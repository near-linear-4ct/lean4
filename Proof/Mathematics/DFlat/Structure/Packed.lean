import DFlat.Structure.Fan
import DFlat.Structure.BeltCheck

namespace DFlat.Structure.Fast
open Trace Outside

/-! Each vertex owns a 96-bit lane of sixteen base-64 digits. A neighbor
label is stored one higher so zero terminates the row. The capacity and
endpoint conditions are part of the checked input. -/
def slot (t u : Nat) := (t >>> (96*u)) % (2^96)
def push (t u v : Nat) := t + ((slot t u * 63 + v + 1) <<< (96*u))
def table : List (Nat × Nat) → Nat
  | [] => 0
  | (x,y)::es => push (push (table es) x y) y x
def valid : List (Nat × Nat) → Bool
  | [] => true
  | (x,y)::es =>
      x != y && x < 63 && y < 63 && slot (table es) x < 2^90 &&
        slot (table es) y < 2^90 && valid es
def decode : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,t => if t == 0 then [] else (t%64 - 1) :: decode n (t/64)


private theorem same (t i j : Nat) (lim : slot t i < 2^90) (small : j < 63) :
    slot (push t i j) i = slot t i * 64 + j + 1 := by
  unfold push slot
  simp only [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,
    Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 2 > 0))]
  change ( (t / 2 ^ (96*i)) + ((t / 2 ^ (96*i)) % (2^96) * 63 + j + 1)) % (2^96) = _
  generalize h : t / 2 ^ (96*i) = y
  unfold slot at lim
  rw [Nat.shiftRight_eq_div_pow,h] at lim
  have e : y + (y%(2^96)*63+j+1) =
      (y%(2^96)*64+j+1) + (2^96)*(y/(2^96)) := by omega
  rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]

private theorem other (t i j k : Nat) (ne : k ≠ i) (lim : slot t i < 2^90)
    (small : j < 63) : slot (push t i j) k = slot t k := by
  let add := slot t i * 63 + j + 1
  have pos : 0 < 2 := by decide
  change ((t + (add <<< (96*i))) >>> (96*k)) % (2^96) = _
  rw [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,slot,Nat.shiftRight_eq_div_pow]
  rcases Nat.lt_or_gt_of_ne ne with a|a
  · obtain ⟨m,eq⟩ : ∃ m, 96*i = 96+ m + 96*k := ⟨96*i-96-96*k,by omega⟩
    rw [eq,Nat.pow_add,Nat.pow_add,← Nat.mul_assoc,
      Nat.add_mul_div_right _ _ (Nat.pow_pos pos),Nat.mul_comm (2^96),← Nat.mul_assoc,
      Nat.add_mul_mod_self_right]
  · obtain ⟨m,eq⟩ : ∃ m, 96*k = 96*i + (96+m) := ⟨96*k-96*i-96,by omega⟩
    rw [eq,Nat.pow_add,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_right _ _ (Nat.pow_pos pos),Nat.pow_add,
      ← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
    have l : (t / 2^(96*i)) % 2^96 = slot t i := by rw [slot,Nat.shiftRight_eq_div_pow]
    have r : (t / 2^(96*i) + add) / 2^96 = (t / 2^(96*i)) / 2^96 := by
      unfold add
      omega
    rw [r]

def encode : List Nat → Nat
  | [] => 0
  | i::xs => encode xs * 64 + i + 1

private def listAt (es : List (Nat × Nat)) (v : Nat) : List Nat :=
  es.filterMap fun (a,b) => if a == v then some b else if b == v then some a else none

private theorem encode_ok {es : List (Nat × Nat)} (h : valid es = true) (v : Nat) :
    slot (table es) v = encode (listAt es v) ∧ ∀ i ∈ listAt es v, i < 63 := by
  induction es with
  | nil => simp [slot,table,encode,listAt]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at h
    obtain ⟨⟨⟨⟨⟨ab,la⟩,lb⟩,ca⟩,cb⟩,tail⟩ := h
    obtain ⟨eq,bounds⟩ := ih tail
    have c : slot (push (table es) a b) b < 2^90 := by rw [other _ _ _ _ ab.symm ca lb]; exact cb
    rw [table]
    unfold listAt at bounds eq ⊢
    simp at bounds
    by_cases e : a=v
    · subst v
      rw [other _ _ _ _ ab c la,same _ _ _ ca lb,eq]
      simp [encode,lb]
      exact bounds
    by_cases k : b=v
    · subst v
      rw [same _ _ _ c la,other _ _ _ _ ab.symm ca lb,eq]
      simp [e,encode,la]
      exact bounds
    rw [other _ _ _ _ (Ne.symm k) c la,other _ _ _ _ (Ne.symm e) ca lb,eq]
    simp [e,k]
    exact bounds

private theorem roundtrip {n : Nat} {xs : List Nat} (lim : encode xs < 64^n)
    (small : ∀ x ∈ xs, x < 63) : decode n (encode xs) = xs := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons x xs => rw [encode,Nat.pow_zero] at lim;omega
  | succ n ih =>
    cases xs with
    | nil => simp [decode,encode]
    | cons x xs =>
      have lx := small x (.head _)
      rw [encode,Nat.pow_succ] at lim
      rw [decode,encode,ite_eq_right (by simp)]
      rw [show (encode xs*64+x+1)%64-1 = x by omega,
          show (encode xs*64+x+1)/64 = encode xs by omega]
      exact congrArg _ (ih (by omega) (fun a m => small a (.tail _ m)))

def read (g : Patch) (v : Nat) := decode 16 (slot (table g.edges) v)

theorem ok {g : Patch} (h : valid g.edges = true) : read g = neighbors g := by
  funext v
  obtain ⟨eq,small⟩ := encode_ok h v
  rw [read,eq]
  apply roundtrip _ small
  rw [← eq]
  exact Nat.mod_lt _ (by decide : 2^96 > 0)

end DFlat.Structure.Fast

namespace DFlat.Structure.Fast
open Trace Outside

abbrev Adj := Nat → List Nat

def inside (g : Patch) (adj : Adj) (v : Nat) :=
  (adj v).filter fun x => g.ring ≤ x && x < g.ring + g.inner

def linked (adj : Adj) : List Nat → Bool
  | x :: y :: ys => (adj x).contains y && linked adj (y :: ys)
  | _ => true

def localCheck (g : Patch) (adj : Adj) (v : Nat) (path : List Nat) :=
  if path.isEmpty then
    let ext := (adj v).filter fun x => x < g.ring
    ext.all fun x => ext.all fun y => x == y || !(adj x).contains y
  else
    (inside g adj v).all (fun x => path.contains x) &&
    (path.all (fun x => (g.ring ≤ x && x < g.ring + g.inner) && x != v) && linked adj path)

def strip (g : Patch) (adj : Adj) : Nat → List (List Nat) → Bool
  | v, [] => v == g.ring + g.inner
  | v, p :: ps => localCheck g adj v p && strip g adj (v+1) ps

def fanCheck (g : Patch) (adj : Adj) (paths : List (List Nat)) :=
  (List.range g.ring).all (fun x => (inside g adj x).length ≤ 4) &&
  strip g adj g.ring paths

private theorem link_eq (g : Patch) (xs : List Nat) :
    linked (neighbors g) xs = links g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => rw [linked,links,ih]

private theorem strip_eq (g : Patch) (n : Nat) (xs : List (List Nat)) :
    strip g (neighbors g) n xs = fans g n xs := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    rw [strip,fans,ih]
    simp only [localCheck,link_eq]
    rfl

private theorem fan_ok (g : Patch) (ps : List (List Nat))
    (p : fanCheck g (neighbors g) ps = true) : checkFans g ps = true := by
  unfold fanCheck at p
  rw [strip_eq] at p
  exact p

def step (g : Patch) (adj : Adj) (c u : Nat) :=
  c == u || (adj c).contains u || (adj c).any fun v =>
    g.ring ≤ v && v < g.ring+g.inner && (adj v).contains u

def validRow (g : Patch) (adj : Adj) (c u : Nat) :=
  let ns := adj u
  (distinct ns && ns.all (fun w => u != w && w < g.ring+g.inner)) &&
    (5 ≤ ns.length && ns.length ≤ 12 && (ns.length ≤ 8 || u == c)) && step g adj c u

def boundCheck (i : Nat) (g : Patch) (adj : Adj) (c : Nat) :=
  if i == 5059 then check i g c else
  (g.inner ≤ 19 && g.ring ≤ 18) && (g.ring ≤ c && c < g.ring+g.inner) &&
  (vertices g).all (validRow g adj c)

private theorem bounds_ok {i c : Nat} {g : Patch}
    (h : boundCheck i g (neighbors g) c = true) : Bounds i g := by
  unfold boundCheck at h
  split at h
  · exact check_sound h
  next ne =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,mem_vertices] at h
    obtain ⟨⟨size,hc⟩,rows⟩ := h
    simp only [validRow,Bool.and_eq_true,distinct_iff,decide_eq_true_eq, List.all_eq_true,
      mem_neighbors,bne_iff_ne,Bool.or_eq_true,beq_iff_eq] at rows
    refine ⟨size,fun v h => (rows v h).1.1,fun v h => (rows v h).1.2.1,?_,
      fun p => False.elim (ne (beq_iff_eq.mpr p))⟩
    intro _
    refine ⟨c,⟨hc,?_⟩,fun v h e => ((rows v h).1.2.2).resolve_left (Nat.not_le.mpr e)⟩
    intro v hv
    have a := (rows v hv).2
    simp only [step,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem,mem_neighbors,
      List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at a
    rcases a with ((rfl|e)|⟨w,e,h,k⟩)
    · exact .stay hv
    · exact .step hc e (.stay hv)
    · exact .step hc e (.step h k (.stay hv))

def uniq (acc : Nat) : List Spoke → Bool
  | [] => true
  | a::xs =>
    let k := a.1*32+a.2
    !acc.testBit k && uniq (acc ||| (2^k)) xs

def turn (adj : Adj) (x : Spoke) : List Spoke → Bool
  | [] => true
  | y::ys =>
    (if x.2 = y.2 then (adj x.1).contains y.1
     else x.1 == y.1 && (adj x.2).contains y.2) && turn adj y ys

def chainOK (g : Patch) (adj : Adj) (w : Schedule) :=
  let xs := w.2 ++ [w.1]
  (0 < g.ring) && xs.all (fun x =>
    (g.ring ≤ x.1 && x.1 < g.ring+g.inner) &&
    (x.2 < g.ring && (adj x.1).contains x.2)) &&
  uniq 0 xs && turn adj w.1 xs &&
    sides w.1 xs == chain 0 (List.range' 1 (g.ring-1)) 0

private theorem uniq_ok {acc : Nat} {xs : List Spoke} (h : uniq acc xs = true) :
    xs.Nodup ∧ ∀ a ∈ xs, acc.testBit (a.1*32+a.2) = false := by
  induction xs generalizing acc with
  | nil => simp
  | cons a xs ih =>
    simp only [uniq,Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨u,mem⟩ := ih h.2
    refine ⟨List.nodup_cons.mpr ⟨fun k => ?_,u⟩,?_⟩
    · have t := mem a k
      simp [Nat.testBit_or] at t
    · intro b hv
      rcases List.mem_cons.mp hv with rfl|m
      · exact h.1
      · have q := mem b m
        simp only [Nat.testBit_or,Bool.or_eq_false_iff] at q
        exact q.1

private theorem turn_eq (g : Patch) (a : Spoke) (l : List Spoke) :
    turn (neighbors g) a l = Belt.turn g a l := by
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih => rw [turn,Belt.turn,ih]

private theorem belt_ok {g : Patch} {w : Schedule} (h : chainOK g (neighbors g) w = true) :
    Belt g w.1 w.2 := by
  simp only [chainOK,Bool.and_eq_true,turn_eq] at h
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ := h
  exact Belt.sound (Bool.and_eq_true_iff.mpr ⟨a,Bool.and_eq_true_iff.mpr ⟨b,
    Bool.and_eq_true_iff.mpr ⟨(Belt.unique_iff).mpr (uniq_ok c).1,Bool.and_eq_true_iff.mpr ⟨d,e⟩⟩⟩⟩)

def many : Nat → List Patch → List Nat → List (List (List Nat)) → List Schedule → Bool
 | _, [], [], [], [] => true
 | i, g::gs, c::cs, p::ps, w::ws =>
   (valid g.edges && (boundCheck i g (read g) c && (fanCheck g (read g) p &&
    chainOK g (read g) w))) && many (i+1) gs cs ps ws
 | _, _, _, _, _ => false

theorem sound {i : Nat} {gs : List Patch} {ws : List Schedule} (cs : List Nat)
    (ps : List (List (List Nat))) (h : many i gs cs ps ws = true) :
    FromIndex i gs ∧ ListVerified gs ∧ Belt.Covers gs ws := by
  induction gs generalizing i cs ps ws with
  | nil =>
    cases cs <;> cases ps <;> cases ws <;> try contradiction
    exact ⟨by simp [FromIndex],by simp [ListVerified],⟨rfl,by simp⟩⟩
  | cons g gs ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
    cases ps with
    | nil => contradiction
    | cons p ps =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
    simp only [many,Bool.and_eq_true] at h
    obtain ⟨⟨raw,current⟩,rest⟩ := h
    rw [ok raw] at current
    obtain ⟨b,a,z⟩ := current
    obtain ⟨ib,ia,iz⟩ := ih cs ps rest
    refine ⟨?_,?_,⟨by simp [iz.length],?_⟩⟩
    · intro j hj
      cases j with
      | zero => exact bounds_ok b
      | succ j =>
        rw [List.getElem_cons_succ,show i+j.succ=i+1+j by omega]
        exact ib j _
    · intro x m
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨p,fan_ok _ _ a⟩
      · exact ia x m
    · intro j hj jk
      cases j with
      | zero => exact belt_ok z
      | succ j =>
        simp only [List.getElem_cons_succ]
        exact iz.valid j _ _

end DFlat.Structure.Fast
