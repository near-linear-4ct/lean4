import DFlat.Cartwheel.Words
import DFlat.Rules.WheelModels

/-! A two-ring chart. Each vertex of the first ring has a complete star
when its degree is at most eight. At higher degree we use only the triangles
on the two rim edges. The second-ring labels may coincide arbitrarily in
the host, subject to the local rotation constraints. -/

namespace DFlat.Cartwheel.Fan
open Plane Rules Rules.Rotation Rules.Wheel

def prev (d i : Nat) := if i = 1 then d else i-1
def succ (d i : Nat) := if i = d then 1 else i+1

/-- Local slots 0,1,2 are the center, previous spoke and preceding corner.
Slots 3–5 are the private vertices of this fan. 6,7 are the next corner
and next spoke. -/
def slot (d i : Nat) : Nat → Nat
  | 0 => 0
  | 1 => prev d i
  | 2 => d + prev d i
  | 6 => d + i
  | 7 => succ d i
  | k => 2*d + 3*(i-1) + (k-2)

def front : Nat → List Nat
  | 5 => [1,2,6]
  | 6 => [1,2,3,6]
  | 7 => [1,2,3,4,6]
  | 8 => [1,2,3,4,5,6]
  | _ => [1,2]

def triples (d i k : Nat) : Triples :=
  let l := front k
  (l.zip l.tail).flatMap fun p =>
    let a := slot d i p.1
    let b := slot d i p.2
    [(i,a,b),(a,b,i),(b,i,a)]

def triangles (l : List Nat) : Triples :=
  fan 0 (rim l.length) ++
  (rim l.length).flatMap fun i => triples l.length i ((l[i-1]?).getD 9)

variable {n e f d : Nat} {G : Plane.Rotation n e f} {x y u v w z a : Fin (n+1)}

private def layout (k : Nat) := 0::front k ++ [7]

private theorem local_slots (t : G.Triangulated) (hy : 5 ≤ t.graph.degree y)
    (t01 : Turn G y x u) (t12 : Turn G y u v)
    (t67 : Turn G y w z) (t70 : Turn G y z x) :
    ∃ F : Nat → Fin (n+1), F 1 = u ∧ F 2 = v ∧ F 6 = w ∧
      let l := front (stamp t y)
      ∀ p ∈ l.zip l.tail, Turn G y (F p.1) (F p.2) := by
  by_cases high : 9 ≤ t.graph.degree y
  · have eq : stamp t y = 9 := Nat.min_eq_right high
    refine ⟨fun k => [x,u,v,x,x,x,w,z].getD k x,rfl,rfl,rfl,?_⟩
    rw [eq]
    dsimp only
    intro p hp
    change p ∈ [(1,2)] at hp
    obtain rfl := List.mem_singleton.mp hp
    exact t12
  let k := t.graph.degree y
  have eq : stamp t y = k := Nat.min_eq_left (by omega)
  have key : k=5 ∨ k=6 ∨ k=7 ∨ k=8 := by unfold k; omega
  let known := fun i : Nat => decide (i ≤ 1)
  let base := fun i : Nat => if i=0 then x else u
  have nd : (layout k).Nodup := by
    rcases key with h|h|h|h <;> rw [h] <;> decide
  have sz : (layout k).length = k := by
    rcases key with h|h|h|h <;> rw [h] <;> rfl
  have live : 0 ∈ layout k := by unfold layout; simp
  have gap : ((turns (layout k)).filter fun p => known p.1 && !(known p.2)).length ≤ 1 := by
    unfold known
    rcases key with h|h|h|h <;> rw [h] <;> decide
  have adj : ∀ i ∈ layout k, known i = true → G.H y (base i) := by
    intro i _ _
    unfold base; split
    · exact t01.edge
    · exact t01.again.choose_spec.edge
  have check : ((turns (layout k)).all fun p =>
      !(known p.1 && known p.2) || p == (0,1)) = true := by
    unfold known
    rcases key with h|h|h|h <;> rw [h] <;> decide
  have step : ∀ p ∈ turns (layout k), known p.1 = true → known p.2 = true →
      Turn G y (base p.1) (base p.2) := by
    intro p hp a b
    have h := List.all_eq_true.mp check _ hp
    simp [a,b] at h
    subst p
    exact t01
  obtain ⟨F,keep,_,all⟩ := expand t nd sz ⟨0,live,rfl⟩ gap adj step
  have h0 : F 0 = x := keep 0 rfl
  have h1 : F 1 = u := keep 1 rfl
  have required : ([(1,2),(6,7),(7,0)] ++
      (front k).zip (front k).tail).all (turns (layout k)).contains = true := by
    rcases key with h|h|h|h <;> rw [h] <;> decide
  have get (i j : Nat) (h : (i,j) ∈ [(1,2),(6,7),(7,0)] ++ (front k).zip (front k).tail) :
      Turn G y (F i) (F j) :=
    all (i,j) (List.contains_iff_mem.mp (List.all_eq_true.mp required _ h))
  have h2 := get 1 2 (by simp)
  have h6 := get 6 7 (by simp)
  have h7 := get 7 0 (by simp)
  rw [h1] at h2
  rw [h0] at h7
  rw [h7.prev t t70] at h6
  refine ⟨F,h1,h2.next t t12,h6.prev t t67,?_⟩
  rw [eq]
  dsimp only
  intro p hp
  exact all p (List.contains_iff_mem.mp (List.all_eq_true.mp required p (List.mem_append_right _ hp)))

private theorem index {i : Nat} : i ∈ rim d ↔ 0 < i ∧ i ≤ d := by
  simp only [rim,List.mem_range']
  constructor
  · rintro ⟨j,h,eq⟩; omega
  · intro h; exact ⟨i-1,by omega,by omega⟩

private theorem around (hd : d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10) (i : Nat) (hi : i ∈ rim d) :
    prev d i ∈ rim d ∧ succ d i ∈ rim d ∧ succ d (prev d i) = i ∧
    (prev d i,i) ∈ turns (rim d) ∧ (i,succ d i) ∈ turns (rim d) := by
  have all : ((rim d).all fun j =>
      (rim d).contains (prev d j) && (rim d).contains (succ d j) &&
      succ d (prev d j) == j && (turns (rim d)).contains (prev d j,j) &&
      (turns (rim d)).contains (j,succ d j)) = true := by
    rcases hd with rfl|rfl|rfl|rfl <;> decide +kernel
  have h := List.all_eq_true.mp all i hi
  simp only [Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq] at h
  exact ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩

private theorem forward (e : G.H u x) : ∃ y, Turn G u x y := by
  obtain ⟨a,h,z⟩ := e
  exact ⟨_,a,h,z,rfl⟩

private def joinSlots (d : Nat) (v p : Nat → Fin (n+1)) (Q : Nat → Nat → Fin (n+1))
    (j : Nat) :=
  if j ≤ d then v j
  else if j ≤ 2*d then p (j-d)
  else Q ((j-2*d-1)/3+1) ((j-2*d-1)%3+3)

private theorem join_slot (i d : Nat) (hi : 0 < i ∧ i ≤ d)
    (v p : Nat → Fin (n+1)) (Q : Nat → Nat → Fin (n+1)) (k : Nat) (hk : 3 ≤ k ∧ k ≤ 5) :
    joinSlots d v p Q (2*d+3*(i-1)+(k-2)) = Q i k := by
  unfold joinSlots
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  congr 1 <;> omega

theorem extendFor (t : G.Triangulated) (hd : d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10) (deg : t.graph.degree x = d)
    {v : Nat → Fin (n+1)} {l : List Nat} (r : v 0 = x)
    (_perm : ((rim d).map v).Perm (t.graph.nb x))
    (spin : ∀ p ∈ turns (rim d), Turn G x (v p.1) (v p.2))
    (lo : ∀ i ∈ rim d, 5 ≤ t.graph.degree (v i))
    (word : (rim d).map (stamp t ∘ v) = l) :
    ∃ F : Nat → Fin (n+1), (∀ i, i ≤ d → F i = v i) ∧
      ∀ p ∈ triangles l, Turn G (F p.1) (F p.2.1) (F p.2.2) := by
  classical
  have across (i) : ∃ y, (i ∈ rim d → Turn G (v (succ d i)) (v i) y) := by
    by_cases hi : i ∈ rim d
    · have h : Turn G x (v i) (v (succ d i)) := spin _ (around hd i hi).2.2.2.2
      obtain ⟨y,h'⟩ := forward (h.rotate t).again.choose_spec.edge
      exact ⟨y,fun _ => h'⟩
    exact ⟨x,fun e => (hi e).elim⟩
  let p := fun i => (across i).choose
  have out (i) (hi : i ∈ rim d) : Turn G (v (succ d i)) (v i) (p i) :=
    (across i).choose_spec hi
  have one (i) : ∃ Q : Nat → Fin (n+1), i ∈ rim d →
      Q 1 = v (prev d i) ∧ Q 2 = p (prev d i) ∧ Q 6 = p i ∧
      ∀ a ∈ (front (stamp t (v i))).zip (front (stamp t (v i))).tail,
        Turn G (v i) (Q a.1) (Q a.2) := by
    by_cases hi : i ∈ rim d
    · obtain ⟨m,_,eq,pr,nx⟩ := around hd i hi
      have ab : Turn G x (v (prev d i)) (v i) := spin _ pr
      have bc : Turn G x (v i) (v (succ d i)) := spin _ nx
      have side := out (prev d i) m
      rw [eq] at side
      obtain ⟨q,h⟩ := local_slots t (lo i hi) (ab.rotate t) side
        (((out i hi).rotate t).rotate t) ((bc.rotate t).rotate t)
      exact ⟨q,fun _ => h⟩
    exact ⟨v,fun h => False.elim (hi h)⟩
  let Q := fun i => (one i).choose
  let F := joinSlots d v p Q
  have keep (i) (hi : i ≤ d) : F i = v i := by simp [F,joinSlots,hi]
  have corner (i) (hi : i ∈ rim d) : F (d+i) = p i := by
    have := index.mp hi
    unfold F joinSlots
    rw [ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]
  have locate (i) (hi : i ∈ rim d) (k) (hk : k ∈ front (stamp t (v i))) :
      F (slot d i k) = Q i k := by
    obtain ⟨a,b,c,_⟩ := (one i).choose_spec hi
    have bounds : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by
      unfold front at hk
      split at hk <;> simp at hk <;> grind
    have prevMem := (around hd i hi).1
    rcases bounds with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (keep _ (index.mp prevMem).2).trans a.symm
    · exact (corner _ prevMem).trans b.symm
    · exact join_slot i d (index.mp hi) v p Q 3 (by decide)
    · exact join_slot i d (index.mp hi) v p Q 4 (by decide)
    · exact join_slot i d (index.mp hi) v p Q 5 (by decide)
    · exact (corner i hi).trans c.symm
  have len : l.length = d := by rw [←word,List.length_map,rim,List.length_range']
  have entry (i) (hi : i ∈ rim d) : (l[i-1]?).getD 9 = stamp t (v i) := by
    rw [←word,List.getElem?_map,List.getElem?_eq_getElem
      (show i-1 < (rim d).length by have := index.mp hi; simp [rim]; omega)]
    have := index.mp hi
    simp [rim,Nat.add_sub_of_le this.1]
  refine ⟨F,keep,?_⟩
  intro z hz
  rw [triangles,len] at hz
  rcases List.mem_append.mp hz with left|right
  · apply fan_real t _ z left
    intro a ha
    obtain ⟨m,b⟩ := List.of_mem_zip (show (a.1,a.2) ∈ _ from ha)
    have n : a.2 ∈ rim d := (List.mem_append.mp b).elim List.mem_of_mem_drop List.mem_of_mem_take
    rw [keep 0 (by omega),r,keep _ (index.mp m).2,keep _ (index.mp n).2]
    exact spin _ ha
  · obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp right
    rw [entry i hi] at h
    obtain ⟨a,ha,hz⟩ := List.mem_flatMap.mp h
    obtain ⟨m,b⟩ := List.of_mem_zip (show (a.1,a.2) ∈ _ from ha)
    have turn : Turn G (F i) (F (slot d i a.1)) (F (slot d i a.2)) := by
      rw [keep _ (index.mp hi).2,locate i hi _ m,locate i hi _ (List.mem_of_mem_tail b)]
      exact ((one i).choose_spec hi).2.2.2 a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    · exact turn
    · exact (turn.rotate t).rotate t
    · exact turn.rotate t

theorem extend (t : G.Triangulated) (hd : d = 9 ∨ d = 10) (deg : t.graph.degree x = d)
    {v : Nat → Fin (n+1)} {l : List Nat} (r : v 0 = x)
    (_perm : ((rim d).map v).Perm (t.graph.nb x))
    (spin : ∀ p ∈ turns (rim d), Turn G x (v p.1) (v p.2))
    (lo : ∀ i ∈ rim d, 5 ≤ t.graph.degree (v i))
    (word : (rim d).map (stamp t ∘ v) = l) :
    ∃ F : Nat → Fin (n+1), (∀ i, i ≤ d → F i = v i) ∧
      ∀ p ∈ triangles l, Turn G (F p.1) (F p.2.1) (F p.2.2) := by
  exact extendFor t (.inr (.inr hd)) deg r _perm spin lo word

end DFlat.Cartwheel.Fan
