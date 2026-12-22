import DFlat.Game
open Probe
namespace DFlat.Trace

/-- A lookup table is a *witness*. All claims about the lookup are
verified, including the mapping of the seed to actual interior colors. -/
structure Witness where
  traces : Nat
  interiors : Nat
  positions : Nat

def extract (x width i : Nat) := (x >>> (width*i)) &&& low width

def digits (n : Nat) (x : Nat) : Word :=
  (List.range n).map fun i => extract x 2 i

def code (w : Word) := w.foldr (fun x v => (x-1)+3*v) 0

def lookup (r : Nat) (wit : Witness) (p : Nat) :=
  digits r (extract wit.traces (2*r) p)

def enumerate : Nat → List Row
  | 0 => [fun _ => false]
  | d+1 => (enumerate d).flatMap fun s =>
     [fun i => if i=d+1 then false else s i, fun i => if i=d+1 then true else s i]

theorem enum_complete (d : Nat) (s : Row) :
    ∃ t ∈ enumerate d, ∀ i, 0 < i → i ≤ d → s i = t i := by
  induction d with
  | zero => exact ⟨_,List.mem_cons_self,fun i a b => by omega⟩
  | succ d ih =>
    obtain ⟨t,ht,h⟩ := ih
    let u := fun i => if i=d+1 then s (d+1) else t i
    refine ⟨u,List.mem_flatMap.mpr ⟨t,ht,?_⟩,?_⟩
    · unfold u
      cases s (d+1) <;> simp
    · intro i hi hd
      by_cases e : i=d+1
      · simp [u,e]
      · simp [u,e,h i hi (by omega)]

def checkLane (r : Nat) (wit : Witness) (m : Nat) (pos : Row → Nat) : Bool :=
  let pat := (lookup r wit (pos (fun _ => false))).map (· != 1)
  pat.length == r && arity pat == m && (enumerate (m-1)).all fun s =>
    lookup r wit (pos s) == word pat s

def checkLayout (r : Nat) (wit : Witness) : Nat → List Feasible.Shape → Bool
  | _,[] => true
  | off,(m,b,w,lanes)::rest =>
    (List.range lanes).all (fun l => checkLane r wit m (fun s => off + addr b l (m-1) s)) &&
      checkLayout r wit (off+w) rest

variable {r m : Nat} {gs : List Feasible.Shape} {wit : Witness} {pos : Row → Nat}

theorem layout_decodes (hp : Slot gs m pos) (off : Nat)
    (h : checkLayout r wit off gs = true) :
    ∃ pat, pat.length = r ∧ arity pat = m ∧ ∀ s, lookup r wit (off + pos s) = word pat s := by
  induction hp generalizing off with
  | @here gs m b w lanes l hl =>
    rw [checkLayout, Bool.and_eq_true, List.all_eq_true] at h
    have t := h.1 l (List.mem_range.mpr hl)
    unfold checkLane at t
    let pat := (lookup r wit (off + addr b l (m-1) (fun _ => false))).map (· != 1)
    change ((pat.length == r && arity pat == m) && (enumerate (m-1)).all
      (fun s => lookup r wit (off + addr b l (m-1) s) == word pat s)) = true at t
    simp only [Bool.and_eq_true, beq_iff_eq,List.all_eq_true] at t
    obtain ⟨⟨hr,hm⟩,he⟩ := t
    refine ⟨pat,hr,hm,?_⟩
    intro s
    obtain ⟨a,ha,hq⟩ := enum_complete (m-1) s
    rw [addr_congr b l hq,he _ ha,word_congr (s := s) (t := a) (pat := pat)
      (fun i hi hk => hq i hi (by omega))]
  | later _ ih =>
    rw [checkLayout, Bool.and_eq_true] at h
    simpa only [Nat.add_assoc] using ih _ h.2

def checkWires (g : Patch) (gs : List Feasible.Shape) (net : List Layer)
    (wit : Witness) (seed n : Nat) : Bool :=
  (List.range n).all fun p => !(validMask gs).testBit p ||
    let w := lookup g.ring wit p
    rotates w (lookup g.ring wit (source net p)) &&
    rotates w (lookup g.ring wit (source net.reverse p)) &&
    (!seed.testBit p || proper g w (digits g.inner (extract wit.interiors (2*g.inner) p)))

def checkDomain (g : Patch) (gs : List Feasible.Shape) (wit : Witness) :=
  (words g.ring).all fun w => !closed w ||
    let p := extract wit.positions 16 (code w)
    (validMask gs).testBit p && lookup g.ring wit p == w

theorem decode_game {g : Patch} {net : List Layer} {seed n v k : Nat}
    (hg : Good gs) (hl : checkLayout g.ring wit 0 gs = true)
    (hnet : checkWires g gs net wit seed n = true) (hsize : validMask gs < 2^n)
    (hv : (validMask gs).testBit v = true) (hw : BoundaryWins gs net seed k v) :
    Game g k (lookup g.ring wit v) := by
  unfold checkWires at hnet
  rw [List.all_eq_true] at hnet
  refine game_of_decoder (f:=lookup g.ring wit) hg ?_ ?_ hv hw
  · intro m pos hp
    simpa only [Nat.zero_add] using layout_decodes hp 0 hl
  · intro v hv
    have hlt : v < n := by
      apply Nat.lt_of_not_ge
      intro ge
      exact (Nat.not_le_of_lt hsize)
        (Nat.le_trans (Nat.pow_le_pow_right (by decide) ge) (Nat.ge_two_pow_of_testBit hv))
    have he := hnet v (List.mem_range.mpr hlt)
    simp only [hv, Bool.not_true,Bool.false_or,Bool.and_eq_true] at he
    refine ⟨he.1,fun hs => ⟨digits g.inner (extract wit.interiors (2*g.inner) v),?_⟩⟩
    simpa only [hs,Bool.not_true,Bool.false_or] using he.2

theorem certify {g : Patch} {net : List Layer} {seed n k : Nat}
    (hg : Good gs) (hl : checkLayout g.ring wit 0 gs = true)
    (hnet : checkWires g gs net wit seed n = true) (hsize : validMask gs < 2^n)
    (dom : checkDomain g gs wit = true)
    (h : ∀ v, (validMask gs).testBit v = true → BoundaryWins gs net seed k v) :
    Certified g k := by
  intro w len hw hc
  rw [checkDomain, List.all_eq_true] at dom
  have hp := dom w (mem_words.mpr ⟨len,hw⟩)
  simp only [hc,Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at hp
  rw [← hp.2]
  exact decode_game hg hl hnet hsize hp.1 (h _ hp.1)

end DFlat.Trace
