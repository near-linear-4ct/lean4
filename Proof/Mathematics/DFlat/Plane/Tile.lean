import DFlat.Plane.CutSideAtlas

/-! There are five ways to fill a face, after rotating its boundary so
a designated fan vertex has index zero. A local number below r denotes
a boundary dart. Remaining numbers occur in pairs for the new edges.
Vertex 5 is the center, when present. -/
namespace DFlat.Plane.Tile

abbrev Kind := Fin 5
def rim (k : Kind) : Nat := if k = 0 then 3 else if k = 1 ∨ k = 3 then 4 else 5
def hub (k : Kind) := decide (3 ≤ k.val)
def added (k : Kind) := if hub k then rim k else rim k - 3
def triangles (k : Kind) := if hub k then rim k else rim k - 2
def span (k : Kind) := rim k + 2 * added k
def successor (k : Kind) (i : Nat) := (i+1) % rim k
def prior (k : Kind) (i : Nat) := (i + rim k - 1) % rim k
def extra (k : Kind) (i : Nat) (back : Bool) := rim k + 2*i + back.toNat
def number (k : Kind) (d : Nat) := (d-rim k)/2
def back (k : Kind) (d : Nat) := decide ((d-rim k)%2 = 1)
def flip (k : Kind) (d : Nat) := extra k (number k d) (!(back k d))

def fromV (k : Kind) (d : Nat) : Nat :=
  if d < rim k then d
  else if back k d then (if hub k then number k d else number k d + 2)
  else if hub k then 5 else 0

def toV (k : Kind) (d : Nat) :=
  if d < rim k then successor k d else fromV k (flip k d)

def face (k : Kind) (d : Nat) :=
  if d < rim k then
    if hub k then d else min (rim k - 3) (d-1)
  else if hub k then
    if back k d then prior k (number k d) else number k d
  else if back k d then number k d else number k d + 1

def step (k : Kind) (d : Nat) :=
  if d < rim k then
    if hub k then extra k (successor k d) true
    else if d = 0 ∨ d = rim k-2 then d+1
    else if d = rim k-1 then (if rim k = 3 then 0 else extra k (rim k-4) false)
    else extra k (d-1) true
  else if hub k then
    if back k d then extra k (prior k (number k d)) false else number k d
  else if back k d then
    if number k d = 0 then 0 else extra k (number k d-1) false
  else number k d + 2

def turn (k : Kind) (d : Nat) := if d < rim k then d else step k (flip k d)

def reachable (k : Kind) (x y : Nat) :=
  y = x ∨ y = turn k x ∨ y = turn k (turn k x) ∨ y = turn k (turn k (turn k x)) ∨
    y = turn k (turn k (turn k (turn k x)))

theorem counts (k : Kind) :
    3 ≤ rim k ∧ rim k ≤ 5 ∧ span k ≤ 15 ∧ 0 < triangles k ∧ triangles k ≤ 5 ∧
    triangles k + (hub k).toNat = added k + 1 := by decide +revert +kernel

theorem extra_ok (k : Kind) (i : Nat) (b : Bool) :
    rim k ≤ extra k i b ∧ (extra k i b < span k ↔ i < added k) ∧
    number k (extra k i b) = i ∧ back k (extra k i b) = b := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold extra;omega
  · unfold extra span;have := Bool.toNat_le b;omega
  · unfold number extra;have := Bool.toNat_le b;omega
  · unfold back
    cases b
    · apply decide_eq_false;unfold extra;simp
    · apply decide_eq_true;unfold extra;simp only [Bool.toNat_true];omega

theorem extra_decode {k : Kind} {i : Nat} (h : rim k ≤ i) :
    extra k (number k i) (back k i) = i := by
  simp only [extra,number,back]
  by_cases p : (i-rim k)%2 = 1 <;> simp [p] <;> omega

instance (k x y) : Decidable (reachable k x y) := by unfold reachable;infer_instance

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

theorem edge (k : Kind) (i : Nat) (h : i < span k) :
    step k i < span k ∧ step k (step k (step k i)) = i ∧
    fromV k (step k i) = toV k i ∧ face k i < triangles k ∧ face k (step k i) = face k i ∧
    (fromV k i < rim k ∨ (fromV k i = 5 ∧ hub k = true)) ∧ fromV k i ≠ toV k i ∧
    (rim k ≤ i → flip k i < span k ∧ (fromV k i < rim k →
      reachable k (step k (prior k (fromV k i))) i ∧ reachable k i (fromV k i))) := by
  have test : ∀ k : Kind, ∀ d : Fin 15, d.val < span k →
      step k d < span k ∧ step k (step k (step k d)) = d.val ∧
      fromV k (step k d) = toV k d ∧ face k d < triangles k ∧ face k (step k d) = face k d ∧
      (fromV k d < rim k ∨ (fromV k d = 5 ∧ hub k = true)) ∧ fromV k d ≠ toV k d ∧
      (rim k ≤ d.val → flip k d < span k ∧ (fromV k d < rim k →
        reachable k (step k (prior k (fromV k d))) d ∧ reachable k d (fromV k d))) := by decide +kernel
  exact test k ⟨i,by have := (counts k).2.2.1;omega⟩ h

theorem around (k : Kind) (i : Nat) (h : i < rim k) :
    reachable k (step k i) (successor k i) ∧ prior k i < rim k ∧
    successor k (prior k i) = i ∧ successor k i < rim k := by
  have test : ∀ k : Kind, ∀ d : Fin 5, d.val < rim k →
    reachable k (step k d) (successor k d) ∧ prior k d < rim k ∧
    successor k (prior k d) = d.val ∧ successor k d < rim k := by decide +kernel
  exact test k ⟨i,by have := (counts k).2.1;omega⟩ h

theorem pair (k : Kind) (i j : Nat) (hi : i < span k) (hj : j < span k) :
    (face k i = face k j → i=j ∨ step k i = j ∨ step k (step k i) = j) ∧
    (fromV k i = fromV k j → toV k i = toV k j → i=j) ∧
    (fromV k i = 5 → fromV k j = 5 → reachable k i j) := by
  have test : ∀ k : Kind, ∀ a b : Fin 15, a.val < span k → b.val < span k →
    (face k a = face k b → a.val=b.val ∨ step k a = b.val ∨ step k (step k a) = b.val) ∧
    (fromV k a = fromV k b → toV k a = toV k b → a.val=b.val) ∧
    (fromV k a = 5 → fromV k b = 5 → reachable k a b) := by decide +kernel
  have := (counts k).2.2.1
  exact test k ⟨i,by omega⟩ ⟨j,by omega⟩ hi hj

theorem covers (k : Kind) (i : Nat) (h : i < triangles k) :
    ∃ j, j < rim k ∧ face k j = i := by
  have test : ∀ k : Kind, ∀ i : Fin 5, i.val < triangles k →
    ∃ j : Fin 5, j.val < rim k ∧ face k j = i.val := by decide +kernel
  obtain ⟨j,hj,eq⟩ := test k ⟨i,by have := (counts k).2.2.2.2.1;omega⟩ h
  exact ⟨j,hj,eq⟩

end DFlat.Plane.Tile
