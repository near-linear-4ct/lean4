import DFlat.Layout
open Probe
namespace DFlat

theorem covers_more {f g : Nat} {w : Work} {X : Row → Prop} {s : Row}
    (hfg : f ≤ g) (h : covers f w X s) : covers g w X s := by
  induction f generalizing g w X with
  | zero => exact covers_of_mem g w s h
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      cases w with
      | nil => exact h
      | cons a tail =>
        cases a; rw [covers] at h ⊢
        exact fun k hk => ih (by omega) (h k hk)

/-- No wire is both the lower and upper endpoint of a switch. -/
def disjoint (net : List Layer) : Bool :=
  net.all fun (gap, mask) => mask &&& (mask <<< gap) == 0

def fromLayer (p : Nat) (layer : Layer) : Nat :=
  let (gap,mask) := layer
  if mask.testBit p then gap+p else if (mask <<< gap).testBit p then p-gap else p

/-- Trace an output bit backwards through a list of parallel exchanges. -/
def source (net : List Layer) (p : Nat) : Nat := net.foldr (fun r k => fromLayer k r) p

theorem network_read {net : List Layer} (h : disjoint net = true) (x p : Nat) :
    (net.foldl exchange x).testBit p = x.testBit (source net p) := by
  induction net generalizing x with
  | nil => rfl
  | cons a tail ih =>
    obtain ⟨gap,mask⟩ := a
    simp only [disjoint, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [List.foldl_cons, ih h.2]
    rw [exchange_read x mask gap (source tail p) (by rw [← Nat.testBit_and,h.1]; simp)]
    simp only [source,List.foldr_cons,fromLayer]
    split <;> simp_all <;> split <;> rfl

/-- A declarative reachability relation on the supplied layout. Each
transition selects one of three orientations, then faces every matching.
This relation contains no packed bit-vector operations on the evolving table.
Identifying wires with ring-color renamings is a separate obligation. -/
def Reach (gs : List Feasible.Shape) (net : List Layer) (seed : Nat) :
    Nat → Nat → Prop
  | 0, p => seed.testBit p = true
  | n+1, p =>
    ∃ m pos s, Slot gs m pos ∧
      (p = pos s ∨ source net p = pos s ∨ source net.reverse p = pos s) ∧
      ∀ cs, Matching (m/2) [(m-1,m/2)] cs →
        ∃ z, switches cs s z ∧ Reach gs net seed n (pos z)

def clean (gs : List Feasible.Shape) (y : Nat) : Prop :=
  y &&& validMask gs = y

instance (gs : List Feasible.Shape) (y : Nat) : Decidable (clean gs y) :=
  inferInstanceAs (Decidable (y &&& validMask gs = y))

def Verified (gs : List Feasible.Shape) (net : List Layer) (seed n x : Nat) : Prop :=
  ∀ p, x.testBit p = true → Reach gs net seed n p

theorem start (gs net x) : Verified gs net x 0 x := fun _ h => h

/-- A checkpoint uses the computed equality once. Cleanliness can be
checked separately on the supplied output literal, without calling step. -/
theorem advance_verified {gs : List Feasible.Shape} {net : List Layer} {seed n x y : Nat}
    (hg : Good gs) (hn : disjoint net = true) (before : Verified gs net seed n x)
    (eqn : Feasible.step gs net x = y) (hy : clean gs y) :
    Verified gs net seed (n+1) y := by
  let z := Feasible.grades gs x
  have hrev : disjoint net.reverse = true := by simpa [disjoint] using hn
  have out (p : Nat) : y.testBit p = true ↔
      z.testBit p = true ∨ z.testBit (source net p) = true ∨
      z.testBit (source net.reverse p) = true := by
    rw [← eqn]
    simp only [Feasible.step, Nat.testBit_or, network_read hn, network_read hrev,
      Bool.or_eq_true, or_assoc]
    rfl
  intro p hp
  have hq : ∃ q, z.testBit q = true ∧ (p = q ∨ source net p = q ∨ source net.reverse p = q) := by
    rcases (out p).mp hp with h|h|h
    · exact ⟨_,h,Or.inl rfl⟩
    · exact ⟨_,h,Or.inr (Or.inl rfl)⟩
    · exact ⟨_,h,Or.inr (Or.inr rfl)⟩
  obtain ⟨q,hz,hlink⟩ := hq
  have hmask : (validMask gs).testBit q = true := by
    have h := (out q).mpr (Or.inl hz)
    unfold clean at hy
    rw [← hy, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.2
  obtain ⟨m,pos,s,hslot,rfl⟩ := mask_slot hg hmask
  rw [Reach]
  refine ⟨m,pos,s,hslot,hlink,?_⟩
  have h := covers_more (Nat.sub_le (m/2) 1) ((grades_read hg hslot x s).mp hz)
  intro cs hcs
  obtain ⟨a,ha,ha'⟩ := (covers_iff _ _ _ _).mp h cs hcs
  exact ⟨a,ha,before _ ha'⟩

theorem all_covered {gs net seed n}
    (h : Verified gs net seed n (validMask gs)) :
    ∀ p, (validMask gs).testBit p = true → Reach gs net seed n p := h

end DFlat
