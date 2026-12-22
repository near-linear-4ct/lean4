import RamGroups
import DFlat.Plane.Placement
import DFlat.Simultaneous.Family

/-! The inactive vertices are exactly the union of the interiors of the
patches that have yet to be restored. -/
namespace DFlat.Ram.FillMany
open GraphMinor.Compute Local Plane Plane.Rotation Classical
variable {n e f : ℕ}

def interiorOf (B : Book) (p : MatchAt n) : Fin (n+1) → Prop :=
  Rotation.interior (B p.1).g p.2

def deleted (B : Book) (xs : List (MatchAt n)) (x : Fin (n+1)) : Prop :=
  ∃ p ∈ xs, interiorOf B p x

noncomputable def active (B : Book) (xs : List (MatchAt n)) (x : Fin (n+1)) : Bool :=
  decide (¬ deleted B xs x)

def suspended (G : Rotation n e f) (B : Book) (xs : List (MatchAt n)) :
    Fin (n+1) → Fin (n+1) → Prop :=
  Simultaneous.remove G.H (interiorOf B) xs

noncomputable def remaining (X ps : List (MatchAt n)) : List (MatchAt n) :=
  X.filter fun p => decide (p ∉ ps)

def Separated (G : Rotation n e f) (B : Book) (p q : MatchAt n) : Prop :=
  ∀ x ∈ supportOf B p, ∀ y ∈ supportOf B q, x ≠ y ∧ ¬ G.H x y

theorem mem_support {B : Book} {p : MatchAt n} {x : Fin (n+1)} :
    x ∈ supportOf B p ↔ interiorOf B p x := by
  simp only [supportOf,List.mem_map,Structure.mem_vertices,Structure.Internal,interiorOf,Rotation.interior]
  constructor
  · rintro ⟨i,⟨lo,hi⟩,eq⟩
    exact ⟨i,lo,hi,eq⟩
  · rintro ⟨i,lo,hi,eq⟩
    exact ⟨i,⟨lo,hi⟩,eq⟩

@[simp] theorem active_iff {B : Book} {xs : List (MatchAt n)} {x : Fin (n+1)} :
    active B xs x = true ↔ ¬ deleted B xs x := by simp [active]

@[simp] theorem inactive_iff {B : Book} {xs : List (MatchAt n)} {x : Fin (n+1)} :
    active B xs x = false ↔ deleted B xs x := by simp [active]

theorem suspended_iff_active {G : Rotation n e f} {B : Book} {xs : List (MatchAt n)}
    {x y : Fin (n+1)} :
    suspended G B xs x y ↔ G.H x y ∧ active B xs x = true ∧ active B xs y = true := by
  simp [suspended,Simultaneous.remove,Plane.delete,deleted]

@[simp] theorem mem_remaining {X ps : List (MatchAt n)} {p : MatchAt n} :
    p ∈ remaining X ps ↔ p ∈ X ∧ p ∉ ps := by simp [remaining]

end DFlat.Ram.FillMany
