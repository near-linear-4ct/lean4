import RestoreExterior
import DFlat.Recurrence.Time

/-! Connecting the explicit structural alternatives to the configuration
branch of §12. Restricting the rich history to the original residual
graph also gives the mathematical extension property of Task 14.1. -/
namespace DFlat.Structure.Restore
open Plane Plane.Rotation Outside Simultaneous

variable {n e f : Nat} {G : Rotation n e f}
    {xs : List (PlacementData n)} {t : G.Triangulated}

def changes (r : Nat) := 25 * scale * (r.log2 + 1)

/-- Given any proper coloring of the smaller graph, choose a coloring of
the original graph. On the original survivor set the result is reachable
from the supplied coloring by the same number of Kempe changes. -/
def Restores (G : Rotation n e f) (xs : List (PlacementData n)) :=
  ∀ c, Coloring (residual G xs) c → ∃ full, Coloring G.H full ∧
    Path (suspended G) ring (changes xs.length) xs (inflate xs c) [] full ∧
    Reaches (residual G xs) (changes xs.length) c (full ∘ embed xs)

theorem reinsert (ok : ∀ p ∈ xs, patchOK t p) (sep : Separated G xs) :
    Restores G xs := by
  intro c hc
  let p := fun a h => Classical.choice (patch_occurs (ok a h))
  obtain ⟨d,path,hd⟩ := restore_family (r:=ring) t.sphere (apart t sep) p
    (fun a _ => (catalogue_properties a.1).diameter)
    (fun a h => (ok a h).2.1) (inflate_ok hc)
  have steps := project (J:=residual G xs) (emb:=embed xs) path
    (fun ys sub => remains sub) (incident ok sep)
  rw [restrict_inflate] at steps
  exact ⟨d,hd,path,steps⟩

theorem reinsert_realized (ok : ∀ p ∈ xs, realized t p) (sep : Separated G xs) :
    Restores G xs :=
  reinsert (t:=t) (fun a h => (ok a h).1) sep

theorem smaller (ok : ∀ p ∈ xs, patchOK t p) (sep : Separated G xs) :
    (remaining xs).length + xs.length ≤ n+1 :=
  Triangulated.size_after_deletion (r:=ring) (distinct sep) (apart t sep)
    (fun a h => Classical.choice (patch_occurs (ok a h)))

theorem positive (ok : ∀ p ∈ xs, patchOK t p) (sep : Separated G xs) :
    0 < (remaining xs).length := by
  apply List.length_pos_iff.mpr
  intro eq
  have nonempty : ∃ y, ¬ ∃ p ∈ xs, patchSupport p y := by
    cases xs with
    | nil => exact ⟨0,by simp⟩
    | cons a l =>
      have ha := (exteriors ok sep).disk _ (List.Sublist.refl _) a List.mem_cons_self
      obtain ⟨y,h⟩ := boundary_edge ha.1 List.mem_cons_self
      exact ⟨_,h.2.1⟩
  obtain ⟨y,hy⟩ := nonempty
  have mem : y ∈ remaining xs := Charge.mem_vertices.mpr hy
  rw [eq] at mem; contradiction

theorem step_bound (ok : ∀ p ∈ xs, patchOK t p) (sep : Separated G xs) :
    changes xs.length ≤ 25 * (3 * 2^18)^25 * ((n+1).log2 + 1) := by
  have size := smaller ok sep
  have le : xs.length.log2 ≤ (n+1).log2 := by
    by_cases h : xs.length = 0
    · simp [h]
    exact Recurrence.log_mono (by omega) (by omega)
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right le 1)

/-- The recursion branch uses the same denominator as the count theorem.
Both proof statements continue to name the given list of placements. -/
theorem branch (ok : ∀ p ∈ xs, patchOK t p) (sep : Separated G xs)
    {K : Nat} (many : n+1 ≤ K * xs.length) :
    Recurrence.Branch K (n+1) [(remaining xs).length] ∧
    K * (remaining xs).length + (n+1) ≤ K * (n+1) ∧
    Restores G xs := by
  have size := smaller ok sep
  have budget := Nat.mul_le_mul_left K size
  rw [Nat.mul_add] at budget
  exact ⟨.configs many (positive ok sep) size,
    Nat.le_trans (Nat.add_le_add_left many _) budget,reinsert ok sep⟩

/-- The output is an actual family certified by the explicit structural
theorem. In the second alternative the whole returned family can be used
at once. There is no second choice of a smaller subfamily. -/
theorem structural_branch (t : G.Triangulated) :
    Family t (fun ds => G.Obstructing ds ∧ G.Chordless ds)
      (fun ds x => x ∈ ds.map G.tail) ∨
    ∃ xs : List (PlacementData n),
      n+1 ≤ familyBound * xs.length ∧
      (∀ p ∈ xs, realized t p ∧ (∃ y, patchSupport p y) ∧
        ∀ y, patchSupport p y → t.graph.degree y ≤ 12) ∧
      Separated G xs ∧
      Recurrence.Branch familyBound (n+1) [(remaining xs).length] ∧
      familyBound * (remaining xs).length + (n+1) ≤ familyBound * (n+1) ∧
      changes xs.length ≤ 25 * (3 * 2^18)^25 * ((n+1).log2 + 1) ∧
      Restores G xs := by
  rcases structural t with cycles|⟨xs,many,valid,sep⟩
  · exact .inl cycles
  have ok := fun a ha => (valid a ha).1.1
  obtain ⟨step,cost,restore⟩ := branch ok sep many
  exact .inr ⟨xs,many,valid,sep,step,cost,step_bound ok sep,restore⟩

#print axioms reinsert_realized
#print axioms branch
#print axioms structural_branch
end DFlat.Structure.Restore
