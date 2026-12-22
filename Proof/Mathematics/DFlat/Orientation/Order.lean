import DFlat.Orientation.Propagate

namespace DFlat.Orientation
open Plane Structure Trace
variable {g : Patch} {rs : Rows}
def checkRows (g : Patch) (rs : Rows) :=
  (vertices g).all fun i =>
    let ns := row g rs i
    distinct ns && (ns.all (neighbors g i).contains) &&
      ((neighbors g i).all ns.contains) &&
      (Rules.turns ns).all fun t => (neighbors g t.1).contains t.2

theorem checkRows_sound (p : checkRows g rs = true) : Order g rs := by
  simp only [checkRows,List.all_eq_true,mem_vertices,Bool.and_eq_true,distinct_iff,
    List.contains_iff_mem,mem_neighbors] at p
  exact ⟨fun i h => (p i h).1.1.1,
         fun i h j => ⟨(p i h).1.1.2 j,(p i h).1.2 j⟩,
         fun i h => (p i h).2⟩

def common (g : Patch) (rs : Rows) (i j : Nat) :=
  (row g rs i).filter (row g rs j).contains

def inside (g : Patch) (x : Nat) := g.ring ≤ x && x < g.ring + g.inner

@[simp] theorem inside_iff {x} : inside g x = true ↔ Internal g x := by
  simp [inside,Internal]

def checkEdges (g : Patch) (rs : Rows) :=
  (vertices g).all fun i => (row g rs i).all fun j =>
    !inside g j || (common g rs i j).length == 2

theorem common_iff (o : Order g rs) {i j z : Nat} (hi : Internal g i) (hj : Internal g j) :
    z ∈ common g rs i j ↔ adjacent g i z ∧ adjacent g j z := by
  simp only [common,List.mem_filter,List.contains_iff_mem,o.adj i hi,o.adj j hj]

theorem checkEdges_sound (o : Order g rs) (p : checkEdges g rs = true) : Regular g := by
  intro i j hi hj e
  have q := List.all_eq_true.mp (List.all_eq_true.mp p _ (mem_vertices.mpr hi))
    _ ((o.adj i hi j).mpr e)
  have k : (common g rs i j).length = 2 := by simpa [inside_iff.mpr hj] using q
  have nd : (common g rs i j).Nodup := List.filter_sublist.nodup (o.nodup i hi)
  have c := fun z => (common_iff (z:=z) o hi hj).symm
  generalize common g rs i j = xs at k nd c
  obtain _|⟨a,_|⟨b,_|⟨_,_⟩⟩⟩ := xs <;> simp at k
  exact ⟨a,b,by simpa using nd,by simpa using c⟩

end DFlat.Orientation
