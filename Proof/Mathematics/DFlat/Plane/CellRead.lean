import DFlat.Plane.BoardRim
import DFlat.Plane.CellRim
import DFlat.Plane.CellMenu
import DFlat.Plane.CellDisk

/-! Relate the quotient boundary to the vertex names in the original
input. The same map reads every stored coloring of a given cell. -/
namespace DFlat.Plane.Rotation.Laminar
open Outside Recurrence.Tree Classical Tile
variable {n e f m k l : Nat} {G : Rotation n e f} {H : Rotation m k l}
  {L : List (List (Dart e))} {root : Fin (n+1)} {D : Domains n L}
  {c : Part n L} {v : Fin (m+1) → Fin (n+1)} {keep : Fin e → Prop}
  {cuts : ∀ i : Label L, Cut G root i.val} {r : G.Restriction H v keep}

namespace CellLayout
open CellModes DFlat.Cycles
variable {p : Placement G c} (t : CellLayout p r cuts) (F : t.board.Filling) (q : Requests p)
    (apart : Apart G L) (j : Fin (l+1))
noncomputable section

def read : Fin (n+1) → Fin (t.remaining F q-1+1) :=
  t.project F q apart ∘ t.old F ∘ backIndex v

def original (i : Nat) := v (H.tail ((t.board.poly j).dart i))

theorem read_original (i : Nat) :
    t.read F q apart (t.original j i) = t.project F q apart (F.point j i) :=
  by
    let a := H.tail ((t.board.poly j).dart i)
    have h : ∃ u, v u = v a := ⟨a,rfl⟩
    change t.project F q apart (t.old F (backIndex v (v a))) = _
    rw [backIndex,dite_eq_left h,r.vertex_inj _ _ h.choose_spec]
    rfl

theorem disk_edges (faces : CellFaces D c cuts r) (star : hub (t.board.kind j) = true) :
    Edges (t.diskGraph F q apart j)
      ((List.range (rim (t.board.kind j))).map fun i =>
        (t.project F q apart (F.point j i),
         t.project F q apart (F.point j (successor (t.board.kind j) i)))) := by
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have bound := List.mem_range.mp hi
  exact ⟨t.rim_ne F q apart j faces bound,_,_,F.rim_edge j star bound,rfl,rfl⟩

def indexRing : Five.Ring (Fin (n+1)) :=
  ⟨t.original j 0,t.original j 1,t.original j 2,t.original j 3,t.original j 4⟩

theorem disk_four (faces : CellFaces D c cuts r) (star : hub (t.board.kind j) = true)
    (size : rim (t.board.kind j) = 4) :
    let x := t.read F q apart ∘ t.original j
    let arcs := [(x 0,x 1),(x 1,x 2),(x 2,x 3),(x 3,x 0)]
    DiskOrder (t.diskGraph F q apart j) arcs ∧ Edges (t.diskGraph F q apart j) arcs := by
  simp only [Function.comp_apply,t.read_original]
  exact ⟨t.disk_order F q apart j faces star (F.four_order j star size),
    by simpa [successor,size,List.range_succ] using t.disk_edges F q apart j faces star⟩

theorem disk_five (faces : CellFaces D c cuts r) (star : hub (t.board.kind j) = true)
    (size : rim (t.board.kind j) = 5) :
    (transport (t.read F q apart) (t.indexRing j)).Disk (t.diskGraph F q apart j) := by
  simp only [Five.Ring.Disk,Five.Ring.arcs,transport,indexRing,chain,t.read_original]
  exact ⟨by simpa [successor,size,List.range_succ] using t.disk_edges F q apart j faces star,
    t.disk_order F q apart j faces star (F.five_order j star size)⟩

theorem star_three (star : hub (t.board.kind j) = true) (size : rim (t.board.kind j) = 5)
    {paint} (s : t.Solution F q (paint ∘ t.project F q apart)) :
    Five.Three (paint ∘ (transport (t.read F q apart) (t.indexRing j)).atPos) := by
  refine ⟨paint (t.project F q apart (F.pole j)),?_⟩
  intro i
  have point : (transport (t.read F q apart) (t.indexRing j)).atPos i =
      t.project F q apart (F.point j i.val) := by
    rw [at_transport]
    match i with
    | 0 | 1 | 2 | 3 | 4 => exact t.read_original F q apart j _
  rw [Function.comp_apply,point]
  apply Ne.symm
  apply s.proper _ _ (t.star_edge F (j:=j) star (u:=i.val) (by rw [size]; exact i.isLt))
  rintro ⟨_,_,_,bad,_⟩
  exact t.not_pole F j star bad rfl

end
end CellLayout
end DFlat.Plane.Rotation.Laminar
