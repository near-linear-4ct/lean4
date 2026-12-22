import RamCellSizing
import RamCellChild

/-! The same command yields the exact quotient and either a tiny palette
or a ready recursive triangulation. -/

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Tile Physical
open Rotation.Laminar CellModes Outside
set_option maxRecDepth 5000

variable {n e f w : Nat} {G : Rotation n e f} {ds : List (List (Plane.Dart e))}
    {s t : State} {q : Prepared G ds s} {plans : Plans n ds}
    {cuts : ∀ i : Label ds, Cut G q.ordered.root i.val} {j : Fin q.ordered.cellPostorder.length}

structure CellReduction (p : PreparedCell q w cuts plans j t)
    (F : p.layout.board.OrderedFilling p.rows.ordering) (apart : Apart G ds) (u : State) where
  edges : Nat
  faces : Nat
  quotient : Rotation (p.layout.remaining F.toFilling p.requests-1) edges faces
  edgeBudget : edges ≤ p.layout.board.edges.length+3*(p.layout.remaining F.toFilling p.requests-1+1)
  packed : Child.Packed u quotient
  relation : ∀ i j, quotient.H i j ↔ imageGraph F.result.H (p.layout.project F.toFilling p.requests apart) i j
  order : u.regs 30 = p.layout.remaining F.toFilling p.requests-1+1
  size : u.regs 650 = p.m+1
  mapSize : u.regs 708 = p.layout.board.vertices.length-1+1
  mapLength : (u.arrs 708).length = p.layout.board.vertices.length-1+1
  map : ∀ x, (u.arrs 708)[x.val]? = some ((p.layout.project F.toFilling p.requests apart) x).val
  result :
    (p.layout.remaining F.toFilling p.requests ≤ 3 ∧
      ∃ paint : Fin (p.layout.remaining F.toFilling p.requests-1+1) → Fin 4,
        (∀ x, (paint x).val = x.val) ∧
        p.layout.Solution F.toFilling p.requests (paint ∘ p.layout.project F.toFilling p.requests apart)) ∨
    (∃ a b, ∃ R : Rotation (p.layout.remaining F.toFilling p.requests-1) a b,
      R.Triangulated ∧ quotient.Simple ∧ quotient.Spherical ∧
      Endpoints u R ∧ Arrays u R ∧ Degrees u R ∧
      ∀ paint, Coloring R.H paint →
        p.layout.Solution F.toFilling p.requests (paint ∘ p.layout.project F.toFilling p.requests apart))

theorem ram_reduce_cell (p : PreparedCell q w cuts plans j t)
    (F : p.layout.board.OrderedFilling p.rows.ordering) (apart : Apart G ds)
    (width : wordSize 2 (p.m+1+p.rows.ordering.rings.length) ≤ w)
    (fit : 2*(p.m+1)+24*(p.e+p.rows.ordering.rings.length)+200 < 2^w)
    (rim : CallRim p) :
    ∃ u time, Exec w Board.boardChild t u time ∧
      time ≤ (Board.linearConstant+150000)*(p.m+1+p.e+p.rows.ordering.rings.length+1) ∧
      Nonempty (CellReduction p F apart u) ∧ Board.RimAt u rim.locals rim.names rim.kind ∧
      u.arrs Dispatch.buf = t.arrs Dispatch.buf := by
  let z := p.layout.remaining F.toFilling p.requests
  have stable {u : State} {k : Nat} (run : Exec w Board.boardChild t u k) :
      Board.RimAt u rim.locals rim.names rim.kind ∧ u.arrs Dispatch.buf = t.arrs Dispatch.buf :=
    ⟨⟨(run.arrs_eq_of_not_mem_writtenArrs (a := 709) (by decide)).trans rim.atRim.localAt,
      (run.arrs_eq_of_not_mem_writtenArrs (a := 710) (by decide)).trans rim.atRim.namesAt,
      (run.regs_eq_of_not_mem_writtenRegs (r := 711) (by decide)).trans rim.atRim.count,
      (run.regs_eq_of_not_mem_writtenRegs (r := 712) (by decide)).trans rim.atRim.code,
      rim.atRim.same,rim.atRim.short⟩,run.arrs_eq_of_not_mem_writtenArrs (by decide)⟩
  by_cases large : 4 ≤ z
  · obtain ⟨u,time,run,fee,order,size,mapSize,mapLength,map,_,_,a,b,S,packed,simple,sphere,relation,
      a',b',R,tri,ends,arrays,degrees,back⟩ := Board.ram_cell_child p.layout F p.requests p.faces p.drops
      apart large p.packed p.input width fit
    have sparse := (simple.edge_bound sphere (show 3 ≤ p.layout.remaining F.toFilling p.requests-1+1 by
      change 4 ≤ p.layout.remaining F.toFilling p.requests at large; omega)).trans (Nat.sub_le _ _)
    exact ⟨u,time,run,fee,⟨⟨a,b,S,sparse.trans (Nat.le_add_left _ _),packed,relation,order,size,mapSize,mapLength,map,
      .inr ⟨a',b',R,tri,simple,sphere,ends,arrays,degrees,back⟩⟩⟩,stable run⟩
  · have small : z ≤ 3 := by omega
    obtain ⟨u,time,run,fee,order,size,mapSize,mapLength,map,_,_,base,paint,identity,back⟩ :=
      Board.ram_cell_small p.layout F p.requests p.faces p.drops apart small p.packed p.input fit
    let matching := p.layout.matching F.toFilling p.requests apart
    have rel (i j : Fin (z-1+1)) :
        matching.numbered.H i j ↔ imageGraph F.result.H matching.minorMap i j := by
      rw [matching.numbered_adj]
      constructor
      · rintro ⟨x,y,edge,ne,xKey,yKey⟩
        exact ⟨ne,x,y,edge,xKey,yKey⟩
      · rintro ⟨ne,x,y,edge,xKey,yKey⟩
        exact ⟨x,y,edge,ne,xKey,yKey⟩
    have pay := Nat.mul_le_mul_right (p.m+1+p.e+p.rows.ordering.rings.length+1)
      (Nat.add_le_add_left (by decide : 4000 ≤ 150000) Board.linearConstant)
    have edges : (Rotation.Bulk.kept (p.layout.kill F.toFilling p.requests)).length ≤ p.layout.board.edges.length :=
      (List.length_filter_le _ _).trans List.length_finRange.le
    exact ⟨u,time,run,fee.trans pay,⟨⟨_,_,matching.numbered,
      edges.trans (Nat.le_add_right _ _),base,rel,order,size,mapSize,mapLength,map,
      .inl ⟨small,paint,identity,back⟩⟩⟩,stable run⟩

end DFlat.Ram.Peel
