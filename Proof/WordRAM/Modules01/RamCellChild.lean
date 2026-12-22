import RamBoardChild
import DFlat.Plane.CellExactDisk

/-! Identify the physical quotient with the labels of the pure cell task. -/

namespace DFlat.Ram.Board
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Tile Physical
open Outside Rotation.Laminar

variable {n e f m k l w : Nat} {G : Rotation n e f} {H : Rotation m k l}
  {L : List (List (Plane.Dart e))} {root : Fin (n+1)} {D : Domains n L}
  {c : Part n L} {v : Fin (m+1) → Fin (n+1)} {keep : Fin e → Prop}
  {cuts : ∀ i : Label L, Cut G root i.val} {r : G.Restriction H v keep}
  {p : Placement G c} {s : State} (t : CellLayout p r cuts)
  {o : t.board.Ordering} (F : t.board.OrderedFilling o) (q : Requests p) {drop : J l → Nat}

theorem ram_cell_child (faces : CellFaces D c cuts r) (dropped : DropRows t q drop)
    (apart : Apart G L) (large : 4 ≤ t.remaining F.toFilling q)
    (packed : PiecePacked s H) (rows : FaceRows s o drop)
    (width : wordSize 2 (m+1+o.rings.length) ≤ w)
    (fit : 2*(m+1)+24*(k+o.rings.length)+200 < 2^w) :
    let z := t.remaining F.toFilling q-1
    let phi := t.project F.toFilling q apart
    ∃ u time, Exec w boardChild s u time ∧ time ≤ (linearConstant+150000)*(m+1+k+o.rings.length+1) ∧
      u.regs 30 = z+1 ∧ u.regs 650 = m+1 ∧ u.regs 708 = t.board.vertices.length-1+1 ∧
      (u.arrs 708).length = t.board.vertices.length-1+1 ∧
      (∀ x, (u.arrs 708)[x.val]? = some (phi x).val) ∧
      (∀ x : Fin (m+1), (u.arrs 708)[x.val]? = some (phi (t.old F.toFilling x)).val) ∧
      (∀ a, 657 < a → a ≠ 708 → u.arrs a = s.arrs a) ∧
      ∃ a b, ∃ S : Rotation z a b, Child.Packed u S ∧ S.Simple ∧ S.Spherical ∧
        (∀ i j, S.H i j ↔ imageGraph F.result.H phi i j) ∧
        ∃ a' b', ∃ T : Rotation z a' b', T.Triangulated ∧ Endpoints u T ∧ Arrays u T ∧ Degrees u T ∧
          ∀ paint, Coloring T.H paint → t.Solution F.toFilling q (paint ∘ phi) := by
  obtain ⟨u,time,run,fee,order,localN,boardN,len,map,mem,a,b,S,base,simple,sphere,adj,
      a',b',T,tri,sub,ends,arrays,degrees⟩ :=
    ram_board_child_with F (t.matching F.toFilling q apart) (kill_eq t F q drop faces dropped)
      large packed rows width fit
  refine ⟨u,time,run,fee,order,localN,boardN,len,map,?_,mem,
    a,b,S,base,simple,sphere,?_,a',b',T,tri,ends,arrays,degrees,?_⟩
  · intro x
    have h := map (t.old F.toFilling x)
    change (u.arrs 708)[(F.vi.key (.inl x)).val]? = _ at h
    rw [F.old_vertex_key] at h
    exact h
  · intro i j
    constructor
    · intro edge
      obtain ⟨x,y,edge,ne,u,v⟩ := (adj i j).mp edge
      exact ⟨ne,x,y,edge,u,v⟩
    · rintro ⟨ne,x,y,edge,u,v⟩
      exact (adj i j).mpr ⟨x,y,edge,ne,u,v⟩
  · intro paint proper
    apply t.minor_solution F.toFilling q faces apart paint
    intro x y edge distinct
    exact proper _ _ (sub _ _ ((adj _ _).mpr ⟨x,y,edge,distinct,rfl,rfl⟩))

theorem ram_cell_small (faces : CellFaces D c cuts r) (dropped : DropRows t q drop)
    (apart : Apart G L) (small : t.remaining F.toFilling q ≤ 3)
    (packed : PiecePacked s H) (rows : FaceRows s o drop)
    (fit : 2*(m+1)+24*(k+o.rings.length)+200 < 2^w) :
    let z := t.remaining F.toFilling q-1
    let phi := t.project F.toFilling q apart
    ∃ u time, Exec w boardSmall s u time ∧ time ≤ (linearConstant+4000)*(m+1+k+o.rings.length+1) ∧
      u.regs 30 = z+1 ∧ u.regs 650 = m+1 ∧ u.regs 708 = t.board.vertices.length-1+1 ∧
      (u.arrs 708).length = t.board.vertices.length-1+1 ∧
      (∀ x, (u.arrs 708)[x.val]? = some (phi x).val) ∧
      (∀ x : Fin (m+1), (u.arrs 708)[x.val]? = some (phi (t.old F.toFilling x)).val) ∧
      (∀ a, 650 < a → a ≠ 708 → u.arrs a = s.arrs a) ∧
      Child.Packed u (t.matching F.toFilling q apart).numbered ∧
      ∃ paint : Fin (z+1) → Fin 4, (∀ x, (paint x).val = x.val) ∧
        t.Solution F.toFilling q (paint ∘ phi) := by
  obtain ⟨u,time,run,fee,order,localN,boardN,len,map,mem,quotient⟩ :=
    ram_board_small F (t.matching F.toFilling q apart) (kill_eq t F q drop faces dropped) small packed rows fit
  refine ⟨u,time,run,fee,order,localN,boardN,len,map,?_,mem,quotient,?_⟩
  · intro x
    have h := map (t.old F.toFilling x)
    change (u.arrs 708)[(F.vi.key (.inl x)).val]? = _ at h
    rw [F.old_vertex_key] at h
    exact h
  · let paint (x : Fin (t.remaining F.toFilling q-1+1)) : Fin 4 :=
      ⟨x.val,by have := x.isLt; omega⟩
    exact ⟨paint,fun _ => rfl,t.minor_solution F.toFilling q faces apart paint
      (fun _ _ _ ne eq => ne (Fin.ext (congrArg (fun c : Fin 4 => c.val) eq)))⟩

end DFlat.Ram.Board
