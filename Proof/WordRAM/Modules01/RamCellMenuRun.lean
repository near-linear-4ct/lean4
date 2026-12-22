import RamMenuCommand
import RamCellReduce
import DFlat.Plane.CellOuterSize

/-! Produce a checked menu from the recursive coloring of one cell. -/
namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam
open Plane Tile Physical Board Disk Outside Rotation.Laminar CellModes
open DFlat.Cycles DFlat.Cycles.Five
set_option maxRecDepth 5000

variable {n e f w : Nat} {G : Rotation n e f} {ds : List (List (Plane.Dart e))}
    {s t u reduced : State} {q : Prepared G ds s} {plans : Plans n ds}
    {cuts : ∀ i : Label ds, Cut G q.ordered.root i.val} {j : Fin q.ordered.cellPostorder.length}
    (p : PreparedCell q w cuts plans j t)
    (F : p.layout.board.OrderedFilling p.rows.ordering) (apart : Apart G ds)

noncomputable def menuCost : Nat := 1500+fourCost+fiveCost

structure CellMenuOutput (u : State) where
  plan : RingRequest (Fin (n+1))
  palettes : List (Palette n)
  data : MenuAt u p.vertex plan palettes
  reply : Reply G q.ordered.domains p.lookup.cell plans plan palettes

private theorem restored_snapshot (rim : CallRim p) (stored : RimAt u rim.locals rim.names rim.kind)
    (nonroot : q.ordered.cellSlot j.val < ds.length) :
    let label := ringAt ds ⟨q.ordered.cellSlot j.val,nonroot⟩
    ∃ i : Fin p.rows.ordering.rings.length, i.val = 0 ∧
      BoundaryFace p.restriction label.val (pieceSide p.lookup.cell (cuts label))
        (p.rows.ordering.rings.get i) ∧
      RimSnapshot p.vertex u (p.layout.board.poly (p.rows.ordering.rings.get i)) := by
  obtain ⟨i,zero,on,data,_,_⟩ := rim.parent nonroot
  have la := stored.localAt.trans rim.atRim.localAt.symm
  have na := stored.namesAt.trans rim.atRim.namesAt.symm
  exact ⟨i,zero,on,(stored.count.trans rim.atRim.count.symm).trans data.length,
    (stored.code.trans rim.atRim.code.symm).trans data.code,
    (congrArg List.length la).trans data.localCount,(congrArg List.length na).trans data.nameCount,
    fun j => by rw [la]; exact data.original j,fun j => by rw [na]; exact data.names j⟩

private theorem compact_at (all : ∀ x, (u.arrs 708)[x.val]? =
    some ((p.layout.project F.toFilling p.requests apart) x).val) :
    ∀ x, (u.arrs 708)[x.val]? = some (compactKey p.layout F.toFilling p.requests apart x).val := by
  intro x
  have read := all (p.layout.old F.toFilling x)
  change (u.arrs 708)[(F.vi.key (.inl x)).val]? = _ at read
  rw [F.old_vertex_key] at read
  exact read

private theorem trivial_frame {triangle : Bool} {a b : State} {cost : Nat}
    (go : Exec w (trivialGather triangle) a b cost) :
    b.regs 650 = a.regs 650 ∧ b.regs Dispatch.sp = a.regs Dispatch.sp ∧ b.arrs Dispatch.buf = a.arrs Dispatch.buf := by
  cases triangle <;>
    exact ⟨go.regs_eq_of_not_mem_writtenRegs (by decide),go.regs_eq_of_not_mem_writtenRegs (by decide),
      go.arrs_eq_of_not_mem_writtenArrs (by decide)⟩

def MenuResult {out : State} (p : PreparedCell q w cuts plans j t) (u : State) : Prop :=
  Nonempty (CellMenuOutput p out) ∧ out.regs 650 = p.m+1 ∧
    out.regs Dispatch.sp = u.regs Dispatch.sp ∧ out.arrs Dispatch.buf = u.arrs Dispatch.buf

theorem ram_cell_root_menu (key : p.lookup.cell.key = none) (empty : u.regs 711 = 0)
    (order : u.regs 30 = p.layout.remaining F.toFilling p.requests-1+1) (size : u.regs 650 = p.m+1)
    (map : ∀ x, (u.arrs 708)[x.val]? = some ((p.layout.project F.toFilling p.requests apart) x).val)
    (paint : Fin (p.layout.remaining F.toFilling p.requests-1+1) → Color)
    (answer : ∀ x, (u.arrs 1)[x.val]? = some (paint x).val)
    (proper : p.layout.Solution F.toFilling p.requests (paint ∘ p.layout.project F.toFilling p.requests apart))
    (fit : 8*(p.m+1)+(p.layout.remaining F.toFilling p.requests-1+1)+30 < 2^w) :
    ∃ out time, Exec w cellMenu u out time ∧ time ≤ 310*(p.m+1+(p.layout.remaining F.toFilling p.requests-1+1)+1) ∧
      MenuResult (out := out) p u := by
  have seed := ram_seed_menu_root (w := w) empty
  obtain ⟨out,k,run,fee,count,kind,base,drop,_,data,frame⟩ := ram_trivial_gather (w := w) false 0
    (by simp) (by omega) order size paint answer (compactKey p.layout F.toFilling p.requests apart)
    (compact_at p F apart map) (by omega)
  have step := select_trivial false empty (by omega : 5 < 2^w) run
  have ⟨sizeT,spT,bufT⟩ := trivial_frame run
  obtain ⟨menu,reply⟩ := root_gather_cert p.layout F.toFilling p.requests apart p.faces
    key p.image p.adj p.installed paint proper count kind base drop data
  exact ⟨out,_,seed.seq step,by omega,⟨⟨_,_,menu,reply⟩⟩,sizeT.trans size,spT,bufT⟩

private theorem triangle_kind (kind : Kind) (eq : rim kind = 3) : kind = 0 := by
  fin_cases kind <;> first | rfl | contradiction

theorem ram_cell_triangle_menu {i : Label ds} (key : p.lookup.cell.key = some i)
    (outer : i.val.length = 3) (row : Fin p.rows.ordering.rings.length)
    (on : BoundaryFace p.restriction i.val (pieceSide p.lookup.cell (cuts i)) (p.rows.ordering.rings.get row))
    (snap : RimSnapshot p.vertex u (p.layout.board.poly (p.rows.ordering.rings.get row)))
    (order : u.regs 30 = p.layout.remaining F.toFilling p.requests-1+1) (size : u.regs 650 = p.m+1)
    (map : ∀ x, (u.arrs 708)[x.val]? = some ((p.layout.project F.toFilling p.requests apart) x).val)
    (paint : Fin (p.layout.remaining F.toFilling p.requests-1+1) → Color)
    (answer : ∀ x, (u.arrs 1)[x.val]? = some (paint x).val)
    (proper : p.layout.Solution F.toFilling p.requests (paint ∘ p.layout.project F.toFilling p.requests apart))
    (fit : 10*(p.layout.board.vertices.length-1+1+(p.layout.remaining F.toFilling p.requests-1+1)+(n+1))+100 < 2^w) :
    ∃ out time, Exec w cellMenu u out time ∧ time ≤ 700*(p.m+1+(p.layout.remaining F.toFilling p.requests-1+1)+1) ∧
      MenuResult (out := out) p u := by
  let face := p.rows.ordering.rings.get row
  let b := p.layout.board.poly face
  let start := p.vertex (p.H.tail (b.dart 0))
  have rimSize : rim (p.layout.board.kind face) = 3 :=
    (congrArg rim (p.layout.atRing p.faces on).1).trans ((p.placement.size i (.inl key)).trans outer)
  have kind := triangle_kind _ rimSize
  have nameOn : start ∈ i.val.map G.tail :=
    (p.layout.vertices on start).mpr ⟨0,by rw [rimSize]; decide,rfl⟩
  have shell : p.m+1 ≤ p.layout.board.vertices.length-1+1 := by
    simp only [Tile.Board.vertices,List.length_append,List.length_map,List.length_finRange]
    omega
  have localFit : p.layout.board.vertices.length-1+1+(p.layout.remaining F.toFilling p.requests-1+1)+n+1+30 < 2^w :=
    by omega
  obtain ⟨v,k,seed,fee,atName,arr,regs⟩ := ram_seed_menu_triangle (w := w) F row kind snap
    (p.layout.project F.toFilling p.requests apart) map localFit
  have readKey (x : Fin (p.m+1)) : (v.arrs 708)[x.val]? = some (compactKey p.layout F.toFilling p.requests apart x).val := by
    rw [arr 708 (by decide) (by decide)]
    exact compact_at p F apart map x
  obtain ⟨out,l,run,time,count,kindWord,base,drop,_,data,frame⟩ := ram_trivial_gather (w := w)
    true start.val (fun _ => atName) (start.isLt.trans (by omega))
    ((regs 30 (by decide) (by decide)).trans order) ((regs 650 (by decide) (by decide)).trans size)
    paint (fun i => by rw [arr 1 (by decide) (by decide)]; exact answer i) _ readKey (by omega)
  have len : v.regs 711 = 3 := (regs 711 (by decide) (by decide)).trans (snap.length.trans rimSize)
  obtain ⟨menu,reply⟩ := triangle_gather_cert p.layout F.toFilling p.requests apart q.ordered.decomposition
    p.faces key outer nameOn p.image p.adj p.installed paint proper count kindWord base drop data
  obtain ⟨sizeT,spT,bufT⟩ := trivial_frame run
  have step := select_trivial true len (by omega : 5 < 2^w) run
  exact ⟨out,k+(3+(3+(1+l))),seed.seq step,by omega,⟨⟨_,_,menu,reply⟩⟩,
    sizeT.trans ((regs 650 (by decide) (by decide)).trans size),
    spT.trans (regs _ (by decide) (by decide)),bufT.trans (arr _ (by decide) (by decide))⟩

private theorem seed_large_menu {length pe pf : Nat}
    (row : Fin p.rows.ordering.rings.length) (first : row.val = 0)
    (star : hub (p.layout.board.kind (p.rows.ordering.rings.get row)) = true)
    (rimSize : rim (p.layout.board.kind (p.rows.ordering.rings.get row)) = length)
    (snap : RimSnapshot p.vertex u (p.layout.board.poly (p.rows.ordering.rings.get row)))
    (S : Rotation (p.layout.remaining F.toFilling p.requests-1) pe pf)
    (simple : S.Simple) (sparse : pe ≤ 3*(p.layout.remaining F.toFilling p.requests-1+1))
    (word : wordSize 4 (p.layout.remaining F.toFilling p.requests-1+1) ≤ w)
    (fit : p.layout.remaining F.toFilling p.requests-1+1+2*pe+100 < 2^w)
    (map : ∀ x, (u.arrs 708)[x.val]? = some ((p.layout.project F.toFilling p.requests apart) x).val)
    (size : u.regs 650 = p.m+1) (order : u.regs 30 = p.layout.remaining F.toFilling p.requests-1+1)
    (ends : Endpoints u S) (paint : Fin (p.layout.remaining F.toFilling p.requests-1+1) → Color)
    (width : p.layout.board.vertices.length-1+1+(p.layout.remaining F.toFilling p.requests-1+1)+n+1+30 < 2^w) :
    let ctx := context p.layout F.toFilling p.requests apart (p.rows.ordering.rings.get row)
      length S simple sparse w word fit
    ∃ v time, Exec w seedMenuBoundary u v time ∧ time ≤ 400+30*(p.layout.remaining F.toFilling p.requests+1) ∧
      Disk.Memory ctx v ∧ Disk.Names ⟨ctx,v,initialValues paint⟩
        (fun i => (localRim p.layout (p.rows.ordering.rings.get row) length i).val) ∧
      (∀ a : Arr, a ≠ 727 → a ≠ 728 → a ≠ 400 → v.arrs a = u.arrs a) ∧
      ∀ r : Reg, r ≠ 94 → r ≠ 799 → r ≠ 713 → v.regs r = u.regs r := by
  let face := p.rows.ordering.rings.get row
  let ctx := context p.layout F.toFilling p.requests apart face length S simple sparse w word fit
  have positive : 0 < p.layout.remaining F.toFilling p.requests :=
    Nat.lt_of_lt_of_le (by decide : 0 < 2) (p.layout.matching F.toFilling p.requests apart).counts.2.2.1
  obtain ⟨v,time,run,fee,memory,names,keep,regs⟩ :=
    ram_seed_outer_disk (w := w) F row first star snap S positive simple sparse word fit
      (p.layout.project F.toFilling p.requests apart) map size order ends paint width
  have read (a : Fin 5) :
      ctx.ring a = p.layout.project F.toFilling p.requests apart
        (F.vi.key (.inl (p.H.tail ((p.layout.board.poly face).dart (a.val%rim (p.layout.board.kind face)))))) := by
    change p.layout.read F.toFilling p.requests apart (p.layout.original face (a.val%length)) = _
    rw [← rimSize]
    exact p.layout.read_original F.toFilling p.requests apart face _
  have mem : Disk.Memory ctx v := ⟨memory.order,memory.ends,memory.active,fun i => by
    rw [read]; exact memory.ring i⟩
  have named : Disk.Names ⟨ctx,v,initialValues paint⟩ (fun i => (localRim p.layout face length i).val) :=
    ⟨fun i => by simpa only [localRim,CellLayout.original,← rimSize] using names.read i,
      fun i => by simpa only [ctx,context,face,localRim,CellLayout.original,← rimSize] using names.fits i⟩
  exact ⟨v,time,run,fee,mem,named,keep,regs⟩

theorem ram_cell_four_menu {i : Label ds} (key : p.lookup.cell.key = some i)
    (row : Fin p.rows.ordering.rings.length) (first : row.val = 0)
    (on : BoundaryFace p.restriction i.val (pieceSide p.lookup.cell (cuts i)) (p.rows.ordering.rings.get row))
    (star : hub (p.layout.board.kind (p.rows.ordering.rings.get row)) = true)
    (rimSize : rim (p.layout.board.kind (p.rows.ordering.rings.get row)) = 4)
    (snap : RimSnapshot p.vertex u (p.layout.board.poly (p.rows.ordering.rings.get row)))
    (red : CellReduction p F apart reduced) (simple : red.quotient.Simple)
    (sparse : red.edges ≤ 3*(p.layout.remaining F.toFilling p.requests-1+1))
    (word : wordSize 4 (p.layout.remaining F.toFilling p.requests-1+1) ≤ w)
    (fit : p.layout.remaining F.toFilling p.requests-1+1+2*red.edges+100 < 2^w)
    (order : u.regs 30 = p.layout.remaining F.toFilling p.requests-1+1) (size : u.regs 650 = p.m+1)
    (ends : Endpoints u red.quotient)
    (map : ∀ x, (u.arrs 708)[x.val]? = some ((p.layout.project F.toFilling p.requests apart) x).val)
    (paint : Fin (p.layout.remaining F.toFilling p.requests-1+1) → Color)
    (answer : ∀ x, (u.arrs 1)[x.val]? = some (paint x).val)
    (proper : p.layout.Solution F.toFilling p.requests (paint ∘ p.layout.project F.toFilling p.requests apart))
    (width : 10*(p.layout.board.vertices.length-1+1+(p.layout.remaining F.toFilling p.requests-1+1)+(n+1))+100 < 2^w) :
    ∃ out time, Exec w cellMenu u out time ∧
      time ≤ menuCost*(p.m+1+(p.layout.remaining F.toFilling p.requests-1+1)+1) ∧
      MenuResult (out := out) p u := by
  let face := p.rows.ordering.rings.get row
  let M := p.layout.remaining F.toFilling p.requests-1+1
  have raw : p.m+1 ≤ p.layout.board.vertices.length-1+1 := by
    simp only [Tile.Board.vertices,List.length_append,List.length_map,List.length_finRange]
    omega
  have enough : p.layout.board.vertices.length-1+1+M+n+1+30 < 2^w := by omega
  obtain ⟨v,k,seed,fee,memory,names,arr,regs⟩ :=
    seed_large_menu p F apart row first star rimSize snap red.quotient simple sparse word fit
      map size order ends paint enough
  let ctx := context p.layout F.toFilling p.requests apart face 4 red.quotient simple sparse w word fit
  have graph : ctx.graph = p.layout.diskGraph F.toFilling p.requests apart face :=
    context_graph p.layout F.toFilling p.requests apart face p.faces star 4 red.quotient simple sparse
      w word fit red.relation
  obtain ⟨edges,disk,colors⟩ := four_geometry p.layout F.toFilling p.requests apart face p.faces
    star rimSize red.quotient simple sparse w word fit red.relation paint proper
  obtain ⟨out,l,result,run,time,data,count,initial,picked,legal,sizeT,spT,bufT⟩ :=
    ram_four_menu ctx v paint (fun i => (localRim p.layout face 4 i).val)
      (compactKey p.layout F.toFilling p.requests apart) memory colors
      (fun i => by rw [arr 1 (by decide) (by decide) (by decide)]; exact answer i)
      names edges disk ((regs 650 (by decide) (by decide) (by decide)).trans size)
      (fun i => by rw [arr 708 (by decide) (by decide) (by decide)]; exact compact_at p F apart map i)
      (by change 8*(p.m+1)+M+20 < 2^w; omega)
  have length : v.regs 711 = 4 :=
    (regs 711 (by decide) (by decide) (by decide)).trans (snap.length.trans rimSize)
  obtain ⟨diag,mode,cover,kind,start,drop⟩ := picked
  have legal0 : Coloring (p.layout.diskGraph F.toFilling p.requests apart face) (result.bank 0) := by
    rwa [← graph,initial]
  have legal1 : Coloring (p.layout.diskGraph F.toFilling p.requests apart face) (result.bank 1) :=
    graph ▸ legal
  obtain ⟨menu,replies⟩ := square_gather_cert p.layout F.toFilling p.requests apart face
    q.ordered.decomposition p.lookup.cellMem p.faces on key star rimSize p.image p.adj p.installed
    result.bank data count legal0 legal1 diag mode cover kind start drop
  have money : k+(3+l) ≤ menuCost*(p.m+1+M+1) := by
    have count := (p.layout.matching F.toFilling p.requests apart).counts.2.2.1
    change 2 ≤ p.layout.remaining F.toFilling p.requests at count
    have lengthEq : p.layout.remaining F.toFilling p.requests = M := by unfold M; omega
    rw [lengthEq] at fee
    have eq : ctx.n+1 = M := rfl
    have time' := time.trans (Nat.mul_le_mul_left fourCost (show p.m+1+ctx.n+1 ≤ p.m+1+M+1 by
      rw [Nat.add_assoc (p.m+1),eq]; exact Nat.le_succ _))
    unfold menuCost
    rw [Nat.add_mul,Nat.add_mul]
    omega
  exact ⟨out,_,seed.seq (select_four length (by omega) run),money,⟨⟨_,_,menu,replies⟩⟩,sizeT,
    spT.trans (regs Dispatch.sp (by decide) (by decide) (by decide)),
    bufT.trans (arr Dispatch.buf (by decide) (by decide) (by decide))⟩

theorem ram_cell_five_menu {i : Label ds} (key : p.lookup.cell.key = some i)
    (row : Fin p.rows.ordering.rings.length) (first : row.val = 0)
    (on : BoundaryFace p.restriction i.val (pieceSide p.lookup.cell (cuts i)) (p.rows.ordering.rings.get row))
    (star : hub (p.layout.board.kind (p.rows.ordering.rings.get row)) = true)
    (rimSize : rim (p.layout.board.kind (p.rows.ordering.rings.get row)) = 5)
    (snap : RimSnapshot p.vertex u (p.layout.board.poly (p.rows.ordering.rings.get row)))
    (red : CellReduction p F apart reduced) (simple : red.quotient.Simple)
    (sparse : red.edges ≤ 3*(p.layout.remaining F.toFilling p.requests-1+1))
    (word : wordSize 4 (p.layout.remaining F.toFilling p.requests-1+1) ≤ w)
    (fit : p.layout.remaining F.toFilling p.requests-1+1+2*red.edges+100 < 2^w)
    (order : u.regs 30 = p.layout.remaining F.toFilling p.requests-1+1) (size : u.regs 650 = p.m+1)
    (ends : Endpoints u red.quotient)
    (map : ∀ x, (u.arrs 708)[x.val]? = some ((p.layout.project F.toFilling p.requests apart) x).val)
    (paint : Fin (p.layout.remaining F.toFilling p.requests-1+1) → Color)
    (answer : ∀ x, (u.arrs 1)[x.val]? = some (paint x).val)
    (proper : p.layout.Solution F.toFilling p.requests (paint ∘ p.layout.project F.toFilling p.requests apart))
    (width : 10*(p.layout.board.vertices.length-1+1+(p.layout.remaining F.toFilling p.requests-1+1)+(n+1))+100 < 2^w) :
    ∃ out time, Exec w cellMenu u out time ∧
      time ≤ menuCost*(p.m+1+(p.layout.remaining F.toFilling p.requests-1+1)+1) ∧
      MenuResult (out := out) p u := by
  let face := p.rows.ordering.rings.get row
  let M := p.layout.remaining F.toFilling p.requests-1+1
  have raw : p.m+1 ≤ p.layout.board.vertices.length-1+1 := by
    simp only [Tile.Board.vertices,List.length_append,List.length_map,List.length_finRange]
    omega
  have enough : p.layout.board.vertices.length-1+1+M+n+1+30 < 2^w := by omega
  obtain ⟨v,k,seed,fee,memory,names,arr,regs⟩ :=
    seed_large_menu p F apart row first star rimSize snap red.quotient simple sparse word fit
      map size order ends paint enough
  let ctx := context p.layout F.toFilling p.requests apart face 5 red.quotient simple sparse w word fit
  have graph : ctx.graph = p.layout.diskGraph F.toFilling p.requests apart face :=
    context_graph p.layout F.toFilling p.requests apart face p.faces star 4 red.quotient simple sparse
      w word fit red.relation
  obtain ⟨disk,colors,three⟩ := five_geometry p.layout F.toFilling p.requests apart face p.faces
    star rimSize red.quotient simple sparse w word fit red.relation paint proper
  obtain ⟨out,l,result,run,time,data,saved,picked,sizeT,spT,bufT⟩ :=
    ram_five_menu ctx v paint (fun i => (localRim p.layout face 5 i).val)
      (compactKey p.layout F.toFilling p.requests apart) memory colors
      (fun i => by rw [arr 1 (by decide) (by decide) (by decide)]; exact answer i)
      names disk three ((regs 650 (by decide) (by decide) (by decide)).trans size)
      (fun i => by rw [arr 708 (by decide) (by decide) (by decide)]; exact compact_at p F apart map i)
      (by change 8*(p.m+1)+M+20 < 2^w; omega)
  have length : v.regs 711 = 5 :=
    (regs 711 (by decide) (by decide) (by decide)).trans (snap.length.trans rimSize)
  obtain ⟨offset,mode,cover,kind,start,drop⟩ := picked
  have legal : ∀ col ∈ (List.range (out.regs 695)).reverse.map result.bank,
      Coloring (p.layout.diskGraph F.toFilling p.requests apart face) col := by
    intro col mem
    exact graph ▸ saved.proper col mem
  obtain ⟨menu,replies⟩ := pentagon_gather_cert p.layout F.toFilling p.requests apart face
    q.ordered.decomposition p.lookup.cellMem p.faces on key star rimSize p.image p.adj p.installed
    result.bank data legal offset mode cover kind start drop
  have money : k+(6+l) ≤ menuCost*(p.m+1+M+1) := by
    have count := (p.layout.matching F.toFilling p.requests apart).counts.2.2.1
    change 2 ≤ p.layout.remaining F.toFilling p.requests at count
    have lengthEq : p.layout.remaining F.toFilling p.requests = M := by unfold M; omega
    rw [lengthEq] at fee
    have eq : ctx.n+1 = M := rfl
    have time' := time.trans (Nat.mul_le_mul_left fiveCost (show p.m+1+ctx.n+1 ≤ p.m+1+M+1 by
      rw [Nat.add_assoc (p.m+1),eq]; exact Nat.le_succ _))
    unfold menuCost
    rw [Nat.add_mul,Nat.add_mul]
    omega
  exact ⟨out,_,seed.seq (select_five length (by omega) run),by
    rw [show k+(3+(3+l)) = k+(6+l) by omega]
    exact money,
    ⟨⟨_,_,menu,replies⟩⟩,sizeT,
    spT.trans (regs Dispatch.sp (by decide) (by decide) (by decide)),
    bufT.trans (arr Dispatch.buf (by decide) (by decide) (by decide))⟩

theorem ram_cell_menu (rim : CallRim p) (restored : RimAt u rim.locals rim.names rim.kind)
    (red : CellReduction p F apart reduced)
    (order : u.regs 30 = p.layout.remaining F.toFilling p.requests-1+1) (size : u.regs 650 = p.m+1)
    (ends : Endpoints u red.quotient)
    (map : ∀ x, (u.arrs 708)[x.val]? = some ((p.layout.project F.toFilling p.requests apart) x).val)
    (paint : Fin (p.layout.remaining F.toFilling p.requests-1+1) → Color)
    (answer : ∀ x, (u.arrs 1)[x.val]? = some (paint x).val)
    (proper : p.layout.Solution F.toFilling p.requests (paint ∘ p.layout.project F.toFilling p.requests apart))
    (word : wordSize 4 (p.layout.remaining F.toFilling p.requests-1+1) ≤ w)
    (width : 10*(p.layout.board.vertices.length-1+1+(p.layout.remaining F.toFilling p.requests-1+1)+(n+1))+100 < 2^w) :
    ∃ out time, Exec w cellMenu u out time ∧
      time ≤ menuCost*(p.m+1+(p.layout.remaining F.toFilling p.requests-1+1)+1) ∧
      MenuResult (out := out) p u := by
  have pay (a : Nat) (small : a ≤ 1500) :
      a*(p.m+1+(p.layout.remaining F.toFilling p.requests-1+1)+1) ≤
        menuCost*(p.m+1+(p.layout.remaining F.toFilling p.requests-1+1)+1) :=
    Nat.mul_le_mul_right _ (small.trans (show 1500 ≤ menuCost by unfold menuCost; omega))
  by_cases outer : q.ordered.cellSlot j.val < ds.length
  · let i : Label ds := ringAt ds ⟨q.ordered.cellSlot j.val,outer⟩
    obtain ⟨row,first,on,snap⟩ := restored_snapshot p rim restored outer
    let face := p.rows.ordering.rings.get row
    have key : p.lookup.cell.key = some i := by rw [p.cell]; exact (q.ordered.cell_slot_key j).1 outer
    by_cases three : i.val.length = 3
    · obtain ⟨out,time,run,fee,done⟩ :=
        ram_cell_triangle_menu p F apart key three row on snap order size map paint answer proper width
      exact ⟨out,time,run,fee.trans (pay 700 (by decide)),done⟩
    · have wideRing : 4 ≤ i.val.length := by have := (cuts i).cycle.length; omega
      have rimSize : Tile.rim (p.layout.board.kind face) = i.val.length :=
        (congrArg Tile.rim (p.layout.atRing p.faces on).1).trans
        (p.placement.size i (.inl key))
      obtain ⟨noDrop,hubbed⟩ := p.outer i key
      have star : hub (p.layout.board.kind face) = true := by
        rw [(p.layout.atRing p.faces on).1]
        exact hubbed wideRing
      have large : 4 ≤ p.layout.remaining F.toFilling p.requests :=
        (show 4 ≤ Tile.rim (p.layout.board.kind face) by rwa [rimSize]).trans
          (p.layout.outer_order F.toFilling p.requests apart face p.faces on noDrop)
      have simpleSphere : red.quotient.Simple ∧ red.quotient.Spherical := by
        rcases red.result with ⟨tiny,_⟩|⟨_,_,_,_,simple,sphere,_⟩
        · omega
        · exact ⟨simple,sphere⟩
      obtain ⟨simple,sphere⟩ := simpleSphere
      have Nlarge : 4 ≤ p.layout.remaining F.toFilling p.requests-1+1 := by omega
      have sparse := (simple.edge_bound sphere (Nat.le_trans (by decide : 3 ≤ 4) Nlarge)).trans (Nat.sub_le _ _)
      have fit := disk_fit Nlarge sparse word
      by_cases four : i.val.length = 4
      · exact ram_cell_four_menu p F apart key row first on star (rimSize.trans four) snap red simple sparse
          word fit order size ends map paint answer proper width
      · have five : i.val.length = 5 := by have := (cuts i).size; omega
        exact ram_cell_five_menu p F apart key row first on star (rimSize.trans five) snap red simple sparse
          word fit order size ends map paint answer proper width
  · have root := Nat.le_of_not_gt outer
    have key : p.lookup.cell.key = none := by rw [p.cell]; exact (q.ordered.cell_slot_key j).2 root
    have empty := restored.count.trans (congrArg List.length (rim.root root).1)
    have raw : p.m+1 ≤ p.layout.board.vertices.length-1+1 := by
      simp only [Tile.Board.vertices,List.length_append,List.length_map,List.length_finRange]
      omega
    obtain ⟨out,time,run,fee,done⟩ := ram_cell_root_menu p F apart key empty order size map paint answer proper
      (by omega)
    exact ⟨out,time,run,fee.trans (pay 310 (by decide)),done⟩

end DFlat.Ram.Peel
