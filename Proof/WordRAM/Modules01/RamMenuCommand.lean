import RamOuterDisk
import RamCellMenu
import RamProtectReg

/-! Dispatch on the actual saved rim length, retaining the recursion
stack pointer across the bounded Kempe schedules. -/
namespace DFlat.Ram.Disk
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Physical Outside
open DFlat.Cycles DFlat.Cycles.Five
noncomputable section

def fourMenu : Cmd := protectReg Dispatch.sp ram_four_gather_full.choose
def fiveMenu : Cmd := protectReg Dispatch.sp ram_five_gather_full.choose
def fourCost : Nat := ram_four_gather_full.choose_spec.choose
def fiveCost : Nat := ram_five_gather_full.choose_spec.choose

def selectMenu : Cmd :=
  .ite (.op .eq (.reg 711) (.const 4)) fourMenu
    (.ite (.op .eq (.reg 711) (.const 5)) fiveMenu
      (.ite (.reg 711) (trivialGather true) (trivialGather false)))

def cellMenu : Cmd := .seq Peel.seedMenuBoundary selectMenu

private theorem input_memory {c : Context} {s : State} (cmd : Cmd) (h : Memory c s) :
    Memory c (protectState Dispatch.sp cmd s) := by
  exact ⟨(protectState_reg _ 30 _ _ (by decide)).trans h.order,
    ⟨(protectState_reg _ 37 _ _ (by decide)).trans h.ends.1,h.ends.2⟩,h.active,h.ring⟩

private theorem keptRegs (cmd : Cmd) {s t : State} {w time : Nat}
    (exec : Exec w cmd s t time) (h : Dispatch.sp ∉ cmd.writtenRegs) :
    t.regs Dispatch.sp = s.regs Dispatch.sp := exec.regs_eq_of_not_mem_writtenRegs h

private theorem gathered_move {s t : State} {N M : Nat} {key : Fin N → Fin M}
    {bank : Nat → Fin M → Color} (data : Gathered s key bank)
    (count : t.regs 695 = s.regs 695) (mem : t.arrs 695 = s.arrs 695) : Gathered t key bank :=
  ⟨count.symm ▸ data.size,by rw [mem,count]; exact data.length,
    fun j x => by rw [mem]; exact data.cells (Fin.cast count j) x⟩

theorem ram_four_menu (c : Context) (s : State) (paint : Fin (c.n+1) → Color)
    (name : Fin 5 → Nat) {N : Nat} (key : Fin N → Fin (c.n+1))
    (memory : Memory c s) (proper : Coloring c.graph paint)
    (answer : ∀ x : Fin (c.n+1), (s.arrs 1)[x.val]? = some (paint x).val)
    (names : Names ⟨c,s,initialValues paint⟩ name)
    (edges : Edges c.graph (squareArcs c)) (disk : DiskOrder c.graph (squareArcs c))
    (order : s.regs 650 = N) (map : ∀ x, (s.arrs 708)[x.val]? = some (key x).val)
    (fit : 8*N+(c.n+1)+20 < 2^c.w) :
    ∃ t time, ∃ vals : Values c, Exec c.w fourMenu s t time ∧ time ≤ fourCost*(N+c.n+1) ∧
      Gathered t key vals.bank ∧ t.regs 695 = 2 ∧ vals.bank 0 = paint ∧
      (∃ j m, Four.covers (c.ring 0) (c.ring 1) (c.ring 2) (c.ring 3) (vals.bank 0) (vals.bank 1) j m ∧
        t.regs 696 = 1 ∧ t.regs 697 = name (squareStart j) ∧
        t.regs 698 = (squareDrop j m).elim 0 (fun x => name x+1)) ∧
      Coloring c.graph (vals.bank 1) ∧ t.regs 650 = N ∧ t.regs Dispatch.sp = s.regs Dispatch.sp ∧
      t.arrs Dispatch.buf = s.arrs Dispatch.buf := by
  let cmd := ram_four_gather_full.choose
  let u := protectState Dispatch.sp cmd s
  obtain ⟨v,time,vals,run,fee,data,count,base,pick,valid,frame,sz⟩ :=
    ram_four_gather_full.choose_spec.choose_spec c u paint name key (input_memory cmd memory)
      proper answer ⟨names.read,names.fits⟩ edges disk
      ((protectState_reg _ 650 _ _ (by decide)).trans order) map fit
  let t := protectState Dispatch.sp cmd v
  have exec : Exec c.w fourMenu s t time := protectReg_exec run
  have keep (r : Reg) (low : r < Dispatch.sp) : t.regs r = v.regs r := protectState_reg _ _ _ _ low
  refine ⟨t,time,vals,exec,fee,?_,(keep 695 (by decide)).trans count,base,?_,valid,
    (keep 650 (by decide)).trans sz,keptRegs fourMenu exec (protectReg_frame _ _),
    frame Dispatch.buf (by decide) (by decide)⟩
  · exact gathered_move data (keep 695 (by decide)) rfl
  · obtain ⟨j,m,covers,kind,start,drop⟩ := pick
    exact ⟨j,m,covers,(keep 696 (by decide)).trans kind,(keep 697 (by decide)).trans start,
      (keep 698 (by decide)).trans drop⟩

theorem ram_five_menu (c : Context) (s : State) (paint : Fin (c.n+1) → Color)
    (name : Fin 5 → Nat) {N : Nat} (key : Fin N → Fin (c.n+1))
    (memory : Memory c s) (proper : Coloring c.graph paint)
    (answer : ∀ x : Fin (c.n+1), (s.arrs 1)[x.val]? = some (paint x).val)
    (names : Names ⟨c,s,initialValues paint⟩ name)
    (disk : (ringMap c.ring indices).Disk c.graph) (three : Three (paint ∘ (ringMap c.ring indices).atPos))
    (order : s.regs 650 = N) (map : ∀ x, (s.arrs 708)[x.val]? = some (key x).val)
    (fit : 8*N+(c.n+1)+20 < 2^c.w) :
    ∃ t time, ∃ vals : Values c, Exec c.w fiveMenu s t time ∧ time ≤ fiveCost*(N+c.n+1) ∧
      Gathered t key vals.bank ∧ Saved c.graph paint ((List.range (t.regs 695)).reverse.map vals.bank) ∧
      (∃ offset mode, Covers (ringMap c.ring (rotateTo offset))
          ((List.range (t.regs 695)).reverse.map vals.bank) mode ∧
        t.regs 696 = requestKind mode ∧ t.regs 697 = name (rotateTo offset).a ∧
        t.regs 698 = (requestDrop offset mode).elim 0 (fun x => name x+1)) ∧
      t.regs 650 = N ∧ t.regs Dispatch.sp = s.regs Dispatch.sp ∧ t.arrs Dispatch.buf = s.arrs Dispatch.buf := by
  let cmd := ram_five_gather_full.choose
  let u := protectState Dispatch.sp cmd s
  obtain ⟨v,time,vals,run,fee,data,saved,pick,frame,sz⟩ :=
    ram_five_gather_full.choose_spec.choose_spec c u paint name key (input_memory cmd memory)
      proper answer ⟨names.read,names.fits⟩ disk three
      ((protectState_reg _ 650 _ _ (by decide)).trans order) map fit
  let t := protectState Dispatch.sp cmd v
  have exec : Exec c.w fiveMenu s t time := protectReg_exec run
  have keep (r : Reg) (low : r < Dispatch.sp) : t.regs r = v.regs r := protectState_reg _ _ _ _ low
  refine ⟨t,time,vals,exec,fee,?_,?_,?_,(keep 650 (by decide)).trans sz,
    keptRegs fiveMenu exec (protectReg_frame _ _),frame Dispatch.buf (by decide) (by decide)⟩
  · exact gathered_move data (keep 695 (by decide)) rfl
  · rwa [keep 695 (by decide)]
  · obtain ⟨offset,mode,cover,kind,start,drop⟩ := pick
    exact ⟨offset,mode,by rwa [keep 695 (by decide)],(keep 696 (by decide)).trans kind,
      (keep 697 (by decide)).trans start,(keep 698 (by decide)).trans drop⟩

private theorem compare_length {w k j : Nat} {s : State} (size : s.regs 711 = k)
    (fit : k < 2^w) (jFit : j < 2^w) (wide : 1 < 2^w) :
    (Expr.op .eq (.reg 711) (.const j)).eval w s = some (if k = j then 1 else 0) :=
  (eval_op (show (Expr.reg 711).eval w s = some k by simp [size,fit]) (eval_const jFit)).trans
    (binop_eq wide)

theorem select_four {w k : Nat} {s t : State} (len : s.regs 711 = 4) (wide : 5 < 2^w)
    (run : Exec w fourMenu s t k) : Exec w selectMenu s t (3+k) :=
  .ite_true (compare_length len (by omega) (by omega) (by omega)) (by decide) run

theorem select_five {w k : Nat} {s t : State} (len : s.regs 711 = 5) (wide : 5 < 2^w)
    (run : Exec w fiveMenu s t k) : Exec w selectMenu s t (3+(3+k)) :=
  .ite_false (compare_length len wide (by omega) (by omega))
    (.ite_true (compare_length len wide wide (by omega)) (by decide) run)

theorem select_trivial {w k : Nat} {s t : State} (triangle : Bool)
    (len : s.regs 711 = if triangle then 3 else 0) (wide : 5 < 2^w)
    (run : Exec w (trivialGather triangle) s t k) : Exec w selectMenu s t (3+(3+(1+k))) := by
  cases triangle
  · have eq : s.regs 711 = 0 := len
    exact .ite_false (compare_length eq (by omega) (by omega) (by omega))
      (.ite_false (compare_length eq (by omega) (by omega) (by omega))
        (.ite_false (by simp [eq]) run))
  · have eq : s.regs 711 = 3 := len
    exact .ite_false (compare_length eq (by omega) (by omega) (by omega))
      (.ite_false (compare_length eq (by omega) (by omega) (by omega))
        (.ite_true (by simp [eq,show 3 < 2^w by omega] : (Expr.reg 711).eval w s = some 3)
          (by decide) run))

end
end DFlat.Ram.Disk
