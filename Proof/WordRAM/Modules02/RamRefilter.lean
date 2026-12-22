import RamProgress
import RamFilterRows

/-! Retain a record when its first interior vertex is still inactive. -/
namespace DFlat.Ram.Batch
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Physical

private def recordBase : Expr := .op .mul (.const 40) (.reg 481)
private def lengthWord : Expr := .read 403 (.op .add recordBase (.const 1))
private def interiorSlot : Expr := .op .add recordBase (.op .add (.const 2) lengthWord)
private def interiorWord : Expr := .read 403 interiorSlot
private def selectInactive : Cmd :=
  .assign 482 (.op .eq (.read 400 interiorWord) (.const 0))

def refilter : Cmd := filterProgram selectInactive

private theorem select_inactive {w N M : Nat} {s : State} (i : Fin M) (x : Fin N)
    (row : Fin 40 → Nat) (active : Fin N → Bool) (cursor : s.regs 481 = i.val)
    (stored : ∀ j : Fin 40, (s.arrs 403)[40*i.val+j.val]? = some (row j))
    (located : ∃ j : Fin 40, j.val = 2+row 1 ∧ row j = x.val)
    (mask : ∀ x : Fin N, (s.arrs 400)[x.val]? = some (active x).toNat)
    (fit : N+40*M+100 < 2^w) :
    ∃ time, Exec w selectInactive s (s.setReg 482 (!(active x)).toNat) time ∧ time ≤ 40 := by
  obtain ⟨j,place,vertex⟩ := located
  have iLt := i.isLt
  have jLt := j.isLt
  have two : 2 < 2^w := by omega
  have one : 1 < 2^w := by omega
  have index : (Expr.reg 481).eval w s = some i.val := by simp [cursor,show i.val < 2^w by omega]
  have base : recordBase.eval w s = some (40*i.val) :=
    (eval_op (eval_const (show 40 < 2^w by omega)) index).trans (checkWord_of_lt (by omega))
  have lengthSlot : (Expr.op .add recordBase (.const 1)).eval w s = some (40*i.val+1) :=
    (eval_op base (eval_const one)).trans (binop_add (by omega))
  have length : lengthWord.eval w s = some (row 1) := eval_read lengthSlot (stored 1) (by omega)
  have shift : (Expr.op .add (.const 2) lengthWord).eval w s = some j.val := by
    rw [place]
    exact (eval_op (eval_const two) length).trans (binop_add (by omega))
  have slot : interiorSlot.eval w s = some (40*i.val+j.val) :=
    (eval_op base shift).trans (binop_add (by omega))
  have vertexAt : (s.arrs 403)[40*i.val+j.val]? = some x.val := (stored j).trans (congrArg some vertex)
  have addr : interiorWord.eval w s = some x.val := eval_read slot vertexAt (x.isLt.trans (by omega))
  have activeWord := eval_read addr (mask x) ((Bool.toNat_le _).trans_lt one)
  have test := (eval_op activeWord (eval_const (show 0 < 2^w by omega))).trans (binop_eq one)
  have result : (Expr.op .eq (.read 400 interiorWord) (.const 0)).eval w s = some (!(active x)).toNat := by
    cases bit : active x <;> simpa [bit] using test
  have run : Exec w selectInactive s (s.setReg 482 (!(active x)).toNat) 17 := .assign result
  exact ⟨17,run,by decide⟩

theorem ram_refilter {α : Type} {N K w : Nat} {F : Format α N K} {xs : List α} {s : State}
    (address : α → Fin N) (active : Fin N → Bool) (stored : Stored F xs s)
    (located : ∀ x ∈ xs, ∃ j : Fin 40, j.val = 2+F.row x 1 ∧ F.row x j = (address x).val)
    (mask : ∀ x : Fin N, (s.arrs 400)[x.val]? = some (active x).toNat)
    (fits : ∀ x ∈ xs, ∀ j, F.row x j < 2^w) (width : N+40*xs.length+100 < 2^w) :
    ∃ t time, Exec w refilter s t time ∧ time ≤ 740*(xs.length+1) ∧
      Stored F (xs.filter fun x => !(active (address x))) t ∧
      (∀ a : Arr, a ≠ 403 → t.arrs a = s.arrs a) ∧
      ∀ r : Reg, r ≠ 455 → (r < 481 ∨ 489 < r) → t.regs r = s.regs r := by
  let I (u : State) := ∀ x : Fin N, (u.arrs 400)[x.val]? = some (active x).toNat
  let keep (i : Fin xs.length) := !(active (address (xs.get i)))
  let row (i : Fin xs.length) := F.row (xs.get i)
  have stable : FilterStableRows I := by
    intro u t h eq _ _ _ x
    rw [eq]
    exact h x
  have step (i : Fin xs.length) (u : State) (h : I u) (cursor : u.regs 481 = i.val)
      (data : ∀ j : Fin 40, (u.arrs 403)[40*i.val+j.val]? = some (row i j)) :
      ∃ k, Exec w selectInactive u (u.setReg 482 (keep i).toNat) k ∧ k ≤ 40 :=
    select_inactive i (address (xs.get i)) (row i) active cursor data (located _ (xs.get_mem i)) h width
  obtain ⟨t,time,run,cost,_,count,data,cap,arrs,regs⟩ :=
    ram_filter_rows_frame (I := I) keep row stored.count stored.cap stored.data
      (fun i j => fits _ (xs.get_mem i) j) (by omega) mask stable step
  have result : Stored F ((keptRows keep).map xs.get) t := subrows _ cap count data
  have same : (keptRows keep).map xs.get = xs.filter (fun x => !(active (address x))) := by
    calc
      _ = ((List.finRange xs.length).map xs.get).filter (fun x => !(active (address x))) :=
        (List.filter_map (f := xs.get) (p := fun x => !(active (address x))) (l := List.finRange xs.length)).symm
      _ = _ := by simp
  rw [same] at result
  exact ⟨t,time,run,cost,result,arrs,regs⟩

end DFlat.Ram.Batch
