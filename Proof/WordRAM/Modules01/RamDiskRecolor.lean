import RamDiskOracle
import RamBoardScatter

/-! Save a recolored palette while retaining the palette from which the
component search started. -/
namespace DFlat.Ram.Disk
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Physical Outside DFlat.Cycles.Five
open Classical
variable {n w : Nat} {s : State}

def colorTable (A B : Color) (i : Fin 8) : Nat :=
  let c : Color := ⟨i.val%4,Nat.mod_lt _ (by decide)⟩
  if 4 ≤ i.val then (exchange A B c).val else c.val

def colorTableWrites (A B : Color) : List DFlat.Ram.Board.Write :=
  (List.finRange 8).map fun i => ⟨719,.const i.val,.const (colorTable A B i)⟩

def colorTableEdits (A B : Color) : List DFlat.Ram.Board.Edit :=
  (List.finRange 8).map fun i => ⟨719,i.val,colorTable A B i⟩

def paintTable (A B : Color) : Cmd := .seq (.alloc 719 (.const 8))
  (DFlat.Ram.Board.scatter (colorTableWrites A B))

private theorem table_fit (A B : Color) (i : Fin 8) : colorTable A B i < 4 := by
  unfold colorTable
  split <;> exact Fin.isLt _

private theorem table_exec (A B : Color) (wide : 8 < 2^w) :
    ∃ t time, Exec w (paintTable A B) s t time ∧ time ≤ 34 ∧
      (∀ i : Fin 8, (t.arrs 719)[i.val]? = some (colorTable A B i)) ∧
      t.regs = s.regs ∧ (∀ a, a ≠ 719 → t.arrs a = s.arrs a) := by
  let u := s.setArr 719 (List.replicate 8 0)
  let xs := colorTableEdits A B
  let ps := colorTableWrites A B
  have allocate : Exec w (.alloc 719 (.const 8)) s u 9 := .alloc (eval_const wide)
  have data (l : List (Fin 8)) :
      List.Forall₂ (fun (p : DFlat.Ram.Board.Write) (x : DFlat.Ram.Board.Edit) =>
        p.array = x.array ∧ ¬(False : Prop) ∧ x.index < (u.arrs x.array).length ∧
          ∀ t : State, t.regs = u.regs → (∀ a : Arr, False → t.arrs a = u.arrs a) →
            p.index.eval w t = some x.index ∧ p.value.eval w t = some x.value)
        (l.map fun i => ⟨719,.const i.val,.const (colorTable A B i)⟩)
        (l.map fun i => ⟨719,i.val,colorTable A B i⟩) := by
    induction l with
    | nil => exact .nil
    | cons i l ih =>
      exact .cons ⟨rfl,not_false,by simp [u],fun _ _ _ =>
        ⟨eval_const (i.isLt.trans wide),eval_const ((table_fit A B i).trans (by omega))⟩⟩ ih
  have ex := DFlat.Ram.Board.scatter_exec (w:=w) (s:=u) (ps:=ps) (xs:=xs)
    (fun _ => False) (data _)
  let t := DFlat.Ram.Board.applyEdits u xs
  have cost : (DFlat.Ram.Board.scatterCost ps) = 25 := by
    have fixed (l : List (Fin 8)) :
        (l.map (fun _ => (3 : Nat))).sum = 3*l.length := by
      induction l with
      | nil => rfl
      | cons _ l ih =>
        simp only [List.map_cons,List.sum_cons,List.length_cons,ih]
        omega
    change (DFlat.Ram.Board.scatterCost (colorTableWrites A B)) = 25
    simp only [DFlat.Ram.Board.scatterCost,colorTableWrites,List.map_map]
    change ((List.finRange 8).map (fun _ => (3 : Nat))).sum+1 = 25
    rw [fixed,List.length_finRange]
  refine ⟨t,_,allocate.seq ex,by omega,?_,DFlat.Ram.Board.edits_regs _ _,?_⟩
  · intro i
    have writes : (⟨719,i.val,colorTable A B i⟩ : DFlat.Ram.Board.Edit) ∈ xs :=
      List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
    refine DFlat.Ram.Board.edits_written xs u 719 i.val (colorTable A B i)
      (by simp [u]) ⟨_,writes,rfl,rfl⟩ ?_
    intro x member _ eq
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp member
    have same : j = i := Fin.ext eq
    rw [same]
  · intro a ne
    refine (DFlat.Ram.Board.edits_frame xs _ _ (fun x hx => ?_)).trans (State.setArr_arrs_ne _ _ ne)
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    exact ne

def recolorWord : Expr :=
  .read 719 (.op .add (.read 401 (.reg 94)) (.op .mul (.const 4) (.read 414 (.reg 94))))

def saveFlip (A B : Color) (dst : Arr) : Cmd :=
  .seq (paintTable A B) (writeArray 30 dst recolorWord)

theorem ram_save_flip (A B : Color) (paint : Fin (n+1) → Color) (mask : Fin (n+1) → Bool)
    (dst : Arr) (separate : dst ≠ 401 ∧ dst ≠ 414 ∧ dst ≠ 719)
    (size : s.regs 30 = n+1) (fit : n+1+8 < 2^w)
    (source : ∀ x, (s.arrs 401)[x.val]? = some (paint x).val)
    (hits : ∀ x, (s.arrs 414)[x.val]? = some (mask x).toNat) :
    ∃ t time, Exec w (saveFlip A B dst) s t time ∧ time ≤ 120*(n+1) ∧
      (t.arrs dst).length = n+1 ∧
      (∀ x, (t.arrs dst)[x.val]? = some (recolor paint A B mask x).val) ∧
      (∀ a, a ≠ dst → a ≠ 719 → t.arrs a = s.arrs a) ∧
      ∀ r, r ≠ 94 → t.regs r = s.regs r := by
  have wide : 8 < 2^w := by omega
  obtain ⟨a,i,prep,prepTime,table,regs,keep⟩ := table_exec (s:=s) A B wide
  have order : a.regs 30 = n+1 := by rw [regs]; exact size
  obtain ⟨t,j,run,work,len,out,frame,r⟩ := ram_write_array (w:=w) (s:=a)
    (count:=30) (dst:=dst) (value:=recolorWord) (fun x => (recolor paint A B mask x).val)
    (by decide) order (by omega) (by omega) (by decide) (by
      intro x u cur fs _
      have atX : (Expr.reg 94).eval w u = some x.val := by simp [cur,show x.val < 2^w by have := x.isLt; omega]
      have C := (paint x).isLt
      have M := Bool.toNat_le (mask x)
      have sourceX := eval_read atX (by rw [fs 401 separate.1.symm,keep 401 (by decide)]; exact source x)
        (show (paint x).val < 2^w by omega)
      have maskX := eval_read atX (by rw [fs 414 separate.2.1.symm,keep 414 (by decide)]; exact hits x)
        (show (mask x).toNat < 2^w by omega)
      let index : Fin 8 := ⟨(paint x).val + 4*(mask x).toNat,by omega⟩
      have shift := (eval_op (eval_const (s:=u) (show 4 < 2^w by omega)) maskX).trans
        (binop_mul (show 4*(mask x).toNat < 2^w by omega))
      have atWord := (eval_op sourceX shift).trans (binop_add (index.isLt.trans wide))
      have value := eval_read atWord (by rw [fs 719 separate.2.2.symm]; exact table index)
        ((table_fit A B index).trans (by omega))
      have dec : colorTable A B index = (recolor paint A B mask x).val := by
        unfold colorTable recolor
        cases m : mask x with
        | false =>
          have key : index.val = (paint x).val := by simp [index,m]
          simp [key,show ¬4 ≤ (paint x).val by omega,Nat.mod_eq_of_lt C]
        | true =>
          have key : index.val = (paint x).val+4 := by simp [index,m]
          have c : (⟨(index.val%4),Nat.mod_lt _ (by decide)⟩ : Color) = paint x :=
            Fin.ext (by change index.val%4 = (paint x).val; rw [key,Nat.add_mod_right,Nat.mod_eq_of_lt C])
          have hi : 4 ≤ index.val := by rw [key]; omega
          simp [ite_eq_left hi,c]
      exact value.trans (congrArg some dec))
  exact ⟨t,i+j,prep.seq run,by omega,len,out,
    fun k nd nt => (frame k nd).trans (keep k nt),
    fun k no => (r k no).trans (congrFun regs k)⟩

end DFlat.Ram.Disk
