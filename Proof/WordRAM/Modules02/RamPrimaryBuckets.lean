import RamBuckets
import RamKempeGraph
import RamInsert

/-! Encode dart tails in the original edge order and group them stably
in the primary-edge workspace. -/
namespace DFlat.Ram.Primary
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Physical Physical.KempeGraph Plane
variable {n e f w : ℕ} {G : Rotation n e f} {s : State}

def decode (i : Fin (2*e)) : Plane.Dart e :=
  (⟨i.val/2,by have := i.isLt; omega⟩,decide (i.val%2 = 1))

def number (d : Plane.Dart e) : Fin (2*e) := ⟨idx d,Add.bound d⟩

@[simp] theorem idx_decode (i : Fin (2*e)) : idx (decode i) = i.val := by
  by_cases h : i.val%2 = 1 <;> simp [idx,decode,h] <;> omega

@[simp] theorem decode_number (d : Plane.Dart e) : decode (number d) = d :=
  Add.code_injective (idx_decode _)

@[simp] theorem number_decode (i : Fin (2*e)) : number (decode i) = i := Fin.ext (idx_decode i)

def key (G : Rotation n e f) (i : Fin (2*e)) : Fin (n+1) := G.tail (decode i)

private def fromCode := Expr.op .div (.reg 686) (.const 2)
private def signCode := Expr.op .mod (.reg 686) (.const 2)

private def tailStep : Cmd :=
  .ite signCode (.write 651 (.reg 686) (.read 37 fromCode)) (.write 651 (.reg 686) (.read 36 fromCode))

def tailKeys : Cmd :=
  .seq (.assign 680 (.op .mul (.const 2) (.reg 37)))
    (.seq (.alloc 651 (.reg 680)) (.seq (.assign 686 (.const 0)) (forUp 686 (.reg 680) tailStep)))

private theorem tailStep_exec (ends : Endpoints s G) (i : Fin (2*e))
    (cursor : s.regs 686 = i.val) (room : (s.arrs 651).length = 2*e)
    (width : n+1+2*e+100 < 2^w) :
    Exec w tailStep s (s.writeArr 651 i.val (key G i).val) 9 := by
  let d := decode i
  have idxW : (Expr.reg 686).eval w s = some i.val := by simp [cursor,show i.val < 2^w by omega]
  have mul := eval_const (s:=s) (show 2 < 2^w by omega)
  have half : i.val/2 = d.1.val := rfl
  have parity : i.val%2 = d.2.toNat := by
    have e := Add.tailBit d
    rwa [show idx d = i.val from idx_decode i] at e
  have edge : fromCode.eval w s = some d.1.val := by
    rw [fromCode,eval_op idxW mul]
    simp [BinOp.eval,BinOp.raw,half,show d.1.val < 2^w by omega]
  have bit : signCode.eval w s = some d.2.toNat := by
    rw [signCode,eval_op idxW mul]
    simp [BinOp.eval,BinOp.raw,parity,(Bool.toNat_le _).trans_lt (show 1 < 2^w by omega)]
  have tail := eval_read edge (ends.2 d) ((G.tail d).isLt.trans (show n+1 < 2^w by omega))
  have fit : i.val < (s.arrs 651).length := room.symm ▸ i.isLt
  cases b : d.2 with
  | false =>
    rw [b] at bit tail
    exact Exec.ite_false bit (Exec.write idxW tail fit)
  | true =>
    rw [b] at bit tail
    exact Exec.ite_true bit (by decide) (Exec.write idxW tail fit)

theorem tailKeys_exec (ends : Endpoints s G) (width : n+1+2*e+100 < 2^w) :
    ∃ u time, Exec w tailKeys s u time ∧ time ≤ 35*(e+1) ∧ u.regs 680 = 2*e ∧
      (∀ i : Fin (2*e), (u.arrs 651)[i.val]? = some (key G i).val) ∧
      (∀ a : Arr, a ≠ 651 → u.arrs a = s.arrs a) ∧
      ∀ j : Reg, j ≠ 680 → j ≠ 686 → u.regs j = s.regs j := by
  let a := s.setReg 680 (2*e)
  let b := a.setArr 651 (List.replicate (2*e) 0)
  let init := b.setReg 686 0
  have count : (Expr.reg 37).eval w s = some e := by simp [ends.1,show e < 2^w by omega]
  have total : Exec w (.assign 680 (.op .mul (.const 2) (.reg 37))) s a 4 :=
    .assign ((eval_op (eval_const (show 2 < 2^w by omega)) count).trans (checkWord_of_lt (by omega)))
  have alloc : Exec w (.alloc 651 (.reg 680)) a b (1+2*e) :=
    .alloc (by simp [a,show 2*e < 2^w by omega])
  have zero : Exec w (.assign 686 (.const 0)) b init 2 := exec_setc (by omega)
  let I j u := u.regs 686 = j ∧ u.regs 680 = 2*e ∧ (u.arrs 651).length = 2*e ∧
    Endpoints u G ∧ ∀ i : Fin (2*e), i.val < j → (u.arrs 651)[i.val]? = some (key G i).val
  have boot : I 0 init := by
    refine ⟨rfl,rfl,by simp [init,b],⟨ends.1,?_⟩,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    rintro ⟨i,_|_⟩
    · simpa [init,b,a] using ends.2 (i,false)
    · simpa [init,b,a] using ends.2 (i,true)
  have test (j) (_ : j ≤ 2*e) (u : State) (h : I j u) :
      u.regs 686 = j ∧ (Expr.reg 680).eval w u = some (2*e) :=
    ⟨h.1,by simp [h.2.1,show 2*e < 2^w by omega]⟩
  have step : ∀ j < 2*e, ⦃I j⦄[w] tailStep
      ⦃fun t => I (j+1) (t.setReg 686 (j+1)) ∧ t.regs 686 = j⦄ ≤ fun _ => 9 := by
    rintro j hj u ⟨cursor,k,cap,endU,before⟩
    let i : Fin (2*e) := ⟨j,hj⟩
    let t := u.writeArr 651 j (key G i).val
    have run := tailStep_exec endU i cursor cap width
    refine ⟨t,9,run,le_rfl,⟨rfl,k,by simp [t,cap],⟨endU.1,?_⟩,?_⟩,cursor⟩
    · rintro ⟨i,b⟩
      cases b
      · simpa [t] using endU.2 (i,false)
      · simpa [t] using endU.2 (i,true)
    · intro h hh
      change ((u.writeArr 651 j (key G i).val).arrs 651)[h.val]? = some (key G h).val
      rw [State.writeArr_arrs_self]
      by_cases eq : h.val = j
      · have same : h = i := Fin.ext eq
        subst h
        exact List.getElem?_set_self (cap.symm ▸ hj)
      · rw [List.getElem?_set_ne (Ne.symm eq)]
        exact before h (by omega)
  obtain ⟨u,j,go,tm,_,num,_,_,data⟩ := Triple.forUp_const I (2*e) 9
    (by omega) (by omega) test step init boot
  change j ≤ 3+2*e*16 at tm
  have run : Exec w tailKeys s u _ := total.seq (alloc.seq (zero.seq go))
  refine ⟨u,_,run,by omega,num,fun i => data i i.isLt,?_,?_⟩
  · intro a ne
    apply run.arrs_eq_of_not_mem_writtenArrs
    simp [tailKeys,tailStep,forUp,ne]
  · intro r n680 n686
    apply run.regs_eq_of_not_mem_writtenRegs
    simp [tailKeys,tailStep,forUp,n680,n686]

private def move (lo len delta : ℕ) (i : ℕ) :=
  if lo ≤ i ∧ i < lo+len then i+delta
  else if lo+delta ≤ i ∧ i < lo+delta+len then i-delta else i

private theorem move_twice (lo len delta : ℕ) (sep : len ≤ delta) (i : ℕ) :
    move lo len delta (move lo len delta i) = i := by
  by_cases h : lo ≤ i ∧ i < lo+len
  · have a : ¬ (lo ≤ i+delta ∧ i+delta < lo+len) := by omega
    have b : lo+delta ≤ i+delta ∧ i+delta < lo+delta+len := by omega
    have one : move lo len delta i = i+delta := ite_eq_left h
    rw [one,move,ite_eq_right a,ite_eq_left b]
    omega
  · by_cases q : lo+delta ≤ i ∧ i < lo+delta+len
    · have a : lo ≤ i-delta ∧ i-delta < lo+len := by omega
      have one : move lo len delta i = i-delta := by simp [move,h,q]
      rw [one,move,ite_eq_left a]
      omega
    · simp [move,h,q]

private def arrays : Arr ≃ Arr := ⟨move 620 5 32,move 620 5 32,move_twice _ _ _ (by decide),move_twice _ _ _ (by decide)⟩
private def regs : Reg ≃ Reg := ⟨move 620 6 60,move 620 6 60,move_twice _ _ _ (by decide),move_twice _ _ _ (by decide)⟩

private theorem roundtrip (reg arr : ℕ ≃ ℕ) (s : State) :
    relocateState reg arr (relocateState reg.symm arr.symm s) = s := by
  ext i <;> simp [relocateState]

private def bucketView (s : State) : State := relocateState regs.symm arrays.symm s

def bucketProgram : Cmd := relocateCmd regs arrays (Buckets.groupProgram 651)

def Grouped (G : Rotation n e f) (s : State) := Buckets.Grouped (key G) (bucketView s)

theorem Grouped.count (h : Grouped G s) (x : Fin (n+1)) :
    (s.arrs 652)[x.val]? = some (Buckets.bucket (key G) x).length :=
  (show Buckets.Grouped (key G) (bucketView s) from h).count x

theorem Grouped.starts (h : Grouped G s) (x : Fin (n+1)) :
    (s.arrs 653)[x.val]? = some (Buckets.start (key G) x) :=
  (show Buckets.Grouped (key G) (bucketView s) from h).starts x

theorem Grouped.item (h : Grouped G s) (x : Fin (n+1))
    (j : Fin (Buckets.bucket (key G) x).length) :
    (s.arrs 654)[Buckets.start (key G) x+j.val]? = some (Buckets.bucket (key G) x)[j.val].val :=
  (show Buckets.Grouped (key G) (bucketView s) from h).item x j

theorem bucketProgram_exec (order : s.regs 30 = n+1) (num : s.regs 680 = 2*e)
    (data : ∀ i : Fin (2*e), (s.arrs 651)[i.val]? = some (key G i).val)
    (width : n+1+2*e+100 < 2^w) :
    ∃ t time, Exec w bucketProgram s t time ∧ time ≤ 100*(n+1+2*e+1) ∧ Grouped G t ∧
      (∀ j : Arr, j < 652 ∨ 656 < j → t.arrs j = s.arrs j) ∧
      ∀ j : Reg, j < 681 ∨ 685 < j → t.regs j = s.regs j := by
  let base := bucketView s
  have atOrder : base.regs 30 = n+1 := order
  have atCount : base.regs 620 = 2*e := num
  have input (i : Fin (2*e)) : (base.arrs 651)[i.val]? = some (key G i).val := data i
  obtain ⟨u,time,run,tm,gr,_,_⟩ := Buckets.ram_buckets (s:=base) (key G) atOrder atCount input (by decide) width
  let t := relocateState regs arrays u
  have ex := relocate_exec regs arrays run
  rw [show relocateState regs arrays base = s from roundtrip regs arrays s] at ex
  refine ⟨t,time,ex,tm,?_ ,?_ ,?_⟩
  · change Buckets.Grouped (key G) (relocateState regs.symm arrays.symm (relocateState regs arrays u))
    have back' : relocateState regs.symm arrays.symm (relocateState regs arrays u) = u := by
      simpa only [Equiv.symm_symm] using roundtrip regs.symm arrays.symm u
    rw [back']
    exact gr
  · intro j out
    apply ex.arrs_eq_of_not_mem_writtenArrs
    have writes : ∀ a ∈ bucketProgram.writtenArrs, 652 ≤ a ∧ a ≤ 656 := by decide
    exact fun h => out.elim (fun l => (Nat.not_le_of_lt l) (writes j h).1)
      (fun l => (Nat.not_le_of_lt l) (writes j h).2)
  · intro j out
    apply ex.regs_eq_of_not_mem_writtenRegs
    have writes : ∀ r ∈ bucketProgram.writtenRegs, 681 ≤ r ∧ r ≤ 685 := by decide
    exact fun h => out.elim (fun l => (Nat.not_le_of_lt l) (writes j h).1)
      (fun l => (Nat.not_le_of_lt l) (writes j h).2)

end DFlat.Ram.Primary
