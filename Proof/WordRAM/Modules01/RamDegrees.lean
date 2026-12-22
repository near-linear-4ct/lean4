import RamSparse
import RamReserve

/-! Degree counters for an evolving rotation. Initialize from the
endpoint arrays, and update only the two counters at the ends of an
inserted diagonal. No use is made of a face labeling. -/

namespace DFlat.Ram.Physical
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam
open Plane Plane.Rotation

variable {n m f w : ℕ} {s t : State} {R : Rotation n m f} {a : Plane.Dart m}

/-- Array 223 is indexed by the original vertex numbers. -/
def Degrees (s : State) (R : Rotation n m f) : Prop :=
  ∀ x, (s.arrs 223)[x.val]? = some (Sparse.degree R x)

namespace Degree

def bump (x : Expr) : Cmd :=
  .write 223 x (.op .add (.read 223 x) (.const 1))

def scanEdge : Cmd := .seq (bump (.read 36 (.reg 130))) (bump (.read 37 (.reg 130)))

def init : Cmd :=
  .seq (.alloc 223 header)
    (.seq (.assign 130 (.const 0)) (forUp 130 (.reg 37) scanEdge))

def headInc (x : Expr) : Cmd :=
  let i := Expr.op .div x (.const 2)
  .ite (.op .mod x (.const 2)) (bump (.read 36 i)) (bump (.read 37 i))

def beforeInsert : Cmd :=
  .seq (headInc (.read 221 (.read 221 (.reg 100)))) (headInc (.reg 100))

def insertProg : Cmd := .seq beforeInsert Add.insert

def Stored (s : State) (values : Fin (n+1) → ℕ) :=
  ∀ x, (s.arrs 223)[x.val]? = some (values x)

def addOne (values : Fin (n+1) → ℕ) (v x : Fin (n+1)) :=
  values x + if v = x then 1 else 0

def count (R : Rotation n m f) (k : ℕ) (x : Fin (n+1)) :=
  (Finset.univ.filter fun d : Plane.Dart m => d.1.val < k ∧ R.tail d = x).card

theorem count_zero (R : Rotation n m f) : count R 0 = fun _ => 0 := by
  funext x; simp [count]

theorem count_all (R : Rotation n m f) : count R m = Sparse.degree R := by
  funext x
  simp [count,Sparse.degree]

theorem count_bound (R : Rotation n m f) (i) (x) : count R i x ≤ 2*m := by
  apply Nat.le_trans (Finset.card_filter_le _ _)
  simp [Plane.Dart,Nat.mul_comm]

theorem count_succ (R : Rotation n m f) (i : Fin m) :
    count R (i.val+1) =
    addOne (addOne (count R i.val) (R.tail (i,false))) (R.tail (i,true)) := by
  let before := Finset.univ.filter fun d : Plane.Dart m => d.1.val < i.val
  have eq : (Finset.univ.filter fun d : Plane.Dart m => d.1.val < i.val + 1) =
      insert (i,true) (insert (i,false) before) := by
    ext d
    obtain ⟨j,_|_⟩ := d <;> simp [before,Fin.ext_iff] <;> omega
  funext x
  have toFilter (k) : count R k x =
      ((Finset.univ.filter fun d : Plane.Dart m => d.1.val < k).filter
        fun d => R.tail d = x).card := by rw [Finset.filter_filter];rfl
  rw [addOne,addOne,toFilter,toFilter,eq,Finset.filter_insert,Finset.filter_insert]
  have old (b) : (i,b) ∉ before.filter (fun d => R.tail d = x) := by simp [before]
  have fresh : (i,true) ∉ insert (i,false) (before.filter (fun d => R.tail d = x)) :=
    by simp [before]
  split_ifs <;> simp only [Finset.card_insert_of_notMem fresh,
    Finset.card_insert_of_notMem (old _),Nat.add_zero] <;> rfl

theorem count_insert (diag : R.Diagonal a) :
    Sparse.degree (inserted diag) =
      addOne (addOne (Sparse.degree R) (R.head (Insert.c R a))) (R.head a) := by
  obtain ⟨old,p,q,_⟩ := inserted_updates diag
  have eq : count (inserted diag) m = Sparse.degree R := by
    funext x
    symm
    apply Finset.card_bij (fun d _ => Insert.old d)
    · intro d mem
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,d.1.isLt,
        (old d).trans (Finset.mem_filter.mp mem).2⟩
    · intro _ _ _ _ e;exact Insert.old_inj.mp e
    · intro y hy
      obtain ⟨_,lt,tail⟩ := Finset.mem_filter.mp hy
      rcases Insert.kinds y with ⟨d,rfl⟩|rfl|rfl
      · exact ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(old d).symm.trans tail⟩,rfl⟩
      · exact False.elim (Nat.lt_irrefl m lt)
      · exact False.elim (Nat.lt_irrefl m lt)
  rw [← count_all (inserted diag)]
  have h := count_succ (inserted diag) (Fin.last m)
  rw [Fin.val_last,eq,show (Fin.last m,false) = Insert.Q m from rfl,
    show (Fin.last m,true) = Insert.P m from rfl,q,p] at h
  exact h

theorem bump_spec {y : Expr} {g : Fin (n+1) → ℕ} {v : Fin (n+1)}
    (ev : y.eval w s = some v.val) (st : Stored s g)
    (limit : g v + 1 < 2^w) :
    ∃ u, Exec w (bump y) s u (2*y.cost+4) ∧ Stored u (addOne g v) ∧
      u.regs = s.regs ∧ (∀ j, j ≠ 223 → u.arrs j = s.arrs j) ∧
      (u.arrs 223).length = (s.arrs 223).length := by
  have fit := (List.getElem?_eq_some_iff.mp (st v)).choose
  have val := eval_read ev (st v) (show g v < 2^w by omega)
  have inc := (eval_op (bop := .add) val (eval_const (show 1 < 2^w by omega))).trans
    (binop_add limit)
  have set := Exec.write ev inc fit
  have cost : y.cost + (Expr.op .add (.read 223 y) (.const 1)).cost + 1 = 2*y.cost+4 :=
    by simp;omega
  rw [cost] at set
  refine ⟨_,set,?_,rfl,fun _ ne => State.writeArr_arrs_ne _ _ _ ne,by simp⟩
  intro x
  rw [State.writeArr_arrs_self,addOne]
  by_cases eq : v=x
  · subst x
    rw [ite_eq_left rfl,List.getElem?_set_self fit]
  · rw [ite_eq_right eq,Nat.add_zero (g x),List.getElem?_set_ne (fun e => eq (Fin.ext e))]
    exact st _

private theorem edge_step (i : Fin m) (addr : s.regs 130 = i.val)
    (ends : Endpoints s R) (st : Stored s (count R i.val))
    (wn : n+1 < 2^w) (hw : 2*(m+1) < 2^w) :
    ∃ u, Exec w scanEdge s u 16 ∧ Stored u (count R (i.val+1)) ∧
      Endpoints u R ∧ u.regs 130 = i.val := by
  have id : (Expr.reg 130).eval w s = some i.val := by simp [addr,show i.val < 2^w by omega]
  have first : (Expr.read 36 (.reg 130)).eval w s = some (R.tail (i,false)).val :=
    eval_read id (ends.2 (i,false)) (by omega)
  have lim := count_bound R i.val
  obtain ⟨u,x,p,reg,keep,_⟩ := bump_spec first st (by have := lim (R.tail (i,false));omega)
  have index : (Expr.reg 130).eval w u = some i.val := by rw [Expr.eval,reg];exact id
  have second : (Expr.read 37 (.reg 130)).eval w u = some (R.tail (i,true)).val :=
    eval_read index (by rw [keep 37 (by decide)];exact ends.2 (i,true)) (by omega)
  obtain ⟨z,y,q,reg',keep',_⟩ := bump_spec second p (by
    have := lim (R.tail (i,true))
    unfold addOne;split <;> omega)
  rw [count_succ]
  refine ⟨_,x.seq y,q,⟨by rw [reg',reg];exact ends.1,?_⟩,by rw [reg',reg];exact addr⟩
  intro a
  have ne : (if a.2 then 37 else 36 : ℕ) ≠ 223 := by split <;> decide
  rw [keep' _ ne,keep _ ne]
  exact ends.2 a

theorem init_spec {G : SimpleGraph (Fin (n+1))} {x : List ℕ} (csr : CSR G x)
    (input : s.arrs inArr = x) (ends : Endpoints s R)
    (wn : n+1 < 2^w) (hw : 2*(m+1) < 2^w) :
    ∃ u k, Exec w init s u k ∧ k ≤ n+1 + 23*m + 7 ∧ Degrees u R := by
  have head : header.eval w s = some (n+1) :=
    eval_read (eval_const (show 0 < 2^w by omega))
      ((congrArg (fun a => a[0]?) input).trans csr.order) wn
  have alloc := Exec.alloc (a := 223) head
  let t := s.setArr 223 (List.replicate (n+1) 0)
  have boot := exec_setc (s := t) (dst := 130) (show 0 < 2^w by omega)
  let I := fun i (u : State) => u.regs 130 = i ∧ Endpoints u R ∧ Stored u (count R i)
  have zero : I 0 (t.setReg 130 0) := by
    refine ⟨rfl,⟨ends.1,?_⟩,?_⟩
    · intro a
      rw [State.setReg_arrs,State.setArr_arrs_ne _ _
        (show (if a.2 then 37 else 36 : ℕ) ≠ 223 by split <;> decide)]
      exact ends.2 _
    · rw [count_zero]
      intro v
      simp [t,List.getElem?_replicate];omega
  have step : ∀ i < m, ⦃I i⦄[w] scanEdge
      ⦃fun z => I (i+1) (z.setReg 130 (i+1)) ∧ z.regs 130 = i⦄ ≤ fun _ => 16 := by
    rintro i hi u ⟨ctr,en,data⟩
    obtain ⟨z,run,ok,p,c⟩ := edge_step ⟨i,hi⟩ ctr en data wn hw
    exact ⟨_,_,run,Nat.le_refl _,⟨rfl,⟨p.1,p.2⟩,ok⟩,c⟩
  have test (i) (_ : i ≤ m) (u : State) (h : I i u) :
      u.regs 130 = i ∧ (Expr.reg 37).eval w u = some m :=
    ⟨h.1,by simp [h.2.1.1,show m < 2^w by omega]⟩
  obtain ⟨z,k,loop,tm,_,_,d⟩ := Triple.forUp_const I m 16 (by omega) (by omega) test step _ zero
  change k ≤ 3 + m*23 at tm
  rw [count_all] at d
  exact ⟨_,_,alloc.seq (boot.seq loop),by rw [show header.cost = 2 from rfl];omega,d⟩

theorem head_spec {x : Expr} {g : Fin (n+1) → ℕ}
    (ends : Endpoints s R) (st : Stored s g)
    (wn : n+1 < 2^w) (hw : 2*(m+1) < 2^w)
    (pos : x.eval w s = some (idx a)) (le : g (R.head a) + 1 < 2^w) :
    ∃ u, Exec w (headInc x) s u (3*x.cost+12) ∧ Stored u (addOne g (R.head a)) ∧
      u.regs = s.regs ∧ (∀ j, j ≠ 223 → u.arrs j = s.arrs j) ∧
      (u.arrs 223).length = (s.arrs 223).length := by
  have c := eval_const (s := s) (show 2 < 2^w by omega)
  have div : (Expr.op .div x (.const 2)).eval w s = some a.1.val := by
    rw [eval_op pos c]
    simp [BinOp.eval,BinOp.raw,Add.half,show a.1.val < 2^w by omega]
  have mod : (Expr.op .mod x (.const 2)).eval w s = some a.2.toNat := by
    rw [eval_op pos c]
    simp [BinOp.eval,BinOp.raw,Add.tailBit,Nat.lt_of_le_of_lt (Bool.toNat_le _) (by omega : 1 < 2^w)]
  have get := ends.2 (Plane.rev a)
  change (s.arrs (if !a.2 then 37 else 36))[a.1.val]? = some (R.head a).val at get
  have read := eval_read div get (show (R.head a).val < 2^w by omega)
  have cost (j) : (Expr.op .mod x (.const 2)).cost +
      (2*(Expr.read j (.op .div x (.const 2))).cost+4) = 3*x.cost+12 := by simp;omega
  cases bit : a.2 with
  | false =>
    rw [bit] at mod read
    obtain ⟨u,run,ok⟩ := bump_spec read st le
    rw [← cost 37]
    exact ⟨u,Exec.ite_false mod run,ok⟩
  | true =>
    rw [bit] at mod read
    obtain ⟨u,run,ok⟩ := bump_spec read st le
    rw [← cost 36]
    exact ⟨u,Exec.ite_true mod (by decide) run,ok⟩

theorem increment (ends : Endpoints s R) (table : Arrays s R) (start : s.regs 100 = idx a)
    (st : Degrees s R) (diag : R.Diagonal a)
    (wn : n+1 < 2^w) (hw : 2*(m+1) < 2^w) :
    ∃ u, Exec w beforeInsert s u 36 ∧ Degrees u (inserted diag) ∧
      u.regs = s.regs ∧ (∀ j, j ≠ 223 → u.arrs j = s.arrs j) ∧
      (u.arrs 223).length = (s.arrs 223).length := by
  have addr (x : Plane.Dart m) : idx x < 2^w := by have := Add.bound x;omega
  have degreeBound (x) : Sparse.degree R x ≤ 2*m := by
    rw [← count_all];exact count_bound R m x
  have first : (Expr.reg 100).eval w s = some (idx a) := by simp [start,addr a]
  have second := eval_read first (table a).2 (addr _)
  have third := eval_read second (table (R.step a)).2 (addr _)
  obtain ⟨t,x,after,reg,arr,len⟩ := head_spec (g := Sparse.degree R) ends st wn hw
    third (by have := degreeBound (R.head (R.step (R.step a)));omega)
  have tEnds : Endpoints t R := by
    refine ⟨by rw [reg,ends.1],?_⟩
    intro d
    have ne : (if d.2 then 37 else 36 : ℕ) ≠ 223 := by split <;> decide
    rw [arr _ ne]
    exact ends.2 d
  have fourth : (Expr.reg 100).eval w t = some (idx a) := by rw [Expr.eval,reg];exact first
  obtain ⟨z,y,d,reg',arr',len'⟩ := head_spec tEnds after wn hw fourth (by
    have := degreeBound (R.head a);unfold addOne;split <;> omega)
  refine ⟨_,x.seq y,?_,reg'.trans reg,fun j h => (arr' j h).trans (arr j h),len'.trans len⟩
  unfold Degrees
  rw [count_insert diag]
  exact d

end Degree

/-- Initialization traverses the m real edges only. The root and cursor
registers used by diagonal scanning are unaffected. -/
theorem ram_degrees {G : SimpleGraph (Fin (n+1))} {x : List ℕ}
    (csr : CSR G x) (input : s.arrs inArr = x) (ends : Endpoints s R)
    (wn : n+1 < 2^w) (hw : 2*(m+1) < 2^w) :
    ∃ t k, Exec w Degree.init s t k ∧ k ≤ n+1 + 23*m + 7 ∧ Degrees t R ∧
      (∀ j : ℕ, j ≠ 223 → t.arrs j = s.arrs j) ∧
      ∀ j : ℕ, j ≠ 130 → t.regs j = s.regs j := by
  obtain ⟨u,k,run,tm,ok⟩ := Degree.init_spec csr input ends wn hw
  refine ⟨u,k,run,tm,ok,?_,?_⟩
  · intro j ne
    apply run.arrs_eq_of_not_mem_writtenArrs
    rw [show Degree.init.writtenArrs = {223} from by decide]
    exact fun h => ne (Finset.mem_singleton.mp h)
  · intro j ne
    apply run.regs_eq_of_not_mem_writtenRegs
    rw [show Degree.init.writtenRegs = {130} from by decide]
    exact fun h => ne (Finset.mem_singleton.mp h)

/-- Inserting a prescribed diagonal with simultaneous maintenance
of both endpoint counts. Edge count register 37 increases by one.
The input dart in 100 and the scan position in 106 are preserved. -/
theorem ram_insert_degrees (diag : R.Diagonal a)
    (word : 2*(m+1) < 2^w) (vn : n+1 < 2^w)
    (cap : Capacity s (m+1)) (ends : Endpoints s R) (arr : Arrays s R)
    (deg : Degrees s R) (start : s.regs 100 = idx a) :
    ∃ t, Exec w Degree.insertProg s t 139 ∧
      Endpoints t (inserted diag) ∧ Arrays t (inserted diag) ∧ Degrees t (inserted diag) ∧
      (∀ j, (t.arrs j).length = (s.arrs j).length) ∧
      (∀ j : ℕ, j ≠ 36 → j ≠ 37 → j ≠ 220 → j ≠ 221 → j ≠ 223 → t.arrs j = s.arrs j) ∧
      ∀ j : ℕ, j ≠ 37 → (j ≤ 100 ∨ 105 < j) → t.regs j = s.regs j := by
  obtain ⟨u,inc,p,reg,keep,len⟩ := Degree.increment ends arr start deg diag vn word
  have uc : Capacity u (m+1) := by
    unfold Capacity
    rw [keep 36 (by decide),keep 37 (by decide),keep 220 (by decide),keep 221 (by decide)]
    exact cap
  have ue : Endpoints u R := by
    refine ⟨by rw [reg,ends.1],?_⟩
    intro d
    have ne : (if d.2 then 37 else 36 : ℕ) ≠ 223 := by split <;> decide
    rw [keep _ ne];exact ends.2 d
  have ua : Arrays u R := by
    unfold Arrays;rw [keep 220 (by decide),keep 221 (by decide)];exact arr
  obtain ⟨t,ex,en,out,sz,other,regs⟩ := ram_insert diag word vn uc ue ua (by rw [reg,start])
  refine ⟨_,inc.seq ex,en,out,?_,?_,fun j l r x y h => (other j l r x y).trans (keep j h),
    fun j l r => (regs j l r).trans (congrFun reg j)⟩
  · unfold Degrees
    rw [other 223 (by decide) (by decide) (by decide) (by decide)]
    exact p
  · intro j
    rw [sz]
    by_cases h : j = 223
    · subst j;exact len
    · rw [keep j h]

/-- Initialization with the other invariants in explicit form. -/
theorem ram_degrees_layout {G : SimpleGraph (Fin (n+1))} {x : List ℕ} {k : ℕ}
    (csr : CSR G x) (input : s.arrs inArr = x) (ends : Endpoints s R)
    (arr : Arrays s R) (cap : Capacity s k)
    (wn : n+1 < 2^w) (hw : 2*(m+1) < 2^w) :
    ∃ t cost, Exec w Degree.init s t cost ∧ cost ≤ n+1 + 23*m + 7 ∧
      t.arrs inArr = x ∧ Endpoints t R ∧ Arrays t R ∧ Capacity t k ∧ Degrees t R ∧
      (∀ j : ℕ, j ≠ 223 → t.arrs j = s.arrs j) ∧
      ∀ j : ℕ, j ≠ 130 → t.regs j = s.regs j := by
  obtain ⟨t,cost,ex,tm,degree,keep,regs⟩ := ram_degrees csr input ends wn hw
  refine ⟨t,cost,ex,tm,(keep _ (by decide)).trans input,
    ⟨(regs _ (by decide)).trans ends.1,?_⟩,?_,?_,degree,keep,regs⟩
  · intro d
    have ne : (if d.2 then 37 else 36 : ℕ) ≠ 223 := by split <;> decide
    rw [keep _ ne]
    exact ends.2 d
  · unfold Arrays
    rw [keep 220 (by decide),keep 221 (by decide)]; exact arr
  · unfold Capacity
    rw [keep 36 (by decide),keep 37 (by decide),keep 220 (by decide),keep 221 (by decide)]
    exact cap

end DFlat.Ram.Physical
