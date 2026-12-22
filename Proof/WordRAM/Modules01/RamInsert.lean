import RamBridge
import DFlat.Plane.Insert

/-! A prescribed diagonal in 103 word RAM steps. The caller reserves
capacity once. Both face successors and vertex rotations are updated,
so their words remain mutually consistent. No face-id array is used. -/

namespace DFlat.Ram.Physical
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam
open Plane Plane.Rotation Plane.Rotation.Insert

/-- The available edge capacity, independent of the number in use. -/
def Capacity (s : State) (k : ℕ) : Prop :=
  k ≤ (s.arrs 36).length ∧ k ≤ (s.arrs 37).length ∧
  2*k ≤ (s.arrs 220).length ∧ 2*k ≤ (s.arrs 221).length

namespace Add
variable {n m f w : ℕ} {R : Rotation n m f} {s t : State} {a : Plane.Dart m}

def opposite (r : Reg) :=
  Expr.op .sub (.op .add (.op .mul (.const 2) (.op .div (.reg r) (.const 2))) (.const 1))
    (.op .mod (.reg r) (.const 2))

def link (x y : Reg) : Cmd :=
  .seq (.write 221 (.reg x) (.reg y)) (.write 220 (opposite x) (.reg y))

def endpoint (dst : Arr) (r : Reg) : Cmd :=
  let i := Expr.op .div (.reg r) (.const 2)
  .ite (.op .mod (.reg r) (.const 2))
    (.write dst (.reg 37) (.read 36 i))
    (.write dst (.reg 37) (.read 37 i))

/-- Register 100 contains a, and registers 101 to 105 receive b, c,
d, Q, P respectively. The first three are successive face steps. -/
def prepare : Cmd :=
  .seq (.assign 101 (.read 221 (.reg 100)))
    (.seq (.assign 102 (.read 221 (.reg 101)))
    (.seq (.assign 103 (.read 221 (.reg 102)))
    (.seq (.assign 104 (.op .mul (.const 2) (.reg 37)))
          (.assign 105 (.op .add (.reg 104) (.const 1))))))

def connect : Cmd :=
  .seq (link 100 105) (.seq (link 105 103) (.seq (link 102 104) (link 104 101)))

def insert : Cmd := .seq prepare
  (.seq (endpoint 37 100) (.seq (endpoint 36 102)
    (.seq connect (.assign 37 (.op .add (.reg 37) (.const 1))))))

theorem bound (x : Plane.Dart m) : idx x < 2*m := by
  unfold idx
  have := Bool.toNat_le x.2
  omega

theorem code_injective {x y : Plane.Dart m} (h : idx x = idx y) : x = y := by
  obtain ⟨i,_|_⟩ := x
  all_goals obtain ⟨j,_|_⟩ := y <;> simp [idx] at h ⊢ <;> omega

theorem rev_code {x y : Plane.Dart m} (h : x ≠ y) : idx (rev x) ≠ idx (rev y) := by
  intro p
  have := congrArg rev (code_injective p)
  simp only [rev_rev] at this
  exact h this

theorem idx_old (x : Plane.Dart m) : idx (old x) = idx x := rfl

theorem half (x : Plane.Dart m) : idx x / 2 = x.1.val := by
  unfold idx;have := Bool.toNat_le x.2;omega

theorem tailBit (x : Plane.Dart m) : idx x % 2 = x.2.toNat := by
  unfold idx;have := Bool.toNat_le x.2;omega

private theorem regValue {j i : ℕ} (p : s.regs j = i) (h : i < 2^w) :
    (Expr.reg j).eval w s = some i := by simp [p,h]

private theorem eval_opposite {a : Plane.Dart m} {r : Reg}
    (word : 2*m < 2^w) (ha : s.regs r = idx a) :
    (opposite r).eval w s = some (idx (rev a)) := by
  have size := bound a
  have l := regValue ha (Nat.lt_trans size word)
  have c := eval_const (s := s) (show 2 < 2^w by omega)
  have div : (Expr.op .div (.reg r) (.const 2)).eval w s = some a.1.val := by
    rw [eval_op l c]
    simp [BinOp.eval,BinOp.raw,half,show a.1.val < 2^w by omega]
  have mod : (Expr.op .mod (.reg r) (.const 2)).eval w s = some a.2.toNat := by
    rw [eval_op l c]
    simp [BinOp.eval,BinOp.raw,tailBit,Nat.lt_of_le_of_lt (Bool.toNat_le _) (by omega : 1 < 2^w)]
  have dbl := (eval_op (bop := .mul) c div).trans
      (show BinOp.eval w .mul 2 a.1.val = some (2*a.1.val) from checkWord_of_lt (by omega))
  have one := (eval_op (bop := .add) dbl (eval_const (show 1 < 2^w by omega))).trans
      (binop_add (by omega))
  have eq : 2*a.1.val+1-a.2.toNat = idx (rev a) := by
    obtain ⟨i,_|_⟩ := a <;> simp [idx,rev]
  unfold opposite
  rw [eval_op one mod]
  simp only [BinOp.eval,BinOp.raw,eq]
  exact checkWord_of_lt (Nat.lt_trans (bound _) word)

def setNext (s : State) (x y : Plane.Dart m) :=
  (s.writeArr 221 (idx x) (idx y)).writeArr 220 (idx (rev x)) (idx y)

def Next (s : State) (x y : Plane.Dart m) :=
  (s.arrs 221)[idx x]? = some (idx y) ∧ (s.arrs 220)[idx (rev x)]? = some (idx y)

theorem setNext_size (x y : Plane.Dart m) (j) :
    ((setNext s x y).arrs j).length = (s.arrs j).length := by
  simp [setNext,State.writeArr,State.setArr,Function.update_apply]
  split_ifs <;> simp_all [List.length_set]

theorem capacity (h : Capacity s m) (x y : Plane.Dart m) : Capacity (setNext s x y) m := by
  simpa only [Capacity,setNext_size] using h

theorem link_spec {x y : Plane.Dart m} {r q : Reg} (word : 2*m < 2^w) (cap : Capacity s m)
    (hx : s.regs r = idx x) (hy : s.regs q = idx y) :
    Exec w (link r q) s (setNext s x y) 16 := by
  have v := regValue hy (Nat.lt_trans (bound _) word)
  have first := Exec.write (a := 221) (regValue hx (Nat.lt_trans (bound _) word))
    v (Nat.lt_of_lt_of_le (bound _) cap.2.2.2)
  let t := s.writeArr 221 (idx x) (idx y)
  have second := Exec.write (a := 220) (eval_opposite (s := t) word hx)
    (show (Expr.reg q).eval w t = some (idx y) from v)
    (by rw [State.writeArr_arrs_ne _ _ _ (by decide)]; exact Nat.lt_of_lt_of_le (bound _) cap.2.2.1)
  exact first.seq second

theorem updated (cap : Capacity s m) (x y : Plane.Dart m) : Next (setNext s x y) x y := by
  simp only [Next,setNext,State.writeArr_arrs_ne _ _ _ (show 221 ≠ 220 by decide),
    State.writeArr_arrs_self,State.writeArr_arrs_ne _ _ _ (show 220 ≠ 221 by decide)]
  exact ⟨List.getElem?_set_self (Nat.lt_of_lt_of_le (bound _) cap.2.2.2),
         List.getElem?_set_self (Nat.lt_of_lt_of_le (bound _) cap.2.2.1)⟩

theorem maintained {x y i j : Plane.Dart m} (ne : i ≠ x) (old : Next s x y) :
    Next (setNext s i j) x y := by
  simp only [Next,setNext,State.writeArr_arrs_ne _ _ _ (show 221 ≠ 220 by decide),
    State.writeArr_arrs_self,State.writeArr_arrs_ne _ _ _ (show 220 ≠ 221 by decide),
    List.getElem?_set_ne (rev_code ne),List.getElem?_set_ne (show idx i ≠ idx x from
      fun h => ne (code_injective h))]
  exact old

theorem endpoint_spec {r dst : ℕ}
    (word : 2*(m+1) < 2^w) (vn : n+1 < 2^w)
    (ends : Endpoints s R) (addr : s.regs r = idx a) (room : m < (s.arrs dst).length) :
    Exec w (endpoint dst r) s (s.writeArr dst m (R.head a).val) 9 := by
  have i := regValue addr (show idx a < 2^w by have := bound a;omega)
  have c := eval_const (s := s) (show 2 < 2^w by omega)
  have div : (Expr.op .div (.reg r) (.const 2)).eval w s = some a.1.val := by
    rw [eval_op i c]
    simp [BinOp.eval,BinOp.raw,half,show a.1.val < 2^w by omega]
  have mod : (Expr.op .mod (.reg r) (.const 2)).eval w s = some a.2.toNat := by
    rw [eval_op i c]
    simp [BinOp.eval,BinOp.raw,tailBit,Nat.lt_of_le_of_lt (Bool.toNat_le _) (by omega : 1 < 2^w)]
  have count := regValue ends.1 (show m < 2^w by omega)
  have get := ends.2 (rev a)
  change (s.arrs (if !a.2 then 37 else 36))[a.1.val]? = some (R.head a).val at get
  have val := eval_read div get (show (R.head a).val < 2^w by omega)
  cases flag : a.2 with
  | false =>
    rw [flag] at mod val
    exact Exec.ite_false mod (Exec.write count val room)
  | true =>
    rw [flag] at mod val
    exact Exec.ite_true mod (by decide) (Exec.write count val room)

theorem prepare_spec (word : 2*(m+1) < 2^w) (ends : Endpoints s R)
    (table : Arrays s R) (atA : s.regs 100 = idx a) :
    ∃ t, Exec w prepare s t 17 ∧ t.arrs = s.arrs ∧ t.regs 37 = m ∧
      t.regs 100 = idx (old a) ∧ t.regs 101 = idx (old (R.step a)) ∧
      t.regs 102 = idx (old (c R a)) ∧ t.regs 103 = idx (old (d R a)) ∧
      t.regs 104 = idx (Q m) ∧ t.regs 105 = idx (P m) := by
  have val (x : Plane.Dart m) : idx x < 2^w := by have := bound x;omega
  have load (t : State) (r : Reg) (x : Plane.Dart m) (same : t.arrs = s.arrs)
      (reg : t.regs r = idx x) : (Expr.read 221 (.reg r)).eval w t = some (idx (R.step x)) :=
    eval_read (regValue reg (val _)) (by rw [same];exact (table x).2) (val _)
  let u := s.setReg 101 (idx (R.step a))
  let v := u.setReg 102 (idx (c R a))
  let z := v.setReg 103 (idx (d R a))
  let r := z.setReg 104 (2*m)
  have first := Exec.assign (r := 101) (load s _ _ rfl atA)
  have second := Exec.assign (r := 102) (load u 101 (R.step a) rfl rfl)
  have third := Exec.assign (r := 103) (load v 102 (c R a) rfl rfl)
  have dbl : (Expr.op .mul (.const 2) (.reg 37)).eval w z = some (2*m) := by
    rw [eval_op (eval_const (show 2 < 2^w by omega))
      (regValue (show z.regs 37 = m from ends.1) (by omega))]
    exact checkWord_of_lt (by omega)
  have plus := (eval_op (bop := .add)
    (regValue (show r.regs 104 = 2*m from rfl) (by omega))
    (eval_const (show 1 < 2^w by omega))).trans (binop_add (by omega))
  exact ⟨_,first.seq (second.seq (third.seq ((Exec.assign (r := 104) dbl).seq
    (Exec.assign (r := 105) plus)))),rfl,ends.1,atA,rfl,rfl,rfl,rfl,rfl⟩

theorem extend_ends (ends : Endpoints s R) (v : ℕ) :
    Endpoints (s.writeArr 37 m v) R := by
  refine ⟨ends.1,?_⟩
  intro x
  have h := ends.2 x
  cases bit : x.2
  · rw [bit] at h;exact h
  · rw [bit] at h
    change ((s.arrs 37).set m v)[x.1.val]? = _
    rw [List.getElem?_set_ne (Nat.ne_of_gt x.1.isLt)]
    exact h

def newEnds (R : Rotation n m f) (a : Plane.Dart m) (s : State) :=
  (s.writeArr 37 m (R.head a).val).writeArr 36 m (R.head (c R a)).val

theorem end_values (ends : Endpoints s R) (cap : Capacity s (m+1))
    (diag : R.Diagonal a) (x : Plane.Dart (m+1)) :
    ((newEnds R a s).arrs (if x.2 then 37 else 36))[x.1.val]? =
      some ((inserted diag).tail x).val := by
  obtain ⟨orig,p,q,_⟩ := inserted_updates diag
  rcases kinds x with ⟨u,rfl⟩|rfl|rfl
  · rw [orig]
    have pre := (extend_ends ends (R.head a).val).2 u
    have ne := Nat.ne_of_gt u.1.isLt
    obtain ⟨i,_|_⟩ := u
    · change (((s.writeArr 37 m (R.head a).val).arrs 36).set m (R.head (c R a)).val)[i.val]? = _
      rw [List.getElem?_set_ne ne]
      exact pre
    · exact pre
  · rw [p]
    exact List.getElem?_set_self cap.2.1
  · rw [q]
    exact List.getElem?_set_self cap.1

def linkAll (R : Rotation n m f) (a : Plane.Dart m) (s : State) : State :=
  setNext (setNext (setNext (setNext s (old a) (P m)) (P m) (old (d R a)))
    (old (c R a)) (Q m)) (Q m) (old (R.step a))

theorem linked (cap : Capacity s (m+1)) (diag : R.Diagonal a) (arr : Arrays s R) :
    Arrays (linkAll R a s) (inserted diag) := by
  have p : P m ≠ Q m := by simp [P,Q]
  have ac : a ≠ c R a := fun h => diag.ne (congrArg R.head h)
  have seq (x : Plane.Dart (m+1)) :
      Next (linkAll R a s) x ((inserted diag).step x) := by
    obtain ⟨_,_,_,atA,atP,atC,atQ,other,_⟩ := inserted_updates diag
    have cap₁ := capacity cap (old a) (P m)
    have cap₂ := capacity cap₁ (P m) (old (d R a))
    have cap₃ := capacity cap₂ (old (c R a)) (Q m)
    rcases kinds x with ⟨v,rfl⟩|rfl|rfl
    · by_cases eq : v = a
      · subst v
        rw [atA]
        exact maintained (notQ _).symm (maintained (fun h => ac (old_inj.mp h.symm))
          (maintained (notP _).symm (updated cap _ _)))
      by_cases pc : v = c R a
      · subst v
        rw [atC]
        exact maintained (notQ _).symm (updated cap₂ _ _)
      rw [other v eq pc]
      have keep : Next s (old v) (old (R.step v)) := by
        have b := (arr (rev v)).1
        rw [rev_rev] at b
        exact ⟨(arr v).2,b⟩
      exact maintained (notQ _).symm (maintained (fun e => pc (old_inj.mp e.symm))
        (maintained (notP _).symm (maintained (fun e => eq (old_inj.mp e.symm)) keep)))
    · rw [atP]
      exact maintained p.symm (maintained (notP _) (updated cap₁ _ _))
    · rw [atQ]
      exact updated cap₃ _ _
  intro d
  have rot := (seq (rev d)).2
  rw [rev_rev] at rot
  exact ⟨rot,(seq d).1⟩

theorem execute (word : 2*(m+1) < 2^w) (vn : n+1 < 2^w) (cap : Capacity s (m+1))
    (ends : Endpoints s R) (arr : Arrays s R) (diag : R.Diagonal a)
    (start : s.regs 100 = idx a) :
    ∃ u, Exec w insert s u 103 ∧ Endpoints u (inserted diag) ∧ Arrays u (inserted diag) ∧
      (∀ j, (u.arrs j).length = (s.arrs j).length) := by
  obtain ⟨z,init,same,count,x,b,y,after,q,p⟩ := prepare_spec word ends arr start
  have input : Endpoints z R := ⟨count,by rw [same];exact ends.2⟩
  have limits : Capacity z (m+1) := by simpa [Capacity,same] using cap
  have e₁ := endpoint_spec (dst := 37) word vn input
    (show z.regs 100 = idx a from x) limits.2.1
  let t := z.writeArr 37 m (R.head a).val
  have e₂ := endpoint_spec (dst := 36) word vn (extend_ends input (R.head a).val)
    (show t.regs 102 = idx (c R a) from y) (show m < (t.arrs 36).length from limits.1)
  let u := newEnds R a z
  have cap₀ : Capacity u (m+1) := by
    simpa [u,newEnds,Capacity] using limits
  let u₁ := setNext u (old a) (P m)
  let u₂ := setNext u₁ (P m) (old (d R a))
  let u₃ := setNext u₂ (old (c R a)) (Q m)
  have cap₁ : Capacity u₁ (m+1) := capacity cap₀ _ _
  have cap₂ : Capacity u₂ (m+1) := capacity cap₁ _ _
  have cap₃ : Capacity u₃ (m+1) := capacity cap₂ _ _
  have links : Exec w connect u (linkAll R a u) 64 :=
    (link_spec word cap₀ x p).seq ((link_spec word cap₁ p after).seq
      ((link_spec word cap₂ y q).seq (link_spec word cap₃ q b)))
  let v := linkAll R a u
  have inc := Exec.assign (r := 37) ((eval_op
    (regValue (show v.regs 37 = m from count) (show m < 2^w by omega))
    (eval_const (show 1 < 2^w by omega))).trans (binop_add (by omega)))
  refine ⟨_,init.seq (e₁.seq (e₂.seq (links.seq inc))),⟨rfl,?_⟩,?_,?_⟩
  · intro d
    have values := end_values input limits diag d
    have keep : (v.arrs (if d.2 then 37 else 36)) = u.arrs (if d.2 then 37 else 36) := by
      split <;> rfl
    rw [State.setReg_arrs,keep]
    exact values
  · apply linked cap₀ diag
    intro i
    change (z.arrs 220)[idx i]? = _ ∧ (z.arrs 221)[idx i]? = _
    rw [same]
    exact arr i
  · intro j
    rw [State.setReg_arrs]
    unfold v linkAll
    rw [setNext_size,setNext_size,setNext_size,setNext_size]
    simp [u,newEnds,State.writeArr,State.setArr,Function.update_apply,same]
    split_ifs <;> simp_all only [List.length_set]

end Add

variable {n m f : ℕ} {R : Rotation n m f} {a : Plane.Dart m}

/-- In-place insertion of one specified diagonal. The caller stores
the dart in register 100. Array capacity and all unrelated storage are
preserved. The old input CSR, if any, still describes the original graph. -/
theorem ram_insert (diag : R.Diagonal a) {w : ℕ} (word : 2*(m+1) < 2^w) (vn : n+1 < 2^w)
    {s : State} (cap : Capacity s (m+1)) (ends : Endpoints s R) (arr : Arrays s R)
    (start : s.regs 100 = idx a) :
    ∃ t, Exec w Add.insert s t 103 ∧ Endpoints t (inserted diag) ∧ Arrays t (inserted diag) ∧
      (∀ j, (t.arrs j).length = (s.arrs j).length) ∧
      (∀ j : ℕ, j ≠ 36 → j ≠ 37 → j ≠ 220 → j ≠ 221 → t.arrs j = s.arrs j) ∧
      (∀ j : ℕ, j ≠ 37 → (j ≤ 100 ∨ 105 < j) → t.regs j = s.regs j) := by
  obtain ⟨t,run,post,table,size⟩ := Add.execute word vn cap ends arr diag start
  refine ⟨_,run,post,table,size,?_,?_⟩
  · intro j h1 h2 h3 h4
    apply run.arrs_eq_of_not_mem_writtenArrs
    have subset : Add.insert.writtenArrs ⊆ {36,37,220,221} := by decide
    intro m
    have p := subset m
    simp only [Finset.mem_insert,Finset.mem_singleton] at p
    rcases p with rfl|rfl|rfl|rfl <;> contradiction
  · intro j h1 h2
    apply run.regs_eq_of_not_mem_writtenRegs
    have subset : Add.insert.writtenRegs ⊆ {37,101,102,103,104,105} := by decide
    intro m
    have p := subset m
    simp only [Finset.mem_insert,Finset.mem_singleton] at p
    rcases p with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

end DFlat.Ram.Physical
