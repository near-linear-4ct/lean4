import RamPieceSeek
import RamReserve

/-! The private representation of one induced cell rotation. This module
allocates and fills only the tables of the current piece. -/

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Plane.Rotation Physical

structure PiecePacked {m k l : ℕ} (s : State) (H : Rotation m k l) : Prop where
  order : s.regs 650 = m+1
  edges : s.regs 651 = k
  tail : ∀ a : Plane.Dart k, (s.arrs (if a.2 then 637 else 636))[a.1.val]? = some (H.tail a).val
  around : ∀ a : Plane.Dart k, (s.arrs 638)[idx a]? = some (idx (H.step (Plane.rev a)))
  step : ∀ a : Plane.Dart k, (s.arrs 639)[idx a]? = some (idx (H.step a))

def PieceFrame (s t : State) : Prop :=
  (∀ j, j < 636 ∨ 639 < j → t.arrs j = s.arrs j) ∧
    ∀ j, j < 640 ∨ 679 < j → t.regs j = s.regs j

def pieceParentArrays : List Arr :=
  [36,37,220,221,600,601,603,613,614,620,621,622,623,628,631,632,633,634]

def pieceParentRegs : List Reg := [37,600,610]

def PieceParentFrame (s t : State) : Prop :=
  (∀ j ∈ pieceParentArrays, t.arrs j = s.arrs j) ∧ ∀ j ∈ pieceParentRegs, t.regs j = s.regs j

theorem piece_parent_bound (j : Arr) (h : j ∈ pieceParentArrays) : j < 636 := by
  simp only [pieceParentArrays,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem piece_register_bound (j : Reg) (h : j ∈ pieceParentRegs) : j < 640 := by
  simp only [pieceParentRegs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl <;> decide

theorem PieceFrame.parent {s t : State} (h : PieceFrame s t) : PieceParentFrame s t :=
  ⟨fun j hj => h.1 j (.inl (piece_parent_bound j hj)),fun j hj => h.2 j (.inl (piece_register_bound j hj))⟩

theorem PieceParentFrame.trans {s t u : State} (h : PieceParentFrame s t) (k : PieceParentFrame t u) :
    PieceParentFrame s u :=
  ⟨fun j hj => (k.1 j hj).trans (h.1 j hj),fun j hj => (k.2 j hj).trans (h.2 j hj)⟩

theorem PieceParentFrame.lookup {s t : State} (h : PieceParentFrame s t) (kind : LookupKind) :
    ∀ j ∈ lookupArrays kind, t.arrs j = s.arrs j := by
  intro j hj
  apply h.1
  simp only [lookupArrays,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases kind <;> decide

def storeDart {m k l : ℕ} (H : Rotation m k l) (a : Plane.Dart k) (s : State) : State :=
  let t := s.writeArr (if a.2 then 637 else 636) a.1.val (H.tail a).val
  let u := t.writeArr 639 (idx a) (idx (H.step a))
  u.writeArr 638 (idx (Plane.rev a)) (idx (H.step a))

def buildPiece (body : Cmd) : Cmd :=
  .seq (.assign 658 (.op .mul (.const 2) (.reg 651)))
    (.seq (.alloc 636 (.reg 651)) (.seq (.alloc 637 (.reg 651))
      (.seq (.alloc 638 (.reg 658)) (.seq (.alloc 639 (.reg 658))
        (.seq (.assign 657 (.const 0)) (forUp 657 (.reg 658) body))))))

variable {m k l w C : ℕ} {H : Rotation m k l} {s : State}

structure PieceDartInput (H : Rotation m k l) (a : Plane.Dart k) (key : ℕ) (s : State) : Prop where
  cursor : s.regs 657 = idx a
  limit : s.regs 658 = 2*k
  component : s.regs 640 = key
  order : s.regs 650 = m+1
  count : s.regs 651 = k
  absent : s.regs 653 = k
  left : (s.arrs 636).length = k
  right : (s.arrs 637).length = k
  around : (s.arrs 638).length = 2*k
  next : (s.arrs 639).length = 2*k

private theorem tail_arr (a : Plane.Dart k) (s : State) (j : Arr) (n638 : j ≠ 638) (n639 : j ≠ 639) :
    (storeDart H a s).arrs j = (s.writeArr (if a.2 then 637 else 636) a.1.val (H.tail a).val).arrs j := by
  simp [storeDart,n638,n639]

private theorem tail_invariant {a b : Plane.Dart k} (s : State) (ne : a ≠ b) :
    ((storeDart H a s).arrs (if b.2 then 637 else 636))[b.1.val]? =
      (s.arrs (if b.2 then 637 else 636))[b.1.val]? := by
  rw [tail_arr a s _ (by cases b.2 <;> decide) (by cases b.2 <;> decide)]
  by_cases bit : a.2 = b.2
  · rw [bit,State.writeArr_arrs_self,List.getElem?_set_ne]
    exact fun eq => ne (Prod.ext (Fin.ext eq) bit)
  · rw [State.writeArr_arrs_ne]
    exact fun eq => bit (by cases ha : a.2 <;> cases hb : b.2 <;> simp_all)

theorem ram_build_piece (H : Rotation m k l) (key : ℕ) (body : Cmd)
    (component : s.regs 640 = key) (order : s.regs 650 = m+1) (count : s.regs 651 = k) (absent : s.regs 653 = k)
    (width : m+1+2*k+20 < 2^w)
    (dartExec : ∀ (a : Plane.Dart k) (u : State), PieceFrame s u → PieceDartInput H a key u →
      ∃ t time, Exec w body u t time ∧ time ≤ C ∧ t.arrs = (storeDart H a u).arrs ∧
        t.regs 640 = u.regs 640 ∧ t.regs 650 = u.regs 650 ∧ t.regs 651 = u.regs 651 ∧
        t.regs 653 = u.regs 653 ∧ t.regs 657 = u.regs 657 ∧ t.regs 658 = u.regs 658 ∧
        ∀ r, r < 640 ∨ 679 < r → t.regs r = u.regs r) :
    ∃ t time, Exec w (buildPiece body) s t time ∧ time ≤ (C+30)*(2*k+1) ∧
      PiecePacked t H ∧ PieceFrame s t ∧ t.regs 640 = key := by
  let q := s.setReg 658 (2*k)
  let a := q.setArr 636 (List.replicate k 0)
  let b := a.setArr 637 (List.replicate k 0)
  let c := b.setArr 638 (List.replicate (2*k) 0)
  let d := c.setArr 639 (List.replicate (2*k) 0)
  let init := d.setReg 657 0
  let I (j : ℕ) (u : State) :=
    u.regs 657 = j ∧ u.regs 658 = 2*k ∧ u.regs 640 = key ∧ u.regs 650 = m+1 ∧ u.regs 651 = k ∧ u.regs 653 = k ∧
    (u.arrs 636).length = k ∧ (u.arrs 637).length = k ∧ (u.arrs 638).length = 2*k ∧
    (u.arrs 639).length = 2*k ∧ PieceFrame s u ∧
    ∀ a : Plane.Dart k, idx a < j →
      (u.arrs (if a.2 then 637 else 636))[a.1.val]? = some (H.tail a).val ∧
      (u.arrs 639)[idx a]? = some (idx (H.step a)) ∧
      (u.arrs 638)[idx (Plane.rev a)]? = some (idx (H.step a))
  have start : I 0 init := by
    refine ⟨by simp [init],by simp [init,d,c,b,a,q],?_,?_,?_,?_,?_,?_,?_,?_,⟨?_,?_⟩,?_⟩
    · simpa [init,d,c,b,a,q] using component
    · simpa [init,d,c,b,a,q] using order
    · simpa [init,d,c,b,a,q] using count
    · simpa [init,d,c,b,a,q] using absent
    · simp [init,d,c,b,a,q]
    · simp [init,d,c,b,a,q]
    · simp [init,d,c,b,a,q]
    · simp [init,d,c,b,a,q]
    · intro j outside
      have ne (r : ℕ) (lo : 636 ≤ r) (hi : r ≤ 639) : j ≠ r :=
        outside.elim (fun h => (h.trans_le lo).ne) (fun h => (hi.trans_lt h).ne.symm)
      simp [init,d,c,b,a,q,ne 636 le_rfl (by decide),ne 637 (by decide) (by decide),
        ne 638 (by decide) (by decide),ne 639 (by decide) le_rfl]
    · intro j outside
      have no (r : ℕ) (lo : 640 ≤ r) (hi : r ≤ 679) : j ≠ r :=
        outside.elim (fun h => (h.trans_le lo).ne) (fun h => (hi.trans_lt h).ne.symm)
      simp [init,d,c,b,a,q,no 657 (by decide) (by decide),no 658 (by decide) (by decide)]
    · simp
  have test (j : ℕ) (_ : j ≤ 2*k) (u : State) (h : I j u) :
      u.regs 657 = j ∧ (Expr.reg 658).eval w u = some (2*k) :=
    ⟨h.1,LookupEval.reg h.2.1 (by omega)⟩
  have step : ∀ j < 2*k, ⦃I j⦄[w] body
      ⦃fun t => I (j+1) (t.setReg 657 (j+1)) ∧ t.regs 657 = j⦄ ≤ fun _ => C := by
    rintro j hj u ⟨pos,limit,keyU,ord,cnt,miss,l636,l637,l638,l639,keep,stored⟩
    obtain ⟨a,eq⟩ := Reserve.dart_of_idx hj
    have atA : u.regs 657 = idx a := pos.trans eq.symm
    obtain ⟨t,time,run,tm,put,f640,f650,f651,f653,f657,f658,regs⟩ :=
      dartExec a u keep ⟨atA,limit,keyU,ord,cnt,miss,l636,l637,l638,l639⟩
    refine ⟨t,time,run,tm,⟨by simp,?_,?_,?_,?_,?_,?_,?_,?_,?_,⟨?_,?_⟩,?_⟩,f657.trans pos⟩
    · simpa using f658.trans limit
    · simpa using f640.trans keyU
    · simpa using f650.trans ord
    · simpa using f651.trans cnt
    · simpa using f653.trans miss
    · rw [State.setReg_arrs,put]
      cases a.2 <;> simp [storeDart,l636]
    · rw [State.setReg_arrs,put]
      cases a.2 <;> simp [storeDart,l637]
    · rw [State.setReg_arrs,put]
      cases a.2 <;> simp [storeDart,l638]
    · rw [State.setReg_arrs,put]
      cases a.2 <;> simp [storeDart,l639]
    · intro j h
      rw [State.setReg_arrs,put,← keep.1 j h]
      have no (r : ℕ) (lo : 636 ≤ r) (hi : r ≤ 639) : j ≠ r :=
        h.elim (fun x => (x.trans_le lo).ne) (fun x => (hi.trans_lt x).ne.symm)
      have nTail : j ≠ (if a.2 then 637 else 636) := by
        cases bit : a.2
        · exact no 636 le_rfl (by decide)
        · exact no 637 (by decide) (by decide)
      simp [storeDart,nTail,no 638 (by decide) (by decide),no 639 (by decide) le_rfl]
    · intro j h
      have ne : j ≠ 657 := h.elim (fun x => (x.trans (by decide : 640 < 657)).ne)
        (fun x => ((by decide : 657 < 679).trans x).ne.symm)
      rw [State.setReg_regs_ne _ _ ne,regs j h,keep.2 j h]
    · intro b hb
      rw [State.setReg_arrs,put]
      by_cases old : idx b < idx a
      · have ne : a ≠ b := fun h => (Nat.ne_of_gt old) (congrArg idx h)
        have neRev : idx (Plane.rev a) ≠ idx (Plane.rev b) := fun eq => ne
          (by simpa only [Plane.rev_rev] using congrArg Plane.rev (Add.code_injective eq))
        have oldData := stored b (old.trans_le eq.le)
        refine ⟨(tail_invariant u ne).trans oldData.1,?_ ,?_⟩
        · have neq : idx a ≠ idx b := Nat.ne_of_gt old
          have different : (639 : Arr) ≠ (if a.2 then 637 else 636) := by cases a.2 <;> decide
          simpa [storeDart,neq,different] using oldData.2.1
        · have different : (638 : Arr) ≠ (if a.2 then 637 else 636) := by cases a.2 <;> decide
          simpa [storeDart,neRev,different] using oldData.2.2
      · have same : b = a := Add.code_injective (by omega)
        subst b
        have rb := Add.bound (Plane.rev a)
        have ab := Add.bound a
        refine ⟨?_ ,?_ ,?_⟩
        · cases bit : a.2 <;> simp [storeDart,bit,l636,l637]
        · cases bit : a.2 <;> simp [storeDart,bit,l639,ab]
        · cases bit : a.2 <;> simp [storeDart,bit,l638,rb]
  obtain ⟨t,kTime,loop,time,_,_,keyAt,ord,cnt,_,_,_,_,_,frame,stored⟩ :=
    Triple.forUp_const I (2*k) C (by omega) (by omega) test step _ start
  have readK : (Expr.reg 651).eval w s = some k := LookupEval.reg count (by omega)
  have dbl : Exec w (.assign 658 (.op .mul (.const 2) (.reg 651))) s q 4 :=
    .assign (LookupEval.mul (eval_const (by omega)) readK (by omega))
  have readKQ : (Expr.reg 651).eval w q = some k := by simpa [q,Expr.eval] using readK
  have readKA : (Expr.reg 651).eval w a = some k := readKQ
  have readKB : (Expr.reg 658).eval w b = some (2*k) := LookupEval.reg rfl (by omega)
  have readKC : (Expr.reg 658).eval w c = some (2*k) := readKB
  have boot := exec_setc (s := d) (dst := 657) (show 0 < 2^w by omega)
  have run : Exec w (buildPiece body) s t
      (4+((1+k)+((1+k)+((1+2*k)+((1+2*k)+(2+kTime)))))) :=
    dbl.seq ((Exec.alloc readKQ).seq ((Exec.alloc readKA).seq
      ((Exec.alloc readKB).seq ((Exec.alloc readKC).seq (boot.seq loop)))))
  have timeBound : kTime ≤ 3+(2*k)*(7+C) := time
  have le : 6*k + (2*k)*(7+C) ≤ (2*k)*(C+30) := by
    have eq : 6*k = (2*k)*3 := by omega
    rw [eq, ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨t,_,run,?_,⟨ord,cnt,fun a => (stored a (Add.bound a)).1,?_,?_⟩,frame,keyAt⟩
  · rw [Nat.mul_succ,Nat.mul_comm (C+30) (2*k)]
    omega
  · intro a
    simpa only [Plane.rev_rev] using (stored (Plane.rev a) (Add.bound _)).2.2
  · intro a
    exact (stored a (Add.bound a)).2.1

end DFlat.Ram.Peel
