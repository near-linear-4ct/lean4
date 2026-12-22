import RamWriteArray

/-! Gather compact boundary labels and mark the deleted outer apex. -/

namespace DFlat.Ram.Board
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Physical

def apexActive : Cmd :=
  writeArray 30 400 (.op .sub (.const 1) (.op .eq (.reg 94) (.reg 713)))

theorem ram_apex_active {N w : Nat} {s : State} (apex : Fin N)
    (order : s.regs 30 = N) (atApex : s.regs 713 = apex.val) (fit : N+10 < 2^w) :
    ∃ t time, Exec w apexActive s t time ∧ time ≤ 30*(N+1) ∧ (t.arrs 400).length = N ∧
      (∀ x : Fin N, (t.arrs 400)[x.val]? = some (decide (x ≠ apex)).toNat) ∧
      (∀ a, a ≠ 400 → t.arrs a = s.arrs a) ∧ ∀ r, r ≠ 94 → t.regs r = s.regs r := by
  exact ram_write_array (w := w) (dst := 400) (value := .op .sub (.const 1) (.op .eq (.reg 94) (.reg 713)))
    (fun x : Fin N => (decide (x ≠ apex)).toNat) (by decide : (30 : Reg) ≠ 94) order
    (by omega) (by omega) (by decide) (by
      intro x u cur _ regs
      have idx : (Expr.reg 94).eval w u = some x.val :=
        by simp [cur,show x.val < 2^w from x.isLt.trans (by omega)]
      have pole : (Expr.reg 713).eval w u = some apex.val :=
        by simp [regs 713 (by decide),atApex,show apex.val < 2^w from apex.isLt.trans (by omega)]
      have same := (eval_op (bop := .eq) idx pole).trans (binop_eq (by omega : 1 < 2^w))
      have complement := eval_op (bop := .sub) (eval_const (by omega : 1 < 2^w)) same
      by_cases eq : x = apex
      · subst x
        exact (by simpa using complement :
          (Expr.op .sub (.const 1) (.op .eq (.reg 94) (.reg 713))).eval w u = BinOp.eval w .sub 1 1).trans
          (by simp [BinOp.eval,BinOp.raw,show 0 < 2^w by omega])
      · have ne : x.val ≠ apex.val := fun h => eq (Fin.ext h)
        exact (by simpa [ne] using complement :
          (Expr.op .sub (.const 1) (.op .eq (.reg 94) (.reg 713))).eval w u = BinOp.eval w .sub 1 0).trans
          (by simp [eq,BinOp.eval,BinOp.raw,show 1 < 2^w by omega]))

def boundaryGather (filled names : Arr) (count : Reg) : Cmd :=
  .seq (writeArray count 727 (.read 708 (.read filled (.reg 94))))
    (writeArray count 728 (.read names (.reg 94)))

theorem ram_boundary_gather {N M P k w : Nat} {s : State} {filled names : Arr} {count : Reg}
    (localId : Fin k → Fin N) (globalId : Fin k → Fin P) (key : Fin N → Fin M)
    (few : k ≤ 5) (length : s.regs count = k) (reg : count ≠ 94)
    (apart : filled ≠ 727 ∧ names ≠ 727 ∧ names ≠ 728)
    (localWords : ∀ i, (s.arrs filled)[i.val]? = some (localId i).val)
    (globalWords : ∀ i, (s.arrs names)[i.val]? = some (globalId i).val)
    (keys : ∀ i, (s.arrs 708)[i.val]? = some (key i).val)
    (fit : N+M+P+20 < 2^w) :
    ∃ t time, Exec w (boundaryGather filled names count) s t time ∧ time ≤ 360 ∧
      (t.arrs 727).length = k ∧ (t.arrs 728).length = k ∧
      (∀ i : Fin k, (t.arrs 727)[i.val]? = some (key (localId i)).val ∧
        (t.arrs 728)[i.val]? = some (globalId i).val) ∧
      (∀ a, a ≠ 727 → a ≠ 728 → t.arrs a = s.arrs a) ∧
      ∀ r, r ≠ 94 → t.regs r = s.regs r := by
  obtain ⟨u,ku,go,fee,len,atKey,frameA,regsA⟩ := ram_write_array (w := w) (dst := 727)
    (value := .read 708 (.read filled (.reg 94))) (fun i => (key (localId i)).val)
    reg length (by omega) (by omega) (by change (5 : Nat) ≤ 14; decide) (by
      intro i state idx mem _
      have cursor : (Expr.reg 94).eval w state = some i.val :=
        by simp [idx,show i.val < 2^w from i.isLt.trans (by omega)]
      have readVertex := eval_read (a := filled) cursor
        (by rw [mem filled apart.1]; exact localWords i) ((localId i).isLt.trans (by omega))
      exact eval_read readVertex (by rw [mem 708 (by decide)]; exact keys _)
        ((key (localId i)).isLt.trans (by omega)))
  obtain ⟨t,kt,copy,cost,full,atName,frameT,regsT⟩ := ram_write_array (w := w) (dst := 728)
    (value := .read names (.reg 94)) (fun i => (globalId i).val)
    reg ((regsA count reg).trans length) (by omega) (by omega) (by change (4 : Nat) ≤ 14; decide) (by
      intro i state idx mem _
      have cursor : (Expr.reg 94).eval w state = some i.val :=
        by simp [idx,show i.val < 2^w from i.isLt.trans (by omega)]
      exact eval_read cursor (by rw [mem names apart.2.2,frameA names apart.2.1]; exact globalWords i)
        ((globalId i).isLt.trans (by omega)))
  exact ⟨t,ku+kt,go.seq copy,by omega,(congrArg List.length (frameT 727 (by decide))).trans len,
    full,fun i => ⟨by rw [frameT 727 (by decide)]; exact atKey i,atName i⟩,
    fun a p q => (frameT a q).trans (frameA a p),fun r h => (regsT r h).trans (regsA r h)⟩

def paddedPosition {k : Nat} (nonempty : 0 < k) (i : Fin 5) : Fin k :=
  ⟨i.val % k,Nat.mod_lt _ nonempty⟩

private def paddedAddress (count : Reg) : Expr := .op .mod (.reg 94) (.reg count)

def boundaryGather5 (filled names : Arr) (count : Reg) : Cmd :=
  .seq (.assign 799 (.const 5))
    (.seq (writeArray 799 727 (.read 708 (.read filled (paddedAddress count))))
      (writeArray 799 728 (.read names (paddedAddress count))))

theorem ram_boundary_gather5 {N M P k w : Nat} {s : State} {filled names : Arr} {count : Reg}
    (localId : Fin k → Fin N) (globalId : Fin k → Fin P) (key : Fin N → Fin M)
    (nonempty : 0 < k) (few : k ≤ 5) (length : s.regs count = k) (reg : count ≠ 94 ∧ count ≠ 799)
    (apart : filled ≠ 727 ∧ names ≠ 727 ∧ names ≠ 728)
    (localWords : ∀ i, (s.arrs filled)[i.val]? = some (localId i).val)
    (globalWords : ∀ i, (s.arrs names)[i.val]? = some (globalId i).val)
    (keys : ∀ i, (s.arrs 708)[i.val]? = some (key i).val)
    (fit : N+M+P+20 < 2^w) :
    ∃ t time, Exec w (boundaryGather5 filled names count) s t time ∧ time ≤ 362 ∧
      (t.arrs 727).length = 5 ∧ (t.arrs 728).length = 5 ∧
      (∀ i : Fin 5, (t.arrs 727)[i.val]? = some (key (localId (paddedPosition nonempty i))).val ∧
        (t.arrs 728)[i.val]? = some (globalId (paddedPosition nonempty i)).val) ∧
      (∀ a, a ≠ 727 → a ≠ 728 → t.arrs a = s.arrs a) ∧
      ∀ r, r ≠ 94 → r ≠ 799 → t.regs r = s.regs r := by
  let a := s.setReg 799 5
  have prep : Exec w (.assign 799 (.const 5)) s a 2 := exec_setc (by omega)
  have address {u : State} (i : Fin 5) (idx : u.regs 94 = i.val) (cnt : u.regs count = k) :
      (paddedAddress count).eval w u = some (paddedPosition nonempty i).val := by
    have hi : (Expr.reg 94).eval w u = some i.val :=
      by simp [idx,show i.val < 2^w from i.isLt.trans (by omega)]
    have hn : (Expr.reg count).eval w u = some k := by simp [cnt,show k < 2^w by omega]
    unfold paddedAddress
    rw [eval_op hi hn]
    simp [paddedPosition,BinOp.eval,BinOp.raw,Nat.ne_of_gt nonempty,
      show i.val % k < 2^w from (Nat.mod_lt _ nonempty).trans (by omega)]
  have lenA : a.regs count = k := (State.setReg_regs_ne _ _ reg.2).trans length
  obtain ⟨u,ku,go,fee,len,atKey,frameA,regsA⟩ := ram_write_array (w := w) (s := a) (dst := 727)
    (value := .read 708 (.read filled (paddedAddress count)))
    (fun i : Fin 5 => (key (localId (paddedPosition nonempty i))).val)
    (by decide : (799 : Reg) ≠ 94) rfl (by omega) (by omega) (by change (7 : Nat) ≤ 14; decide)
    (by
      intro i state idx mem same
      have readIndex := address i idx ((same count reg.1).trans lenA)
      have readVertex := eval_read (a := filled) readIndex
        (by rw [mem filled apart.1]; exact localWords _) ((localId (paddedPosition nonempty i)).isLt.trans (by omega))
      exact eval_read readVertex (by rw [mem 708 (by decide)]; exact keys _)
        ((key (localId (paddedPosition nonempty i))).isLt.trans (by omega)))
  obtain ⟨t,kt,copy,cost,full,atName,frameT,regsT⟩ := ram_write_array (w := w) (dst := 728)
    (value := .read names (paddedAddress count))
    (fun i : Fin 5 => (globalId (paddedPosition nonempty i)).val)
    (by decide : (799 : Reg) ≠ 94) ((regsA 799 (by decide)).trans rfl)
    (by omega) (by omega) (by change (6 : Nat) ≤ 14; decide) (by
      intro i state idx mem same
      have readIndex := address i idx ((same count reg.1).trans ((regsA count reg.1).trans lenA))
      exact eval_read readIndex (by rw [mem names apart.2.2,frameA names apart.2.1]; exact globalWords _)
        ((globalId (paddedPosition nonempty i)).isLt.trans (by omega)))
  exact ⟨t,2+(ku+kt),prep.seq (go.seq copy),by omega,(congrArg List.length (frameT 727 (by decide))).trans len,
    full,fun i => ⟨by rw [frameT 727 (by decide)]; exact atKey i,atName i⟩,
    fun a p q => (frameT a q).trans (frameA a p),
    fun r h ne => (regsT r h).trans ((regsA r h).trans (State.setReg_regs_ne _ _ ne))⟩

end DFlat.Ram.Board
