import RamVoteAll

/-! Test whether one request belongs to the elected partition and agrees
with every picked bit in its bounded scope. -/

namespace DFlat.Ram.Vote
open Simultaneous GraphMinor.Compute GraphMinor.Compute.PlanarityRam DFlat.Ram.Probe

theorem accepted_iff {M N : Nat} (q : Fin M → Request) (i : Fin M) :
    i ∈ accepted q N ↔ (q i).partition = elected q ∧ accepts (q i) (picked q N) = true := by
  simp [accepted, groupAt, group, and_comm]

private structure AcceptView where
  s : State
  w : Nat
  N : Nat
  request : Request
  part : Fin 3
  bits : Picks
  wide : 38 < 2^w
  fits : N < 2^w
  room : 38 * s.regs 481 + 38 < 2^w
  short : request.scope.length ≤ 18
  labels : ∀ x ∈ request.scope, x < N
  fields : Fields s (38 * s.regs 481) request
  electedMode : s.regs 469 = part.val
  pickedBits : ∀ j < N, (s.arrs 451)[j]? = some (bits j).toNat

private def acceptModel : Model AcceptView := ⟨AcceptView.s,AcceptView.w,fun v => by have := v.wide; omega⟩

private theorem baseWord (P : AcceptView → Prop) : Word acceptModel P (fun v => 38 * v.s.regs 481) := by
  refine .leaf (.op .mul (.const 38) (.reg 481)) (fun v _ => ?_)
  have r := v.room
  exact (eval_op (eval_const v.wide) (eval_reg (show v.s.regs 481 < 2^v.w by omega))).trans
    (checkWord_of_lt (by omega))

private theorem matchingMode : Known acceptModel (fun _ => True)
    (fun v => v.request.partition == v.part) := by
  have read : Word acceptModel (fun _ => True) (fun v => v.request.partition.val) :=
    Word.read (baseWord _) 450 (fun v _ => v.fields.1) (fun v _ => by
      change v.request.partition.val < 2^v.w
      have := v.request.partition.isLt
      have := v.wide
      omega)
  have electedWord : Word acceptModel (fun _ => True) (fun v => v.part.val) := by
    refine .leaf (.reg 469) (fun v _ => ?_)
    change (Expr.reg 469).eval v.w v.s = some v.part.val
    rw [← v.electedMode]
    exact eval_reg (by rw [v.electedMode]; have := v.part.isLt; have := v.wide; omega)
  apply (read.eq electedWord).congr
  intro v _
  apply Bool.eq_iff_iff.mpr
  simp [Fin.ext_iff]

private theorem scopeLength : Fixed acceptModel (fun _ => True) (fun v => v.request.scope.length) := by
  have offset := (baseWord (fun _ => True)).addConst 1
    (fun v _ => by change 38*v.s.regs 481+1 < 2^v.w; have := v.room; omega)
  apply Word.finite (k := 18)
  · apply Word.read offset 450 (fun v _ => v.fields.2.1)
    intro v _
    change v.request.scope.length < 2^v.w
    have := v.short
    have := v.wide
    omega
  · exact fun v _ => v.short
  · exact fun v _ => by change 18 < 2^v.w; have := v.wide; omega

private def scopeLabel (j : Nat) (v : AcceptView) : Nat := v.request.scope[j]?.getD 0

private theorem matchesBit {P : AcceptView → Prop} (j : Nat)
    (live : ∀ v, P v → j < v.request.scope.length) : Known acceptModel P
    (fun v => v.bits (scopeLabel j v) == v.request.want (scopeLabel j v)) := by
  have room (v) (hv : P v) : 38*v.s.regs 481+(3+2*j) < 2^(acceptModel.w v) := by
    have := v.room
    have := v.short
    have := live v hv
    change 38*v.s.regs 481+(3+2*j) < 2^v.w
    omega
  have labelBound (v) (hv : P v) : scopeLabel j v < v.N := by
    rw [scopeLabel,List.getElem?_eq_getElem (live v hv)]
    exact v.labels _ (List.getElem_mem _)
  have labelRead : Word acceptModel P (scopeLabel j) := by
    apply Word.read ((baseWord P).addConst (2+2*j) (fun v hv => by have := room v hv; omega)) 450
    · intro v hv
      rw [scopeLabel,List.getElem?_eq_getElem (live v hv)]
      exact (v.fields.2.2 j (live v hv)).1
    · exact fun v hv => (labelBound v hv).trans v.fits
  have wantRead : Word acceptModel P (fun v => (v.request.want (scopeLabel j v)).toNat) := by
    apply Word.read ((baseWord P).addConst (3+2*j) room) 450
    · intro v hv
      rw [scopeLabel,List.getElem?_eq_getElem (live v hv)]
      exact (v.fields.2.2 j (live v hv)).2
    · exact fun v _ => (Bool.toNat_le _).trans_lt (acceptModel.wide v)
  have bitRead : Word acceptModel P (fun v => (v.bits (scopeLabel j v)).toNat) :=
    Word.read labelRead 451 (fun v hv => v.pickedBits _ (labelBound v hv))
      (fun v _ => (Bool.toNat_le _).trans_lt (acceptModel.wide v))
  apply (bitRead.eq wantRead).congr
  intro v _
  cases v.bits (scopeLabel j v) <;> cases v.request.want (scopeLabel j v) <;> rfl

private theorem matchesScope : Known acceptModel (fun _ => True)
    (fun v => accepts v.request v.bits) := by
  apply Plan.bind scopeLength
  intro k
  have testBit (j : Nat) (mem : j ∈ List.range k) :=
    matchesBit (P := fun v => True ∧ v.request.scope.length = k) j
      (fun _ h => by rw [h.2]; exact List.mem_range.mp mem)
  refine (Known.all (List.range k) testBit).congr ?_
  intro v h
  have labels : (List.range k).map (fun j => scopeLabel j v) = v.request.scope := by
    apply List.ext_getElem (by simp [h.2])
    intro j left right
    rw [List.getElem_map,List.getElem_range,scopeLabel,List.getElem?_eq_getElem right]
    rfl
  unfold accepts
  rw [← labels,List.all_map]
  rfl

theorem ram_accepted :
    ∃ cmd : Cmd, ∃ C : Nat, ∀ {M N w : Nat} (q : Fin M → Request) (s : State) (i : Fin M),
      Fits w N M → Valid N q → s.regs 481 = i.val → Fields s (38*i.val) (q i) →
      s.regs 469 = (elected q).val → (∀ j < N, (s.arrs 451)[j]? = some (picked q N j).toNat) →
      ∃ k, Exec w cmd s (s.setReg 482 (decide (i ∈ accepted q N)).toNat) k ∧ k ≤ C := by
  obtain ⟨cmd,C,test⟩ := (matchingMode.and matchesScope).store 482
  refine ⟨cmd,C,?_⟩
  intro M N w q s i fit valid cursor fields mode bits
  have bounds := fit
  unfold Fits at bounds
  let z : AcceptView := {
    s := s
    w := w
    N := N
    request := q i
    part := elected q
    bits := picked q N
    wide := by omega
    fits := by omega
    room := by rw [cursor]; have := i.isLt; omega
    short := valid.short i
    labels := valid.labels i
    fields := by rw [cursor]; exact fields
    electedMode := mode
    pickedBits := bits }
  obtain ⟨t,k,run,time,eq⟩ := test z trivial
  rw [eq] at run
  change Exec w cmd s (s.setReg 482 ((z.request.partition == z.part) && accepts z.request z.bits).toNat) k at run
  have mark : ((z.request.partition == z.part) && accepts z.request z.bits) =
      decide (i ∈ accepted q N) := by
    apply Bool.eq_iff_iff.mpr
    simp [z, accepted_iff]
  rw [mark] at run
  exact ⟨k,run,time⟩

end DFlat.Ram.Vote
