import RamPickOne
import RamFoldTrace
import RamCollect

namespace DFlat.Ram.Local
open Physical GraphMinor.Compute Plane

/-- Preserve an earlier output and two registers reserved for its length
and record count. The marking table itself is reset on each new sweep. -/
def Protected (p : ℕ) (s t : State) :=
  t.arrs p = s.arrs p ∧ t.regs 148 = s.regs 148 ∧ t.regs 149 = s.regs 149

variable {n m f w p a b L C : ℕ} {G : Rotation n m f} {r : G.Rows} {s base : State}
  {cmd : Cmd} {F : Groups}

def stay (w : ℕ) {G : Rotation n m f} (r : G.Rows) (p : ℕ) (base s : State) :=
  Frame w G r s ∧ Protected p base s

theorem stable (prev : 225 < p) (out : p < b) : FoldStable (stay w r p base) b where
  cursor _ _ h := ⟨h.1.keep rfl (fun _ _ => rfl),h.2.1,h.2.2⟩
  used _ _ h := ⟨h.1.keep rfl (fun _ _ => rfl),h.2.1,h.2.2⟩
  counter _ _ h := ⟨h.1.keep rfl (fun _ _ => rfl),h.2.1,h.2.2⟩
  alloc _ _ h := ⟨h.1.keep rfl (fun _ le => State.setArr_arrs_ne _ _
    (Nat.ne_of_lt (Nat.lt_trans (Nat.lt_succ_of_le le) (Nat.lt_trans prev out)))),
    (State.setArr_arrs_ne _ _ (Nat.ne_of_lt out)).trans h.2.1,h.2.2⟩
  flags _ _ h := ⟨h.1.keep rfl (fun _ le => State.setArr_arrs_ne _ _
    (Nat.ne_of_lt (Nat.lt_succ_of_le le))),
    (State.setArr_arrs_ne _ _ (Nat.ne_of_gt prev)).trans h.2.1,h.2.2⟩

def pickingBody (cmd : Cmd) (a b : Arr) :=
  Cmd.seq cmd (.seq (markProgram a) (appendProgram a b))

theorem run_body (t : G.Triangulated) (part : one F L C a cmd)
    (prev : 225 < p) (scratch : p < a) (out : a < b)
    (fit : L*(n+1)+L+(n+1)+20 < 2^w) :
    FoldBody w L (C+140*(L+1)) b (pickingBody cmd a b)
      (stay w r p base) (traceOf (F r)) := by
  intro i s h size cursor len stored count bound
  let z := traceOf (F r) i.val
  let o := chooseOne (F r i) z.used
  have above : 225 < a := Nat.lt_trans prev scratch
  have dest : 225 < b := Nat.lt_trans above out
  obtain ⟨u,k,ex,tm,layout,short,valid,reg,arr⟩ :=
    part t h.1 stored (by omega) (by omega) i cursor
  change u.arrs a = emitChoice o at layout
  change (emitChoice o).length ≤ L at short
  have maxLen : (u.arrs a).length ≤ L := layout ▸ short
  have rb : Rep b u z := by
    unfold Rep
    rw [reg,arr _ (Nat.ne_of_lt above),arr _ (Nat.ne_of_gt out)]
    exact stored
  obtain ⟨v,l,ex',tm',tally,flags,used,others,regs⟩ :=
    mark_step (w:=w) above o layout rb (by omega) (by omega)
      (Nat.le_trans count i.isLt.le)
  have before : v.arrs b = s.arrs b := (others _ (Nat.ne_of_gt dest)).trans (arr _ (Nat.ne_of_gt out))
  have words : v.arrs a = emitChoice o := (others _ (Nat.ne_of_gt above)).trans layout
  have save (j : ℕ) (n1 : j ≠ 138) (n2 : j ≠ 139) : v.regs j = s.regs j :=
    (regs j n1 n2).trans (congrFun reg j)
  have pos : v.regs 136 = z.output.length :=
    (save _ (by decide) (by decide)).trans stored.2.2.1
  have room : v.regs 136 + (v.arrs a).length ≤ (v.arrs b).length := by
    rw [before,len,words,pos]
    have cap := Nat.mul_le_mul_left L i.isLt
    rw [Nat.mul_succ L i.val] at cap
    exact Nat.le_trans (Nat.add_le_add bound short) cap
  obtain ⟨u',j,run,cost,last,endLen,copy,rest,keep⟩ :=
    ram_append (w:=w) (Nat.ne_of_lt out) room (by rw [before,len];omega)
      (by rw [words];exact valid)
  have identical (i : ℕ) (low : i < 136 ∨ 139 < i) : u'.regs i = s.regs i :=
    (keep i (by omega) (by omega)).trans (save i (by omega) (by omega))
  have table (i : ℕ) (low : i ≤ 224 ∨ i = p) : u'.arrs i = s.arrs i := by
    have ne : i ≠ 225 := by omega
    have small : i < a := by omega
    exact (rest i (Nat.ne_of_lt (Nat.lt_trans small out))).trans ((others i ne).trans (arr i (Nat.ne_of_lt small)))
  rw [words] at cost
  rw [before,len] at endLen
  rw [trace_step]
  refine ⟨u',_,ex.seq (ex'.seq run),by omega,⟨h.1.keep (identical 37 (by decide))
    (fun i x => table i (.inl x)),(table _ (.inr rfl)).trans h.2.1,
    (identical _ (by decide)).trans h.2.2.1,(identical _ (by decide)).trans h.2.2.2⟩,
    (identical _ (by decide)).trans size,(identical _ (by decide)).trans cursor,endLen,?_,?_,?_⟩
  · change Rep b u' (applyChoice z o)
    unfold Rep
    rw [rest 225 (Nat.ne_of_lt dest),keep 138 (by decide) (by decide)]
    refine ⟨flags,used,?_,?_,tally⟩
    · rw [last,words,pos,applyChoice,List.length_append]
    · rw [copy,before,words,save 136 (by decide) (by decide),stored.2.2.2.1]
      rfl
  · change z.count + o.toList.length ≤ z.count + 1
    cases o <;> simp
  · change (z.output ++ emitChoice o).length ≤ z.output.length+L
    rw [List.length_append];exact Nat.add_le_add_left short _


def chosen (F : Groups) {G : Rotation n m f} (r : G.Rows) :=
  chooseMany ((List.finRange (n+1)).map (F r)) (fun _ => false)

def Pass (F : Groups) (p : ℕ) (prog : Cmd) (dest C c : ℕ) :=
  ∀ {n m f} {G : Rotation n m f} {r : G.Rows} {w : ℕ} {s : State},
    G.Triangulated → wordSize c (n+1) ≤ w → s.regs 30 = n+1 → Frame w G r s →
    ∃ t k, Exec w prog s t k ∧ k ≤ C*(n+1+1) ∧ Frame w G r t ∧ Protected p s t ∧
      t.regs 30 = n+1 ∧ t.regs 136 < 2^w ∧ t.regs 138 < 2^w ∧
      t.regs 138 = (chosen F r).length ∧
      t.regs 136 = ((chosen F r).flatMap emitOne).length ∧
      (t.arrs dest).take (t.regs 136) = (chosen F r).flatMap emitOne

theorem pass (inspect : Inspectable F) (prev : 225 < p) :
    ∃ prog b C c, p < b ∧ 0 < c ∧ Pass F p prog b C c := by
  obtain ⟨A,L,C,produce⟩ := local_pick inspect
  let a : ℕ := A+(p+1)
  let b : ℕ := a+1
  obtain ⟨cmd,part⟩ := produce a (Nat.le_add_right _ _)
  have scratch : p < a := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_left _ _)
  have out : a < b := Nat.lt_succ_self _
  have dest := Nat.lt_trans scratch out
  refine ⟨Physical.fold L b (pickingBody cmd a b),b,L+(C+140*(L+1))+30,(L+10)+15,dest,by omega,?_⟩
  intro n m f G r w s t width order frame
  have fit : L*(n+1)+L+(n+1)+20 < 2^w := by
    have top := (room _ _ _ width).1
    rw [Nat.add_mul] at top
    omega
  obtain ⟨u,k,ex,tm,keep,N,_,_,z,count,bound⟩ :=
    ram_fold (Nat.lt_trans prev dest) fit
      (show stay w r p s s from ⟨frame,rfl,rfl,rfl⟩) order (stable prev dest)
      (trace_zero (F r)) (run_body t part prev scratch out fit)
  obtain ⟨_,_,used,data,cnt⟩ := z
  obtain ⟨mem,num⟩ := trace_final (F r)
  exact ⟨_,_,ex,tm,keep.1,keep.2,N,by omega,by omega,
    cnt.trans num,used.trans (congrArg List.length mem),data.trans mem⟩

#print axioms pass
end DFlat.Ram.Local
