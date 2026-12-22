import RamMaskedCompact
import RamWriteArray
import RamSeekAll
import RamChild

/-! Restrict a rotation using an edge mask while keeping all vertex indices. -/

namespace DFlat.Ram.Physical
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Plane.Rotation
open Classical

noncomputable def maskedEdges {e : Nat} (keep : Fin e → Prop) :=
  survivors fun i => decide (keep i)

private def maskedTail (src dst : Arr) : Cmd :=
  writeArray 153 dst (.read src (.read 230 (.reg 94)))

private theorem masked_tail {N e k w : Nat} {s : State} {src dst : Arr}
    (select : Fin k → Fin e) (tails : Fin e → Fin N)
    (srcNe : src ≠ dst) (invNe : 230 ≠ dst) (count : s.regs 153 = k)
    (inverse : ∀ i, (s.arrs 230)[i.val]? = some (select i).val)
    (old : ∀ i, (s.arrs src)[i.val]? = some (tails i).val)
    (fit : e+k+N+10 < 2^w) :
    ∃ t time, Exec w (maskedTail src dst) s t time ∧ time ≤ 30*(k+1) ∧
      (∀ i : Fin k, (t.arrs dst)[i.val]? = some (tails (select i)).val) ∧
      (∀ a, a ≠ dst → t.arrs a = s.arrs a) ∧ ∀ r, r ≠ 94 → t.regs r = s.regs r := by
  obtain ⟨t,time,run,fee,_,out,mem,regs⟩ := ram_write_array (w := w) (dst := dst)
    (value := .read src (.read 230 (.reg 94))) (fun i => (tails (select i)).val)
    (by decide : (153 : Reg) ≠ 94) count (by omega) (by omega)
    (by change (5 : Nat) ≤ 14; decide) (by
      intro i u cur arrays _
      have idx : (Expr.reg 94).eval w u = some i.val := by
        simp [cur,show i.val < 2^w from i.isLt.trans (by omega)]
      have source : (Expr.read 230 (.reg 94)).eval w u = some (select i).val :=
        eval_read idx (by rw [arrays 230 invNe]; exact inverse i)
          ((select i).isLt.trans (by omega))
      exact eval_read source (by rw [arrays src srcNe]; exact old (select i))
        ((tails (select i)).isLt.trans (by omega)))
  exact ⟨t,time,run,fee,out,mem,regs⟩

def maskedRestrictProgram : Cmd :=
  .seq (.assign 151 (.reg 30))
    (.seq maskedCompact (.seq (maskedTail 36 233) (.seq (maskedTail 37 234) seekAll)))

theorem ram_restrict_masked {n e f k l w : Nat} {s : State}
    {R : Rotation n e f} {H : Rotation n k l} {keep : Fin e → Prop}
    (r : R.Restriction H id keep) (order : s.regs 30 = n+1)
    (ends : Endpoints s R) (arrays : Arrays s R)
    (mask : ∀ i : Fin e, (s.arrs 650)[i.val]? = some (decide (keep i)).toNat)
    (lengthEq : (maskedEdges keep).length = k)
    (ordered : ∀ j : Fin k, r.edge j = (maskedEdges keep).get (Fin.cast lengthEq.symm j))
    (fit : 2*e+2*k+(n+1)+30 < 2^w) :
    ∃ t time, Exec w maskedRestrictProgram s t time ∧ time ≤ 650*(e+(n+1)+1) ∧
      Child.Packed t H ∧ (∀ j : Fin k, (t.arrs 226)[(r.edge j).val]? = some (j.val+1)) ∧
      (∀ j : Fin k, (t.arrs 230)[j.val]? = some (r.edge j).val) ∧ SeekMap w keep t ∧
      (∀ j, 234 < j → t.arrs j = s.arrs j) ∧ t.regs 30 = n+1 ∧ t.regs 37 = e := by
  let flags : Fin e → Bool := fun i => decide (keep i)
  let a := s.setReg 151 (n+1)
  have init : Exec w (.assign 151 (.reg 30)) s a 2 :=
    .assign (by simp [order,show n+1 < 2^w by omega])
  obtain ⟨b,kv,runB,feeB,count,maps,zero,_,_,memB,regsB⟩ :=
    ram_masked_compact (w := w) flags (s := a) ends.1 mask (by omega)
  have countB := count.trans lengthEq
  have mapped (i : Fin k) :
      (b.arrs 230)[i.val]? = some (r.edge i).val ∧
        (b.arrs 226)[(r.edge i).val]? = some (i.val+1) := by
    let j := Fin.cast lengthEq.symm i
    have res := maps j
    change (b.arrs 230)[i.val]? = some ((maskedEdges keep).get j).val ∧
      (b.arrs 226)[((maskedEdges keep).get j).val]? = some (i.val+1) at res
    rwa [← ordered i] at res
  have preA : ∀ i : Fin e, (b.arrs 36)[i.val]? = some (R.tail (i,false)).val := by
    intro i
    rw [memB 36 (by decide) (by decide)]
    exact ends.2 (i,false)
  have preB : ∀ i : Fin e, (b.arrs 37)[i.val]? = some (R.tail (i,true)).val := by
    intro i
    rw [memB 37 (by decide) (by decide)]
    exact ends.2 (i,true)
  obtain ⟨c,kc,runC,feeC,tailsC,memC,regsC⟩ := masked_tail (w := w) r.edge
    (fun i => R.tail (i,false)) (src := 36) (dst := 233) (by decide) (by decide)
    countB (fun i => (mapped i).1) preA (by omega)
  obtain ⟨d,kd,runD,feeD,tailsD,memD,regsD⟩ := masked_tail (w := w) r.edge
    (fun i => R.tail (i,true)) (src := 37) (dst := 234) (by decide) (by decide)
    ((regsC 153 (by decide)).trans countB)
    (fun i => by rw [memC 230 (by decide)]; exact (mapped i).1)
    (fun i => by rw [memC 37 (by decide)]; exact preB i) (by omega)
  have old : Arrays d R := by
    intro x
    rw [memD 220 (by decide),memD 221 (by decide),memC 220 (by decide),memC 221 (by decide),
      memB 220 (by decide) (by decide),memB 221 (by decide) (by decide)]
    exact arrays x
  have direct (i : Fin k) : (d.arrs 226)[(r.edge i).val]? = some (i.val+1) := by
    rw [memD 226 (by decide),memC 226 (by decide)]
    exact (mapped i).2
  have inverse (i : Fin k) : (d.arrs 230)[i.val]? = some (r.edge i).val := by
    rw [memD 230 (by decide),memC 230 (by decide)]
    exact (mapped i).1
  have seek : SeekMap w keep d := by
    intro i
    by_cases live : keep i
    · obtain ⟨j,rfl⟩ := (r.image i).mp live
      exact ⟨j.val+1,direct j,by omega,by simp [live]⟩
    · refine ⟨0,?_,by omega,by simp [live]⟩
      rw [memD 226 (by decide),memC 226 (by decide)]
      exact zero i (by simp [flags,live])
  have countD : d.regs 153 = k := (regsD 153 (by decide)).trans ((regsC 153 (by decide)).trans countB)
  obtain ⟨t,kt,runT,feeT,new,_,_,memT,regsT⟩ :=
    ram_seek_all r (by omega) old seek direct inverse countD
  have root (reg : Reg) (p : reg ≠ 150) (q : reg ≠ 160) (v : reg ≠ 161)
      (h : reg ≠ 162) (j : reg ≠ 94) (x : reg ≠ 153) (y : reg ≠ 154) :
      t.regs reg = a.regs reg :=
    (regsT reg p q v h).trans ((regsD reg j).trans ((regsC reg j).trans (regsB reg x y)))
  have packed : Child.Packed t H := by
    refine ⟨root 151 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      (regsT 153 (by decide) (by decide) (by decide) (by decide)).trans countD,
      ?_,fun x => (new x).1, fun x => (new x).2⟩
    rintro ⟨i,b⟩
    cases b
    · change (t.arrs 233)[i.val]? = some (H.tail (i,false)).val
      rw [memT 233 (by decide) (by decide),memD 233 (by decide), tailsC i]
      exact congrArg (fun x : Fin (n+1) => some x.val) (r.tail (i,false))
    · change (t.arrs 234)[i.val]? = some (H.tail (i,true)).val
      rw [memT 234 (by decide) (by decide),tailsD i]
      exact congrArg (fun x : Fin (n+1) => some x.val) (r.tail (i,true))
  have small : k ≤ e := by
    rw [← lengthEq]
    exact (List.length_filter_le _ _).trans List.length_finRange.le
  refine ⟨t,2+(kv+(kc+(kd+kt))),init.seq (runB.seq (runC.seq (runD.seq runT))),
    by omega,packed,?_,?_,?_,?_,
    (root 30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans order,
    (root 37 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ends.1⟩
  · intro i; rw [memT 226 (by decide) (by decide)]; exact direct i
  · intro i; rw [memT 230 (by decide) (by decide)]; exact inverse i
  · intro i; rw [memT 226 (by decide) (by decide)]; exact seek i
  · intro j high
    have ne (z : Arr) (bound : z ≤ 234) : j ≠ z := ((Nat.lt_of_le_of_lt bound high)).ne.symm
    rw [memT j (ne 231 (by decide)) (ne 232 (by decide)), memD j (ne 234 le_rfl),
      memC j (ne 233 (by decide)),memB j (ne 226 (by decide)) (ne 230 (by decide))]
    rfl

end DFlat.Ram.Physical
