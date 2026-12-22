import ReturnRam

/-! The parent-index reconstruction and return program, for an
arbitrary recursive solution in the usual output color format. -/
namespace DFlat.Ram.Recovery
open Physical GraphMinor.Compute GraphMinor.Compute.PlanarityRam
open Local Structure Outside Plane
noncomputable section
variable {n e f w : ℕ} {G : Rotation n e f} {s : State} {t : G.Triangulated}
    {xs : List (PlacementData n)}

structure SavedParent (G : Rotation n e f) (xs : List (PlacementData n)) (s : State) : Prop where
  order : s.regs 30 = n+1
  ends : Endpoints s G
  rows : Rows xs s
  mask : ∀ i : Fin (n+1), (s.arrs 227)[i.val]? = some (available xs i).toNat

def Solution {N : ℕ} (G : Fin N → Fin N → Prop) (s : State) :=
  ∃ c : Fin N → Color, s.arrs outArr = List.ofFn (fun i => (c i).val) ∧ Coloring G c

def remap := Cmd.seq compact
  (.seq (.alloc 402 (.reg 151)) (Reserve.copy outArr 402 151))

theorem reindex (saved : SavedParent G xs s) (sol : Solution (Restore.residual G xs) s)
    (width : n+1+10 < 2^w) :
    ∃ u k, Exec w remap s u k ∧ k ≤ 80*(n+1) ∧ Parent G xs u ∧ ChildColor G xs u := by
  let N := (Restore.remaining xs).length
  have sz : N ≤ n+1 := by
    unfold N Restore.remaining Charge.vertices
    exact (List.length_filter_le _ _).trans (le_of_eq List.length_finRange)
  obtain ⟨v,k,run,time,count,keys,_,_,_,arr,reg⟩ :=
    ram_compact _ saved.order saved.mask width
  rw [exact_survivors] at count
  have read : (Expr.reg 151).eval w v = some N := by
    have eq : v.regs 151 = N := count
    simp [eq,show N < 2^w by omega]
  let a := v.setArr 402 (List.replicate N 0)
  have init : Exec w (.alloc 402 (.reg 151)) v a (1+N) := .alloc read
  obtain ⟨c,output,color⟩ := sol
  have same (j : ℕ) (ne : j ≠ 228) (ne' : j ≠ 229) (other : j ≠ 402) : a.arrs j = s.arrs j :=
    (State.setArr_arrs_ne v _ other).trans (arr _ ne ne')
  have cells (i : Fin N) : (a.arrs outArr)[i.val]? = some (c i).val := by
    rw [same _ (by decide) (by decide) (by decide),output,List.getElem?_ofFn]
    simp;exact i.isLt
  have can : Reserve.Readable w N (a.arrs outArr) := by
    intro i hi
    exact ⟨_,cells ⟨i,hi⟩,by omega⟩
  obtain ⟨u,j,go,cost,frame,values⟩ := Reserve.copy_spec (src:=outArr) (dst:=402) (cnt:=151)
    (s:=a) (m:=N) (by decide) (by decide) count (by omega) (by omega) can (by simp [a])
  have table (j : ℕ) (ne : j ≠ 228) (ne' : j ≠ 229) (other : j ≠ 402) :
      u.arrs j = s.arrs j := (frame.1 _ other).trans (same _ ne ne' other)
  have regs (i : ℕ) (ne : i ≠ 94) (lo : i < 151 ∨ 155 < i) :
      u.regs i = s.regs i := (frame.2.2 i ne).trans (reg i lo)
  refine ⟨_,_,run.seq (init.seq go),by omega,
    ⟨(regs 30 (by decide) (by decide)).trans saved.order,
    ⟨(regs 37 (by decide) (by decide)).trans saved.ends.1,?_⟩,
    saved.rows.keep ((regs 455 (by decide) (by decide)).trans saved.rows.count)
      (table _ (by decide) (by decide) (by decide)),?_,?_⟩,
    c,color,fun i => (values _ i.isLt).trans (cells i)⟩
  · intro x
    rw [table _ (by split <;> decide) (by split <;> decide) (by split <;> decide)]
    exact saved.ends.2 _
  · intro i
    rw [table 227 (by decide) (by decide) (by decide)]
    exact saved.mask i
  · let spec (l : List (Fin (n+1))) := ∀ i : Fin l.length, (v.arrs 228)[(l.get i).val]? = some (i.val+1)
    have given : spec (survivors (available xs)) := fun i => (keys i).2
    have done : spec (Restore.remaining xs) := (congrArg spec (exact_survivors xs)).mp given
    rw [frame.1 228 (by decide),show a.arrs 228 = v.arrs 228 from State.setArr_arrs_ne _ _ (by decide)]
    exact done

theorem resume_program :
    ∃ (cmd : Cmd) (A a : ℕ), 0 < a ∧
    ∀ {n e f w} {G : Rotation n e f} (t : G.Triangulated)
      {xs : List (PlacementData n)} {s : State}, wordSize a (n+1) ≤ w →
      (∀ x ∈ xs, patchOK t x) → Restore.Separated G xs →
      SavedParent G xs s → Solution (Restore.residual G xs) s →
      ∃ t' k, Exec w cmd s t' k ∧ k ≤ Recurrence.frame A (n+1) ∧ Solution G.H t' := by
  obtain ⟨cmd,C,c,pos,go⟩ := restore_program
  refine ⟨.seq remap cmd,80+C,2+c,by omega,?_⟩
  intro n e f w G t xs s width ok sep par answer
  have big := Reserve.fit (Nat.le_trans (wordSize_mono_left (show 2 ≤ 2+c by omega) _) width)
  have ord := t.order
  obtain ⟨u,k,ex,time,parent,child⟩ := reindex par answer (by omega : n+1+10 < 2^w)
  obtain ⟨v,j,run,fee,col⟩ :=
    go t (Nat.le_trans (wordSize_mono_left (show c ≤ 2+c by omega) _) width) ok sep parent child
  refine ⟨v,_,ex.seq run,?_,col⟩
  unfold Recurrence.frame at *
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (time.trans (Nat.le_mul_of_pos_right _ (by omega))) fee

#print axioms resume_program
end
end DFlat.Ram.Recovery
