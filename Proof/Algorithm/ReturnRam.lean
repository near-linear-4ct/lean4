import Upper
import RamUnpack

/-! From the recursive coloring to a coloring of all original
vertices, in actual RAM arrays. The parent keeps just the two endpoint
tables, assignment records, survivor flags and original-to-child map. -/
namespace DFlat.Ram.Recovery
open Structure Local Physical Physical.KempeGraph GraphMinor.Compute Outside Plane
noncomputable section
variable {n e f w : ℕ} {G : Rotation n e f} {s : State} {t : G.Triangulated}
  {xs : List (PlacementData n)}

/-- A record of what the parent must save while its child runs. -/
structure Parent (G : Rotation n e f) (xs : List (PlacementData n)) (s : State) : Prop where
  order : s.regs 30 = n+1
  ends : Endpoints s G
  rows : Rows xs s
  mask : ∀ i : Fin (n+1), (s.arrs 227)[i.val]? = some (available xs i).toNat
  names : ∀ i : Restore.Vertex xs, (s.arrs 228)[(Restore.embed xs i).val]? = some (i.val+1)

def ChildColor (G : Rotation n e f) (xs : List (PlacementData n)) (s : State) :=
  ∃ c : Restore.Vertex xs → Color, Coloring (Restore.residual G xs) c ∧
    ∀ i, (s.arrs 402)[i.val]? = some (c i).val

theorem exact_survivors (xs : List (PlacementData n)) :
    survivors (available xs) = Restore.remaining xs := by rw [← mask,alive]

theorem translate (par : Parent G xs s) (out : ChildColor G xs s) :
    let l := survivors (available xs)
    (∀ i : Fin l.length, (s.arrs 228)[(l.get i).val]? = some (i.val+1)) ∧
    ∃ c : Fin l.length → Color, Coloring (fun i j => G.H (l.get i) (l.get j)) c ∧
      ∀ i, (s.arrs 402)[i.val]? = some (c i).val := by
  let spec := fun (l : List (Fin (n+1))) =>
    (∀ i : Fin l.length, (s.arrs 228)[(l.get i).val]? = some (i.val+1)) ∧
    ∃ c : Fin l.length → Color, Coloring (fun i j => G.H (l.get i) (l.get j)) c ∧
      ∀ i : Fin l.length, (s.arrs 402)[i.val]? = some (c i).val
  exact (congrArg spec (exact_survivors xs)).mpr ⟨par.names,out⟩

theorem load (par : Parent G xs s) (out : ChildColor G xs s) (width : n+1+10 < 2^w) :
    ∃ u k, Exec w Physical.inflate s u k ∧ k ≤ 30*(n+1+1) ∧ Rows xs u ∧
      ∃ c, StateOK G xs c u := by
  obtain ⟨back,c,col,child⟩ := translate par out
  obtain ⟨u,k,run,time,info,arr,regs⟩ :=
    ram_inflate (available xs) c par.order par.mask back child width
  refine ⟨_,_,run,time,par.rows.keep ((regs 455 (by decide)).trans par.rows.count)
    (arr _ (by decide) (by decide)),inflatePaint (available xs) c,
    (regs _ (by decide)).trans par.order,
    ⟨(regs _ (by decide)).trans par.ends.1,?_⟩,⟨info.mask,info.colors⟩,?_⟩
  · intro a
    rw [arr _ (by split <;> decide) (by split <;> decide)]
    exact par.ends.2 a
  · rw [← graph]
    intro x y edge
    have get (u) (h : available xs u = true) :
        ∃ i : Fin (survivors (available xs)).length, (survivors (available xs))[i.val] = u := by
      have m : u ∈ survivors (available xs) := List.mem_filter.mpr ⟨List.mem_finRange _,h⟩
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
      exact ⟨⟨i,hi⟩,rfl⟩
    obtain ⟨i,rfl⟩ := get x edge.2.1
    obtain ⟨j,rfl⟩ := get y edge.2.2
    rw [inflatePaint_survivor,inflatePaint_survivor]
    exact col i j edge.1

def sendColors : Cmd :=
  .seq (.alloc outArr (.reg 30))
    (Parts.transfer (.reg 30) (.reg 94) (.read 401 (.reg 94)) outArr)

theorem send {N} {paint : Fin N → Color} (order : s.regs 30 = N)
    (colors : ∀ i : Fin N, (s.arrs 401)[i.val]? = some (paint i).val)
    (size : N+10 < 2^w) :
    ∃ t k, Exec w sendColors s t k ∧ k ≤ 30*(N+1) ∧
      t.arrs outArr = List.ofFn fun i => (paint i).val := by
  let a := s.setArr outArr (List.replicate N 0)
  have len : (a.arrs outArr).length = N := by simp [a]
  have alloc : Exec w (.alloc outArr (.reg 30)) s a (1+N) := by
    exact .alloc (by simp [order,show N < 2^w by omega])
  have read (t) (keep : Parts.Frame outArr a t) : (Expr.reg 30).eval w t = some N := by
    have h : t.regs 30 = N := (keep.2.2 _ (by decide)).trans order
    simp [h,show N < 2^w by omega]
  have both (i : Fin N) (t : State) (f : Parts.Frame outArr a t) (q : t.regs 94 = i.val) :
      (Expr.reg 94).eval w t = some i.val ∧
      (Expr.read 401 (.reg 94)).eval w t = some (paint i).val := by
    have idx : (Expr.reg 94).eval w t = some i.val := by simp [q,show i.val < 2^w by omega]
    refine ⟨idx,PlanarityRam.eval_read idx ?_ (by omega)⟩
    rw [f.1 _ (by decide),show a.arrs 401 = s.arrs 401 from State.setArr_arrs_ne _ _ (by decide)]
    exact colors i
  obtain ⟨t,k,run,time,frame,cells,_⟩ := Parts.transfer_spec Fin.val (fun i => (paint i).val)
    (show N < 2^w by omega) (show 1 < 2^w by omega)
    (fun i => by rw [len];exact i.isLt) Fin.val_injective
    (by decide) (by decide) read both
  refine ⟨t,_,alloc.seq run,by omega,?_⟩
  apply List.ext_getElem (by rw [frame.2.1,len,List.length_ofFn])
  intro i hi bound
  have lt : i < N := by simpa using bound
  rw [List.getElem_ofFn]
  exact Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans (cells ⟨i,lt⟩))

theorem restore_program :
    ∃ (cmd : Cmd) (A a : ℕ), 0 < a ∧
    ∀ {n e f w} {G : Rotation n e f} (t : G.Triangulated)
      {xs : List (PlacementData n)} {s : State}, wordSize a (n+1) ≤ w →
      (∀ x ∈ xs, patchOK t x) → Restore.Separated G xs → Parent G xs s → ChildColor G xs s →
      ∃ t' k, Exec w cmd s t' k ∧ k ≤ Recurrence.frame A (n+1) ∧
        ∃ c : Fin (n+1) → Fin 4, t'.arrs outArr = List.ofFn (fun i => (c i).val) ∧ Coloring G.H c := by
  obtain ⟨cmd,L,C,go⟩ := restore_all
  refine ⟨.seq Physical.inflate (.seq cmd sendColors),C+120,22+L+1,by omega,?_⟩
  intro n e f w G t xs s width ok sep par child
  have wide := Nat.le_trans (wordSize_mono_left (show 22 ≤ 22+L+1 by omega) _) width
  have lo := Nat.le_trans (wordSize_mono_left (show L+1 ≤ 22+L+1 by omega) _) width
  have high := Nat.lt_of_lt_of_le (pow_lt_two_pow_wordSize (show 1 ≤ L+1 by omega) (n+1))
    (Nat.pow_le_pow_right (by decide) lo)
  have limit := Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (show 2 ≤ n+1+2 by omega) (L+1)) high
  have big : L < 2^w := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans
    (Nat.le_of_lt (Nat.lt_two_pow_self (n:=L+1))) limit.le)
  have room : n+1+10 < 2^w := by
    have := (bounds (selection_size ok sep) wide).1
    omega
  obtain ⟨u,k,setup,fee,data,c,inv⟩ := load par child room
  obtain ⟨v,j,run,time,N,d,col,read⟩ := go t wide big ok sep inv data
  obtain ⟨z,l,finish,cost,result⟩ := send N read room
  refine ⟨_,_,setup.seq (run.seq finish),?_,d,result,col⟩
  unfold Recurrence.frame
  rw [Nat.add_mul,Nat.add_mul]
  have extra := Nat.le_mul_of_pos_right (120*(n+1)) (Nat.succ_pos ((n+1).log2))
  change 120*(n+1) ≤ 120*(n+1)*((n+1).log2+1) at extra
  omega

#print axioms restore_program
end
end DFlat.Ram.Recovery
