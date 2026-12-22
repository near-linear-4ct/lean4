module

public import Chains

@[expose] public section
namespace DFlat.Ram.Flex
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam GraphMinor.LRPlanarity
variable {n : ℕ} [NeZero n] {M w : ℕ} {s : Search} {m : State} {sign : Arc n → Color}
  {src dst : ℕ}

theorem pass_spec (data : Prepared M s sign m) (hw : n+M+1 < 2^w)
    (mode : Mode) (large : 210 ≤ dst) (ne : src ≠ dst) (l : List ℕ)
    (bounded : ∀ i ∈ l, i < s.edges.size) (nd : l.Nodup)
    (u : State) (mem : lowMem u m) (head : u.regs 82 = ptr l)
    (original : Chain l (u.arrs src)) (capacity : (u.arrs dst).length = M)
    (acc : List ℕ) (root : u.regs 83 = ptr acc)
    (small : ∀ j ∈ acc, j < s.edges.size)
    (fresh : ∀ i ∈ l, permits n s sign mode i → i ∉ acc) (chain : Chain acc (u.arrs dst)) :
    let next := (l.filter (permits n s sign mode)).reverse ++ acc
    ∃ v t, Exec w (pass mode src dst) u v t ∧ t ≤ 21*l.length+1 ∧
      Frame u v dst l ∧ v.regs 83 = ptr next ∧ Chain next (v.arrs dst) := by
  have max : s.edges.size ≤ M := by simpa using data.search.2.2.2.2.2.2.2.2.1.2.1
  induction l generalizing u acc with
  | nil =>
    have z : u.regs 82 = 0 := head
    have cond : (Expr.reg 82).eval w u = some 0 := by simp [z]
    exact ⟨_,_,Exec.while_false cond,by simp,⟨fun _ _ => rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩,
      root,chain⟩
  | cons i l ih =>
    have hi := bounded i (.head _)
    have bnd : ∀ j ∈ l, j < s.edges.size := fun j h => bounded j (.tail _ h)
    have top : u.regs 82 = i+1 := head
    have test : (Expr.reg 82).eval w u = some (i+1) := by simp [top,show i+1 < 2^w by omega]
    have set : Exec w (.assign 81 (.op .sub (.reg 82) (.const 1))) u (u.setReg 81 i) 4 := by
      apply Exec.assign
      rw [eval_op test (eval_const (show 1 < 2^w by omega))]
      simp [BinOp.eval,BinOp.raw,show i < 2^w by omega]
    let a := u.setReg 81 i
    let next := if permits n s sign mode i then i::acc else acc
    obtain ⟨t,k,run,tm,f,id,root',chain'⟩ := accept_spec data hw mode dst a mem hi rfl top
      capacity root small (fresh i (.head _)) chain
    have addr : (t.arrs src)[i]? = some (ptr l) := by
      rw [f.1 src ne]; exact original _ _ (List.suffix_refl _)
    have adv : Exec w (.assign 82 (.read src (.reg 81))) t (t.setReg 82 (ptr l)) 3 := by
      exact Exec.assign (eval_read (show (Expr.reg 81).eval w t = some i by simp [id,show i < 2^w by omega])
        addr (Nat.lt_of_le_of_lt (ptr_bound bnd) (by omega)))
    let v := t.setReg 82 (ptr l)
    have frame : Frame u v dst [i] := by
      refine ⟨f.1,f.2.1,f.2.2.1,?_⟩
      intro j hj
      simp [v,show j ≠ 82 by omega,f.2.2.2 _ hj,a,show j ≠ 81 by omega]
    have left : Chain l (v.arrs src) := by rw [frame.1 _ ne];exact original.tail
    have safe : ∀ j ∈ next, j < s.edges.size := by
      intro j m
      unfold next at m
      split at m
      · exact (List.mem_cons.mp m).elim (fun e => e.symm ▸ hi) (small _)
      · exact small _ m
    have disj : ∀ j ∈ l, permits n s sign mode j → j ∉ next := by
      intro j h p
      have miss := fresh j (.tail _ h) p
      unfold next
      split
      · exact fun m => (List.mem_cons.mp m).elim
          (fun e => (List.nodup_cons.mp nd).1 (e ▸ h)) miss
      · exact miss
    obtain ⟨z,time,loop,cost,endF,hz,endList⟩ := ih bnd (List.nodup_cons.mp nd).2 v
      (frame.same large mem) rfl left (frame.2.1.trans capacity) next
      (by simp [v];exact root') safe disj chain'
    have eq : ((i::l).filter (permits n s sign mode)).reverse ++ acc =
        (l.filter (permits n s sign mode)).reverse ++ next := by
      unfold next
      by_cases p : permits n s sign mode i <;> simp [p]
    dsimp only
    rw [eq]
    exact ⟨_,_,Exec.while_true test (Nat.succ_ne_zero _) (set.seq (run.seq adv)) loop,
      by rw [Expr.cost_reg,List.length_cons];omega,frame.trans endF,hz,endList⟩

end DFlat.Ram.Flex
