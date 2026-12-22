module

public import Pass

@[expose] public section
namespace DFlat.Ram.Flex
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam GraphMinor.LRPlanarity

variable {n : ℕ} [NeZero n] {M w : ℕ} {s : Search} {m : State} {sign : Arc n → Color}

def ids (n : ℕ) (s : Search) (v : ℕ) := (bucketOrder n s.edges)[v]!

def orderedIds (n : ℕ) [NeZero n] (s : Search) (sign : Arc n → Color) (v : ℕ) :=
  ((ids n s v).filter (permits n s sign .left)).reverse ++
  ((ids n s v).filter (permits n s sign .right))

theorem row_perm (n : ℕ) [NeZero n] (s : Search) (sign : Arc n → Color) (v : ℕ) :
    (orderedIds n s sign v).Perm (ids n s v) :=
  ((List.reverse_perm _).append_right _).trans (List.filter_append_perm (permits n s sign .left) _)

theorem row_decode (n : ℕ) [NeZero n] (s : Search) (sign : Arc n → Color) (v : Fin n) :
    (orderedIds n s sign v.val).map (arcOfIdx n s) = bySide sign (outgoingRows n s v) := by
  simp only [bySide,orderedIds,outgoingRows,List.map_append,List.map_reverse,List.filter_map]
  rfl

def zeroHead := Cmd.assign 83 (.const 0)
def firstId := Cmd.assign 82 (.read Field.outgoingFirst.array (.reg 84))
def buildRow : Cmd :=
  .seq firstId (.seq zeroHead (.seq (pass .all Field.outgoingNext.array 210)
    (.seq (.assign 82 (.reg 83)) (.seq zeroHead (.seq (pass .right 210 211)
      (.seq firstId (.seq (pass .left Field.outgoingNext.array 211)
        (.write 212 (.reg 84) (.reg 83)))))))))

theorem bound_ids (_data : Prepared M s sign m) (v : ℕ) (hv : v < n) :
    ∀ i ∈ ids n s v, i < s.edges.size := by
  obtain ⟨sz,_,bnd⟩ := bucketOrder_facts n s.edges
  intro i m
  apply bnd _ _ i m
  unfold ids
  rw [getElem!_pos (bucketOrder n s.edges) v (show v < (bucketOrder n s.edges).size by omega)]
  exact Array.getElem_mem_toList _

structure Buffers (n M : ℕ) (u : State) : Prop where
  temp : (u.arrs 210).length = M
  table : (u.arrs 211).length = M
  head : (u.arrs 212).length = n

theorem buildRow_spec (data : Prepared M s sign m) (hw : n+M+1 < 2^w)
    (v : ℕ) (hv : v < n) (nd : (ids n s v).Nodup)
    (u : State) (mem : lowMem u m) (reg : u.regs 84 = v) (cap : Buffers n M u) :
    ∃ t k, Exec w buildRow u t k ∧ k ≤ 63*(ids n s v).length+20 ∧
      lowMem t m ∧ t.regs 84 = v ∧ Buffers n M t ∧
      t.arrs 212 = (u.arrs 212).set v (ptr (orderedIds n s sign v)) ∧
      Chain (orderedIds n s sign v) (t.arrs 211) ∧
      ∀ i ∉ ids n s v, (t.arrs 211)[i]? = (u.arrs 211)[i]? := by
  let l := ids n s v
  obtain ⟨a,h,next⟩ := data.out v hv
  obtain ⟨e,chain⟩ := fromOutgoing next
  have bound := bound_ids data v hv
  have max : s.edges.size ≤ M := by simpa using data.search.2.2.2.2.2.2.2.2.1.2.1
  have load (z : State) (p : lowMem z m) (eq : z.regs 84 = v) :
      Exec w firstId z (z.setReg 82 (ptr l)) 3 := by
    have vreg : (Expr.reg 84).eval w z = some v := by simp [eq,show v < 2^w by omega]
    apply Exec.assign
    apply eval_read vreg
    · rw [p _ (by decide)]
      exact h.trans (congrArg some e)
    · exact Nat.lt_of_le_of_lt (ptr_bound bound) (by omega)
  let u₁ := (u.setReg 82 (ptr l)).setReg 83 0
  have src : Chain l (u₁.arrs Field.outgoingNext.array) := by
    change Chain l (u.arrs _)
    rw [mem _ (by decide)]
    exact chain
  obtain ⟨t₁,k₁,x₁,f₁,p₁,r₁,l₁⟩ := pass_spec data hw .all (dst := 210)
    (src := Field.outgoingNext.array) (by decide) (by decide) l bound nd u₁ mem
    (by simp [u₁]) src cap.temp [] rfl (by simp) (by simp) (emptyChain _)
  have keep : l.filter (permits n s sign .all) = l :=
    List.filter_eq_self.mpr (fun _ _ => rfl)
  rw [keep,List.append_nil] at r₁ l₁
  have bRev : ∀ i ∈ l.reverse, i < s.edges.size := fun _ m => bound _ (List.mem_reverse.mp m)
  have copy : Exec w (.assign 82 (.reg 83)) t₁ (t₁.setReg 82 (ptr l.reverse)) 2 :=
    Exec.assign (by simp [r₁,show ptr l.reverse < 2^w from Nat.lt_of_le_of_lt (ptr_bound bRev) (by omega)])
  let u₂ := (t₁.setReg 82 (ptr l.reverse)).setReg 83 0
  have reset : Exec w zeroHead (t₁.setReg 82 (ptr l.reverse)) u₂ 2 := exec_setc (by omega)
  have sz : (u₂.arrs 211).length = M :=
    (congrArg List.length (p₁.1 211 (by decide))).trans cap.table
  obtain ⟨t₂,k₂,x₂,f₂,p₂,r₂,l₂⟩ := pass_spec data hw .right (dst := 211)
    (src := 210) (by decide) (by decide) l.reverse bRev (List.nodup_reverse.mpr nd) u₂
    (p₁.same (by decide) mem) (by simp [u₂]) l₁ sz [] rfl (by simp) (by simp) (emptyChain _)
  rw [List.filter_reverse,List.reverse_reverse,List.append_nil] at r₂ l₂
  have at₂ : t₂.regs 84 = v := by
    rw [p₂.2.2.2 84 (by decide)]
    simp [u₂,p₁.2.2.2 84 (by decide),u₁,reg]
  have mem₂ : lowMem t₂ m := p₂.same (by decide) (p₁.same (by decide) mem)
  have pull := load t₂ mem₂ at₂
  let u₃ := t₂.setReg 82 (ptr l)
  have ori : Chain l (u₃.arrs Field.outgoingNext.array) := by
    change Chain l (t₂.arrs _)
    rw [mem₂ _ (by decide)]
    exact chain
  have apart : ∀ i ∈ l, permits n s sign .left i → i ∉ l.filter (permits n s sign .right) := by
    intro i _ p m
    have q := (List.mem_filter.mp m).2
    cases h : sign (arcOfIdx n s i) <;> simp [permits,Mode.keep,h] at p q
  obtain ⟨t₃,k₃,x₃,f₃,p₃,r₃,l₃⟩ := pass_spec data hw .left (dst := 211)
    (src := Field.outgoingNext.array) (by decide) (by decide) l bound nd u₃ mem₂ rfl ori
    (p₂.2.1.trans sz) _ (by simp [u₃,r₂,l]) (fun j m => bound j (List.mem_filter.mp m).1) apart l₂
  have at₃ : t₃.regs 84 = v := by rw [p₃.2.2.2 84 (by decide)];simp [u₃,at₂]
  have headSize : t₃.arrs 212 = u.arrs 212 :=
    (p₃.1 _ (by decide)).trans ((p₂.1 _ (by decide)).trans (p₁.1 _ (by decide)))
  have pBound : ptr (orderedIds n s sign v) < 2^w :=
    Nat.lt_of_le_of_lt (ptr_bound (fun j m => bound j ((row_perm n s sign v).mem_iff.mp m))) (by omega)
  have last := Exec.write (a := 212)
    (show (Expr.reg 84).eval w t₃ = some v by simp [at₃,show v < 2^w by omega])
    (show (Expr.reg 83).eval w t₃ = some (ptr (orderedIds n s sign v)) by
      rw [Expr.eval,r₃];exact checkWord_of_lt pBound)
    (by rw [headSize,cap.head];exact hv)
  refine ⟨_,_,(load u mem reg).seq ((exec_setc (by omega)).seq (x₁.seq (copy.seq (reset.seq
    (x₂.seq (pull.seq (x₃.seq last))))))),?_,?_,at₃,?_,?_,?_,?_⟩
  · rw [List.length_reverse] at f₂
    change _ ≤ 63*l.length+20
    simp only [Expr.cost_reg];omega
  · intro j hj
    rw [State.writeArr_arrs_ne _ _ _ (Nat.ne_of_lt (Nat.lt_trans hj (by decide : 210 < 212)))]
    exact p₃.same (by decide) mem₂ _ hj
  · constructor
    · rw [State.writeArr_arrs_ne _ _ _ (by decide),p₃.1 _ (by decide)]
      exact (congrArg List.length (p₂.1 210 (by decide))).trans (p₁.2.1.trans cap.temp)
    · rw [State.writeArr_arrs_ne _ _ _ (by decide)]
      exact p₃.2.1.trans (p₂.2.1.trans sz)
    · rw [State.writeArr_arrs_self,List.length_set,headSize,cap.head]
  · rw [State.writeArr_arrs_self,headSize]
  · rw [State.writeArr_arrs_ne _ _ _ (by decide)]
    exact l₃
  · intro j hj
    rw [State.writeArr_arrs_ne _ _ _ (by decide),p₃.2.2.1 _ hj]
    exact (p₂.2.2.1 j (by simpa using hj)).trans
      (congrArg (fun a => a[j]?) (p₁.1 211 (by decide)))

end DFlat.Ram.Flex
