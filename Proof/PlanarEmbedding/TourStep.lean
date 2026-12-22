module

public import Tour

@[expose] public section
namespace DFlat.Ram.Flex
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam GraphMinor.LRPlanarity
open GraphMinor.LRPlanarity.SearchTree Undo

variable {n : ℕ} [NeZero n] {M w : ℕ} {s : Search} {m a b : State} {sign : Arc n → Color}
  {G : SimpleGraph (Fin n)} {v : Fin n} {history l : List ℕ} {i : ℕ}

theorem Cursor.tail (h : Cursor M m s sign v (i+1) history a)
    (part : (i::l).IsSuffix (RowsAt s sign v)) :
    (a.arrs 211)[i]? = some (ptr l) := (h.order v).2 _ _ part

theorem Context.tailBound (ctx : Context w M G s sign m)
    (part : (i::l).IsSuffix (RowsAt s sign v)) : ptr l < 2^w := by
  have := ctx.hw
  have lim := ctx.data.bound
  have incl : ∀ j ∈ l, j < s.edges.size :=
    fun j m => (((ctx.facts.row sign v).2 j).mp (part.subset (.tail _ m))).1
  exact Nat.lt_of_le_of_lt (ptr_bound incl) (by omega)

theorem descend_step (ctx : Context w M G s sign m)
    (h : Cursor M m s sign v (i+1) history a)
    (part : (i::l).IsSuffix (RowsAt s sign v))
    (yes : (s.edges[i]!).tree = true) :
    let u := (arcOfIdx n s i).2
    ∃ b, Segment w a b 24 ∧ Cursor M m s sign u (ptr (RowsAt s sign u)) history b := by
  intro u
  obtain ⟨hi,src⟩ := ((ctx.facts.row sign v).2 i).mp (part.subset (.head _))
  have hw := ctx.hw
  have lim := ctx.data.bound
  have parent : (s.forest n).parent u = some v := by
    rcases (ctx.facts.record hi).2.2 with ⟨_,p,_⟩|⟨no,_⟩
    · exact p.trans (congrArg some src)
    · exact Bool.noConfusion (no.symm.trans yes)
  let x := (a.setReg 81 i).setReg 86 u.val
  have y : (Expr.reg 86).eval w x = some u.val := by simp [x,show u.val < 2^w by omega]
  have put := Exec.write (a := 213)
    (show (Expr.reg 85).eval w x = some v.val by simp [x,h.atV,show v.val < 2^w by omega])
    y (show v.val < (x.arrs 213).length by change _ < (a.arrs 213).length;rw [h.capacity];exact v.isLt)
  let t := x.writeArr 213 v.val u.val
  have mv := Exec.assign (r := 85) (show (Expr.reg 86).eval w t = some u.val from y)
  let z := t.setReg 85 u.val
  have size : ptr (RowsAt s sign u) < 2^w := by
    have bound : ∀ j ∈ RowsAt s sign u, j < s.edges.size :=
      fun j m => (((ctx.facts.row sign u).2 j).mp m).1
    exact Nat.lt_of_le_of_lt (ptr_bound bound) (by omega)
  have get := Exec.assign (r := 82) (eval_read (show (Expr.reg 86).eval w z = some u.val by
    simp [z,t,x,show u.val < 2^w by omega]) (show (z.arrs 212)[u.val]? =
      some (ptr (RowsAt s sign u)) by simp [z,t,x];exact (h.order u).1) size)
  let r := z.setReg 82 (ptr (RowsAt s sign u))
  have body : Exec w descend x r 8 := put.seq (mv.seq get)
  have cond := h.treeRead ctx hi
  rw [yes] at cond
  refine ⟨r,(h.next ctx hi _ _ (Exec.ite_true cond (by decide) body)).le (by decide),
    ?_,?_,?_,?_,?_,?_,?_⟩
  · intro j hj
    simp only [r,z,t,x,State.setReg_arrs,State.writeArr_arrs_ne _ _ _
      (Nat.ne_of_lt (Nat.lt_trans hj (by decide : 210 < 213)))]
    exact h.mem j hj
  · intro v
    simp only [Done,r,z,t,x,State.setReg_arrs,State.writeArr_arrs_ne _ _ _
      (show 212 ≠ 213 by decide),State.writeArr_arrs_ne _ _ _ (show 211 ≠ 213 by decide)]
    exact h.order v
  · simp [r,z,t,x,h.capacity]
  · simp only [r,z,t,x,State.setReg_arrs,State.writeArr_arrs_self]
    exact down ctx.facts.dfs parent h.capacity h.spine
  · simpa [r,z,t,x] using h.table
  · simp [r,z]
  · simp [r]

theorem ascend_step (ctx : Context w M G s sign m)
    (h : Cursor M m s sign (arcOfIdx n s i).2 0 history a)
    (part : (i::l).IsSuffix (RowsAt s sign v)) (yes : (s.edges[i]!).tree = true) :
    ∃ b, Segment w a b 16 ∧ Cursor M m s sign v (ptr l) history b := by
  obtain ⟨hi,src⟩ := ((ctx.facts.row sign v).2 i).mp (part.subset (.head _))
  let u := (arcOfIdx n s i).2
  have hw := ctx.hw
  have lim := ctx.data.bound
  have tree := ((ctx.facts.record hi).2.2).resolve_right
    (fun p => Bool.noConfusion (p.1.symm.trans yes))
  have par : (s.forest n).parent u = some v := tree.2.1.trans (congrArg some src)
  have ptag : s.parent[u.val]?.join = some v.val := by
    obtain ⟨_,_,inv,_,_⟩ := ctx.facts.valid
    exact (inv.forest_parent_some_iff _ _).mp par
  have cond := h.condition ctx (Nat.zero_le _)
  rw [ptag] at cond
  have pp : (a.arrs Field.parent.array)[u.val]? = some (v.val+1) := by
    have size := ctx.data.search.2.1
    rw [h.mem _ (by decide),ctx.data.search.2.2.2.2.2.2.1.get (by simp [size])]
    simp only [List.getElem_map,Array.getElem_toList]
    rw [Array.getElem?_eq_getElem (by simp [size] : u.val < s.parent.size)] at ptag
    rw [show s.parent[u.val]'(by simp [size]) = some v.val from ptag]; rfl
  have pe : (a.arrs Field.parentEdge.array)[u.val]? = some (i+1) := by
    have size := ctx.data.search.2.2.1
    rw [h.mem _ (by decide),ctx.data.search.2.2.2.2.2.2.2.1.get (by simp [size])]
    have etag : s.parentEdge[u.val]?.join = some i := tree.2.2
    simpa [optionWord,Array.getElem?_eq_getElem (show u.val < s.parentEdge.size by simp [size])] using
      congrArg optionWord etag
  have r : (Expr.reg 85).eval w a = some u.val := by
    rw [Expr.eval,h.atV]; exact checkWord_of_lt (show u.val < 2^w by omega)
  have id : resumeId.eval w a = some i := by
    rw [resumeId,eval_op (eval_read r pe (by omega)) (eval_const (show 1 < 2^w by omega))]
    simp [BinOp.eval,BinOp.raw,show i < 2^w by omega]
  have first := Exec.assign (r := 82) (eval_read (a := 211) id
    ((h.order v).2 _ _ part) (ctx.tailBound part))
  let y := a.setReg 82 (ptr l)
  have second : Exec w (.assign 85 (.op .sub parentWord (.const 1))) y (y.setReg 85 v.val) 5 := by
    apply Exec.assign
    have parent : parentWord.eval w y = some (v.val+1) :=
      eval_read (show (Expr.reg 85).eval w y = some u.val from r) pp (by omega)
    rw [eval_op parent (eval_const (show 1 < 2^w by omega))]
    simp [BinOp.eval,BinOp.raw,show v.val < 2^w by omega]
  have body : Exec w tourBody a (y.setReg 85 v.val) 12 :=
    Exec.ite_false (by simp [h.atP]) (first.seq second)
  exact ⟨_,(Segment.step cond (by simp [optionWord]) body).le (by decide),
    h.mem,h.order,h.capacity,up par h.spine,h.table,rfl,rfl⟩

end DFlat.Ram.Flex
