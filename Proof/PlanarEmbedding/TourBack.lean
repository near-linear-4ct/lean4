module

public import TourStep

@[expose] public section
namespace DFlat.Ram.Flex
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam GraphMinor.LRPlanarity
open GraphMinor.LRPlanarity.SearchTree Undo

variable {n : ℕ} [NeZero n] {M w : ℕ} {s : Search} {m a b : State} {sign : Arc n → Color}
  {G : SimpleGraph (Fin n)} {v : Fin n} {history l : List ℕ} {i : ℕ}

theorem target_step (ctx : Context w M G s sign m)
    (h : Cursor M m s sign v (i+1) history a)
    (part : (i::l).IsSuffix (RowsAt s sign v)) (no : (s.edges[i]!).tree = false)
    (fresh : i ∉ history) :
    ∃ b, Segment w a b 40 ∧ Cursor M m s sign v (ptr l) (history++[i]) b := by
  obtain ⟨hi,src⟩ := ((ctx.facts.row sign v).2 i).mp (part.subset (.head _))
  let e := arcOfIdx n s i
  let u := e.2
  let child := routeTo (s.forest n) e
  let k := keyAt n s sign i
  have hw := ctx.hw
  have bound := ctx.data.bound
  have back := (((ctx.facts.record hi).2.2).resolve_left
    (fun p => Bool.noConfusion (p.1.symm.trans no))).2
  obtain ⟨p,anc⟩ := route_spec (s.forest n) back
  have slot : (a.arrs 213)[u.val]? = some child.val :=
    h.spine u child p (src ▸ anc)
  have kt : k < 2*n := tag_bound _ _
  let x := (a.setReg 81 i).setReg 86 u.val
  obtain ⟨dt,ex,tm⟩ := readSide_spec ctx.data (w := w) (by omega) hi x h.mem rfl
  let y := x.setReg 80 (bit (sign e))
  have reg : (Expr.reg 86).eval w y = some u.val := by simp [y,x,show u.val < 2^w by omega]
  have r80 : (Expr.reg 80).eval w y = some (bit (sign e)) := by
    simp [y,Nat.lt_of_le_of_lt (bit_le _) (show 1 < 2^w by omega)]
  have mult : (Expr.op .mul (.const 2) (.read 213 (.reg 86))).eval w y = some (2*child.val) := by
    rw [eval_op (eval_const (show 2 < 2^w by omega))
      (eval_read reg (show (y.arrs 213)[u.val]? = some child.val from slot) (by omega))]
    exact checkWord_of_lt (by omega)
  have code : (Expr.op .add (.op .mul (.const 2) (.read 213 (.reg 86))) (.reg 80)).eval w y =
      some k := by
    rw [eval_op mult r80]
    exact checkWord_of_lt (show k < 2^w by omega)
  let z := y.setReg 87 k
  have saveK := Exec.assign (r := 87) code
  have pos : (Expr.reg 87).eval w z = some k := by simp [z,show k < 2^w by omega]
  let old := ptr (group n s sign history k)
  have addr : old < 2^w := Nat.lt_of_le_of_lt (h.table.fits k) (by omega)
  have link := Exec.write (a := 215) (show (Expr.reg 81).eval w z = some i by
    simp [z,y,x,show i < 2^w by omega]) (eval_read (a := 214) pos (h.table.head k kt) addr)
    (by change i < (a.arrs 215).length;rw [h.table.lSize];omega)
  let z' := z.writeArr 215 i old
  have setHead := Exec.write (a := 214)
    (show (Expr.reg 87).eval w z' = some k from pos)
    (show (Expr.reg 82).eval w z' = some (i+1) by simp [z',z,y,x,h.atP,show i+1 < 2^w by omega])
    (by change k < (a.arrs 214).length;rw [h.table.hSize];exact kt)
  let z'' := z'.writeArr 214 k (i+1)
  have adv := Exec.assign (r := 82) (eval_read
    (show (Expr.reg 81).eval w z'' = some i by simp [z'',z',z,y,x,show i < 2^w by omega])
    (show (z''.arrs 211)[i]? = some (ptr l) by simp [z'',z',z,y,x];exact h.tail part)
    (ctx.tailBound part))
  have body : Exec w storeTarget x (z''.setReg 82 (ptr l)) (dt+(7+(4+(3+3)))) :=
    ex.seq (saveK.seq (link.seq (setHead.seq adv)))
  have cond := h.treeRead ctx hi
  rw [no] at cond
  refine ⟨_,(h.next ctx hi _ _ (Exec.ite_false cond body)).le
    (by simp only [Expr.cost_read,Expr.cost_reg];omega),?_,?_,?_,?_,?_,?_,rfl⟩
  · intro j hj
    have ne : j ≠ 214 := Nat.ne_of_lt (Nat.lt_trans hj (by decide : 210 < 214))
    have ne' : j ≠ 215 := Nat.ne_of_lt (Nat.lt_trans hj (by decide : 210 < 215))
    simp [z'',z',z,y,x,ne,ne',h.mem j hj]
  · intro t
    simpa [Done,z'',z',z,y,x] using h.order t
  · simp [z'',z',z,y,x,h.capacity]
  · simpa [z'',z',z,y,x] using h.spine
  · simp only [z'',z',z,y,x,State.setReg_arrs,State.writeArr_arrs_self,
      State.writeArr_arrs_ne _ _ _ (show 215 ≠ 214 by decide),
      State.writeArr_arrs_ne _ _ _ (show 214 ≠ 215 by decide)]
    exact h.table.push (Nat.lt_of_lt_of_le hi bound) fresh
  · simp [z'',z',z,y,x,h.atV]

end DFlat.Ram.Flex
