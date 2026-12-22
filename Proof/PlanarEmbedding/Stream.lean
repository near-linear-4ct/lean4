module

public import Writer

/-! Stream a bundle: the targets on the left, one child edge, and
the targets on the right. Back edges have one event. -/

@[expose] public section
namespace DFlat.Ram.Flex
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam GraphMinor.LRPlanarity Undo

def cursorIndex (r : ℕ) := Expr.op .sub (.reg r) (.const 1)
def nextPtr (r src : ℕ) := Cmd.assign r (.read src (cursorIndex r))
def targetsLoop := Cmd.while (.reg 88) (.seq (emitDart 88 true) (nextPtr 88 215))
def tagExpr (side : Color) := Expr.op .add
  (.op .mul (.const 2) (.read Field.head.array (cursorIndex 82))) (.const (bit side))
def sendSide (side : Color) :=
  Cmd.seq (.assign 88 (.read 214 (tagExpr side))) targetsLoop
def sendOne : Cmd :=
  .ite (.read Field.tree.array (cursorIndex 82))
    (.seq (sendSide .left) (.seq (emitDart 82 false) (sendSide .right)))
    (emitDart 82 false)

variable {M w : ℕ} {a b u : State} {o : Links} {prev : Token} {i : ℕ}

theorem sameData.trans {c : State} (h : sameData a b) (g : sameData b c) : sameData a c :=
  fun i m => (h i m).trans (g i m)

theorem cursorEval {r : ℕ} (hw : 2*M+2 < 2^w) (hi : i < M) (reg : u.regs r = i+1) :
    (cursorIndex r).eval w u = some i := by
  have ptr : (Expr.reg r).eval w u = some (i+1) := by simp [reg,show i+1 < 2^w by omega]
  rw [cursorIndex,eval_op ptr (eval_const (show 1 < 2^w by omega))]
  simp [BinOp.raw,BinOp.eval,show i < 2^w by omega]

theorem streamSet (h : Stream M o prev a) {r v : ℕ} (p : r ≠ 90) (q : r ≠ 91) :
    Stream M o prev (a.setReg r v) :=
  ⟨⟨h.rot,h.face,h.cells⟩,h.size,by simp [Ne.symm p,h.pred],by simp [Ne.symm q,h.opposite]⟩

theorem targetsLoop_spec (hw : 2*M+2 < 2^w) (l : List ℕ) (chain : Chain l (u.arrs 215))
    (bound : ∀ i ∈ l, i < M) (atPtr : u.regs 88 = ptr l)
    (st : Stream M o prev u) :
    ∃ t k, Exec w targetsLoop u t k ∧ k ≤ 40*l.length+1 ∧
      Stream M (pair o prev (l.map revToken)) (last prev (l.map revToken)) t ∧
      sameData t u ∧ t.regs 82 = u.regs 82 ∧ t.regs 84 = u.regs 84 := by
  induction l generalizing u o prev with
  | nil =>
    have zero : u.regs 88 = 0 := atPtr
    exact ⟨_,_,Exec.while_false (show (Expr.reg 88).eval w u = some 0 by simp [zero]),
      by simp,st,fun _ _ => rfl,rfl,rfl⟩
  | cons i l ih =>
    have hi := bound _ (.head _)
    have h : u.regs 88 = i+1 := atPtr
    have cond : (Expr.reg 88).eval w u = some (i+1) := by simp [h,show i+1 < 2^w by omega]
    obtain ⟨v,run,wrote,mem,regs⟩ := emit_spec hw st h (by decide) hi.le true
    have tail : ∀ j ∈ l, j < M := fun _ m => bound _ (.tail _ m)
    have next : (v.arrs 215)[i]? = some (ptr l) := by
      rw [mem _ (by decide)]
      exact chain _ _ (List.suffix_refl _)
    have move : Exec w (nextPtr 88 215) v (v.setReg 88 (ptr l)) 5 :=
      Exec.assign (eval_read (cursorEval hw hi ((regs 88 (by decide) (by decide)).trans h)) next
        (Nat.lt_of_le_of_lt (ptr_bound tail) (by omega)))
    have rest : Chain l ((v.setReg 88 (ptr l)).arrs 215) := by
      rw [State.setReg_arrs,mem _ (by decide)];exact chain.tail
    obtain ⟨z,k,loop,cost,out,low,eq,root⟩ :=
      ih rest tail rfl (streamSet wrote (by decide) (by decide))
    exact ⟨_,_,Exec.while_true cond (by omega) (run.seq move) loop,by simp;omega,out,
      low.trans mem,eq.trans (regs 82 (by decide) (by decide)),root.trans (regs 84 (by decide) (by decide))⟩

variable {n : ℕ} [NeZero n] {s : Search} {sign : Arc n → Color} {G : SimpleGraph (Fin n)}
  {r : Fin n} {m : State}

structure Engine (w M : ℕ) (G : SimpleGraph (Fin n)) (s : Search)
    (sign : Arc n → Color) (r : Fin n) (a : State) : Prop where
  source : ∃ m, Context w M G s sign m ∧ TargetRows M s sign m a (hist s sign r)
  word : 2*M+2 < 2^w

theorem Engine.atTable (E : Engine w M G s sign r a) :
    Table M s sign (hist s sign r) (a.arrs 214) (a.arrs 215) :=
  E.source.elim fun _ m => m.2.table

theorem Engine.high (E : Engine w M G s sign r a) : 2*n+M+2 < 2^w :=
  E.source.elim fun _ m => m.1.hw

theorem Engine.limit (E : Engine w M G s sign r a) : s.edges.size ≤ M :=
  E.source.elim fun _ m => m.1.data.bound

theorem Engine.signRow (E : Engine w M G s sign r a) (v : Fin n) : Done s sign v.val a :=
  E.source.elim fun _ m => m.2.order v

theorem Engine.head (E : Engine w M G s sign r a) (hi : i < s.edges.size) :
    (a.arrs Field.head.array)[i]? = some (arcOfIdx n s i).2.val := by
  obtain ⟨m,ctx,t⟩ := E.source
  rw [t.mem _ (by decide),ctx.data.search.2.2.2.2.2.2.2.2.2.1.get (by simpa),
    ← (ctx.facts.record hi).2.1]
  simp [getElem!_pos s.edges i hi]

theorem Engine.tree (E : Engine w M G s sign r a) (hi : i < s.edges.size) :
    (a.arrs Field.tree.array)[i]? = some (s.edges[i]!).tree.toNat := by
  obtain ⟨m,ctx,t⟩ := E.source
  rw [t.mem _ (by decide),ctx.data.search.2.2.2.2.2.2.2.2.2.2.1.get (by simpa)]
  simp [getElem!_pos s.edges i hi]

theorem sendSide_spec (E : Engine w M G s sign r a) (hi : i < s.edges.size) (side : Color)
    (mem : sameData u a) (addr : u.regs 82 = i+1) (st : Stream M o prev u) :
    let l := incoming s sign r (arcOfIdx n s i).2 side
    ∃ t k, Exec w (sendSide side) u t k ∧ k ≤ 40*l.length+12 ∧
      Stream M (pair o prev l) (last prev l) t ∧
      sameData t a ∧ t.regs 82 = i+1 ∧ t.regs 84 = u.regs 84 := by
  have hw := E.high
  have max := E.limit
  let v := (arcOfIdx n s i).2
  let k := tag v side
  let l := group n s sign (hist s sign r) k
  have idx : (u.arrs Field.head.array)[i]? = some v.val := by
    rw [mem _ (by decide)];exact E.head hi
  have head := eval_read (cursorEval E.word (Nat.lt_of_lt_of_le hi max) addr) idx
    (show v.val < 2^w by omega)
  have dbl := (eval_op (bop := .mul) (eval_const (show 2 < 2^w by omega)) head).trans
    (show BinOp.eval w .mul 2 v.val = some (2*v.val) from checkWord_of_lt (by omega))
  have key : (tagExpr side).eval w u = some k := by
    rw [tagExpr,eval_op dbl (eval_const (Nat.lt_of_le_of_lt (bit_le side) (by omega)))]
    exact checkWord_of_lt (Nat.lt_trans (tag_bound _ _) (by omega))
  have data : (u.arrs 214)[k]? = some (ptr l) := by
    rw [mem _ (by decide)];exact E.atTable.head _ (tag_bound _ _)
  have init := Exec.assign (r := 88)
    (eval_read key data (Nat.lt_of_le_of_lt (E.atTable.fits k) (by omega)))
  let b := u.setReg 88 (ptr l)
  have chain : Chain l (b.arrs 215) := by
    rw [State.setReg_arrs,mem _ (by decide)]
    exact E.atTable.chain _ (tag_bound _ _)
  have bound : ∀ j ∈ l, j < M :=
    fun j m => E.atTable.bound j (List.mem_filter.mp (List.mem_reverse.mp m)).1
  obtain ⟨t,j,loop,tm,doneWriting,low,idx',v'⟩ :=
    targetsLoop_spec E.word _ chain bound rfl (streamSet st (by decide) (by decide))
  refine ⟨_,_,init.seq loop,?_,doneWriting,low.trans mem,idx'.trans addr,v'⟩
  change 10+j ≤ 40*(l.map revToken).length+12
  rw [List.length_map];omega

end DFlat.Ram.Flex
