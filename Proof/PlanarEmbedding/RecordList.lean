module

public import Push
public import GraphMinor.Compute.PlanarityRamSolveList

/-! A forward RAM routine reads the physical LR solver node chains.
Registers 18 and 19 hold the cursor and cutoff depth. For a list with
a chosen surviving reference it logs all erased nodes in stack order.
The node addresses and edge indices are distinct concepts. -/

@[expose] public section
namespace DFlat.Ram.Undo
open GraphMinor.Compute GraphMinor.LRPlanarity GraphMinor.Compute.PlanarityRam

def doneTest : Expr := .op .lt (.read Field.nodeDepth.array (.reg 18)) (.reg 19)
def stopList : Cmd := .assign 18 (.const 0)
def nextList : Cmd := .assign 18 (.read Field.nodeNext.array (.reg 18))
def readEdge : Cmd := .assign 24 (.read Field.nodeEdge.array (.reg 18))

def logList : Cmd :=
  .while (.reg 18) (.ite doneTest stopList (.seq readEdge (.seq push nextList)))

variable {M D w d ptr : ℕ} {mem : State} {ps : List ℕ} {l : List ReturnNode}

def sameMem (mem s : State) := ∀ a : ℕ, a < 200 → s.arrs a = mem.arrs a

private theorem ready (s : State) (atPtr : s.regs 18 = ptr) (cut : s.regs 19 = d)
    (hd : d < 2^w) (fit : 1 < 2^w) (hp : ptr < 2^w)
    {k : ℕ} (slot : (s.arrs Field.nodeDepth.array)[ptr]? = some k)
    (small : k < 2^w) :
    doneTest.eval w s = some (if k < d then 1 else 0) := by
  have p : (Expr.reg 18).eval w s = some ptr := by simp [atPtr,hp]
  have c : (Expr.reg 19).eval w s = some d := by simp [cut,hd]
  exact (eval_op (eval_read p slot small) c).trans (binop_lt fit)

theorem logList_spec (chain : NodeChain mem (M+1) ptr ps l) (words : Words D mem)
    (lim : D < 2^w) (hd : d < 2^w) (fit : M < 2^w) (large : 1 < 2^w)
    (ref : Ref) (inv : Bool)
    (safeBatch : safe M (prefixLog d ref inv l))
    (s : State) (p : List Instruction) (st : Stored M p s)
    (cap : Capacity M s) (same : sameMem mem s)
    (atPtr : s.regs 18 = ptr) (cut : s.regs 19 = d)
    (src : s.regs 25 = source M ⟨0,ref,inv⟩) (flag : s.regs 26 = sign ⟨0,ref,inv⟩)
    (room : (prefixLog d ref inv l).length+p.length ≤ M) :
    ∃ s' t, Exec w logList s s' t ∧
      t ≤ 24*(prefixLog d ref inv l).length + 8 ∧
      Stored M ((prefixLog d ref inv l).reverse ++ p) s' ∧
      Capacity M s' ∧ sameMem mem s' := by
  induction chain generalizing s p with
  | nil =>
    have test : (Expr.reg 18).eval w s = some 0 := by simp [atPtr]
    exact ⟨_,_,Exec.while_false test,by simp [prefixLog],by simpa [prefixLog] using st,cap,same⟩
  | @cons a b ps u us pos lt edge depth next rest ih =>
    have pa : a < 2^w := by omega
    have test : (Expr.reg 18).eval w s = some a := by simp [atPtr,pa]
    have val : u.depth < 2^w := Nat.lt_of_le_of_lt (words.get (by decide) (by decide) depth) lim
    have cond := ready s atPtr cut hd large pa
      (by rw [same _ (by decide)];exact depth : (s.arrs Field.nodeDepth.array)[a]? = some u.depth) val
    by_cases stop : u.depth < d
    · rw [ite_eq_left stop] at cond
      have halt := exec_setc (s := s) (dst := 18) (show 0 < 2^w by omega)
      have z : (Expr.reg 18).eval w (s.setReg 18 0) = some 0 := by simp
      have off : prefixLog d ref inv (u::us) = [] := by
        simp [prefixLog,erased,live,stop]
      refine ⟨_,_,Exec.while_true test (Nat.ne_of_gt pos)
        (Exec.ite_true cond (by decide) halt) (Exec.while_false z),?_,?_,cap,same⟩
      · rw [off]; decide
      · simpa [off,Stored] using st
    · rw [ite_eq_right stop] at cond
      let inst : Instruction := ⟨u.edge,ref,inv⟩
      have log : prefixLog d ref inv (u::us) = inst :: prefixLog d ref inv us := by
        simp [prefixLog,erased,live,stop,inst]
      rw [log] at safeBatch room ⊢
      obtain ⟨dst,ok⟩ := safeBatch inst (.head _)
      let temp := s.setReg 24 u.edge
      have get : Exec w readEdge s temp 3 := Exec.assign
        (eval_read test (by rw [same _ (by decide)]; exact edge)
          (Nat.lt_trans dst fit))
      obtain ⟨t,put,cap',st',kept,mem'⟩ := push_spec (a := inst) (s := temp)
        fit (show p.length < M by simp only [List.length_cons] at room; omega)
        cap (by simpa [Stored,temp] using st) (by simp [loaded,temp,inst,src,flag];exact ⟨rfl,rfl⟩) dst ok
      have tmem : sameMem mem t := fun i h => (mem' i h).trans (same i h)
      have tt : (Expr.reg 18).eval w t = some a := by rw [Expr.eval,kept 18 (by decide)]; exact test
      have pnext : b < 2^w := Nat.lt_of_le_of_lt (words.get (by decide) (by decide) next) lim
      have advance : Exec w nextList t (t.setReg 18 b) 3 :=
        Exec.assign (eval_read tt (by rw [tmem _ (by decide)];exact next) pnext)
      have move := get.seq (put.seq advance)
      obtain ⟨s',cost,loop,time,finalLog,cap'',sm⟩ := ih
        (fun i h => safeBatch i (.tail _ h)) (t.setReg 18 b) (inst::p)
        (by simpa [Stored] using st') cap' tmem (by simp)
        (by simp [kept 19 (by decide),temp,cut])
        (by simp [kept 25 (by decide),temp,src])
        (by simp [kept 26 (by decide),temp,flag])
        (by simp only [List.length_cons] at room ⊢; omega)
      exact ⟨s',_,Exec.while_true test (Nat.ne_of_gt pos) (Exec.ite_false cond move) loop,
        by simp only [List.length_cons,doneTest,Expr.cost_op,Expr.cost_reg,Expr.cost_read]; omega,
        by simpa using finalLog,cap'',sm⟩

/-- Search the same prefix for the first surviving representative.
A null result leaves the caller's default unchanged. -/
def probe : Cmd := .while (.reg 18) (.ite doneTest
    (.seq (.assign 25 (.read Field.nodeEdge.array (.reg 18))) stopList) nextList)

theorem probe_spec (chain : NodeChain mem (M+1) ptr ps l) (words : Words D mem)
    (lim : D < 2^w) (hd : d < 2^w) (fit : M < 2^w) (large : 1 < 2^w)
    (s : State) (same : sameMem mem s)
    (atPtr : s.regs 18 = ptr) (cut : s.regs 19 = d) :
    ∃ s' t, Exec w probe s s' t ∧ t ≤ 8*(l.takeWhile (erased d)).length + 11 ∧
      s'.regs 25 = ((l.find? (live d)).map ReturnNode.edge).getD (s.regs 25) := by
  induction chain generalizing s with
  | nil =>
    have test : (Expr.reg 18).eval w s = some 0 := by simp [atPtr]
    exact ⟨_,_,Exec.while_false test,by simp,rfl⟩
  | @cons a b ps u us pos lt edge depth next rest ih =>
    have pa : a < 2^w := by omega
    have test : (Expr.reg 18).eval w s = some a := by simp [atPtr,pa]
    have val : u.depth < 2^w := Nat.lt_of_le_of_lt (words.get (by decide) (by decide) depth) lim
    have cond := ready s atPtr cut hd large pa
      (by rw [same _ (by decide)];exact depth : (s.arrs Field.nodeDepth.array)[a]? = some u.depth) val
    by_cases stop : u.depth < d
    · rw [ite_eq_left stop] at cond
      have hv : u.edge < 2^w := Nat.lt_of_le_of_lt (words.get (by decide) (by decide) edge) lim
      have get := Exec.assign (r := 25) (eval_read test
        (show (s.arrs Field.nodeEdge.array)[a]? = some u.edge by rw [same _ (by decide)];exact edge) hv)
      have halt := exec_setc (s := s.setReg 25 u.edge) (dst := 18) (show 0 < 2^w by omega)
      have z : (Expr.reg 18).eval w ((s.setReg 25 u.edge).setReg 18 0) = some 0 := by simp
      exact ⟨_,_,Exec.while_true test (Nat.ne_of_gt pos)
        (Exec.ite_true cond (by decide) (get.seq halt)) (Exec.while_false z),
        by simp [doneTest,erased,live,stop],by simp [live,stop]⟩
    · rw [ite_eq_right stop] at cond
      have nextSmall := Nat.lt_of_le_of_lt (words.get (by decide) (by decide) next) lim
      have advance : Exec w nextList s (s.setReg 18 b) 3 :=
        Exec.assign (eval_read test (by rw [same _ (by decide)];exact next) nextSmall)
      obtain ⟨s',t,loop,time,res⟩ := ih (s.setReg 18 b) same (by simp) (by simp [cut])
      exact ⟨_,_,Exec.while_true test (Nat.ne_of_gt pos) (Exec.ite_false cond advance) loop,
        by simp [doneTest,erased,live,stop] at *; omega,by simpa [live,stop] using res⟩

end DFlat.Ram.Undo
