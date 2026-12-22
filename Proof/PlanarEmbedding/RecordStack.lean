module

public import RecordBlock

/-! The block-stack recorder scans only whole disappearing blocks
followed by at most one partially trimmed block. -/

@[expose] public section
namespace DFlat.Ram.Undo
open GraphMinor.Compute GraphMinor.LRPlanarity GraphMinor.Compute.PlanarityRam

/-- Register 15 points at the top block. -/
def finishBlock : Cmd :=
  .ite (.op .eq (.reg 25) (.reg 27)) (.assign 15 (.read Field.blockBelow.array (.reg 15)))
    (.assign 15 (.const 0))

def stackBody : Cmd :=
  .seq (.assign 17 (.read Field.blockLeftFirst.array (.reg 15)))
    (.seq (.assign 16 (.read Field.blockRightFirst.array (.reg 15))) (.seq logBlock finishBlock))

def logStack := Cmd.while (.reg 15) stackBody

private theorem logBlock_ref {s t : State} {w k : ℕ} (e : Exec w logBlock s t k)
    {M D d lf rf : ℕ} {mem : State} {ls rs : List ℕ} {q : Block}
    (lc : NodeChain mem (M+1) lf ls q.left)
    (rc : NodeChain mem (M+1) rf rs q.right)
    (words : Words D mem) (lim : D < 2^w) (hd : d < 2^w) (fit : M < 2^w)
    (large : 1 < 2^w) (valid : ∀ b ∈ q.nodes, b.edge < M)
    (same : sameMem mem s) (i : Inputs M d lf rf s) :
    t.regs 25 = source M ⟨0,reference d q,false⟩ := by
  obtain ⟨_,_,choose,_,src,_⟩ := chooseRef_spec lc rc words lim hd fit large valid s same i
  cases e with
  | seq a b =>
    rw [b.regs_eq_of_not_mem_writtenRegs (by decide),(a.deterministic choose).1]
    exact src

private theorem nonempty {l : List ReturnNode} {d : ℕ}
    (non : l ≠ []) (absent : l.find? (live d) = none) :
    0 < (l.takeWhile (erased d)).length := by
  cases l with
  | nil => contradiction
  | cons u l =>
    have h := List.find?_eq_none.mp absent u (.head _)
    have e : erased d u = true := by simp [erased,h]
    simp [e]

theorem scan_eq_cons (d : ℕ) (q : Block) (qs : List Block) :
    scan d (q::qs) = blockBatch d q ++
      if (reference d q).isSome then [] else scan d qs := rfl

theorem logStack_spec {M D d w start : ℕ} {mem : State} {bs ns : List ℕ} {qs : List Block}
    (chain : BlockChain mem (M+1) start bs ns qs) (words : Words D mem)
    (lim : D < 2^w) (hd : d < 2^w) (fit : M < 2^w) (large : 1 < 2^w)
    (valid : ∀ q ∈ qs, q.nodes ≠ [] ∧ ∀ b ∈ q.nodes, b.edge < M)
    (s : State) (same : sameMem mem s) (top : s.regs 15 = start) (cut : s.regs 19 = d)
    (count : s.regs 27 = M) (p : List Instruction) (st : Stored M p s) (cap : Capacity M s)
    (room : (scan d qs).length+p.length ≤ M) :
    ∃ s' t, Exec w logStack s s' t ∧ t ≤ 112*(scan d qs).length+80 ∧
      Stored M ((scan d qs).reverse ++ p) s' ∧ Capacity M s' ∧ sameMem mem s' := by
  induction chain generalizing s p with
  | nil =>
    have test : (Expr.reg 15).eval w s = some 0 := by simp [top]
    exact ⟨_,_,Exec.while_false test,by simp [scan],by simpa [scan] using st,cap,same⟩
  | @cons ptr below lf ll rf rl bs ns la ra q qs pos bound left _ right _ next l r rest ih =>
    have test : (Expr.reg 15).eval w s = some ptr := by simp [top,show ptr < 2^w by omega]
    have lFit := Nat.lt_of_le_of_lt (words.get (by decide) (by decide) left) lim
    have rFit := Nat.lt_of_le_of_lt (words.get (by decide) (by decide) right) lim
    have first := Exec.assign (r := 17) (eval_read test (a := Field.blockLeftFirst.array)
      (by rw [same _ (by decide)];exact left) lFit)
    have second := Exec.assign (r := 16) (eval_read
      (show (Expr.reg 15).eval w (s.setReg 17 lf) = some ptr from test)
      (a := Field.blockRightFirst.array) (by simp [same _ (show Field.blockRightFirst.array < 200 by decide),right])
      rFit)
    let u := (s.setReg 17 lf).setReg 16 rf
    have args : Inputs M d lf rf u := by constructor <;> simp [u,count,cut]
    rw [scan_eq_cons] at room ⊢
    have space : (blockBatch d q).length+p.length ≤ M := by rw [List.length_append] at room;omega
    obtain ⟨a,k,go,tm,log,cap',mem'⟩ := logBlock_spec l.1 r.1 words lim hd fit large
      (valid _ (.head _)).2 u same args p (by simpa [u,Stored] using st) cap space
    have ref := logBlock_ref go l.1 r.1 words lim hd fit large (valid _ (.head _)).2 same args
    have a15 : a.regs 15 = ptr := by rw [go.regs_eq_of_not_mem_writtenRegs (by decide)]; exact top
    have a19 : a.regs 19 = d := by rw [go.regs_eq_of_not_mem_writtenRegs (by decide)];exact cut
    have a27 : a.regs 27 = M := by rw [go.regs_eq_of_not_mem_writtenRegs (by decide)];exact count
    have limit : (Expr.reg 27).eval w a = some M := by simp [a27,fit]
    cases src : reference d q with
    | some pair =>
      obtain ⟨j,b⟩ := pair
      obtain ⟨node,m,rfl,_⟩ := ref_in q d j b src
      have lt := (valid _ (.head _)).2 node m
      rw [src] at ref
      change a.regs 25 = node.edge at ref
      have sel : (Expr.reg 25).eval w a = some node.edge := by simp [ref,Nat.lt_trans lt fit]
      have cond := (eval_op (bop := .eq) sel limit).trans (binop_eq large)
      rw [ite_eq_right (Nat.ne_of_lt lt)] at cond
      have stop : Exec w finishBlock a (a.setReg 15 0) 5 :=
        Exec.ite_false cond (exec_setc (by omega))
      have body : Exec w stackBody s (a.setReg 15 0) (3+(3+(k+5))) :=
        first.seq (second.seq (go.seq stop))
      have term := Exec.while_false (body := stackBody)
        (show (Expr.reg 15).eval w (a.setReg 15 0) = some 0 by simp)
      exact ⟨_,_,Exec.while_true test (Nat.ne_of_gt pos) body term,by simp;omega,
        by simpa [Stored] using log,cap',mem'⟩
    | none =>
      rw [src] at ref
      change a.regs 25 = M at ref
      have sel : (Expr.reg 25).eval w a = some M := by simp [ref,fit]
      have cond := (eval_op (bop := .eq) sel limit).trans (binop_eq large)
      rw [ite_eq_left rfl] at cond
      have fitNext := Nat.lt_of_le_of_lt (words.get (by decide) (by decide) next) lim
      have read : (Expr.reg 15).eval w a = some ptr := by simp [a15,show ptr < 2^w by omega]
      have advance : Exec w finishBlock a (a.setReg 15 below) 6 :=
        Exec.ite_true cond (by decide) (Exec.assign
          (eval_read read (by rw [mem' _ (by decide)];exact next) fitNext))
      have body : Exec w stackBody s (a.setReg 15 below) (3+(3+(k+6))) :=
        first.seq (second.seq (go.seq advance))
      have non : 0 < (blockBatch d q).length := by
        have nq := (valid q (.head _)).1
        have noL : q.left.find? (live d) = none := by
          unfold reference at src
          split at src
          · contradiction
          · assumption
        have noR : q.right.find? (live d) = none := by
          simpa [reference,noL] using src
        rw [blockBatch,List.length_append,prefixLog,prefixLog,List.length_map,List.length_map]
        by_cases ne : q.left = []
        · have := nonempty (l := q.right) (by simpa [Block.nodes,ne] using nq) noR
          omega
        · have := nonempty ne noL
          omega
      simp only [src,Option.isSome_none,Bool.false_eq_true,↓reduceIte,List.length_append] at room
      obtain ⟨a',time,loop,cost,data,cap'',mem''⟩ := ih
        (fun _ m => valid _ (.tail _ m)) (a.setReg 15 below) mem' (by simp)
        (by simp [a19]) (by simp [a27]) ((blockBatch d q).reverse ++ p)
        (by simpa [Stored] using log) cap' (by simp only [List.length_append,List.length_reverse];omega)
      exact ⟨_,_,Exec.while_true test (Nat.ne_of_gt pos) body loop,by simp;omega,
        by simpa using data,cap'',mem''⟩

end DFlat.Ram.Undo
