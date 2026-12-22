module

public import GraphMinor.Compute.PlanarityRamSolveVertex
public import GraphMinor.LRPlanarity.DefsSummary

/-! Constant-time lookup of a maximum-depth representative in the
physical block stack after trimming. -/

@[expose] public section
namespace DFlat.Ram.Flex
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam GraphMinor.LRPlanarity

def firstMax (s : Summary) : ReturnNode :=
  match s.blocks with
  | [] => s.anchor.headD default
  | q::_ =>
    match q.left, q.right with
    | a::_, b::_ => if a.depth < b.depth then b else a
    | a::_, [] => a
    | [], b::_ => b
    | [], [] => default

def hint (M : ℕ) : Option Summary → ℕ
  | none => M
  | some s => (firstMax s).edge

def headPtr : Expr := .read Field.summaryFirst.array (.reg 57)
def topPtr : Expr := .read Field.summaryTop.array (.reg 57)
def lptr : Expr := .read Field.blockLeftFirst.array topPtr
def rptr : Expr := .read Field.blockRightFirst.array topPtr
def chooseRight : Expr :=
  .op .lt (.read Field.nodeDepth.array lptr) (.read Field.nodeDepth.array rptr)

def save (loc : Expr) : Cmd := .write 203 (.reg 56) (.read Field.nodeEdge.array loc)

def saveBlock : Cmd :=
  .ite lptr (.ite rptr (.ite chooseRight (save rptr) (save lptr)) (save lptr)) (save rptr)

def peek : Cmd :=
  .ite (.reg 57) (.ite topPtr saveBlock (save headPtr)) (.write 203 (.reg 56) (.reg 27))

variable {w M D N : ℕ} {s : State}

private theorem save_one {a : Expr} {p : ℕ} {u : ReturnNode} {l : List ReturnNode} {ps : List ℕ}
    (words : Words D s) (lim : D < 2^w) (base : a.eval w s = some p)
    (chain : NodeChain s (M+1) p ps (u::l))
    (slot : s.regs 56 < (s.arrs 203).length) (pos : s.regs 56 < 2^w) :
    Exec w (save a) s (s.writeArr 203 (s.regs 56) u.edge) (a.cost+3) := by
  cases chain with
  | cons _ _ edge _ _ _ =>
    simpa only [save,Nat.reduceAdd,Expr.cost_read,Expr.cost_reg,Nat.add_comm 1 (a.cost+1),Nat.add_assoc] using
      Exec.write (eval_reg pos) (eval_read base edge
     (Nat.lt_of_le_of_lt (words.get (by decide) (by decide) edge) lim)) slot

private theorem depth_one {a : Expr} {p : ℕ} {u : ReturnNode} {l : List ReturnNode} {ps : List ℕ}
    (words : Words D s) (lim : D < 2^w) (base : a.eval w s = some p)
    (chain : NodeChain s (M+1) p ps (u::l)) :
    (Expr.read Field.nodeDepth.array a).eval w s = some u.depth := by
  cases chain with
  | cons _ _ _ depth _ _ =>
    exact eval_read base depth (Nat.lt_of_le_of_lt (words.get (by decide) (by decide) depth) lim)

private theorem save_block {q : Block} {qs : List Block} {ls rs : List ℕ} {lf rf : ℕ}
    (words : Words D s) (lim : D < 2^w) (large : 1 < 2^w)
    (left : lptr.eval w s = some lf) (right : rptr.eval w s = some rf)
    (lc : NodeChain s (M+1) lf ls q.left) (rc : NodeChain s (M+1) rf rs q.right)
    (slot : s.regs 56 < (s.arrs 203).length) (pos : s.regs 56 < 2^w)
    (t : Summary) (eq : t.blocks = q::qs) (non : q.nodes ≠ []) :
    ∃ k, Exec w saveBlock s (s.writeArr 203 (s.regs 56) (firstMax t).edge) k ∧ k ≤ 22 := by
  rw [firstMax,eq]
  dsimp only
  rw [Block.nodes] at non
  have ln := lc.first_eq_zero_iff
  have rn := rc.first_eq_zero_iff
  cases l : q.left with
  | nil =>
    rw [ln.mpr l] at left
    cases r : q.right with
    | nil => simp [l,r] at non
    | cons a as =>
      rw [r] at rc
      exact ⟨_,Exec.ite_false left (save_one words lim right rc slot pos),by decide⟩
  | cons a as =>
    have lp : lf ≠ 0 := fun h => by have := ln.mp h;rw [l] at this;contradiction
    rw [l] at lc
    cases r : q.right with
    | nil =>
      rw [rn.mpr r] at right
      exact ⟨_,Exec.ite_true left lp (Exec.ite_false right (save_one words lim left lc slot pos)),by decide⟩
    | cons b bs =>
      have rp : rf ≠ 0 := fun h => by have := rn.mp h;rw [r] at this;contradiction
      rw [r] at rc
      have cond : chooseRight.eval w s = some (if a.depth < b.depth then 1 else 0) :=
        (eval_op (depth_one words lim left lc) (depth_one words lim right rc)).trans (binop_lt large)
      dsimp only
      by_cases d : a.depth < b.depth
      · rw [ite_eq_left d] at cond ⊢
        exact ⟨_,Exec.ite_true left lp (Exec.ite_true right rp
          (Exec.ite_true cond (by decide) (save_one words lim right rc slot pos))),by decide⟩
      · rw [ite_eq_right d] at cond ⊢
        exact ⟨_,Exec.ite_true left lp (Exec.ite_true right rp
          (Exec.ite_false cond (save_one words lim left lc slot pos))),by decide⟩

theorem peek_spec {results : Array (Option Summary)} {cur : Option Summary}
    (rep : RepAt s N M results cur (s.regs 57))
    (healthy : ∀ t, cur = some t → t.Valid)
    (words : Words D s) (lim : D < 2^w) (large : 1 < 2^w) (fit : M < 2^w)
    (size : s.regs 27 = M) (slot : s.regs 56 < (s.arrs 203).length) (pos : s.regs 56 < 2^w) :
    ∃ k, Exec w peek s (s.writeArr 203 (s.regs 56) (hint M cur)) k ∧ k ≤ 25 := by
  obtain ⟨ptr,⟨bs,ns,pool⟩,e,_,_⟩ := rep
  have atN := pool.1 N (by omega)
  rw [e,slotOf_self] at atN
  have le := atN.ptr_lt
  have hdr := eval_reg (show s.regs 57 < 2^w by omega)
  generalize bs N = blocks at atN
  generalize ns N = nodes at atN
  cases cur with
  | none =>
    have zero : s.regs 57 = 0 := atN.1
    rw [zero] at hdr
    exact ⟨_,Exec.ite_false hdr (Exec.write (eval_reg pos)
      (show (Expr.reg 27).eval w s = some M by rw [Expr.eval,size]; exact checkWord_of_lt fit) slot),by decide⟩
  | some t =>
    obtain ⟨nz,_,_,a,_,top,_,_,anchor,_,header,head,blocks,_,_,_⟩ := atN
    have yes := Nat.ne_of_gt nz
    have topOk : topPtr.eval w s = some top :=
      eval_read hdr header (Nat.lt_of_le_of_lt (words.get (by decide) (by decide) header) lim)
    have ok := healthy t rfl
    cases eq : t.blocks with
    | nil =>
      rw [eq] at blocks
      have z : top = 0 := by cases blocks; rfl
      rw [z] at topOk
      have first : headPtr.eval w s = some a :=
        eval_read hdr anchor (Nat.lt_of_le_of_lt (words.get (by decide) (by decide) anchor) lim)
      have ch := head.1
      cases h : t.anchor with
      | nil => exact False.elim (ok.1 h)
      | cons x xs =>
        rw [h] at ch
        rw [hint,firstMax,eq,h]
        exact ⟨_,Exec.ite_true hdr yes (Exec.ite_false topOk (save_one words lim first ch slot pos)),by decide⟩
    | cons q qs =>
      rw [eq] at blocks
      cases blocks with
      | cons positive _ left _ right _ _ lc rc _ =>
        have el := eval_read topOk left (Nat.lt_of_le_of_lt (words.get (by decide) (by decide) left) lim)
        have er := eval_read topOk right (Nat.lt_of_le_of_lt (words.get (by decide) (by decide) right) lim)
        obtain ⟨k,ex,time⟩ := save_block words lim large el er lc.1 rc.1 slot pos t eq
          (ok.2.2.1 q (by simp [eq])).1
        exact ⟨_,Exec.ite_true hdr yes (Exec.ite_true topOk (Nat.ne_of_gt positive) ex),
          by rw [show topPtr.cost = 2 from rfl,Expr.cost_reg];omega⟩

end DFlat.Ram.Flex
