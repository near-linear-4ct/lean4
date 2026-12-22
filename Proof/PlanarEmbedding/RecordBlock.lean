module

public import RecordList

/-! Determine the surviving reference and emit both sides of a
single stack block without touching any solver arena. -/

@[expose] public section
namespace DFlat.Ram.Undo
open GraphMinor.Compute GraphMinor.LRPlanarity GraphMinor.Compute.PlanarityRam

def rightProbe : Cmd :=
  .seq (.assign 18 (.reg 16)) (.seq probe (.assign 26 (.op .lt (.reg 25) (.reg 27))))

def chooseRef : Cmd :=
  .seq (.seq (.assign 25 (.reg 27)) (.seq (.assign 26 (.const 0)) (.seq (.assign 18 (.reg 17))
    probe))) (.ite (.op .eq (.reg 25) (.reg 27)) rightProbe .skip)

def logBlock : Cmd :=
  .seq chooseRef (.seq (.assign 18 (.reg 17)) (.seq logList
    (.seq (.assign 18 (.reg 16)) (.seq (.assign 26 (.op .sub (.const 1) (.reg 26))) logList))))

variable {M D w d lf rf : ℕ} {mem : State} {ls rs : List ℕ} {q : Block}

structure Inputs (M d lf rf : ℕ) (s : State) : Prop where
  limit : s.regs 27 = M
  depth : s.regs 19 = d
  left : s.regs 17 = lf
  right : s.regs 16 = rf

private theorem readReg {s : State} {r i : ℕ} (h : s.regs r = i) (small : i < 2^w) :
    (Expr.reg r).eval w s = some i := by simp [h,small]

private theorem unchanged {s t : State} {j : ℕ} (e : Exec w probe s t j) :
    t.arrs = s.arrs ∧ t.regs 19 = s.regs 19 ∧ t.regs 16 = s.regs 16 ∧
    t.regs 26 = s.regs 26 ∧ t.regs 27 = s.regs 27 := by
  have h : probe.writtenArrs = ∅ := by decide
  exact ⟨funext (fun i => e.arrs_eq_of_not_mem_writtenArrs (by simp [h])),
    e.regs_eq_of_not_mem_writtenRegs (by decide),e.regs_eq_of_not_mem_writtenRegs (by decide),
    e.regs_eq_of_not_mem_writtenRegs (by decide),e.regs_eq_of_not_mem_writtenRegs (by decide)⟩

/-- Probe left first. Only if no such witness exists do we probe right. -/
theorem chooseRef_spec (lc : NodeChain mem (M+1) lf ls q.left)
    (rc : NodeChain mem (M+1) rf rs q.right)
    (words : Words D mem) (lim : D < 2^w) (hd : d < 2^w) (fit : M < 2^w)
    (large : 1 < 2^w) (valid : ∀ b ∈ q.nodes, b.edge < M)
    (s : State) (same : sameMem mem s) (i : Inputs M d lf rf s) :
    ∃ s' t, Exec w chooseRef s s' t ∧
      t ≤ 8*((q.left.takeWhile (erased d)).length + (q.right.takeWhile (erased d)).length) + 40 ∧
      s'.regs 25 = source M ⟨0,reference d q,false⟩ ∧
      s'.regs 26 = sign ⟨0,reference d q,false⟩ := by
  have first := Exec.assign (r := 25) (readReg i.limit fit)
  let a := s.setReg 25 M
  have second := exec_setc (s := a) (dst := 26) (show 0 < 2^w by omega)
  let b := a.setReg 26 0
  have small : lf < 2^w := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ (lc.first_lt (by omega))) fit
  have third := Exec.assign (r := 18)
    (readReg (show b.regs 17 = lf by simp [b,a,i.left]) small)
  let c := b.setReg 18 lf
  obtain ⟨u,t,e,time,res⟩ := probe_spec lc words lim hd fit large c same
    (by simp [c]) (by simp [c,b,a,i.depth])
  have start := first.seq (second.seq (third.seq e))
  obtain ⟨arr,dep,ptr,flag,cap⟩ := unchanged e
  have uc : u.regs 27 = M := cap.trans (by simp [c,b,a,i.limit])
  have base : c.regs 25 = M := by simp [c,b,a]
  rw [base] at res
  cases l : q.left.find? (live d) with
  | some x =>
    have xe := valid x (List.mem_append_left _ (List.mem_of_find?_eq_some l))
    rw [l] at res
    change u.regs 25 = x.edge at res
    have test := (eval_op (bop := .eq) (readReg res (Nat.lt_trans xe fit))
      (readReg uc fit)).trans (binop_eq large)
    rw [ite_eq_right (Nat.ne_of_lt xe)] at test
    refine ⟨_,_,start.seq (Exec.ite_false test (Exec.skip u)),?_,?_,?_⟩
    · simp only [Expr.cost_op,Expr.cost_reg]; omega
    · simp [source,reference,l,res]
    · simp [sign,reference,l,flag,c,b,a]
  | none =>
    rw [l] at res
    change u.regs 25 = M at res
    have test := (eval_op (bop := .eq) (readReg res fit) (readReg uc fit)).trans (binop_eq large)
    rw [ite_eq_left rfl] at test
    have get := Exec.assign (r := 18)
      (readReg (show u.regs 16 = rf by simp [ptr,c,b,a,i.right])
        (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ (rc.first_lt (by omega))) fit))
    let r := u.setReg 18 rf
    obtain ⟨v,cost,e',tm,out⟩ := probe_spec rc words lim hd fit large r
      (fun j h => by simp [r,arr]; exact same j h) (by simp [r])
      (by simp [r,dep,c,b,a,i.depth])
    have mc : v.regs 27 = M := (unchanged e').2.2.2.2.trans (by simp [r,uc])
    rw [show r.regs 25 = M by simp [r,res]] at out
    let idx := ((q.right.find? (live d)).map ReturnNode.edge).getD M
    have bound : idx < 2^w := by
      unfold idx
      cases h : q.right.find? (live d) with
      | none => exact fit
      | some x =>
        exact Nat.lt_trans (valid x (List.mem_append_right _ (List.mem_of_find?_eq_some h))) fit
    have flagTest := (eval_op (bop := .lt) (readReg out bound) (readReg mc fit)).trans (binop_lt large)
    have setFlag := Exec.assign (r := 26) flagTest
    refine ⟨_,_,start.seq (Exec.ite_true test (by decide) (get.seq (e'.seq setFlag))),?_,?_,?_⟩
    · simp only [Expr.cost_op,Expr.cost_reg]; omega
    · cases r' : q.right.find? (live d) <;> simp [source,reference,l,out,r']
    · cases r' : q.right.find? (live d) with
      | none => simp [sign,reference,l,r']
      | some x =>
        have xe := valid x (List.mem_append_right _ (List.mem_of_find?_eq_some r'))
        simp [sign,reference,l,r',xe]

def blockBatch (d : ℕ) (q : Block) :=
  prefixLog d (reference d q) false q.left ++ prefixLog d (reference d q) true q.right

theorem logBlock_spec (lc : NodeChain mem (M+1) lf ls q.left)
    (rc : NodeChain mem (M+1) rf rs q.right)
    (words : Words D mem) (lim : D < 2^w) (hd : d < 2^w) (fit : M < 2^w)
    (large : 1 < 2^w) (valid : ∀ b ∈ q.nodes, b.edge < M)
    (s : State) (same : sameMem mem s) (i : Inputs M d lf rf s)
    (p : List Instruction) (st : Stored M p s) (cap : Capacity M s)
    (room : (blockBatch d q).length+p.length ≤ M) :
    ∃ s' t, Exec w logBlock s s' t ∧ t ≤ 32*(blockBatch d q).length+64 ∧
      Stored M ((blockBatch d q).reverse ++ p) s' ∧
      Capacity M s' ∧ sameMem mem s' := by
  obtain ⟨a,fee,choose,tm,src,inv⟩ := chooseRef_spec lc rc words lim hd fit large valid s same i
  have arr : a.arrs = s.arrs := by
    funext k
    apply choose.arrs_eq_of_not_mem_writtenArrs
    rw [show chooseRef.writtenArrs = ∅ by decide]
    simp
  have ad : a.regs 19 = d := (choose.regs_eq_of_not_mem_writtenRegs (by decide)).trans i.depth
  have la : a.regs 17 = lf := (choose.regs_eq_of_not_mem_writtenRegs (by decide)).trans i.left
  have ra : a.regs 16 = rf := (choose.regs_eq_of_not_mem_writtenRegs (by decide)).trans i.right
  have a28 : a.regs 28 = s.regs 28 := choose.regs_eq_of_not_mem_writtenRegs (by decide)
  have start := Exec.assign (r := 18)
    (readReg la (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ (lc.first_lt (by omega))) fit))
  let ref := reference d q
  let left := prefixLog d ref false q.left
  let right := prefixLog d ref true q.right
  have safeOne (l : List ReturnNode) (sub : ∀ u ∈ l, u ∈ q.nodes) (b : Bool) :
      safe M (prefixLog d ref b l) := by
    intro x m
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m
    have mem : u ∈ l := by
      rw [← show _ = l from (List.takeWhile_append_dropWhile (p := erased d))]
      exact List.mem_append_left _ mu
    refine ⟨valid u (sub u mem),?_⟩
    intro j b h
    obtain ⟨v,mv,rfl,_⟩ := ref_in q d j b h
    exact valid _ mv
  have room' : left.length + right.length + p.length ≤ M := by
    rw [blockBatch,List.length_append] at room
    exact room
  obtain ⟨b,cl,runL,tl,stL,capL,memL⟩ := logList_spec lc words lim hd fit large ref false
    (safeOne _ (fun _ m => List.mem_append_left _ m) _) (a.setReg 18 lf) p
    (by simpa [Stored,arr,a28] using st) (by simpa [Capacity,arr] using cap)
    (fun j h => by simp [arr]; exact same j h) (by simp) (by simp [ad]) (by simp [src,ref])
    (by simp [inv,ref]) (by change left.length + p.length ≤ M; omega)
  have b16 : b.regs 16 = rf := by rw [runL.regs_eq_of_not_mem_writtenRegs (by decide)];simp [ra]
  have b19 : b.regs 19 = d := by rw [runL.regs_eq_of_not_mem_writtenRegs (by decide)];simp [ad]
  have b25 : b.regs 25 = source M ⟨0,ref,true⟩ := by
    rw [runL.regs_eq_of_not_mem_writtenRegs (by decide)]; simp; exact src
  have b26 : b.regs 26 = sign ⟨0,ref,false⟩ := by
    rw [runL.regs_eq_of_not_mem_writtenRegs (by decide)]; simp; exact inv
  have get := Exec.assign (r := 18)
    (readReg b16 (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ (rc.first_lt (by omega))) fit))
  have flip : (Expr.op .sub (.const 1) (.reg 26)).eval w (b.setReg 18 rf) =
      some (sign ⟨0,ref,true⟩) := by
    have r : (Expr.reg 26).eval w (b.setReg 18 rf) = some (sign ⟨0,ref,false⟩) :=
      readReg (by simp [b26]) (Nat.lt_of_le_of_lt (sign_le _) large)
    rw [eval_op (eval_const large) r]
    have e : 1 - sign ⟨0,ref,false⟩ = sign ⟨0,ref,true⟩ := by
      unfold sign
      cases (ref.map Prod.snd).getD false <;> rfl
    simp only [BinOp.eval,BinOp.raw,e]
    exact checkWord_of_lt (Nat.lt_of_le_of_lt (sign_le _) large)
  let c := (b.setReg 18 rf).setReg 26 (sign ⟨0,ref,true⟩)
  obtain ⟨t,cr,runR,tr,stR,capR,memR⟩ := logList_spec rc words lim hd fit large ref true
    (safeOne _ (fun _ m => List.mem_append_right _ m) _) c (left.reverse ++ p)
    (by simpa [c,Stored] using stL) capL memL (by simp [c]) (by simp [c,b19])
    (by simp [c,b25]) (by simp [c]) (by
      change right.length + _ ≤ M
      simp only [List.length_append,List.length_reverse]
      omega)
  refine ⟨_,_,choose.seq (start.seq (runL.seq (get.seq ((Exec.assign (r := 26) flip).seq runR)))),
    ?_,?_,capR,memR⟩
  · simp only [blockBatch,prefixLog,List.length_append,List.length_map,Expr.cost_reg,
      Expr.cost_op,Expr.cost_const] at tl tr ⊢
    omega
  · simpa [blockBatch,left,ref] using stR

end DFlat.Ram.Undo
