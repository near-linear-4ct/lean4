module

public import RecordStack

/-! Insert this phase immediately before the physical TRIM. The
summary pointer and cutoff are read from registers 57 and 62 of the
existing solver. All solver arrays and registers are preserved. -/

@[expose] public section
namespace DFlat.Ram.Undo
open GraphMinor.Compute GraphMinor.LRPlanarity GraphMinor.Compute.PlanarityRam

def logAnchor : Cmd :=
  .ite (.op .eq (.read Field.summaryLeast.array (.reg 57)) (.reg 19))
    (.seq (.assign 18 (.read Field.summaryFirst.array (.reg 57)))
      (.seq (.assign 25 (.reg 27)) (.seq (.assign 26 (.const 0)) logList))) .skip

def recordProg : Cmd :=
  .ite (.reg 57) (.seq (.assign 19 (.reg 62))
    (.seq logAnchor (.seq (.assign 15 (.read Field.summaryTop.array (.reg 57))) logStack))) .skip

def anchorBatch (t : Summary) (d : ℕ) :=
  if t.least = d then prefixLog d none false t.anchor else []

variable {w M D d : ℕ} {mem : State} {p : List Instruction}

private theorem anchor_spec {t : Summary} {first : ℕ} {nodes : List ℕ}
    (chain : NodeChain mem (M+1) first nodes t.anchor)
    (least : (mem.arrs Field.summaryLeast.array)[mem.regs 57]? = some t.least)
    (head : (mem.arrs Field.summaryFirst.array)[mem.regs 57]? = some first)
    (address : mem.regs 57 < M+1)
    (words : Words D mem) (lim : D < 2^w) (hd : d < 2^w) (fit : M < 2^w)
    (large : 1 < 2^w) (valid : ∀ b ∈ t.anchor, b.edge < M)
    (count : mem.regs 27 = M) (st : Stored M p mem) (cap : Capacity M mem)
    (room : (anchorBatch t d).length+p.length ≤ M) :
    ∃ s' cost, Exec w logAnchor (mem.setReg 19 d) s' cost ∧
      cost ≤ 24*(anchorBatch t d).length+20 ∧
      Stored M ((anchorBatch t d).reverse ++ p) s' ∧ Capacity M s' ∧ sameMem mem s' := by
  let s := mem.setReg 19 d
  have at57 : (Expr.reg 57).eval w s = some (mem.regs 57) := eval_reg (by simp [s];omega)
  have a : (Expr.read Field.summaryLeast.array (.reg 57)).eval w s = some t.least :=
    eval_read at57 least (Nat.lt_of_le_of_lt (words.get (by decide) (by decide) least) lim)
  have b : (Expr.reg 19).eval w s = some d := by simp [s,hd]
  have cond := (eval_op (bop := .eq) a b).trans (binop_eq large)
  by_cases gone : t.least = d
  · rw [ite_eq_left gone] at cond
    rw [anchorBatch,ite_eq_left gone] at room ⊢
    have e1 := Exec.assign (r := 18) (eval_read at57
      (show (s.arrs Field.summaryFirst.array)[mem.regs 57]? = some first from head)
      (Nat.lt_of_le_of_lt (words.get (by decide) (by decide) head) lim))
    let u := s.setReg 18 first
    have e2 := Exec.assign (r := 25) (show (Expr.reg 27).eval w u = some M by simp [u,s,count,fit])
    have e3 := exec_setc (s := u.setReg 25 M) (dst := 26) (show 0 < 2^w by omega)
    let cur := (u.setReg 25 M).setReg 26 0
    have good : safe M (prefixLog d none false t.anchor) := by
      intro inst m
      obtain ⟨node,hn,rfl⟩ := List.mem_map.mp m
      have inA : node ∈ t.anchor := by
        have split : t.anchor.takeWhile (erased d) ++ t.anchor.dropWhile (erased d) = t.anchor :=
          List.takeWhile_append_dropWhile
        exact split ▸ List.mem_append_left _ hn
      exact ⟨valid _ inA,fun _ _ h => by contradiction⟩
    obtain ⟨y,k,run,tm,data,cap',pres⟩ := logList_spec chain words lim hd fit large none false
      good cur p (by simpa [Stored,cur,u,s] using st) cap (fun _ _ => rfl)
      (by simp [cur,u]) (by simp [cur,u,s]) (by simp [cur,source]) (by simp [cur,sign]) room
    exact ⟨_,_,Exec.ite_true cond (by decide) (e1.seq (e2.seq (e3.seq run))),
      by simp;omega,data,cap',pres⟩
  · rw [ite_eq_right gone] at cond
    rw [anchorBatch,ite_eq_right gone]
    exact ⟨_,_,Exec.ite_false cond (Exec.skip _),by simp,by simpa [Stored] using st,cap,fun _ _ => rfl⟩

theorem record_some {t : Summary} {bs ns : List ℕ}
    (repr : SummaryAt mem M (mem.regs 57) t bs ns)
    (words : Words D mem) (lim : D < 2^w) (hd : d < 2^w) (fit : M < 2^w)
    (large : 1 < 2^w) (valid : t.Valid) (indices : ∀ b ∈ t.nodes, b.edge < M)
    (count : mem.regs 27 = M) (cut : mem.regs 62 = d)
    (st : Stored M p mem) (cap : Capacity M mem)
    (room : (fastRecord d t).length+p.length ≤ M) :
    ∃ s' cost, Exec w recordProg mem s' cost ∧
      cost ≤ 112*(fastRecord d t).length+106 ∧
      Stored M ((fastRecord d t).reverse ++ p) s' ∧ Capacity M s' ∧ sameMem mem s' := by
  obtain ⟨pos,addr,least,first,last,top,anchor,stack,head,_,stackHead,hA,hB,_,_,_⟩ := repr
  change (anchorBatch t d ++ scan d t.blocks).length+p.length ≤ M at room
  rw [List.length_append] at room
  have hdr : (Expr.reg 57).eval w mem = some (mem.regs 57) := eval_reg (by omega)
  have set := Exec.assign (r := 19) (show (Expr.reg 62).eval w mem = some d by simp [cut,hd])
  obtain ⟨s,k,anchorExec,tm,st',cap',sm⟩ := anchor_spec hA.1 least head addr words lim hd fit
    large (fun b h => indices b (List.mem_append_left _ h)) count st cap (by omega)
  have eq57 : s.regs 57 = mem.regs 57 :=
    (anchorExec.regs_eq_of_not_mem_writtenRegs (by decide)).trans (by simp)
  have start := Exec.assign (r := 15)
    (eval_read (show (Expr.reg 57).eval w s = some (mem.regs 57) by
      simp [eq57,show mem.regs 57 < 2^w by omega])
      (show (s.arrs Field.summaryTop.array)[mem.regs 57]? = some top by
        rw [sm _ (by decide)];exact stackHead)
      (Nat.lt_of_le_of_lt (words.get (by decide) (by decide) stackHead) lim))
  have blocks : ∀ q ∈ t.blocks, q.nodes ≠ [] ∧ ∀ b ∈ q.nodes, b.edge < M := fun q h =>
    ⟨(valid.2.2.1 q h).1,fun b m => indices b
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q,h,m⟩))⟩
  have reg19 : s.regs 19 = d := by rw [anchorExec.regs_eq_of_not_mem_writtenRegs (by decide)];simp
  have reg27 : s.regs 27 = M := by rw [anchorExec.regs_eq_of_not_mem_writtenRegs (by decide)];simp [count]
  obtain ⟨y,j,loop,time,data,cap'',sm'⟩ := logStack_spec hB words lim hd fit large blocks
    (s.setReg 15 top) sm (by simp) (by simp [reg19]) (by simp [reg27])
    ((anchorBatch t d).reverse ++ p) (by simpa [Stored] using st') cap'
    (by rw [List.length_append,List.length_reverse];omega)
  refine ⟨_,_,Exec.ite_true hdr (Nat.ne_of_gt pos) (set.seq (anchorExec.seq (start.seq loop))),
    ?_,?_,cap'',sm'⟩
  · change _ ≤ 112*(anchorBatch t d ++ scan d t.blocks).length+106
    simp only [Expr.cost_reg,Expr.cost_read,List.length_append]
    omega
  · simpa [fastRecord,anchorBatch] using data

theorem preserves_solver {t : State} {k : ℕ} (ex : Exec w recordProg mem t k) :
    (∀ j : ℕ, 30 ≤ j → t.regs j = mem.regs j) ∧ sameMem mem t := by
  constructor
  · intro j h
    apply ex.regs_eq_of_not_mem_writtenRegs
    have sub : recordProg.writtenRegs ⊆ {15,16,17,18,19,24,25,26,28} := by decide
    intro m
    have := sub m
    simp only [Finset.mem_insert,Finset.mem_singleton] at this
    rcases this with h'|h'|h'|h'|h'|h'|h'|h'|h' <;> subst j <;> contradiction
  · intro j h
    apply ex.arrs_eq_of_not_mem_writtenArrs
    have sub : recordProg.writtenArrs ⊆ {200,201,202} := by decide
    intro m
    have := sub m
    simp only [Finset.mem_insert,Finset.mem_singleton] at this
    rcases this with h'|h'|h' <;> subst j <;> contradiction

end DFlat.Ram.Undo
