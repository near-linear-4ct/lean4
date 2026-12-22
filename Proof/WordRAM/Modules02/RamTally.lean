import RamVoteOrder
import RamIncidenceChain

/-! Accumulate one conditional-expectation score for a component.
Register 451 is its numeric label, 469 the partition. The pointer
and running sum use registers 466 and 467. -/
namespace DFlat.Ram.Vote
open Simultaneous GraphMinor.Compute GraphMinor.Compute.PlanarityRam
variable {M N w C : ℕ} {q : Fin M → Request} {part : Fin 3} {p : Picks}
  {j : ℕ} {s u : State} {program : Cmd} {b : Bool}

def Fits (w N M : ℕ) := 2^18*(M+1)+N+38*M+100 < 2^w

structure Inputs (s : State) (q : Fin M → Request) (part : Fin 3) (N j : ℕ) (p : Picks) : Prop where
  labels : Valid N q
  request : ∀ i, Fields s (38*i.val) (q i)
  bits : ∀ z < N, (s.arrs 451)[z]? = some (p z).toNat
  index : s.regs 451 = j
  partition : s.regs 469 = part.val
  low : j < N

def Subroutine (program : Cmd) (C : ℕ) (b : Bool) :=
  ∀ (w N : ℕ) (q : Request) (p : Picks) (s : State),
      2^18 < 2^w → N < 2^w → s.regs 450+38 < 2^w → s.regs 451 < N →
      q.scope.length ≤ 18 → (∀ x ∈ q.scope, x < N) → Fields s (s.regs 450) q →
      (∀ j < N, (s.arrs 451)[j]? = some (p j).toNat) →
      ∃ k, Exec w program s (s.setReg 452 (value q (s.regs 451) p b)) k ∧ k ≤ C

def Same (s u : State) := u.arrs = s.arrs ∧
  ∀ i : ℕ, i ≠ 450 → i ≠ 452 → i ≠ 466 → i ≠ 467 → u.regs i = s.regs i

theorem Same.trans {v} (h : Same s u) (k : Same u v) : Same s v :=
  ⟨k.1.trans h.1,fun i a b c d => (k.2 i a b c d).trans (h.2 i a b c d)⟩

theorem Inputs.keep (h : Inputs s q part N j p) (same : Same s u) :
    Inputs u q part N j p := by
  obtain ⟨mem,reg⟩ := same
  refine ⟨h.labels,?_,?_,(reg _ (by decide) (by decide) (by decide) (by decide)).trans h.index,
    (reg _ (by decide) (by decide) (by decide) (by decide)).trans h.partition,h.low⟩
  · intro i;unfold Fields;rw [mem];exact h.request i
  · rw [mem];exact h.bits

def slot := Expr.op .sub (.reg 466) (.const 1)
def base := Expr.op .mul (.const 38) (.read 454 slot)
def matchesPart := Expr.op .eq (.read 450 (.reg 450)) (.reg 469)
def compute (prog : Cmd) := Cmd.ite matchesPart prog (.assign 452 (.const 0))
def accumulate := Cmd.assign 467 (.op .add (.reg 467) (.reg 452))
def follow := Cmd.assign 466 (.read 453 slot)
def step (prog : Cmd) :=
  Cmd.seq (.assign 450 base) (.seq (compute prog) (.seq accumulate follow))
def loop (prog : Cmd) := Cmd.while (.reg 466) (step prog)

theorem compute_spec (run : Subroutine program C b) (fit : Fits w N M)
    (input : Inputs s q part N j p) (i : Fin M) (start : s.regs 450 = 38*i.val) :
    ∃ k, Exec w (compute program) s (s.setReg 452 (charge q part j p b i)) k ∧ k ≤ C+6 := by
  unfold Fits at fit
  have cell := input.request i
  have pos : 38*i.val+38 < 2^w := by omega
  have test := (eval_op (bop:=.eq)
    (eval_read (a:=450) (eval_reg (r:=450) (show s.regs 450 < 2^w by omega))
      (show (s.arrs 450)[s.regs 450]? = some (q i).partition.val by rw [start];exact cell.1)
      (by omega))
    (show (Expr.reg 469).eval w s = some part.val by
      simp [input.partition,show part.val < 2^w by omega])).trans (binop_eq (by omega))
  by_cases agree : (q i).partition = part
  · obtain ⟨k,go,time⟩ := run w N (q i) p s (by omega) (by omega) (by omega)
      (by rw [input.index];exact input.low) (input.labels.short i)
      (input.labels.labels i) (by rw [start];exact cell) input.bits
    rw [input.index] at go
    rw [ite_eq_left (congrArg Fin.val agree)] at test
    rw [charge,ite_eq_left agree]
    exact ⟨_,Exec.ite_true test (by decide) go,by rw [show matchesPart.cost = 4 from rfl];omega⟩
  · rw [ite_eq_right (mt Fin.ext agree)] at test
    rw [charge,ite_eq_right agree]
    exact ⟨_,Exec.ite_false test (Exec.assign (eval_const (by omega))),by rw [show matchesPart.cost = 4 from rfl];simp⟩

theorem slot_eval (fit : Fits w N M) {i} (hi : i < 18*M) (ptr : s.regs 466 = i+1) :
    slot.eval w s = some i := by
  unfold Fits at fit
  have src : (Expr.reg 466).eval w s = some (i+1) := by simp [ptr,show i+1 < 2^w by omega]
  rw [slot,eval_op src (eval_const (by omega))]
  simp [BinOp.eval,BinOp.raw,show i < 2^w by omega]

theorem step_spec (run : Subroutine program C b) (fit : Fits w N M)
    (input : Inputs s q part N j p) (i : Fin M) {pos next}
    (hi : pos < 18*M) (ptr : s.regs 466 = pos+1)
    (link : (s.arrs 453)[pos]? = some next) (small : next ≤ 18*M)
    (record : (s.arrs 454)[pos]? = some i.val)
    (room : s.regs 467 + charge q part j p b i < 2^w) :
    ∃ t k, Exec w (step program) s t k ∧ k ≤ C+30 ∧
      Same s t ∧ t.regs 466 = next ∧ t.regs 467 = s.regs 467 + charge q part j p b i := by
  have lim := fit
  unfold Fits at lim
  have ri := eval_read (slot_eval fit hi ptr) record (show i.val < 2^w by omega)
  have addr : base.eval w s = some (38*i.val) :=
    (eval_op (eval_const (by omega)) ri).trans (checkWord_of_lt (by omega))
  let u := s.setReg 450 (38*i.val)
  let v := u.setReg 452 (charge q part j p b i)
  let z := v.setReg 467 (s.regs 467 + charge q part j p b i)
  have first : Exec w (.assign 450 base) s u 7 := .assign addr
  have same : Same s u := ⟨rfl,by intro k h _ _ _;simp [u,h]⟩
  obtain ⟨k,go,cost⟩ := compute_spec run fit (input.keep same) i rfl
  have add : Exec w accumulate v z 4 := .assign
    ((eval_op (eval_reg (show v.regs 467 < 2^w by change s.regs 467 < _;omega))
      (eval_reg (show v.regs 452 < 2^w by change charge q part j p b i < _;omega))).trans (binop_add room))
  have hop : Exec w follow z (z.setReg 466 next) 5 :=
    .assign (eval_read (slot_eval (s:=z) fit hi ptr) link (by omega))
  refine ⟨_,_,first.seq (go.seq (add.seq hop)),by omega,⟨rfl,?_⟩,rfl,rfl⟩
  intro a h g k n
  simp [z,v,u,h,g,k,n]

theorem loop_spec (run : Subroutine program C b) (fit : Fits w N M) (input : Inputs s q part N j p)
    {ptr ids} (chain : Incidence.Chain s (18*M) M ptr ids) (atP : s.regs 466 = ptr)
    (room : s.regs 467 + tally q part j p b ids < 2^w) :
    ∃ t k, Exec w (loop program) s t k ∧ k ≤ (C+31)*ids.length+1 ∧
      Same s t ∧ t.regs 467 = s.regs 467 + tally q part j p b ids := by
  suffices ∀ ids s', Inputs s' q part N j p → ∀ z,
      Incidence.Chain s' (18*M) M z ids → s'.regs 466 = z →
      s'.regs 467 + tally q part j p b ids < 2^w →
      ∃ t k, Exec w (loop program) s' t k ∧ k ≤ (C+31)*ids.length+1 ∧
        Same s' t ∧ t.regs 467 = s'.regs 467 + tally q part j p b ids from
    this _ _ input _ chain atP room
  intro l
  induction l with
  | nil =>
    intro u _ z chain cursor _
    cases chain
    have flag : (Expr.reg 466).eval w u = some 0 := by simp [cursor]
    exact ⟨_,_,Exec.while_false flag,by simp,⟨rfl,fun _ _ _ _ _ => rfl⟩,rfl⟩
  | cons i l ih =>
    intro u input' z ch cursor free
    cases ch with
    | @cons pos next _ _ hi link record tail =>
      have flag : (Expr.reg 466).eval w u = some (pos+1) := by
        have := fit;unfold Fits at this
        simp [cursor,show pos+1 < 2^w by omega]
      change u.regs 467 + (charge q part j p b i + tally q part j p b l) < 2^w at free
      obtain ⟨v,k,go,cost,same,atNext,sum⟩ :=
        step_spec run fit input' i hi cursor link tail.head_le record (by omega)
      obtain ⟨t,k',ex,tm,keep,total⟩ := ih v (input'.keep same) next
        (tail.of_arrs_eq (congrFun same.1 _) (congrFun same.1 _)) atNext (by omega)
      refine ⟨_,_,Exec.while_true flag (by omega) go ex,?_,same.trans keep,?_⟩
      · rw [Expr.cost_reg,List.length_cons,Nat.mul_succ];omega
      · change _ = u.regs 467 + (charge q part j p b i + tally q part j p b l)
        rw [total,sum,Nat.add_assoc]

def totalProgram (cmd : Cmd) :=
  Cmd.seq (.assign 466 (.read 452 (.reg 451))) (.seq (.assign 467 (.const 0)) (loop cmd))

theorem tally_spec (run : Subroutine program C b) (fit : Fits w N M) (input : Inputs s q part N j p)
    (table : Incidence.Index s N q) :
    ∃ t k, Exec w (totalProgram program) s t k ∧ k ≤ (C+31)*(related q j).length+6 ∧
      Same s t ∧ t.regs 467 = tally q part j p b (related q j) := by
  obtain ⟨head,l,entry,chain,perm⟩ := table.index ⟨j,input.low⟩
  change (s.arrs 452)[j]? = some head at entry
  change l.Perm (related q j) at perm
  have lim := fit
  unfold Fits at lim
  have loc : (Expr.reg 451).eval w s = some j := by
    have := input.low
    simp [input.index,show j < 2^w by omega]
  have first := Exec.assign (r:=466) (eval_read loc entry
    (by have := chain.head_le;omega))
  let u := (s.setReg 466 head).setReg 467 0
  have start : Same s u := ⟨rfl,by intro i _ _ h k;simp [u,h,k]⟩
  have zero : Exec w (.assign 467 (.const 0)) (s.setReg 466 head) u 2 := exec_setc (by omega)
  have len : (related q j).length ≤ M := by
    unfold related incident
    exact (List.length_filter_le _ _).trans (le_of_eq List.length_finRange)
  have bound := cost_le q part input.labels j p b (related q j)
  obtain ⟨t,k,ex,tm,stable,actual⟩ := loop_spec run fit (input.keep start)
    (chain.of_arrs_eq rfl rfl) rfl (by rw [order _ _ perm];change 0+_ < _;omega)
  rw [perm.length_eq] at tm
  exact ⟨t,_,first.seq (zero.seq ex),by simp;omega,start.trans stable,
    by rw [actual,order _ _ perm,show u.regs 467 = 0 from rfl,Nat.zero_add]⟩

#print axioms tally_spec
end DFlat.Ram.Vote
