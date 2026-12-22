import RamFinite
import DFlat.Simultaneous.Sparse

/-! A request record occupies 38 words. The first two words contain
the partition and the number of distinct component labels. The next
36 words consist of up to 18 (label, desired switch) pairs and padding.
When deciding bit j, exactly the labels greater than j are undecided. -/
namespace DFlat.Ram.Vote
open Simultaneous GraphMinor.Compute GraphMinor.Compute.PlanarityRam DFlat.Ram.Probe

def openAfter (j : ℕ) := fun i => decide (j < i)

def value (r : Request) (j : ℕ) (p : Picks) (b : Bool) :=
  weight r * assignedScore r.want (openAfter j) (setBit p j b) r.scope

theorem score_bound (want pending p : Picks) (l : List ℕ) :
    assignedScore want pending p l ≤ 2^l.length := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    simp only [assignedScore,List.length_cons,Nat.pow_succ]
    split_ifs <;> omega

theorem bound (r : Request) (j : ℕ) (p : Picks) (b : Bool) (h : r.scope.length ≤ 18) :
    value r j p b ≤ 2^18 := by
  unfold value
  apply Nat.le_trans (Nat.mul_le_mul_left _ (score_bound _ _ _ _))
  rw [Simultaneous.weight,← pow_add,Nat.sub_add_cancel h]

def Fields (s : State) (offset : ℕ) (r : Request) :=
  (s.arrs 450)[offset]? = some r.partition.val ∧
  (s.arrs 450)[offset+1]? = some r.scope.length ∧
    ∀ k (h : k < r.scope.length),
      (s.arrs 450)[offset+(2+2*k)]? = some r.scope[k] ∧
      (s.arrs 450)[offset+(3+2*k)]? = some (r.want r.scope[k]).toNat

structure View where
  s : State
  w : ℕ
  N : ℕ
  q : Request
  p : Picks
  high : 2^18 < 2^w
  fit : N < 2^w
  addr : s.regs 450 + 38 < 2^w
  current : s.regs 451 < N
  short : q.scope.length ≤ 18
  labels : ∀ x ∈ q.scope, x < N
  data : Fields s (s.regs 450) q
  previous : ∀ j < N, (s.arrs 451)[j]? = some (p j).toNat

def world : Model View := ⟨View.s,View.w,fun i => by have := i.high; omega⟩
abbrev start (i : View) := i.s.regs 450
abbrev current (i : View) := i.s.regs 451
def label (k : ℕ) (i : View) : ℕ := i.q.scope[k]?.getD 0

theorem address (P : View → Prop) : Word world P start :=
  .leaf (.reg 450) fun i _ => eval_reg (show i.s.regs 450 < 2^i.w by have := i.addr;omega)

theorem cursor (P : View → Prop) : Word world P current :=
  .leaf (.reg 451) fun i _ => eval_reg (Nat.lt_trans i.current i.fit)

theorem length : Fixed world (fun _ => True) (fun i => i.q.scope.length) := by
  have idx := (address (fun _ => True)).addConst 1
    (fun i _ => by change i.s.regs 450 + 1 < 2^i.w;have := i.addr;omega)
  apply Word.finite (k:=18)
  · apply Word.read idx 450
    · intro i _;exact i.data.2.1
    · intro i _
      change i.q.scope.length < 2^i.w; have := i.high; have := i.short;omega
  · exact fun i _ => i.short
  · exact fun i _ => by change 18 < 2^i.w;have := i.high;omega

variable {P : View → Prop} {k : ℕ}
theorem index (ok : ∀ i, P i → k < i.q.scope.length) :
    Word world P (label k) ∧ Fixed world P (fun i => i.q.want (label k i)) := by
  have room (i) (hi : P i) : start i + (3+2*k) < 2^(world.w i) := by
    have := ok i hi
    have := i.short
    have := i.addr
    change i.s.regs 450 + _ < 2^i.w
    omega
  constructor
  · apply Word.read ((address P).addConst (2+2*k) (by
      intro i h;have := room i h;omega)) 450
    · intro i hi
      rw [label,List.getElem?_eq_getElem (ok i hi)]
      exact (i.data.2.2 k (ok i hi)).1
    · intro i hi
      rw [label,List.getElem?_eq_getElem (ok i hi)]
      exact Nat.lt_trans (i.labels _ (List.getElem_mem _)) i.fit
  · apply Word.bit
    apply Word.read ((address P).addConst (3+2*k) room) 450
    · intro i hi
      rw [label,List.getElem?_eq_getElem (ok i hi)]
      exact (i.data.2.2 k (ok i hi)).2
    · exact fun i _ => (Bool.toNat_le _).trans_lt (world.wide i)

theorem currentScore (b : Bool) (ok : ∀ i, P i → k < i.q.scope.length) :
    Fixed world P (fun i =>
      if openAfter (current i) (label k i) then 1
      else if setBit i.p (current i) b (label k i) = i.q.want (label k i)
      then 2 else (0 : Nat)) := by
  obtain ⟨x,want⟩ := index ok
  have assigned : Fixed world P (fun i => i.p (label k i)) := by
    apply Word.bit
    apply Word.read x 451
    · intro i hi
      apply i.previous
      rw [label,List.getElem?_eq_getElem (ok i hi)]
      exact i.labels _ (List.getElem_mem _)
    · exact fun i _ => (Bool.toNat_le _).trans_lt (world.wide i)
  have now : Fixed world P (fun i => setBit i.p (current i) b (label k i)) := by
    apply (Fixed.op (x.eq (cursor _)) assigned (fun same old => if same then b else old)).congr
    intro i _
    simp [setBit]
  have score := now.op want (fun a d => if a = d then 2 else (0:ℕ))
  exact Fixed.op ((cursor P).lt x) score (fun pending v => if pending then 1 else v)

def contribution (i : View) (b : Bool) (k : ℕ) :=
  if openAfter (current i) (label k i) then 1
  else if setBit i.p (current i) b (label k i) = i.q.want (label k i) then 2 else 0

def tail (i : View) (b : Bool) (k : ℕ) :=
  assignedScore i.q.want (openAfter (current i)) (setBit i.p (current i) b)
    (i.q.scope.drop k)

theorem tail_eq (i : View) (b : Bool) (k : ℕ) (ok : k < i.q.scope.length) :
    tail i b k = contribution i b k * tail i b (k+1) := by
  unfold tail contribution
  rw [List.drop_eq_getElem_cons ok,assignedScore,label,List.getElem?_eq_getElem ok]
  dsimp
  split_ifs <;> simp

theorem tail_read (b : Bool) (d k : ℕ) (lim : ∀ i, P i → i.q.scope.length = k + d) :
    Fixed world P (fun i => tail i b k) := by
  induction d generalizing k with
  | zero =>
    exact (Fixed.const 1).congr fun i h => by
      rw [tail,List.drop_eq_nil_of_le (by have := lim i h;omega)];rfl
  | succ d ih =>
    have enough : ∀ i, P i → k < i.q.scope.length := fun i h => by have := lim i h;omega
    have right := ih (k+1) (fun i h => by have := lim i h;omega)
    exact ((currentScore b enough).op right Nat.mul).congr fun i h =>
      (tail_eq i b k (enough i h)).symm

theorem read_value (b : Bool) :
    Fixed world (fun _ => True) (fun i => value i.q (current i) i.p b) := by
  apply Plan.bind length
  intro k
  have read := tail_read (P:=fun i => True ∧ i.q.scope.length = k)
    b k 0 (fun _ h => by rw [Nat.zero_add];exact h.2)
  apply (read.map (fun x => 2^(18-k)*x)).congr
  intro i h
  unfold value Simultaneous.weight tail
  rw [h.2,List.drop_zero]

theorem ram_vote (b : Bool) :
    ∃ (cmd : Cmd) (C : ℕ), ∀ (w N : ℕ) (q : Request) (p : Picks) (s : State),
      2^18 < 2^w → N < 2^w → s.regs 450+38 < 2^w → s.regs 451 < N →
      q.scope.length ≤ 18 → (∀ x ∈ q.scope, x < N) → Fields s (s.regs 450) q →
      (∀ j < N, (s.arrs 451)[j]? = some (p j).toNat) →
      ∃ k, Exec w cmd s (s.setReg 452 (value q (s.regs 451) p b)) k ∧ k ≤ C := by
  obtain ⟨cmd,C,h⟩ := ((read_value b).word
    (fun i _ => Nat.lt_of_le_of_lt (bound _ _ _ _ i.short) i.high)).store 452
  refine ⟨cmd,C,?_⟩
  intro w N q p s big fit addr cur short labels data bits
  obtain ⟨t,k,run,time,rfl⟩ := h ⟨s,w,N,q,p,big,fit,addr,cur,short,labels,data,bits⟩ trivial
  exact ⟨k,run,time⟩

#print axioms ram_vote
end DFlat.Ram.Vote
