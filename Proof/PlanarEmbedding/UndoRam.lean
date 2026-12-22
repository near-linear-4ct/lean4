module

public import Replay

/-! A fixed RAM program to replay the reverse log in linear time.
The arrays at 200–202 receive the log in stack order, so the first
assignment to replay is stored at its last position. Prefix capacity
can be larger than the number of used entries. -/

@[expose] public section
namespace DFlat.Ram.Undo
open GraphMinor.Compute GraphMinor.LRPlanarity

def bit : Color → ℕ | .left => 0 | .right => 1

def source (M : ℕ) (a : Instruction) := (a.src.map Prod.fst).getD M

def sign (a : Instruction) := (a.invert ^^ (a.src.map Prod.snd).getD false).toNat

theorem bit_le (b : Color) : bit b ≤ 1 := by cases b <;> decide

theorem sign_le (a : Instruction) : sign a ≤ 1 := by unfold sign; exact Bool.toNat_le _

theorem source_bound {M : ℕ} {a : Instruction}
    (h : ∀ i b, a.src = some (i,b) → i < M) : source M a ≤ M := by
  unfold source
  cases e : a.src with
  | none => exact Nat.le_refl _
  | some p => exact Nat.le_of_lt (h p.1 p.2 e)

theorem read_sign (a : Instruction) (M : ℕ) (c : Paint) (sentinel : c M = .left) :
    (bit (c (source M a)) + sign a) % 2 = bit (result c a) := by
  obtain ⟨d,_|⟨i,b⟩,inv⟩ := a
  · cases inv <;> simp [result,value,source,sign,sentinel,Color.flip,bit]
  · cases inv <;> cases b <;> cases eq : c i <;> simp [result,value,source,sign,eq,Color.flip,bit]

def Stored (M : ℕ) (p : List Instruction) (s : State) : Prop :=
  s.regs 28 = p.length ∧ ∀ i (h : i < p.length),
    let j := p.length - (i+1)
    (s.arrs 200)[j]? = some p[i].dst ∧
    (s.arrs 201)[j]? = some (source M p[i]) ∧
    (s.arrs 202)[j]? = some (sign p[i])

def Colors (M : ℕ) (c : Paint) (s : State) : Prop :=
  c M = .left ∧ (s.arrs outArr).length = M+1 ∧
  ∀ j ≤ M, (s.arrs outArr)[j]? = some (bit (c j))

def pos : Expr := .op .sub (.reg 28) (.op .add (.reg 29) (.const 1))

def playOne : Cmd :=
  .write outArr (.read 200 pos)
    (.op .mod (.op .add (.read outArr (.read 201 pos)) (.read 202 pos)) (.const 2))

def play : Cmd :=
  .seq (.alloc outArr (.op .add (.reg 27) (.const 1)))
    (.seq (.assign 29 (.const 0)) (forUp 29 (.reg 28) playOne))

variable {w M : ℕ} {p : List Instruction}

private theorem read_ok {expr : Expr} {s : State} {a : Arr} {i v : ℕ}
    (he : expr.eval w s = some i) (ha : (s.arrs a)[i]? = some v) (fit : v < 2^w) :
    (Expr.read a expr).eval w s = some v := by
  have lt : i < (s.arrs a).length := by
    by_contra! h
    rw [List.getElem?_eq_none h] at ha
    contradiction
  rw [List.getElem?_eq_getElem lt] at ha
  rw [Expr.eval,he]
  simp only [dite_eq_left lt,Option.some.inj ha,checkWord_of_lt fit]

private theorem op_ok {s : State} {a b : Expr} {i j z : ℕ} {op : BinOp}
    (hi : a.eval w s = some i) (hj : b.eval w s = some j) (raw : op.raw i j = some z)
    (fit : z < 2^w) : (Expr.op op a b).eval w s = some z := by
  rw [Expr.eval,hi,hj]
  simp only [BinOp.eval,raw,checkWord_of_lt fit]

private def inv (M : ℕ) (p : List Instruction) (i : ℕ) (s : State) :=
  s.regs 29 = i ∧ Stored M p s ∧ Colors M (run (p.take i) (fun _ => .left)) s

private theorem step (safeLog : safe M p) (fit : M+1 < 2^w) (len : p.length < 2^w)
    (hw : 2 < 2^w) (i : ℕ) (hi : i < p.length) :
    ⦃inv M p i⦄[w] playOne
      ⦃fun t => inv M p (i+1) (t.setReg 29 (i+1)) ∧ t.regs 29 = i⦄ ≤ fun _ => 24 := by
  apply Triple.write
  intro s h
  obtain ⟨ctr,⟨count,entries⟩,blank,slots,read⟩ := h
  let a := p[i]
  let c := run (p.take i) (fun _ => .left)
  obtain ⟨dst,m⟩ := safeLog a (List.getElem_mem hi)
  have atPos : pos.eval w s = some (p.length-(i+1)) := by
    have x : (Expr.reg 29).eval w s = some i := by simp [ctr,show i < 2^w by omega]
    have y : (Expr.reg 28).eval w s = some p.length := by simp [count,len]
    exact op_ok y (op_ok x (checkWord_of_lt (show 1 < 2^w by omega)) rfl
      (show i+1 < 2^w by omega)) rfl (by omega)
  have lim := source_bound m
  have target := read_ok atPos (entries i hi).1 (Nat.lt_trans dst (by omega))
  have src := read_ok atPos (entries i hi).2.1 (Nat.lt_of_le_of_lt lim (by omega))
  have sgn := read_ok atPos (entries i hi).2.2 (Nat.lt_of_le_of_lt (sign_le _) (by omega))
  have col := read_ok src (read _ lim) (Nat.lt_of_le_of_lt (bit_le _) (by omega))
  have plus : (Expr.op .add (.read outArr (.read 201 pos)) (.read 202 pos)).eval w s =
      some (bit (c (source M a)) + sign a) := by
    apply op_ok col sgn rfl
    have := bit_le (c (source M a))
    have := sign_le a
    omega
  have readout : (Expr.op .mod (.op .add (.read outArr (.read 201 pos)) (.read 202 pos))
      (.const 2)).eval w s = some (bit (result c a)) := by
    have two : (Expr.const 2).eval w s = some 2 := checkWord_of_lt hw
    refine op_ok plus two ?_ (Nat.lt_of_le_of_lt (bit_le _) (by omega))
    exact congrArg some (read_sign a M c blank)
  refine ⟨a.dst,bit (result c a),target,readout,by omega,?_,by decide⟩
  refine ⟨⟨by simp,?_,?_⟩,by simp [ctr]⟩
  · simpa [Stored,outArr] using (show Stored M p s from ⟨count,entries⟩)
  · have eq : run (p.take (i+1)) (fun _ => .left) = write c a := by
      rw [List.take_succ_eq_append_getElem hi, run, List.foldl_append]
      rfl
    rw [eq]
    refine ⟨by rw [write,ite_eq_right (by omega)];exact blank, by simp [slots],?_⟩
    intro j hj
    simp only [State.setReg_arrs,State.writeArr_arrs_self]
    by_cases t : j = a.dst
    · subst j
      rw [List.getElem?_set_self (by omega),write,ite_eq_left rfl]
    · rw [List.getElem?_set_ne (Ne.symm t),write,ite_eq_right t]
      exact read _ hj

theorem play_spec (safeLog : safe M p) (fit : M+1 < 2^w) (len : p.length < 2^w)
    (hw : 2 < 2^w) :
    ⦃fun s => s.regs 27 = M ∧ Stored M p s⦄[w] play
      ⦃Colors M (run p (fun _ => .left))⦄ ≤ fun _ => M + 31*p.length + 10 := by
  have alloc : ⦃fun s => s.regs 27 = M ∧ Stored M p s⦄[w]
      .alloc outArr (.op .add (.reg 27) (.const 1))
      ⦃fun s => Stored M p s ∧ s.arrs outArr = List.replicate (M+1) 0⦄ ≤
      fun _ => M+4 := by
    apply Triple.alloc
    rintro s ⟨cnt,st⟩
    have x : (Expr.reg 27).eval w s = some M := by simp [cnt,show M < 2^w by omega]
    have y : (Expr.const 1).eval w s = some 1 := checkWord_of_lt (by omega)
    refine ⟨M+1,op_ok x y rfl fit,?_,by simp; omega⟩
    simpa [Stored,outArr] using st
  have init : ⦃fun s => Stored M p s ∧ s.arrs outArr = List.replicate (M+1) 0⦄[w]
      .assign 29 (.const 0) ⦃inv M p 0⦄ ≤ fun _ => 2 := by
    apply Triple.assign
    rintro s ⟨st,blank⟩
    refine ⟨0,checkWord_of_lt (by omega),⟨rfl,by simpa [Stored] using st,?_,?_,?_⟩,by decide⟩
    · rfl
    · simp [blank]
    · intro i hi
      simp [blank,show i < M+1 by omega,run,bit]
  have loop := Triple.forUp_const (inv M p) p.length 24 (hi := .reg 28) (by omega) len
    (fun i _ s h => ⟨h.1,by simp [h.2.1.1,len]⟩) (step safeLog fit len hw)
  refine (alloc.seq_const₂ (init.seq_const₂ loop)).conseq (fun _ h => h) ?_ ?_
  · intro t h
    simpa using h.2.2
  · intro _ _
    simp
    omega

end DFlat.Ram.Undo
