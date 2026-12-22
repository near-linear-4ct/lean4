module

public import UndoRam

/-! Stack layout used by the forward recording pass. One push appends
three words to distinct buffers and advances the stack pointer. The
representation is exactly the one consumed by `Undo.play`. -/

@[expose] public section
namespace DFlat.Ram.Undo
open GraphMinor.Compute

def Capacity (M : ℕ) (s : State) : Prop :=
  (s.arrs 200).length = M ∧ (s.arrs 201).length = M ∧ (s.arrs 202).length = M

def allocLog : Cmd :=
  .seq (.alloc 200 (.reg 27)) (.seq (.alloc 201 (.reg 27))
    (.seq (.alloc 202 (.reg 27)) (.assign 28 (.const 0))))

def push : Cmd :=
  .seq (.write 200 (.reg 28) (.reg 24)) (.seq (.write 201 (.reg 28) (.reg 25))
    (.seq (.write 202 (.reg 28) (.reg 26))
      (.assign 28 (.op .add (.reg 28) (.const 1)))))

variable {w M : ℕ} {p : List Instruction} {a : Instruction} {s : State}

theorem allocLog_spec (fit : M < 2^w) (n : s.regs 27 = M) :
    ∃ s' t, Exec w allocLog s s' t ∧ t = 3*M+5 ∧ Capacity M s' ∧ Stored M [] s' ∧
      s'.regs 27 = M := by
  have init : (Expr.reg 27).eval w s = some M := by simp [n,fit]
  have a := Exec.alloc (a := 200) init
  have b := Exec.alloc (a := 201)
    (show (Expr.reg 27).eval w (s.setArr 200 (List.replicate M 0)) = some M from init)
  let s₂ := (s.setArr 200 (List.replicate M 0)).setArr 201 (List.replicate M 0)
  have c := Exec.alloc (a := 202) (show (Expr.reg 27).eval w s₂ = some M from init)
  have d := Exec.assign (r := 28) (show (Expr.const 0).eval w (s₂.setArr 202
    (List.replicate M 0)) = some 0 from checkWord_of_lt (by omega))
  exact ⟨_,_,a.seq (b.seq (c.seq d)),by simp; omega,by simp [Capacity,s₂],
    by simp [Stored],by simp [s₂,n]⟩

def loaded (M : ℕ) (a : Instruction) (s : State) :=
  s.regs 24 = a.dst ∧ s.regs 25 = source M a ∧ s.regs 26 = sign a

theorem push_spec (fit : M < 2^w) (room : p.length < M) (cap : Capacity M s)
    (st : Stored M p s) (input : loaded M a s)
    (dst : a.dst < M) (src : ∀ i b, a.src = some (i,b) → i < M) :
    ∃ s', Exec w push s s' 13 ∧ Capacity M s' ∧ Stored M (a::p) s' ∧
      (∀ j, j ≠ 28 → s'.regs j = s.regs j) ∧
      (∀ j, j < 200 → s'.arrs j = s.arrs j) := by
  obtain ⟨h1,h2,h3⟩ := cap
  obtain ⟨top,stack⟩ := st
  obtain ⟨r1,r2,r3⟩ := input
  let s₁ := s.writeArr 200 p.length a.dst
  let s₂ := s₁.writeArr 201 p.length (source M a)
  let s₃ := s₂.writeArr 202 p.length (sign a)
  have index : (Expr.reg 28).eval w s = some p.length := by simp [top,show p.length < 2^w by omega]
  have one : (Expr.reg 24).eval w s = some a.dst := by simp [r1,show a.dst < 2^w by omega]
  have two : (Expr.reg 25).eval w s₁ = some (source M a) := by
    simp [s₁,r2,Nat.lt_of_le_of_lt (source_bound src) fit]
  have three : (Expr.reg 26).eval w s₂ = some (sign a) := by
    simp [s₁,s₂,r3,Nat.lt_of_le_of_lt (sign_le a) (show 1 < 2^w by omega)]
  have inc : (Expr.op .add (.reg 28) (.const 1)).eval w s₃ = some (p.length+1) := by
    have i : (Expr.reg 28).eval w s₃ = some p.length := index
    rw [Expr.eval,i,Expr.eval,checkWord_of_lt (show 1 < 2^w by omega)]
    exact checkWord_of_lt (by omega)
  have e1 := Exec.write (a := 200) index one (h1.symm ▸ room)
  have e2 := Exec.write (a := 201) (show (Expr.reg 28).eval w s₁ = some p.length from index)
    two (by simp [s₁,h2,room])
  have e3 := Exec.write (a := 202) (show (Expr.reg 28).eval w s₂ = some p.length from index)
    three (by simp [s₁,s₂,h3,room])
  refine ⟨_,e1.seq (e2.seq (e3.seq (Exec.assign (r := 28) inc))),?_,?_,?_,?_⟩
  · simp [Capacity,s₂,s₁,h1,h2,h3]
  · refine ⟨by simp,?_⟩
    intro i hi
    cases i with
    | zero =>
      simp [s₂,s₁,h1,h2,h3,room]
    | succ i =>
      have lt : i < p.length := Nat.lt_of_succ_lt_succ hi
      have ne : p.length ≠ p.length-(i+1) := by omega
      simpa [s₃,s₂,s₁,List.getElem?_set_ne ne] using stack i lt
  · intro j hj
    simp [s₂,s₁,hj]
  · intro j hj
    have a : j ≠ 200 := Nat.ne_of_lt hj
    have b : j ≠ 201 := Nat.ne_of_lt (Nat.lt_trans hj (by decide))
    have c : j ≠ 202 := Nat.ne_of_lt (Nat.lt_trans hj (by decide))
    simp [s₂,s₁,a,b,c]

end DFlat.Ram.Undo
