import RamStackParent
import RamTime

/-! The recursive command is a single while loop. A call enters with
phase zero and returns with phase one. The top word of the stack selects
which caller to resume. Phase two closes the outer invocation. -/

namespace DFlat.Ram.Dispatch
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Recurrence

def phase : Reg := 829
def buf : Arr := 830
def sp : Reg := 831

structure Handlers where
  enter : Cmd
  config : Cmd
  ring : Cmd

def guard : Expr := .op .lt (.reg phase) (.const 2)
def lastSlot : Expr := .op .sub (.reg sp) (.const 1)
def lastTag : Expr := .read buf lastSlot
def pullTag : Cmd := .assign sp lastSlot

def pushTag (rings : Bool) : Cmd :=
  .seq (.write buf (.reg sp) (.const rings.toNat))
    (.assign sp (.op .add (.reg sp) (.const 1)))

def body (h : Handlers) : Cmd :=
  .ite (.reg phase)
    (.ite (.reg sp)
      (.ite lastTag (.seq pullTag h.ring) (.seq pullTag h.config))
      (.assign phase (.const 2)))
    h.enter

def loop (h : Handlers) : Cmd := .while guard (body h)

def held (cap : Nat) (words : List Nat) (s : State) : Prop := Stack.Holds buf sp cap words s

private theorem stack_length {cap : Nat} {xs : List Nat} {s : State} (hold : held cap xs s) :
    xs.length ≤ cap := by
  have len := congrArg List.length hold.2.2
  rw [List.length_take,hold.1] at len
  exact len ▸ Nat.min_le_right _ _

theorem push_tag {w cap : Nat} {xs : List Nat} {s : State} (rings : Bool) (hold : held cap xs s)
    (room : xs.length < cap) (fit : cap+10 < 2^w) :
    ∃ t, Exec w (pushTag rings) s t 7 ∧ held cap (xs ++ [rings.toNat]) t ∧
      (∀ a, a ≠ buf → t.arrs a = s.arrs a) ∧ ∀ r, r ≠ sp → t.regs r = s.regs r := by
  let u := s.writeArr buf xs.length rings.toNat
  let t := u.setReg sp (xs.length+1)
  have ptr : (Expr.reg sp).eval w s = some xs.length :=
    by simp [hold.2.1,show xs.length < 2^w by omega]
  have put : Exec w (.write buf (.reg sp) (.const rings.toNat)) s u 3 :=
    .write ptr (eval_const ((Bool.toNat_le _).trans_lt (by omega))) (hold.1.symm ▸ room)
  have move : Exec w (.assign sp (.op .add (.reg sp) (.const 1))) u t 4 :=
    .assign ((eval_op ptr (eval_const (by omega : 1 < 2^w))).trans (binop_add (by omega)))
  have p : PrefixAt s buf cap xs := ⟨hold.1,room.le,hold.2.2⟩
  have wrote := p.write_end room rings.toNat
  refine ⟨t,put.seq move,⟨wrote.1,by simp [t],wrote.2.2⟩,?_,?_⟩
  · intro a ne; exact State.writeArr_arrs_ne _ _ _ ne
  · intro r ne; exact State.setReg_regs_ne _ _ ne

private theorem read_tag {w cap : Nat} {xs : List Nat} {s : State} (rings : Bool)
    (hold : held cap (xs ++ [rings.toNat]) s) (fit : cap+10 < 2^w) :
    (Expr.reg sp).eval w s = some (xs.length+1) ∧
      lastTag.eval w s = some rings.toNat ∧ lastSlot.eval w s = some xs.length ∧
      held cap xs (s.setReg sp xs.length) := by
  have room := stack_length hold
  simp only [List.length_append,List.length_singleton] at room
  have ptr : (Expr.reg sp).eval w s = some (xs.length+1) :=
    by simp [hold.2.1,show xs.length+1 < 2^w by omega]
  have address : lastSlot.eval w s = some xs.length := by
    unfold lastSlot
    rw [eval_op ptr (eval_const (by omega : 1 < 2^w))]
    simp [BinOp.eval,BinOp.raw,show xs.length < 2^w by omega]
  have word : (s.arrs buf)[xs.length]? = some rings.toNat := by
    have eq := congrArg (fun l : List Nat => l[xs.length]?) hold.2.2
    simpa [List.getElem?_take,List.getElem?_append_right le_rfl] using eq
  have takeOld : (s.arrs buf).take xs.length = xs := by
    calc
      _ = ((s.arrs buf).take (xs ++ [rings.toNat]).length).take xs.length := by
        rw [List.take_take,Nat.min_eq_left (by simp)]
      _ = xs := by rw [hold.2.2,List.take_append_of_le_length le_rfl]; simp
  exact ⟨ptr,eval_read address word ((Bool.toNat_le _).trans_lt (by omega)),
    address,hold.1,rfl,takeOld⟩

theorem read_phase {w : Nat} {s : State} {p : Nat} (atP : s.regs phase = p)
    (small : p < 2^w) : (Expr.reg phase).eval w s = some p := by simp [atP,small]

theorem guard_value {w : Nat} {s : State} {p : Nat} (atP : s.regs phase = p)
    (small : p < 2^w) (wide : 2 < 2^w) :
    guard.eval w s = some (if p < 2 then 1 else 0) :=
  (eval_op (read_phase atP small) (eval_const wide)).trans (binop_lt (by omega))

/-- A segment may stop with phase one even when the stack has callers
waiting. Concatenating such segments does not introduce a loop exit. -/
inductive Walk (w : Nat) (h : Handlers) : State → State → Nat → Prop where
  | empty (s) : Walk w h s s 0
  | step {s u t : State} {k l : Nat} (test : guard.eval w s = some 1)
      (turn : Exec w (body h) s u k) (rest : Walk w h u t l) : Walk w h s t (3+k+l)

theorem Walk.append {w : Nat} {h : Handlers} {s u t : State} {k l : Nat}
    (first : Walk w h s u k) (rest : Walk w h u t l) : Walk w h s t (k+l) := by
  induction first with
  | empty => simpa only [Nat.zero_add] using rest
  | step test turn _ ih => simpa only [Nat.add_assoc] using Walk.step test turn (ih rest)

theorem Walk.while_exec {w : Nat} {h : Handlers} {s t : State} {k : Nat}
    (walk : Walk w h s t k) (stop : guard.eval w t = some 0) :
    Exec w (loop h) s t (k+3) := by
  induction walk with
  | empty => exact .while_false stop
  | step test turn _ ih =>
    simpa only [loop,show guard.cost = 3 from rfl,Nat.add_assoc] using
      (Exec.while_true test (by decide : 1 ≠ 0) turn (ih stop) :
        Exec w (.while guard (body h)) _ _ (3+_+(_+3)))

theorem enter_step {w : Nat} {h : Handlers} {s t : State} {k : Nat}
    (atP : s.regs phase = 0) (wide : 2 < 2^w) (run : Exec w h.enter s t k) :
    Walk w h s t (4+k) := by
  have test : guard.eval w s = some 1 := guard_value atP (by omega) wide
  have cmd : Exec w (body h) s t (1+k) := .ite_false (read_phase atP (by omega)) run
  simpa only [Nat.add_zero,← Nat.add_assoc] using Walk.step test cmd (.empty t)

theorem return_step {w cap : Nat} {h : Handlers} {s t : State} {k : Nat} {xs : List Nat}
    (rings : Bool) (atP : s.regs phase = 1)
    (hold : held cap (xs ++ [rings.toNat]) s) (fit : cap+10 < 2^w)
    (run : Exec w (if rings then h.ring else h.config) (s.setReg sp xs.length) t k) :
    Walk w h s t (13+k) := by
  obtain ⟨ptr,tag,address,_⟩ := read_tag rings hold fit
  have test : guard.eval w s = some 1 := guard_value atP (by omega) (by omega)
  have read : (Expr.reg phase).eval w s = some 1 := read_phase atP (by omega)
  have pop : Exec w pullTag s (s.setReg sp xs.length) 4 := .assign address
  have cmd : Exec w (body h) s t (10+k) := by
    rw [show 10+k = 1+(1+(4+(4+k))) by omega]
    unfold body
    cases rings
    · exact .ite_true read (by decide) (.ite_true ptr (by omega)
        (.ite_false tag (pop.seq run)))
    · exact .ite_true read (by decide) (.ite_true ptr (by omega)
        (.ite_true tag (by decide) (pop.seq run)))
  simpa only [Nat.add_zero,← Nat.add_assoc] using Walk.step test cmd (.empty t)

theorem pulled_holds {w cap : Nat} {xs : List Nat} {s : State} (rings : Bool)
    (hold : held cap (xs ++ [rings.toNat]) s) (fit : cap+10 < 2^w) :
    held cap xs (s.setReg sp xs.length) := (read_tag rings hold fit).2.2.2

theorem close_loop {w cap : Nat} {h : Handlers} {s u : State} {time : Nat}
    (walk : Walk w h s u time) (phaseU : u.regs phase = 1)
    (hold : held cap [] u) (wide : 2 < 2^w) :
    Exec w (loop h) s (u.setReg phase 2) (time+10) := by
  let t := u.setReg phase 2
  have test : guard.eval w u = some 1 := guard_value phaseU (by omega) wide
  have read : (Expr.reg phase).eval w u = some 1 := read_phase phaseU (by omega)
  have empty : (Expr.reg sp).eval w u = some 0 := by simp [hold.2.1]
  have cmd : Exec w (body h) u t 4 :=
    .ite_true read (by decide) (.ite_false empty (exec_setc wide))
  have halt : guard.eval w t = some 0 := guard_value (s := t) (p := 2) rfl wide wide
  have last : Walk w h u t 7 := .step test cmd (.empty t)
  exact (walk.append last).while_exec halt

end DFlat.Ram.Dispatch
