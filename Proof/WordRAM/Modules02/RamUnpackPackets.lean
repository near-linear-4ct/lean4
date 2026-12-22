import RamMaskOutput
import GraphMinor.Compute.Logic

/-! Consume a tagged packet, either skipping its data or copying its data
words to the contiguous destination interval. -/

namespace DFlat.Ram.Unpack
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Local

variable {s t : State} {d w : ℕ}

def moveSource (k : ℕ) : Cmd := .assign 491 (.op .add (.reg 491) (.const k))
private def moveDest : Cmd := .assign 492 (.op .add (.reg 492) (.const 1))
private def packetTag (d : Arr) : Expr := .read d (.reg 491)
private def packetValue (d : Arr) : Expr := .read d (.op .add (.reg 491) (.const 1))
private def packetStep (d : Arr) (copy : Bool) : Cmd :=
  if copy then .seq (.write 403 (.reg 492) (packetValue d)) (.seq moveDest (moveSource 2))
  else moveSource 2

def parsePacket (d : Arr) (copy : Bool) : Cmd :=
  .seq (.while (packetTag d) (packetStep d copy)) (moveSource 1)

theorem move_source (k : ℕ) (fit : s.regs 491 + k < 2^w) :
    Exec w (moveSource k) s (s.setReg 491 (s.regs 491+k)) 4 :=
  .assign ((eval_op (eval_reg (by omega)) (eval_const (by omega))).trans (binop_add fit))

theorem drop_word {offset : ℕ} {xs rest : List ℕ}
    (data : (s.arrs d).drop offset = xs ++ rest) (j : ℕ) (lt : j < xs.length) :
    (s.arrs d)[offset+j]? = xs[j]? := by
  have h := congrArg (fun l : List ℕ => l[j]?) data
  rwa [List.getElem?_drop, List.getElem?_append_left lt] at h

private def growth (copy : Bool) (xs : List ℕ) := if copy then xs.length else 0

structure Parsed (s t : State) (copy : Bool) (xs : List ℕ) : Prop where
  source : t.regs 491 = s.regs 491 + (packet xs).length
  dest : t.regs 492 = s.regs 492 + growth copy xs
  cap : (t.arrs 403).length = (s.arrs 403).length
  copied : copy = true → ∀ j < xs.length, (t.arrs 403)[s.regs 492+j]? = xs[j]?
  other : ∀ j, (j < s.regs 492 ∨ s.regs 492 + growth copy xs ≤ j) →
    (t.arrs 403)[j]? = (s.arrs 403)[j]?
  arrs : ∀ j, j ≠ 403 → t.arrs j = s.arrs j
  regs : ∀ j, j ≠ 491 → j ≠ 492 → t.regs j = s.regs j

private def stepState (s : State) (copy : Bool) (x : ℕ) : State :=
  (if copy then (s.writeArr 403 (s.regs 492) x).setReg 492 (s.regs 492+1) else s).setReg
    491 (s.regs 491+2)

private theorem step_spec (copy : Bool) (x : ℕ)
    (lookup : (s.arrs d)[s.regs 491+1]? = some x) (fit : s.regs 491+2 < 2^w)
    (ready : copy = true → s.regs 492 < (s.arrs 403).length ∧ s.regs 492+1 < 2^w ∧ x < 2^w) :
    ∃ k, Exec w (packetStep d copy) s (stepState s copy x) k ∧ k ≤ 14 := by
  cases copy
  · exact ⟨4, move_source 2 fit, by decide⟩
  · obtain ⟨room, lim, word⟩ := ready rfl
    let a := s.writeArr 403 (s.regs 492) x
    let b := a.setReg 492 (s.regs 492+1)
    have val : (packetValue d).eval w s = some x :=
      eval_read ((eval_op (eval_reg (show s.regs 491 < 2^w by omega))
        (eval_const (show 1 < 2^w by omega))).trans (binop_add (by omega))) lookup word
    have put : Exec w (.write 403 (.reg 492) (packetValue d)) s a 6 :=
      .write (eval_reg (show s.regs 492 < 2^w by omega)) val room
    have inc : Exec w moveDest a b 4 :=
      .assign ((eval_op (eval_reg (show a.regs 492 < 2^w by exact Nat.lt_of_succ_lt lim))
        (eval_const (show 1 < 2^w by omega))).trans (binop_add lim))
    exact ⟨14, put.seq (inc.seq (move_source 2 (s := b) fit)), le_rfl⟩

theorem parse_packet (copy : Bool) (xs rest : List ℕ) (ne : d ≠ 403)
    (data : (s.arrs d).drop (s.regs 491) = packet xs ++ rest)
    (fit : s.regs 491+(packet xs).length < 2^w)
    (room : copy = true → s.regs 492+xs.length ≤ (s.arrs 403).length ∧
      s.regs 492+xs.length < 2^w ∧ ∀ x ∈ xs, x < 2^w) :
    ∃ t time, Exec w (parsePacket d copy) s t time ∧ time ≤ 16*xs.length+6 ∧ Parsed s t copy xs := by
  induction xs generalizing s with
  | nil =>
    have z : (s.arrs d)[s.regs 491]? = some 0 := by
      simpa [packet] using drop_word data 0 (by decide : 0 < ([0] : List ℕ).length)
    have h : (packetTag d).eval w s = some 0 :=
      eval_read (eval_reg (show s.regs 491 < 2^w by simpa [packet] using Nat.lt_of_succ_lt fit)) z
        (by omega)
    let u := s.setReg 491 (s.regs 491+1)
    refine ⟨u, 6, (Exec.while_false h).seq (move_source 1 fit), by decide,
      ⟨rfl, ?_, rfl, by simp, fun _ _ => rfl, fun _ _ => rfl, ?_⟩⟩
    · cases copy <;> rfl
    · intro j ne _
      simp [u, ne]
  | cons x xs ih =>
    have shape : (packet (x::xs)).length = 2+(packet xs).length := by
      change (1 :: x :: packet xs).length = _
      simp; omega
    have stepFit : s.regs 491+2 < 2^w := by rw [shape] at fit; omega
    have tagRead : (s.arrs d)[s.regs 491]? = some 1 := by
      have read := drop_word data 0 (by rw [shape]; omega)
      change (s.arrs d)[s.regs 491+0]? = some 1 at read
      simpa using read
    have valueRead : (s.arrs d)[s.regs 491+1]? = some x :=
      drop_word data 1 (by rw [shape]; omega)
    have h : (packetTag d).eval w s = some 1 :=
      eval_read (eval_reg (show s.regs 491 < 2^w by omega)) tagRead (by omega)
    let u := stepState s copy x
    obtain ⟨k, step, tk⟩ := step_spec copy x valueRead stepFit (by
      intro mode
      obtain ⟨l, f, all⟩ := room mode
      have sz : 0 < (x::xs).length := by simp
      exact ⟨by omega, by omega, all x List.mem_cons_self⟩)
    have source : u.regs 491 = s.regs 491+2 := by cases copy <;> simp [u,stepState]
    have dest : u.regs 492 = s.regs 492+copy.toNat := by cases copy <;> simp [u,stepState]
    have cap : (u.arrs 403).length = (s.arrs 403).length := by cases copy <;> simp [u,stepState]
    have frame (j : ℕ) (ne : j ≠ 403) : u.arrs j = s.arrs j := by cases copy <;> simp [u,stepState,ne]
    have tail : (u.arrs d).drop (u.regs 491) = packet xs ++ rest := by
      rw [source,frame d ne,← List.drop_drop,data]
      rfl
    obtain ⟨t, time, run, cost, done⟩ := ih tail (by rw [source]; rw [shape] at fit; omega)
      (by intro mode; obtain ⟨l,f,all⟩ := room mode
          simp only [dest,mode,Bool.toNat_true,cap] at *
          exact ⟨by simp at l; omega, by simp at f; omega, fun y hy => all y (.tail _ hy)⟩)
    have g : growth copy (x::xs) = copy.toNat + growth copy xs := by
      cases copy <;> simp [growth, Nat.add_comm]
    have cell (j : ℕ) (outside : copy = false ∨ s.regs 492 ≠ j) :
        (u.arrs 403)[j]? = (s.arrs 403)[j]? := by
      cases copy with
      | false => rfl
      | true =>
        have ne := outside.resolve_left (by decide)
        simpa only [u,stepState,↓reduceIte,State.setReg_arrs,State.writeArr_arrs_self] using
          (List.getElem?_set_ne (l := s.arrs 403) (a := x) ne)
    unfold parsePacket at run
    cases run with
    | seq whileRun endRun =>
      refine ⟨t, _, (Exec.while_true h (by decide) step whileRun).seq endRun, ?_,
        ⟨?_, ?_, done.cap.trans cap, ?_, ?_, ?_, ?_⟩⟩
      · change 2+k+_+_ ≤ _
        simp only [List.length_cons] at *
        omega
      · rw [done.source,shape,source,Nat.add_assoc]
      · rw [done.dest,dest,g,Nat.add_assoc]
      · intro mode j hj
        cases j with
        | zero =>
          have earlier : s.regs 492+0 < u.regs 492 := by simp [dest,mode]
          rw [done.other _ (.inl earlier)]
          have pos := (room mode).1
          rw [Nat.add_zero]
          simpa only [u,stepState,mode,↓reduceIte,State.setReg_arrs,State.writeArr_arrs_self,
            List.getElem?_cons_zero] using
            (List.getElem?_set_self (l := s.arrs 403) (a := x) (by simp at pos; omega : s.regs 492 < (s.arrs 403).length))
        | succ j =>
          have lt : j < xs.length := Nat.lt_of_succ_lt_succ hj
          simpa [dest,mode,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using done.copied mode j lt
      · intro j outside
        have outer : j < u.regs 492 ∨ u.regs 492 + growth copy xs ≤ j := by
          rw [dest]
          rw [g] at outside
          rcases outside with lt | ge
          · exact .inl (by omega)
          · exact .inr (by omega)
        refine (done.other j outer).trans (cell j ?_)
        cases copy with
        | false => exact .inl rfl
        | true =>
          change j < s.regs 492 ∨ s.regs 492+(xs.length+1) ≤ j at outside
          exact .inr (fun eq => by subst j; omega)
      · intro j ne'
        exact (done.arrs j ne').trans (frame j ne')
      · intro j n₁ n₂
        rw [done.regs j n₁ n₂]
        cases copy <;> simp [u,stepState,n₁,n₂]

end DFlat.Ram.Unpack
