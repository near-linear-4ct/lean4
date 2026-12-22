import RamBoardRow
import RamCellDrops

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Tile Physical

def boardRowFrame (s t : State) : Prop :=
  (∀ a : Arr, a ≠ 700 → t.arrs a = s.arrs a) ∧
    ∀ r : ℕ, r < 641 ∨ 673 < r ∨ r = 650 ∨ r = 651 → t.regs r = s.regs r

def boardRowProgram (body : Cmd) : Cmd :=
  .seq (.alloc 700 (.op .mul (.const 3) (.reg 700)))
    (.seq (.assign 673 (.const 0)) (forUp 673 (.reg 700) body))

variable {m k l w C : ℕ} {H : Rotation m k l} {B : Tile.Board H} {s : State}

def RowWords (order : B.Ordering) (drop : Fin (l+1) → ℕ) (u : State)
    (i : Fin order.rings.length) : Prop :=
  (u.arrs 700)[3*i.val]? = some (B.kind (order.rings.get i)).val ∧
  (u.arrs 700)[3*i.val+1]? = some (idx ((B.poly (order.rings.get i)).dart 0)) ∧
  (u.arrs 700)[3*i.val+2]? = some (drop (order.rings.get i))

theorem ram_board_rows (order : B.Ordering) (drop : Fin (l+1) → ℕ)
    (valid : ∀ j, drop j = 0 ∨ (hub (B.kind j) = false ∧ 3 ≤ drop j ∧ drop j < rim (B.kind j)))
    (body : Cmd) (count : s.regs 700 = order.rings.length)
    (word : 3*order.rings.length+30 < 2^w)
    (stepExec : ∀ (i : Fin order.rings.length) (u : State), boardRowFrame s u →
      u.regs 673 = i.val → (u.arrs 700).length = 3*order.rings.length →
      ∃ t time, Exec w body u t time ∧ time ≤ C ∧ t.regs 673 = i.val ∧ boardRowFrame u t ∧
        (t.arrs 700).length = (u.arrs 700).length ∧ RowWords order drop t i ∧
        ∀ j : ℕ, j < 3*i.val → (t.arrs 700)[j]? = (u.arrs 700)[j]?) :
    ∃ t time, Exec w (boardRowProgram body) s t time ∧ time ≤ (C+50)*(order.rings.length+1) ∧
      Board.FaceRows t order drop ∧ boardRowFrame s t := by
  let n := order.rings.length
  let a := s.setArr 700 (List.replicate (3*n) 0)
  let b := a.setReg 673 0
  let I (p : ℕ) (u : State) :=
    u.regs 673 = p ∧ (u.arrs 700).length = 3*n ∧ boardRowFrame s u ∧
      ∀ i : Fin n, i.val < p → RowWords order drop u i
  have init : I 0 b := by
    refine ⟨by simp [b],by simp [b,a],⟨fun j h => by simp [b,a,h],?_⟩,?_⟩
    · intro j h
      have ne : j ≠ 673 := by omega
      simp [a,b,ne]
    · intro _ bad
      omega
  have small : n < 2^w := by dsimp [n]; omega
  have test (p : ℕ) (_ : p ≤ n) (u : State) (h : I p u) :
      u.regs 673 = p ∧ (Expr.reg 700).eval w u = some n :=
    ⟨h.1,LookupEval.reg ((h.2.2.1.2 700 (by decide)).trans count) small⟩
  have step : ∀ p < n, ⦃I p⦄[w] body ⦃fun t => I (p+1) (t.setReg 673 (p+1)) ∧ t.regs 673 = p⦄ ≤ fun _ => C := by
    rintro p hp u ⟨cursor,cap,frame,done⟩
    let i : Fin n := ⟨p,hp⟩
    obtain ⟨t,k,run,cost,pos,keep,length,atRow,old⟩ := stepExec i u frame cursor cap
    refine ⟨t,k,run,cost,⟨by simp,length.trans cap,⟨?_,?_⟩,?_⟩,pos⟩
    · intro j h
      exact (keep.1 j h).trans (frame.1 j h)
    · intro j h
      exact (State.setReg_regs_ne _ _ (show j ≠ 673 by omega)).trans ((keep.2 j h).trans (frame.2 j h))
    · intro j hj
      by_cases earlier : j.val < p
      · have rows := done j earlier
        exact ⟨(old _ (by change 3*j.val < 3*p; omega)).trans rows.1,
          (old _ (by change 3*j.val+1 < 3*p; omega)).trans rows.2.1,
          (old _ (by change 3*j.val+2 < 3*p; omega)).trans rows.2.2⟩
      · have eq : j = i := Fin.ext (by dsimp [i]; omega)
        subst j
        exact atRow
  obtain ⟨t,time,loop,tm,_,_,frame,done⟩ := Triple.forUp_const I n C (by omega) small test step _ init
  have boot : Exec w (.alloc 700 (.op .mul (.const 3) (.reg 700))) s a (3+3*n) :=
    .alloc (LookupEval.mul (eval_const (by omega)) (LookupEval.reg count small) (by dsimp [n]; omega))
  have seed : Exec w (.assign 673 (.const 0)) a b 2 := exec_setc (by omega)
  refine ⟨t,(3+3*n)+(2+time),boot.seq (seed.seq loop),?_,?_,frame⟩
  · have tim : time ≤ 3+n*(7+C) := tm
    change 3+3*n+(2+time) ≤ (C+50)*(n+1)
    rw [Nat.mul_succ,Nat.mul_comm (C+50) n]
    have bound := Nat.mul_le_mul_left n (show 7+C+3 ≤ C+50 by omega)
    rw [Nat.mul_add] at bound
    omega
  · exact ⟨(frame.2 700 (by decide)).trans count,fun i => (done i i.isLt).1,
      fun i => (done i i.isLt).2.1,fun i => (done i i.isLt).2.2,valid⟩

end DFlat.Ram.Peel
