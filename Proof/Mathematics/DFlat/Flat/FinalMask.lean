import DFlat.Flat.Test

/-!
Three bits record the lower cut points 5,6,7 below a degree interval.
Three more record the cuts at or above its upper endpoint. On the
opposite side the two triples are reversed, so that a single common
bit rules out a common degree.
-/
namespace DFlat.Flat
open Plane Rules Rules.Rotation Rules.Wheel Cartwheel

private def highBits (n : Nat) :=
  if n ≤ 5 then 0 else if n ≤ 6 then 1 else if n ≤ 7 then 3 else 7
private def lowBits (n : Nat) :=
  if n ≤ 5 then 7 else if n ≤ 6 then 6 else if n ≤ 7 then 4 else 0

private theorem disjoint {i j : Nat} (h : i ≤ j) : highBits i &&& lowBits j = 0 := by
  unfold highBits lowBits
  split <;> repeat first | rfl | split | omega

private theorem glue_bits {x y X Y : Nat} (l : x < 8) (r : y < 8)
    (z : x &&& y = 0) (e : X &&& Y = 0) :
    (x ||| (X <<< 3)) &&& (y ||| (Y <<< 3)) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases h : j ≥ 3
  · have low : 8 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) h
    have x0 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le l low)
    have y0 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le r low)
    simp [x0,y0,h,← Nat.testBit_and,e]
  · simp [h,← Nat.testBit_and,z]

private def code (s : State) (back : Bool) : List Nat → Nat
  | [] => 0
  | i::l =>
    let a := if i ≤ 5*s.word.length then highBits (s.lo i) else 0
    let b := if i ≤ 5*s.word.length then lowBits (s.hi i) else 0
    let t := code s back l
    if back then b ||| ((a ||| (t <<< 3)) <<< 3) else a ||| ((b ||| (t <<< 3)) <<< 3)

def mask (s : State) (i : Nat) (back : Bool) := code s back (Edge.labels s.word i back)

private theorem codes_disjoint {s r : State} {u v : Nat → Nat} (h : s.Matches u)
    (k : r.Matches v) {xs ys : List Nat} (eq : xs.map u = ys.map v) :
    code s false xs &&& code r true ys = 0 := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp_all [code]
  | cons i xs ih =>
    cases ys with
    | nil => simp at eq
    | cons j ys =>
      obtain ⟨d,t⟩ := List.cons.inj eq
      simp only [code,Bool.false_eq_true,ite_false,ite_true]
      have H (i : Nat) : highBits i < 8 := by unfold highBits; split <;> repeat first | decide | split
      have L (i : Nat) : lowBits i < 8 := by unfold lowBits; split <;> repeat first | decide | split
      refine glue_bits (by split; exact H _; decide) (by split; exact L _; decide) ?_
        (glue_bits (by split; exact L _; decide) (by split; exact H _; decide) ?_ (ih t))
      · split <;> split <;> try simp
        next a b =>
          have := h i a
          have := k j b
          exact disjoint (by omega)
      · split <;> split <;> try simp
        next a b =>
          have := h i a
          have := k j b
          rw [Nat.and_comm]
          exact disjoint (by omega)

def PairStep (s r : State) (i j : Nat) := mask s i false &&& mask r j true == 0

variable {n e f : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}
  {x y : Fin (n+1)} {F H : Nat → Fin (n+1)} {s r : State} {i j : Nat}

theorem allowed (p : s.Realizes t x F) (q : r.Realizes t y H)
    (hs : Edge.soundWord s.word = true) (hr : Edge.soundWord r.word = true)
    (mi : i ∈ rim s.word.length) (mj : j ∈ rim r.word.length)
    (di : 7 ≤ t.graph.degree (F i)) (dj : 7 ≤ t.graph.degree (H j))
    (xy : F i = y) (yx : H j = x) : PairStep s r i j = true := by
  have same := Edge.aligned p q (Edge.ready p hs mi di) (Edge.ready q hr mj dj) xy yx
  apply beq_iff_eq.mpr
  exact codes_disjoint p.bounds q.bounds (by rw [← List.map_map,same,List.map_map])

end DFlat.Flat
