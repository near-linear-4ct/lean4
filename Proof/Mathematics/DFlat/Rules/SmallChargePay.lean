import DFlat.Rules.SmallChargeRules
import DFlat.Rules.Close

/-! Conservation of Mayer's packets at degree five and six. A packet
is charged to exactly one direction. Advance it to the next spoke
or the next-but-one spoke. The small exceptional fans get a separate
certificate in the catalogue. -/
namespace DFlat.Rules.SmallCharge
open Plane Rotation

variable {n e f : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}
    {x y z u v j k p c q r s : Fin (n+1)} {b : Bool}

theorem close5 (t : G.Triangulated) (dc : D t c = 5) (a : Dir G b c j v)
    (d : Dir G b c v u) (h : Dir G b c u q) (i : Dir G b c q r) :
    Dir G b c r j := by
  cases b
  · exact Propagation.close5 t dc a d h i
  · exact Propagation.close5 t dc i h d a

theorem close6 (t : G.Triangulated) (dc : D t c = 6) (a : Dir G b c j v)
    (d : Dir G b c v u) (h : Dir G b c u q) (i : Dir G b c q r) (l : Dir G b c r s) :
    Dir G b c s j := by
  cases b
  · exact Propagation.close6 t dc a d h i l
  · exact Propagation.close6 t dc l i h d a

structure Clear (t : G.Triangulated) (v : Fin (n+1)) : Prop where
  low : ∀ x, G.H v x → 5 ≤ D t x
  three : ∀ b c j u q, Minor t c → Minor t u → D t q = 5 →
    Dir G b c j v → Dir G b c v u → Dir G b c u q → D t j ≠ 5
  four : ∀ b c j u q r, D t v = 6 → Minor t c → Minor t u → Minor t q → D t r = 5 →
    Dir G b c j v → Dir G b c v u → Dir G b c u q → Dir G b c q r →
    6 ≤ D t j ∧ (D t c = 5 → 7 ≤ D t j ∧ D t u = 6)
  five : ∀ b c j u q r s, D t v = 6 → D t c = 6 → D t u = 6 → Minor t q → Minor t r →
    D t s = 5 → Dir G b c j v → Dir G b c v u → Dir G b c u q → Dir G b c q r →
    Dir G b c r s → 7 ≤ D t j

theorem pay1 (h : Clear t v) (dv : Minor t v)
    (u₁ : Dir G b v u c) (u₂ : Dir G b v c j) (du : D t u = 5) :
    fires t v c (two b) ∨ fires t v j (three b) := by
  have dc := h.low c u₁.last
  by_cases hi : 7 ≤ D t c
  · exact .inl (sendTwo dv hi du u₁.last u₁)
  exact .inr (sendThree dv (h.low j u₂.last) (by unfold Minor; omega) du u₂.last u₁ u₂)

theorem pay3 (h : Clear t v) (dv : Minor t v)
    (a : Dir G b v u c) (d : Dir G b v c j) (hit : fires t u v (three b)) :
    fires t v j (four b) := by
  obtain ⟨q,du,dc,dq,uq⟩ := gotThree a hit
  have jv := (d.rotate t).rotate t
  have vu := a.rotate t
  have no := h.three b c j u q dc du dq jv vu uq
  have low := h.low j d.last
  exact sendFour dv (by omega) dc du dq d.last jv vu uq

theorem pay4 (h : Clear t v) (dv : Minor t v)
    (a : Dir G b v u c) (d : Dir G b v c j) (hit : fires t u v (four b)) :
    fires t v j (five b) ∨ fires t v j (six b) := by
  have sixv : D t v = 6 := by
    obtain ⟨F,m⟩ := hit
    have le := m.low 2
    rw [m.target] at le
    have lo : 6 ≤ D t v := by cases b <;> exact le
    unfold Minor at dv; omega
  obtain ⟨q,r,du,dc,dq,dr,uq,qr⟩ := gotFour a hit
  have jv := (d.rotate t).rotate t
  have vu := a.rotate t
  obtain ⟨low,more⟩ := h.four b c j u q r sixv dc du dq dr jv vu uq qr
  rcases dc with five|six
  · exact .inr (sendSix sixv (more five).1 (more five).2 five dr dq d.last
      jv vu uq qr (close5 t five jv vu uq qr))
  exact .inl (sendFive sixv low six du dq dr d.last jv vu uq qr)

theorem pay5 (h : Clear t v) (dv : Minor t v)
    (a : Dir G b v u c) (d : Dir G b v c j) (hit : fires t u v (five b)) :
    fires t v j (seven b) := by
  have sixv : D t v = 6 := by
    obtain ⟨F,m⟩ := hit
    have le := m.low 2
    rw [m.target] at le
    have lo : 6 ≤ D t v := by cases b <;> exact le
    unfold Minor at dv; omega
  obtain ⟨q,r,s,du,dc,dq,dr,ds,uq,qr,rs⟩ := gotFive a hit
  have jv := (d.rotate t).rotate t
  have vu := a.rotate t
  have high := h.five b c j u q r s sixv dc du dq dr ds jv vu uq qr rs
  exact sendSeven sixv high dc du dq dr ds d.last jv vu uq qr rs (close6 t dc jv vu uq qr rs)

open Classical
noncomputable section

def fee (P : Prop) : Int := if P then 1 else 0

def incoming (t : G.Triangulated) (v : Fin (n+1)) (b : Bool) (u : Fin (n+1)) :=
  fee (D t u = 5) + fee (fires t u v (three b)) + fee (fires t u v (four b)) +
    fee (fires t u v (five b))

def nearPay (t : G.Triangulated) (v : Fin (n+1)) (b : Bool) (u : Fin (n+1)) :=
  fee (fires t v u (two b))

def farPay (t : G.Triangulated) (v : Fin (n+1)) (b : Bool) (u : Fin (n+1)) :=
  fee (fires t v u (three b)) + fee (fires t v u (four b)) + fee (fires t v u (five b)) +
    fee (fires t v u (six b)) + fee (fires t v u (seven b))

private theorem pays {P Q : Prop} (h : P → Q) : fee P ≤ fee Q := by
  unfold fee; split <;> split <;> grind

private theorem split_pay {P Q R : Prop} (h : P → Q ∨ R) : fee P ≤ fee Q + fee R := by
  unfold fee; split <;> split <;> split <;> grind

theorem pointwise (h : Clear t v) (dv : Minor t v)
    (a : Dir G b v u c) (d : Dir G b v c j) :
    incoming t v b u ≤ nearPay t v b c + farPay t v b j := by
  have h₁ := split_pay (pay1 h dv a d)
  have h₂ := pays (pay3 h dv a d)
  have h₃ := split_pay (pay4 h dv a d)
  have h₄ := pays (pay5 h dv a d)
  unfold incoming nearPay farPay
  omega
end
end DFlat.Rules.SmallCharge
