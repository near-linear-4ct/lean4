import DFlat.Cartwheel.Words
import DFlat.Rules.WheelModels

/-! A word with no clipped letter specifies the wheel used in the
finite star checks. Only the hub may have degree above eight. -/
namespace DFlat.Cartwheel
open Plane Rules Rules.Rotation Rules.Wheel

variable {n e f : Nat} {G : Plane.Rotation n e f} {x : Fin (n+1)} {d : Nat}
    {v : Nat → Fin (n+1)} {l : List Nat}

theorem basicWheel (t : G.Triangulated) (deg : t.graph.degree x = d) (root : v 0 = x)
    (perm : ((rim d).map v).Perm (t.graph.nb x))
    (spin : ∀ p ∈ turns (rim d), Turn G x (v p.1) (v p.2))
    (word : (rim d).map (stamp t ∘ v) = l)
    (cap : ∀ a ∈ l, a ≤ 8) :
    Model t x v (d::l) (fan 0 (rim d)) ∧
    ∀ i, i < (d::l).length → t.graph.Ball x 2 (v i) := by
  subst l
  have slot (j : Nat) (hj : j < d) : j+1 ∈ rim d :=
    List.mem_range'.mpr ⟨j,hj,by omega⟩
  have small (j : Nat) (hj : j < d) : t.graph.degree (v (j+1)) ≤ 8 := by
    have h := cap _ (List.mem_map_of_mem (slot j hj))
    simp only [Function.comp_apply,stamp] at h
    omega
  have ball : ∀ i, i < (d :: (rim d).map (stamp t ∘ v)).length → t.graph.Ball x 2 (v i) := by
    intro i hi
    cases i with
    | zero => rw [root]; exact ⟨.self _,.inl rfl⟩
    | succ j =>
      have lt : j < d := by simpa [rim] using hi
      exact ⟨.step (.self 1) (.inl rfl) (perm.mem_iff.mp (List.mem_map_of_mem (slot _ lt))),
        .inr (small _ lt)⟩
  refine ⟨⟨?_,fun i hi => (ball i hi).1.near,fan_real t (by rw [root]; exact spin)⟩,ball⟩
  intro i m h
  cases i with
  | zero => simpa [root,deg] using h
  | succ j =>
    rw [List.getElem?_cons_succ,List.getElem?_map] at h
    obtain ⟨y,hy,eq⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨lt,atj⟩ := List.getElem?_eq_some_iff.mp hy
    have e : y = j+1 := by rw [← atj]; simp [rim,Nat.add_comm]
    rw [e,Function.comp_apply,stamp,Nat.min_eq_left (Nat.le_trans
       (small j (by simpa [rim] using lt)) (by decide))] at eq
    exact eq

end DFlat.Cartwheel
