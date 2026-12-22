import DFlat.Rules.WheelModels
import DFlat.Rules.Locality

/-! Rewrite the charge sum at a vertex in cyclic order. On a wheel
of degree at least 9 no outgoing rule can apply. -/
namespace DFlat.Cartwheel
open Plane Charge Rules Rules.Rotation

variable {n e f : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}
  {x y : Fin (n+1)}

private theorem sum_perm {a b : List Int} (p : a.Perm b) : a.sum = b.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp; omega
  | trans _ _ ih jh => exact ih.trans jh

private theorem sum_filter (A : List (Fin (n+1))) (P : Fin (n+1) → Int)
    (xs : List (Fin (n+1))) :
    (xs.map (fun u => if u ∈ A then P u else 0)).sum =
      ((xs.filter fun u => decide (u ∈ A)).map P).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases b : x ∈ A <;> simp [b,ih]

theorem cyclic_charge {is : List Nat} {v : Nat → Fin (n+1)}
    (h : (is.map v).Perm (t.graph.nb x)) (φ : Fin (n+1) → Fin (n+1) → Int) :
    t.graph.finalCharge φ x =
      10 * (6 - (is.length : Int)) +
      ((is.map fun i => φ (v i) x).sum - (is.map fun i => φ x (v i)).sum) := by
  let vs := List.finRange (n+1)
  let A := t.graph.nb x
  have nd : (vs.filter (fun u => decide (u ∈ A))).Nodup :=
    List.filter_sublist.nodup (List.nodup_finRange _)
  have perm : (vs.filter (fun u => decide (u ∈ A))).Perm A :=
    (List.perm_ext_iff_of_nodup nd (t.graph.simple x)).mpr (by intro i; simp [vs,A])
  have sum (P : Fin (n+1) → Int) :
      (vs.map fun u => if u ∈ A then P u else 0).sum = (is.map fun i => P (v i)).sum := by
    rw [sum_filter]
    simpa [List.map_map,Function.comp_def] using sum_perm ((perm.trans h.symm).map P)
  have eq : t.graph.degree x = is.length := by
    rw [Graph.degree,← h.length_eq,List.length_map]
  have e (y) : x ∈ t.graph.nb y ↔ y ∈ A := ⟨t.graph.sym,t.graph.sym⟩
  have ein : (fun y => t.graph.sent φ y x) = fun y => if y ∈ A then φ y x else 0 := by
    funext y
    by_cases p : x ∈ t.graph.nb y
    · simp [Graph.sent,p,(e y).mp p]
    · simp [Graph.sent,p,mt (e y).mpr p]
  rw [Graph.finalCharge,eq,ein]
  exact congrArg (fun z => 10 * (6 - (is.length : Int)) + z)
    (by rw [← sum (fun y => φ y x),← sum (φ x)]; rfl)

private theorem low_sender :
    rules.all (fun r => (r.row 1).hi != 0 && (r.row 1).hi ≤ 8) = true := by decide +kernel

theorem no_send (t : G.Triangulated) (large : 9 ≤ t.graph.degree x) (y) :
    phi t x y = 0 := by
  have none (r) (hr : r ∈ rules) : sent (Applies (frame t) x y) r = 0 := by
    have impossible : ¬ Applies (frame t) x y r := by
      rintro ⟨f,m⟩
      have hi := List.all_eq_true.mp low_sender _ hr
      simp only [Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at hi
      have p := (m.degree 1).2.resolve_left hi.1
      rw [m.source] at p
      exact Nat.not_le_of_lt large (Nat.le_trans p hi.2)
    exact ite_eq_right impossible
  unfold phi transfer
  rw [List.map_congr_left none]
  suffices ∀ l : List Rule, (l.map fun _ => (0:Nat)).sum = 0 by simp [this]
  intro l
  induction l <;> simp_all

noncomputable def deficit (t : G.Triangulated) (x y : Fin (n+1)) := 5 - phi t y x

theorem budget {is : List Nat} {v : Nat → Fin (n+1)}
    (h : (is.map v).Perm (t.graph.nb x)) (pos : 0 ≤ t.graph.finalCharge (phi t) x)
    (large : 9 ≤ t.graph.degree x) :
    (is.map (fun i => deficit t x (v i))).sum ≤ 60 - 5 * (is.length : Int) := by
  rw [cyclic_charge h] at pos
  have out (l : List Nat) : (l.map (fun i => phi t x (v i))).sum = 0 := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons,List.sum_cons,no_send t large,ih]; decide
  have eq (l : List Nat) :
      (l.map (fun i => deficit t x (v i))).sum =
      5 * (l.length : Int) - (l.map fun i => phi t (v i) x).sum := by
    induction l with
    | nil => simp
    | cons a l ih => rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,List.length_cons,ih]; unfold deficit; omega
  rw [out] at pos
  rw [eq]
  omega

/-- There is a cyclic enumeration starting at any prescribed neighbor. -/
theorem enumerate (t : G.Triangulated) {k : Nat} (deg : t.graph.degree x = k)
    (small : k ≤ 11) (first : G.H x y) :
    ∃ v : Nat → Fin (n+1), v 0 = x ∧ v 1 = y ∧
      ((Wheel.rim k).map v).Perm (t.graph.nb x) ∧
      ∀ p ∈ turns (Wheel.rim k), Turn G x (v p.1) (v p.2) := by
  let known := fun i : Nat => decide (i ≤ 1)
  let v := fun i : Nat => if i=0 then x else y
  have lo := t.localTriangles.minDeg x
  have ok : (Wheel.rim k).Nodup ∧ 1 ∈ Wheel.rim k ∧
      ((turns (Wheel.rim k)).filter fun p => known p.1 && !(known p.2)).length ≤ 1 ∧
      (turns (Wheel.rim k)).all (fun p => !(known p.1 && known p.2)) = true := by
    have h : k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold known <;> decide
  have adj : ∀ i ∈ Wheel.rim k, known i = true → G.H x (v i) := by
    intro i hi _
    have ne : i ≠ 0 := by obtain ⟨_,_,h⟩ := List.mem_range'.mp hi; omega
    simpa [v,ne] using first
  have next : ∀ p ∈ turns (Wheel.rim k), known p.1 = true → known p.2 = true →
      Turn G x (v p.1) (v p.2) := by
    intro p hp a b
    have := List.all_eq_true.mp ok.2.2.2 _ hp
    simp [a,b] at this
  obtain ⟨w,eq,perm,steps⟩ := expand t ok.1 (by simp [Wheel.rim,deg] :
    (Wheel.rim k).length = t.graph.degree x) ⟨1,ok.2.1,rfl⟩ ok.2.2.1 adj next
  exact ⟨w,eq 0 rfl,eq 1 rfl,perm,steps⟩

end DFlat.Cartwheel
