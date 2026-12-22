import DFlat.Plane.Parity

namespace DFlat.Plane
namespace Rotation

open Outside
variable {n e f : Nat} (G : Rotation n e f)

/-- An internal walk gives a mod-two edge set supported inside its vertex
set. Backtracking and repeated edges cancel. -/
theorem edge_set {A : Fin (n+1) → Prop} {u v} (h : Inside G.H A u v) :
    ∃ z : Bits e,
      (∀ w, G.boundary z w = (decide (u=w) ^^ decide (v=w))) ∧
      ∀ d : Dart e, ¬ A (G.tail d) → z d.1 = false := by
  induction h with
  | stay =>
    refine ⟨fun _ => false,?_,fun _ _ => rfl⟩
    intro w
    simp [boundary, parity_zero]
  | edge h hu hv =>
    obtain ⟨d,rfl,rfl⟩ := h
    refine ⟨fun i => decide (i=d.1),G.boundary_single d,?_⟩
    rintro ⟨i,b⟩ h
    obtain ⟨j,c⟩ := d
    simp only [decide_eq_false_iff_not]
    rintro rfl
    cases b <;> cases c <;> first | exact h hu | exact h hv
  | rev _ ih =>
    obtain ⟨z,hz,ha⟩ := ih
    exact ⟨z,fun w => (hz w).trans (Bool.xor_comm _ _), ha⟩
  | trans _ _ ih jh =>
    obtain ⟨z,hz,ha⟩ := ih
    obtain ⟨y,hy,hb⟩ := jh
    exact ⟨fun i => z i ^^ y i,
      fun w => by rw [G.boundary_add,hz,hy,xor_cancel],
      fun d h => by simp [ha d h,hb d h]⟩

/-- Paths from vertex zero give arbitrary boundary data at the remaining
vertices. The parity at the root is not specified. -/
theorem realize (x : Bits n) :
    ∃ z, ∀ i : Fin n, G.boundary z i.succ = x i := by
  have build (l : List (Fin n)) (hl : l.Nodup) :
      ∃ z, ∀ i : Fin n, G.boundary z i.succ = (decide (i ∈ l) && x i) := by
    induction l with
    | nil =>
      refine ⟨fun _ => false,?_⟩
      intro i
      simp [boundary,parity_zero]
    | cons a l ih =>
      rw [List.nodup_cons] at hl
      obtain ⟨z,hz⟩ := ih hl.2
      by_cases hx : x a = true
      · obtain ⟨p,hp,_⟩ := G.edge_set (G.connected 0 a.succ trivial trivial)
        refine ⟨fun j => p j ^^ z j,?_⟩
        intro i
        rw [G.boundary_add,hp,hz]
        have ne : (0 : Fin (n+1)) ≠ i.succ := Ne.symm (Fin.succ_ne_zero _)
        by_cases e : i = a
        · subst i
          simp [hx,hl.1,ne]
        · simp [e, Ne.symm e,ne]
      · refine ⟨z,?_⟩
        intro i
        rw [hz]
        by_cases e : i = a
        · subst i; simp [Bool.eq_false_iff.mpr hx]
        · simp [e]
  obtain ⟨z,hz⟩ := build _ (List.nodup_finRange n)
  exact ⟨z,fun i => by simpa using hz i⟩

/-- Dual connectedness follows from primal connectedness and the rotations.
Fixing the label of face zero makes the face cut map injective. -/
theorem cut_injective (y y' : Bits f)
    (h : G.cut (front false y) = G.cut (front false y')) : y = y' := by
  let g := fun (d : Dart e) => front false y (G.face d) ^^ front false y' (G.face d)
  have edge (a : Dart e) (_ : True) : g a = g (rev a) := by
    have eq := congrFun h a.1
    unfold cut at eq
    rw [across_rev _ a,across_rev _ a] at eq
    have t : ∀ a b c d : Bool, (a ^^ b) = (c ^^ d) → (a ^^ c) = (b ^^ d) := by decide
    exact t _ _ _ _ eq
  have around (a : Dart e) (h : True) : g a = g (G.step (rev a)) := by
    simpa only [g,G.stays] using edge a h
  funext i
  obtain ⟨a,ha⟩ := G.hasFace 0
  obtain ⟨b,hb⟩ := G.hasFace i.succ
  have eq := G.propagate (A := fun _ => True) edge around
    (G.connected (G.tail a) (G.tail b) trivial trivial) a b rfl rfl
  simp [g,ha,hb] at eq
  grind

/-- Every even subgraph of a sphere map is the boundary of a family of
faces. The only numerical hypothesis here is the Euler identity. -/
theorem even_is_cut (sphere : G.Spherical) (z : Bits e)
    (hz : ∀ v, G.boundary z v = false) : ∃ y, G.cut y = z := by
  let path := fun x => Classical.choose (G.realize x)
  have hp (x) (i : Fin n) : G.boundary (path x) i.succ = x i :=
    Classical.choose_spec (G.realize x) i
  let pack := fun (x : Bits n) (y : Bits f) (j : Fin e) =>
    path x j ^^ G.cut (front false y) j
  have key (x : Bits n) (y : Bits f) (i : Fin n) :
      G.boundary (pack x y) i.succ = x i := by
    unfold pack
    rw [G.boundary_add,hp,G.cut_even,Bool.xor_false]
  have inj : ∀ x y x' y', pack x y = pack x' y' → x = x' ∧ y = y' := by
    intro x y x' y' eq
    have hxx : x = x' := by
      funext i
      rw [← key x y i, eq, key]
    subst x'
    refine ⟨rfl,G.cut_injective y y' ?_⟩
    funext j
    exact Bool.xor_right_inj.mp (congrFun eq j)
  have euler : n+f=e := by unfold Spherical at sphere; omega
  -- Translate by the chosen representative of zero. It need not itself be zero.
  let zero : Bits n := fun _ => false
  obtain ⟨x,y,eq⟩ := packed_onto euler pack inj (fun j => path zero j ^^ z j)
  have hx : x = zero := by
    funext i
    rw [← key x y i, eq, G.boundary_add,hp,hz,Bool.xor_false]
  subst x
  exact ⟨front false y,funext fun j => Bool.xor_right_inj.mp (congrFun eq j)⟩

end Rotation
end DFlat.Plane
