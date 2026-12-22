import DFlat.Rules.Transfer

namespace DFlat.Rules.Rotation
open Plane
variable {n e f : Nat} {M : Plane.Rotation n e f}
variable {x y z : Fin (n+1)}

theorem Turn.rotate (h : M.Triangulated) (t : Turn M x y z) : Turn M z x y := by
  obtain ⟨d,rfl,rfl,rfl⟩ := t
  refine ⟨rev (M.step (rev d)),rfl,by simp [Plane.Rotation.head,M.follows],?_⟩
  simp only [rev_rev]
  exact (M.follows (M.step (M.step (rev d)))).symm.trans (congrArg M.tail (h.tri _))

theorem Turn.edge (t : Turn M x y z) : M.H x y := by
  obtain ⟨d,h,j,_⟩ := t
  exact ⟨d,h,j⟩

theorem Turn.again (t : Turn M x y z) : ∃ w, Turn M x z w := by
  obtain ⟨d,rfl,_,rfl⟩ := t
  exact ⟨_,M.step (rev d),by simp [M.follows],rfl,rfl⟩

/-- A nonempty forward-closed list contains the entire cyclic neighborhood. -/
theorem closed (h : M.Triangulated) {l : List (Fin (n+1))} (a : M.H x y) (b : y ∈ l)
    (step : ∀ i ∈ l, ∃ j ∈ l, Turn M x i j) : h.graph.degree x ≤ l.length := by
  obtain ⟨d,dx,dy⟩ := a
  apply (h.graph.simple x).length_le_of_subset
  intro z hz
  obtain ⟨q,qx,qz⟩ := (h.adjacency _ _).mp hz
  suffices ∀ p, Orbit (fun t => M.step (rev t)) d p →
      M.tail p = x ∧ M.head p ∈ l by
    rw [← qz]
    exact (this q (M.rotation _ _ (dx.trans qx.symm))).2
  intro p path
  induction path with
  | refl => exact ⟨dx,by rw [← dy] at b; exact b⟩
  | @next t _ ih =>
    obtain ⟨j,hj,e⟩ := step _ ih.2
    have e' : Turn M x (M.head t) (M.head (M.step (rev t))) := ⟨t,ih.1,rfl,rfl⟩
    exact ⟨by simp [M.follows,ih.1],by rw [e'.next h e]; exact hj⟩

theorem cycle5 (h : M.Triangulated) (deg : h.graph.degree x = 5) (a : M.H x y) :
    ∃ b c d e, [y,b,c,d,e].Nodup ∧ Turn M x y b ∧ Turn M x b c ∧
      Turn M x c d ∧ Turn M x d e ∧ Turn M x e y := by
  obtain ⟨t,tx,ty⟩ := a
  have yb : Turn M x y (M.head (M.step (rev t))) := ⟨t,tx,ty,rfl⟩
  generalize M.head (M.step (rev t)) = b at yb
  obtain ⟨c,bc⟩ := yb.again
  obtain ⟨d,cd⟩ := bc.again
  obtain ⟨e,de⟩ := cd.again
  obtain ⟨w,ew⟩ := de.again
  have next : ∀ i j k, Turn M x i j → Turn M x i k → j = k := fun _ _ _ => Turn.next h
  have prev : ∀ i j k, Turn M x j i → Turn M x k i → j = k := fun _ _ _ => Turn.prev h
  have n1 : y ≠ b := by
    intro eq
    have t := closed h yb.edge (l := [y]) (by simp) (by
      intro i hi; simp at hi; subst i; exact ⟨b,by simp [eq],yb⟩)
    simp [deg] at t
  have n2 : y ≠ c := by
    intro eq
    have t := closed h yb.edge (l := [y,b]) (by simp) (by
      intro i hi; simp at hi; rcases hi with rfl|rfl
      · exact ⟨_,by simp,yb⟩
      · exact ⟨c,by simp [eq],bc⟩)
    simp [deg] at t
  have n3 : y ≠ d := by
    intro eq
    have t := closed h yb.edge (l := [y,b,c]) (by simp) (by
      intro i hi; simp at hi; rcases hi with rfl|rfl|rfl
      · exact ⟨_,by simp,yb⟩
      · exact ⟨_,by simp,bc⟩
      · exact ⟨d,by simp [eq],cd⟩)
    simp [deg] at t
  have n4 : y ≠ e := by
    intro eq
    have t := closed h yb.edge (l := [y,b,c,d]) (by simp) (by
      intro i hi; simp at hi; rcases hi with rfl|rfl|rfl|rfl
      · exact ⟨_,by simp,yb⟩
      · exact ⟨_,by simp,bc⟩
      · exact ⟨_,by simp,cd⟩
      · exact ⟨e,by simp [eq],de⟩)
    simp [deg] at t
  have nd : [y,b,c,d,e].Nodup := by simp [not_or]; grind
  refine ⟨_,_,_,_,nd,yb,bc,cd,de,?_⟩
  by_cases eq : w = y
  · rwa [← eq]
  have nd' : [w,y,b,c,d,e].Nodup := by simp [nd,not_or]; grind
  have zw := (ew.rotate h).rotate h
  have xw : M.H x w := (ew.again.choose_spec).edge
  have l := nd'.length_le_of_subset (l₂ := h.graph.nb x) (by
    simp [List.cons_subset,h.adjacency,xw,yb.edge,bc.edge,cd.edge,de.edge,ew.edge])
  exact False.elim (by change 6 ≤ h.graph.degree x at l; omega)

end DFlat.Rules.Rotation
