import ElevenSimple
import RimBound
import DFlat.Cartwheel.Slack

namespace DFlat.Structure
open Plane Rules Cartwheel Rules.Rotation Charge
variable {n e f : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}
    {x : Fin (n+1)}

theorem neighbor_min (t : G.Triangulated) (no : ¬ found G (t.graph.Ball x 2)) :
    ∀ y, G.H x y → 5 ≤ t.graph.degree y := by
  intro y edge
  apply Nat.le_of_not_gt
  intro low
  obtain ⟨i,u,_,app,_,sing⟩ := low_appearance t (show t.graph.degree y ≤ 4 by omega)
  refine no ⟨.inr (i,u),.inr app,⟨y,(sing y).mpr rfl⟩,?_⟩
  intro z m
  rw [(sing z).mp m]
  exact ⟨.step (.self 1) (.inl rfl) ((t.adjacency _ _).mpr edge),.inr (by omega)⟩

theorem bounded_at (t : G.Triangulated) (large : 9 ≤ t.graph.degree x)
    (no : ¬ found G (t.graph.Ball x 2)) : BoundedAt t x := by
  intro a b c l r
  have low := neighbor_min t no
  exact rim_bound t large l r (low _ l.edge) (low _ r.edge)
    (low _ r.again.choose_spec.edge) no

theorem eleven_deep (t : G.Triangulated) (deg : t.graph.degree x = 11)
    (pos : 0 ≤ t.graph.finalCharge (phi t) x) (no : ¬ found G (t.graph.Ball x 2)) :
    ∃ v : Nat → Fin (n+1), Arranged t x v ∧ WordAt t v ∈ deep11 ∧
      ((WordAt t v = alternating ∧ phi t (v 5) x = 5 ∧ phi t (v 7) x = 5) ∨
       (WordAt t v ≠ alternating ∧
         ∃ i ∈ Wheel.rim 11, t.graph.degree (v i) = 7 ∧ phi t (v i) x = 5)) := by
  have large : 9 ≤ t.graph.degree x := by omega
  have b := bounded_at t large no
  have five := fun y (_ : G.H x y) => lemma7_2_bound t y x no
  have ne : ∃ y, G.H x y := by
    change (t.graph.nb x).length = 11 at deg
    cases eq : t.graph.nb x with
    | nil => simp [eq] at deg
    | cons a l => exact ⟨a,(t.adjacency _ _).mp (by simp [eq])⟩
  obtain ⟨y,e⟩ := ne
  obtain ⟨u,h₀,_,pm,s,m⟩ := covered deg (by decide) (Nat.le_refl _) b five
    (neighbor_min t no) pos e
  have all := List.all_eq_true.mp complete11 _ m
  obtain ⟨v,h,ok⟩ := classified (v:=u) (t:=t) (x:=x) ⟨h₀,pm,s⟩ all
  rcases ok with small | deep
  · exact False.elim (no (eleven_simple t deg h.1 h.2.1 h.2.2 small))
  refine ⟨v,h,deep,?_⟩
  by_cases eq : WordAt t v = alternating
  · have same := exact_each b h deg pos eq
    exact .inl ⟨eq,(same 5 (by decide)).trans (by decide +kernel),
      (same 7 (by decide)).trans (by decide +kernel)⟩
  · exact .inr ⟨eq,seven_sends b h deg pos deep eq five⟩

#print axioms eleven_deep
end DFlat.Structure
