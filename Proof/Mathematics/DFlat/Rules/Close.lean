import DFlat.Rules.Propagation
import DFlat.Rules.FiveData

namespace DFlat.Rules.Propagation
open Plane Rotation
variable {n e f : Nat} {M : Plane.Rotation n e f} {h : M.Triangulated}
    {u v x y z : Fin (n+1)}

private theorem completeSix (h : M.Triangulated) {u a b c d e f w : Fin (n+1)}
    (deg : h.graph.degree u = 6) (t1 : Turn M u a b)
    (t2 : Turn M u b c) (t3 : Turn M u c d) (t4 : Turn M u d e)
    (t5 : Turn M u e f) (t6 : Turn M u f w) : a = w := by
  have prev : ∀ i j k, Turn M u j i → Turn M u k i → j = k := fun _ _ _ => Turn.prev h
  have n1 : a ≠ b := by
    intro eq
    have t := closed h t1.edge (l := [a]) (by simp) (by
      intro i hi
      simp at hi
      rcases hi with rfl
      · exact ⟨b,by simp [eq],t1⟩)
    simp [deg] at t
  have n2 : a ≠ c := by
    intro eq
    have t := closed h t1.edge (l := [a,b]) (by simp) (by
      intro i hi
      simp at hi
      rcases hi with rfl|rfl
      · exact ⟨b,by simp,t1⟩
      · exact ⟨c,by simp [eq],t2⟩)
    simp [deg] at t
  have n3 : a ≠ d := by
    intro eq
    have t := closed h t1.edge (l := [a,b,c]) (by simp) (by
      intro i hi
      simp at hi
      rcases hi with rfl|rfl|rfl
      · exact ⟨b,by simp,t1⟩
      · exact ⟨c,by simp,t2⟩
      · exact ⟨d,by simp [eq],t3⟩)
    simp [deg] at t
  have n4 : a ≠ e := by
    intro eq
    have t := closed h t1.edge (l := [a,b,c,d]) (by simp) (by
      intro i hi
      simp at hi
      rcases hi with rfl|rfl|rfl|rfl
      · exact ⟨b,by simp,t1⟩
      · exact ⟨c,by simp,t2⟩
      · exact ⟨d,by simp,t3⟩
      · exact ⟨e,by simp [eq],t4⟩)
    simp [deg] at t
  have n5 : a ≠ f := by
    intro eq
    have t := closed h t1.edge (l := [a,b,c,d,e]) (by simp) (by
      intro i hi
      simp at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl
      · exact ⟨b,by simp,t1⟩
      · exact ⟨c,by simp,t2⟩
      · exact ⟨d,by simp,t3⟩
      · exact ⟨e,by simp,t4⟩
      · exact ⟨f,by simp [eq],t5⟩)
    simp [deg] at t
  by_cases eq : a = w
  · exact eq
  have nd : [a,b,c,d,e,f,w].Nodup := by simp [not_or]; grind (ematch := 20)
  have uw := t6.again.choose_spec.edge
  have l := nd.length_le_of_subset (l₂ := h.graph.nb u) (by
    simp [List.cons_subset,h.adjacency,t1.edge,t2.edge,t3.edge,t4.edge,t5.edge,t6.edge,uw])
  change 7 ≤ h.graph.degree u at l
  omega

theorem close6 {a b c d e f : Fin (n+1)} (h : M.Triangulated)
    (deg : h.graph.degree u = 6) (p : Turn M u a b) (q : Turn M u b c)
    (r : Turn M u c d) (s : Turn M u d e) (t : Turn M u e f) :
    Turn M u f a := by
  obtain ⟨w,j⟩ := t.again
  have eq := completeSix h deg p q r s t j
  exact eq.symm ▸ j

theorem align5 {r s : Rule} {f g : Nat → Fin (n+1)} (a : Match (frame h) u v r f)
    (b : Match (frame h) u v s g) (l k i j m n : Nat)
    (lpos : i ≠ 0) (kpos : j ≠ 0)
    (lo : follow r true m l 1 = i) (hi : follow s false n k 1 = j)
    (sum : l+k = 5) (mid : f m = g n) (degree : h.graph.degree (f m) = 5) : f i = g j := by
  have e := (follow_sound a true m l 1 (lo ▸ lpos)).2
  have d := (follow_sound b false n k 1 (hi ▸ kpos)).2
  simp only [lo,hi,a.source,b.source,Bool.false_eq_true,↓reduceIte] at e d
  rw [← mid] at d
  have c := e.chain d
  rw [sum] at c
  cases c with
  | first a c =>
  cases c with
  | first b c =>
  cases c with
  | first p c =>
  cases c with
  | first q c =>
  cases c with
  | first r c =>
  cases c
  exact Turn.next h (close5 h degree a b p q) r

end DFlat.Rules.Propagation
