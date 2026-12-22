import DFlat.Rules.RimBoundData
import DFlat.Rules.Propagation
namespace DFlat.Rules.Rim
open Plane Rotation Propagation

variable {n e f : Nat} {M : Plane.Rotation n e f}

private theorem completeEight (h : M.Triangulated) {u a b c d e f g j w : Fin (n+1)}
    (deg : h.graph.degree u = 8) (t1 : Turn M u a b)
    (t2 : Turn M u b c) (t3 : Turn M u c d) (t4 : Turn M u d e)
    (t5 : Turn M u e f) (t6 : Turn M u f g) (t7 : Turn M u g j) (t8 : Turn M u j w) : a = w := by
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
  have n6 : a ≠ g := by
    intro eq
    have t := closed h t1.edge (l := [a,b,c,d,e,f]) (by simp) (by
      intro i hi
      simp at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨b,by simp,t1⟩
      · exact ⟨c,by simp,t2⟩
      · exact ⟨d,by simp,t3⟩
      · exact ⟨e,by simp,t4⟩
      · exact ⟨f,by simp,t5⟩
      · exact ⟨g,by simp [eq],t6⟩)
    simp [deg] at t
  have n7 : a ≠ j := by
    intro eq
    have t := closed h t1.edge (l := [a,b,c,d,e,f,g]) (by simp) (by
      intro i hi
      simp at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨_,by simp,t1⟩
      · exact ⟨_,by simp,t2⟩
      · exact ⟨_,by simp,t3⟩
      · exact ⟨_,by simp,t4⟩
      · exact ⟨_,by simp,t5⟩
      · exact ⟨_,by simp,t6⟩
      · exact ⟨j,by simp [eq],t7⟩)
    simp [deg] at t
  by_cases eq : a = w
  · exact eq
  have nd : [a,b,c,d,e,f,g,j,w].Nodup := by simp [not_or]; grind (ematch := 20)
  have uw := t8.again.choose_spec.edge
  have l := nd.length_le_of_subset (l₂ := h.graph.nb u) (by
    simp [List.cons_subset,h.adjacency,t1.edge,t2.edge,t3.edge,t4.edge,t5.edge,t6.edge,t7.edge,t8.edge,uw])
  change 9 ≤ h.graph.degree u at l
  omega

theorem periodic8 (h : M.Triangulated) : ∀ u v w, h.graph.degree u = 8 → Turns (frame h) u 8 v w → v = w := by
  intro u v w deg t
  cases t with
  | first a t =>
  cases t with
  | first b t =>
  cases t with
  | first c t =>
  cases t with
  | first d t =>
  cases t with
  | first e t =>
  cases t with
  | first f t =>
  cases t with
  | first g t =>
  cases t with
  | first j t =>
  cases t
  exact completeEight h deg a b c d e f g j


variable {h : M.Triangulated} {u v : Fin (n+1)}

theorem align8 {r s : Rule} {f g : Nat → Fin (n+1)} (a : Match (frame h) u v r f)
    (b : Match (frame h) u v s g) (l k i j : Nat)
    (lpos : i ≠ 0) (kpos : j ≠ 0)
    (lo : follow r true 1 l 2 = i) (hi : follow s false 1 k 2 = j)
    (sum : l+k = 8) (degree : h.graph.degree u = 8) : f i = g j := by
  have e := (follow_sound a true 1 l 2 (lo ▸ lpos)).2
  have d := (follow_sound b false 1 k 2 (hi ▸ kpos)).2
  simp only [lo,hi,a.source,b.source,a.target,b.target,Bool.false_eq_true,↓reduceIte] at e d
  have c := e.chain d
  rw [sum] at c
  exact periodic8 h _ _ _ degree c



theorem incompatible8 {r s : Rule} (p : Applies (frame h) u v r)
    (q : Applies (frame h) u v s)
    (lo : (r.row 1).lo = 8) (hi : (r.row 1).hi = 8)
    (l k i j : Nat) (sum : l+k = 8) (hi' : i ≠ 0) (hj' : j ≠ 0)
    (back : follow r true 1 l 2 = i)
    (next : follow s false 1 k 2 = j)
    (bad : clash (r.row i) (s.row j) = true) : False := by
  obtain ⟨f,a⟩ := p
  obtain ⟨g,b⟩ := q
  have d : h.graph.degree u = 8 := a.source ▸ a.exact 1 8 lo hi (by decide)
  have same := align8 a b l k i j hi' hj' back next sum d
  have c := a.degree i
  rw [same] at c
  rw [clash_false c (b.degree j)] at bad
  contradiction

theorem clash_excluded {p : PC} (mem : p ∈ clashes) (live : Live h u v p) : False := by
  simp only [clashes,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact incompatible8 (rule rule042_1 (live 80 (by decide)) rfl)
      (rule rule043_2 (live 83 (by decide)) rfl) rfl rfl 3 5 5 7 rfl (by decide) (by decide) rfl rfl rfl
  · exact incompatible8 (rule rule043_1 (live 82 (by decide)) rfl)
      (rule rule042_2 (live 81 (by decide)) rfl) rfl rfl 5 3 7 5 rfl (by decide) (by decide) rfl rfl rfl
  · exact incompatible8 (rule rule043_1 (live 82 (by decide)) rfl)
      (rule rule043_2 (live 83 (by decide)) rfl) rfl rfl 3 5 5 7 rfl (by decide) (by decide) rfl rfl rfl

end DFlat.Rules.Rim
