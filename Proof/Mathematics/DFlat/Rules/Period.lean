import DFlat.Rules.Cycle

namespace DFlat.Rules
open Plane

inductive Turns {V : Type} (G : Frame V) (u : V) : Nat → V → V → Prop where
  | stop {v} : Turns G u 0 v v
  | first {v w x k} : G.turn u v w → Turns G u k w x → Turns G u (k+1) v x

variable {V : Type} {G : Frame V} {u v w x : V} {k j : Nat}

theorem Turns.chain (a : Turns G u k v w) (b : Turns G u j w x) : Turns G u (k+j) v x := by
  induction a with
  | stop => simpa using b
  | first t _ ih => rw [Nat.succ_add]; exact .first t (ih b)

def Periodic (G : Frame V) : Prop :=
  ∀ u v w, G.degree u = 7 → Turns G u 7 v w → v = w

namespace Rotation
variable {n e f : Nat} {M : Plane.Rotation n e f}

private theorem completeSeven (h : M.Triangulated) {u a b c d e f g w : Fin (n+1)}
    (deg : h.graph.degree u = 7) (t1 : Turn M u a b)
    (t2 : Turn M u b c) (t3 : Turn M u c d) (t4 : Turn M u d e)
    (t5 : Turn M u e f) (t6 : Turn M u f g) (t7 : Turn M u g w) : a = w := by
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
  by_cases eq : a = w
  · exact eq
  have nd : [a,b,c,d,e,f,g,w].Nodup := by simp [not_or]; grind (ematch := 20)
  have uw := t7.again.choose_spec.edge
  have l := nd.length_le_of_subset (l₂ := h.graph.nb u) (by
    simp [List.cons_subset,h.adjacency,t1.edge,t2.edge,t3.edge,t4.edge,t5.edge,t6.edge,t7.edge,uw])
  change 8 ≤ h.graph.degree u at l
  omega

theorem periodic (h : M.Triangulated) : Periodic (frame h) := by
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
  cases t
  exact completeSeven h deg a b c d e f g

end Rotation

def follow (r : Rule) (back : Bool) (i : Nat) : Nat → Nat → Nat
  | 0, j => j
  | k+1, j => if j = 0 then 0 else follow r back i k (r.spin back i j)

theorem follow_sound {r : Rule} {f : Nat → V} (h : Match G u v r f) (back : Bool)
    (i k j : Nat) (ok : follow r back i k j ≠ 0) :
    j ≠ 0 ∧ (if back then Turns G (f i) k (f (follow r back i k j)) (f j)
           else Turns G (f i) k (f j) (f (follow r back i k j))) := by
  induction k generalizing j with
  | zero =>
    refine ⟨ok,?_⟩
    cases back <;> exact .stop
  | succ k ih =>
    by_cases z : j = 0
    · simp [follow,z] at ok
    simp only [follow,ite_eq_right z] at ok ⊢
    have ⟨q,t⟩ := ih _ ok
    have p := h.face back i j z q
    refine ⟨z,?_⟩
    cases back
    · exact .first p t
    · exact Turns.chain (k := k) (j := 1) t (.first p .stop)

def cross (a b : Rule) (i j k : Nat) :=
  let x := follow a false i k j
  let y := follow b true i (7-k) j
  (k ≤ 7 && (a.row i).lo == 7 && (a.row i).hi == 7) &&
    (x != 0 && y != 0 && clash (a.row x) (b.row y))

theorem cross_false (cyc : Periodic G) {a b : Rule} {f g : Nat → V}
    (p : Match G u v a f) (q : Match G u v b g)
    {i j : Nat} (h : f i = g i) (t : f j = g j) (k : Nat) :
    cross a b i j k = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  simp only [cross,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨le,lo⟩,hi⟩,⟨nx,ny⟩,c⟩ := ok
  have x := (follow_sound p false i k j nx).2
  have y := (follow_sound q true i (7-k) j ny).2
  simp only [Bool.false_eq_true,↓reduceIte] at x y
  rw [← h,← t] at y
  have z := y.chain x
  rw [show 7-k+k=7 by omega] at z
  have eq := cyc _ _ _ (p.exact i 7 lo hi (by decide)) z
  have d := q.degree (follow b true i (7-k) j)
  rw [eq] at d
  rw [clash_false (p.degree _) d] at c
  contradiction

end DFlat.Rules
