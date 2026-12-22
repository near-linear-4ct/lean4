import DFlat.Rules.Cycle
import DFlat.Rules.Figure

/-! Mayer transfers in the directed order of the 84-rule catalogue.
A sign picks one of the two directions around a minor vertex. -/

namespace DFlat.Rules.SmallCharge
open Plane Rotation

def two (b : Bool) := if b then rule002_1 else rule002_2
def three (b : Bool) := if b then rule003_2 else rule003_1
def four (b : Bool) := if b then rule004_2 else rule004_1
def five (b : Bool) := if b then rule005_1 else rule005_2
def six (b : Bool) := if b then rule006_2 else rule006_1
def seven (b : Bool) := if b then rule007_2 else rule007_1

variable {n e f : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}
    {x y z u v w k p : Fin (n+1)} {b : Bool}

abbrev D (t : G.Triangulated) := t.graph.degree
abbrev Minor (t : G.Triangulated) (x : Fin (n+1)) := D t x = 5 ∨ D t x = 6
abbrev fires (t : G.Triangulated) := Applies (frame t)
def Dir (G : Plane.Rotation n e f) (b : Bool) (x y z : Fin (n+1)) :=
  if b then Turn G x z y else Turn G x y z

theorem Dir.rotate (t : G.Triangulated) (d : Dir G b x y z) : Dir G b z x y := by
  cases b
  · exact Turn.rotate t d
  · exact Turn.rotate t (Turn.rotate t d)

theorem Dir.next (t : G.Triangulated) (d : Dir G b x y z) (d' : Dir G b x y u) : z = u := by
  cases b
  · exact Turn.next t d d'
  · exact Turn.prev t d d'

theorem Dir.prev (t : G.Triangulated) (d : Dir G b x z y) (d' : Dir G b x u y) : z = u := by
  cases b
  · exact Turn.prev t d d'
  · exact Turn.next t d d'

theorem Dir.edge (d : Dir G b x y z) : G.H x y := by
  cases b
  · exact Turn.edge d
  · exact (Turn.again d).choose_spec.edge

theorem Dir.last (d : Dir G b x y z) : G.H x z := by
  cases b
  · exact (Turn.again d).choose_spec.edge
  · exact Turn.edge d

private theorem reverse (h : G.H x y) : G.H y x := by
  obtain ⟨d,dx,dy⟩ := h
  exact ⟨rev d,dy,by rw [rev_rev]; exact dx⟩

private abbrev Tri := Nat × Nat × Nat

private def corners (l : List Tri) : List Tri :=
  l.flatMap fun (x,y,z) => [(x,y,z),(y,z,x),(z,x,y)]

private def labels (r : Rule) := List.range' 1 r.rows.length

private def test (r : Rule) (b : Bool) (l : List Tri) :=
  let s := corners l
  (labels r).all fun i => (r.row i).ns.all fun j =>
    j == 0 || (
      ((i == 1 && j == 2) || (i == 2 && j == 1) ||
        s.any fun a => a.1 == i && (a.2.1 == j || a.2.2 == j)) &&
      [false,true].all fun dir =>
        let k := r.spin dir i j
        k == 0 || s.contains (if b == dir then (i,j,k) else (i,k,j)))

private theorem outside {r : Rule} {i : Nat} (h : i ∉ labels r) :
    r.row i = ⟨0,0,[]⟩ := by
  unfold Rule.row
  split
  · rfl
  · have lt : r.rows.length ≤ i-1 := by
      apply Classical.byContradiction
      intro small
      exact h (List.mem_range'.mpr ⟨i-1, by omega, by omega⟩)
    simp [List.getElem?_eq_none lt]

private theorem after_mem {j} (l : List Nat) (h : after j l ≠ 0) : j ∈ l := by
  induction l with
  | nil => simp [after] at h
  | cons a l ih =>
    cases l with
    | nil => simp [after] at h
    | cons b l =>
      rw [after] at h
      split at h
      · subst a; simp
      · exact List.mem_cons_of_mem _ (ih h)

private theorem spin_mem (r : Rule) (dir : Bool) (i j : Nat) (h : r.spin dir i j ≠ 0) :
    j ∈ (r.row i).ns := by
  have m := after_mem (j:=j) ((if dir then (r.row i).ns.reverse else (r.row i).ns) ++
    (if dir then (r.row i).ns.reverse else (r.row i).ns).take 1) h
  have p := (List.mem_append.mp m).elim id List.mem_of_mem_take
  cases dir <;> simpa using p

private def Good (G : Plane.Rotation n e f) (b : Bool) (F : Nat → Fin (n+1)) :
    List Tri → Prop
  | [] => True
  | a::l => Dir G b (F a.1) (F a.2.1) (F a.2.2) ∧ Good G b F l

private theorem match_of (t : G.Triangulated) (r : Rule) (F : Nat → Fin (n+1))
    (b : Bool) (l : List Tri) (ok : test r b l = true)
    (root : G.H (F 1) (F 2)) (limits : ∀ i ∈ labels r, (r.row i).allows (D t (F i)))
    (good : Good G b F l) : fires t (F 1) (F 2) r := by
  have all : ∀ a ∈ l, Dir G b (F a.1) (F a.2.1) (F a.2.2) := by
    clear ok
    induction l with
    | nil => simp
    | cons a l ih =>
      intro p hp
      rcases List.mem_cons.mp hp with rfl|h
      · exact good.1
      · exact ih good.2 _ h
  have spin : ∀ a ∈ corners l, Dir G b (F a.1) (F a.2.1) (F a.2.2) := by
    intro p hp
    obtain ⟨a,ha,m⟩ := List.mem_flatMap.mp hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · exact all a ha
    · exact ((all a ha).rotate t).rotate t
    · exact (all a ha).rotate t
  have index (i j) (m : j ∈ (r.row i).ns) : i ∈ labels r := by
    apply Classical.byContradiction
    intro no
    rw [outside no] at m
    contradiction
  simp only [test,List.all_eq_true,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    List.any_eq_true,List.contains_iff_mem] at ok
  refine ⟨F,rfl,rfl,?_,?_,?_⟩
  · intro i
    by_cases h : i ∈ labels r
    · exact limits _ h
    rw [outside h]; exact ⟨Nat.zero_le _,Or.inl rfl⟩
  · intro i j hj m
    rcases ((ok i (index i j m) j m).resolve_left hj).1 with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|⟨a,ha,rfl,h⟩
    · exact root
    · exact reverse root
    · rcases h with rfl|rfl
      · exact (spin a ha).edge
      · exact (spin a ha).last
  · intro dir i j hj hk
    have m := spin_mem _ _ _ _ hk
    have h := ((ok i (index i j m) j m).resolve_left hj).2
    have mem : dir ∈ [false,true] := by cases dir <;> simp
    have hh := (h dir mem).resolve_left hk
    cases b <;> cases dir <;> exact spin _ hh

theorem one
    (dx : D t x = 5) (dy : 5 ≤ D t y)
    (root : G.H x y)  :
    fires t x y (rule001) := by
  let F := fun i : Nat => [x,y].getD (i-1) x
  refine match_of t (rule001) F false []
    (by decide) root ?_ trivial
  intro i hi
  have mem : i ∈ [1,2] := by exact hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · change 5 ≤ D t x ∧ (5 = 0 ∨ D t x ≤ 5)
    all_goals omega
  · change 5 ≤ D t y ∧ (0 = 0 ∨ D t y ≤ 0)
    all_goals omega

theorem sendTwo {v c u : Fin (n+1)}
    (dv : Minor t v) (dc : 7 ≤ D t c) (du : D t u = 5)
    (root : G.H v c) (h0 : Dir G b v u c) :
    fires t v c (two b) := by
  let F := fun i : Nat => [v,c,u].getD (i-1) v
  refine match_of t (two b) F b [(1,3,2)]
    (by cases b <;> decide +kernel) root ?_ ⟨h0,trivial⟩
  intro i hi
  have mem : i ∈ [1,2,3] := by cases b <;> exact hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · cases b <;> change 5 ≤ D t v ∧ (6 = 0 ∨ D t v ≤ 6)
    unfold Minor at dv
    all_goals omega
  · cases b <;> change 7 ≤ D t c ∧ (0 = 0 ∨ D t c ≤ 0)
    all_goals omega
  · cases b <;> change 5 ≤ D t u ∧ (5 = 0 ∨ D t u ≤ 5)
    all_goals omega

theorem sendThree {v j c u : Fin (n+1)}
    (dv : Minor t v) (dj : 5 ≤ D t j) (dc : Minor t c) (du : D t u = 5)
    (root : G.H v j) (h0 : Dir G b v u c) (h1 : Dir G b v c j) :
    fires t v j (three b) := by
  let F := fun i : Nat => [v,j,c,u].getD (i-1) v
  refine match_of t (three b) F b [(1,4,3),(1,3,2)]
    (by cases b <;> decide +kernel) root ?_ ⟨h0,h1,trivial⟩
  intro i hi
  have mem : i ∈ [1,2,3,4] := by cases b <;> exact hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · cases b <;> change 5 ≤ D t v ∧ (6 = 0 ∨ D t v ≤ 6)
    unfold Minor at dv
    all_goals omega
  · cases b <;> change 5 ≤ D t j ∧ (0 = 0 ∨ D t j ≤ 0)
    all_goals omega
  · cases b <;> change 5 ≤ D t c ∧ (6 = 0 ∨ D t c ≤ 6)
    unfold Minor at dc
    all_goals omega
  · cases b <;> change 5 ≤ D t u ∧ (5 = 0 ∨ D t u ≤ 5)
    all_goals omega

theorem sendFour {v j c u q : Fin (n+1)}
    (dv : Minor t v) (dj : 6 ≤ D t j) (dc : Minor t c) (du : Minor t u) (dq : D t q = 5)
    (root : G.H v j) (h0 : Dir G b c j v) (h1 : Dir G b c v u) (h2 : Dir G b c u q) :
    fires t v j (four b) := by
  let F := fun i : Nat => [v,j,c,u,q].getD (i-1) v
  refine match_of t (four b) F b [(3,2,1),(3,1,4),(3,4,5)]
    (by cases b <;> decide +kernel) root ?_ ⟨h0,h1,h2,trivial⟩
  intro i hi
  have mem : i ∈ [1,2,3,4,5] := by cases b <;> exact hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · cases b <;> change 5 ≤ D t v ∧ (6 = 0 ∨ D t v ≤ 6)
    unfold Minor at dv
    all_goals omega
  · cases b <;> change 6 ≤ D t j ∧ (0 = 0 ∨ D t j ≤ 0)
    all_goals omega
  · cases b <;> change 5 ≤ D t c ∧ (6 = 0 ∨ D t c ≤ 6)
    unfold Minor at dc
    all_goals omega
  · cases b <;> change 5 ≤ D t u ∧ (6 = 0 ∨ D t u ≤ 6)
    unfold Minor at du
    all_goals omega
  · cases b <;> change 5 ≤ D t q ∧ (5 = 0 ∨ D t q ≤ 5)
    all_goals omega

theorem sendFive {v j c u q r : Fin (n+1)}
    (dv : D t v = 6) (dj : 6 ≤ D t j) (dc : D t c = 6) (du : Minor t u) (dq : Minor t q) (dr : D t r = 5)
    (root : G.H v j) (h0 : Dir G b c j v) (h1 : Dir G b c v u) (h2 : Dir G b c u q) (h3 : Dir G b c q r) :
    fires t v j (five b) := by
  let F := fun i : Nat => [v,j,c,u,q,r].getD (i-1) v
  refine match_of t (five b) F b [(3,2,1),(3,1,4),(3,4,5),(3,5,6)]
    (by cases b <;> decide +kernel) root ?_ ⟨h0,h1,h2,h3,trivial⟩
  intro i hi
  have mem : i ∈ [1,2,3,4,5,6] := by cases b <;> exact hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · cases b <;> change 6 ≤ D t v ∧ (6 = 0 ∨ D t v ≤ 6)
    all_goals omega
  · cases b <;> change 6 ≤ D t j ∧ (0 = 0 ∨ D t j ≤ 0)
    all_goals omega
  · cases b <;> change 6 ≤ D t c ∧ (6 = 0 ∨ D t c ≤ 6)
    all_goals omega
  · cases b <;> change 5 ≤ D t u ∧ (6 = 0 ∨ D t u ≤ 6)
    unfold Minor at du
    all_goals omega
  · cases b <;> change 5 ≤ D t q ∧ (6 = 0 ∨ D t q ≤ 6)
    unfold Minor at dq
    all_goals omega
  · cases b <;> change 5 ≤ D t r ∧ (5 = 0 ∨ D t r ≤ 5)
    all_goals omega

theorem sendSix {v j u c s q : Fin (n+1)}
    (dv : D t v = 6) (dj : 7 ≤ D t j) (du : D t u = 6) (dc : D t c = 5) (ds : D t s = 5) (dq : Minor t q)
    (root : G.H v j) (h0 : Dir G b c j v) (h1 : Dir G b c v u) (h2 : Dir G b c u q) (h3 : Dir G b c q s) (h4 : Dir G b c s j) :
    fires t v j (six b) := by
  let F := fun i : Nat => [v,j,u,c,s,q].getD (i-1) v
  refine match_of t (six b) F b [(4,2,1),(4,1,3),(4,3,6),(4,6,5),(4,5,2)]
    (by cases b <;> decide +kernel) root ?_ ⟨h0,h1,h2,h3,h4,trivial⟩
  intro i hi
  have mem : i ∈ [1,2,3,4,5,6] := by cases b <;> exact hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · cases b <;> change 6 ≤ D t v ∧ (6 = 0 ∨ D t v ≤ 6)
    all_goals omega
  · cases b <;> change 7 ≤ D t j ∧ (0 = 0 ∨ D t j ≤ 0)
    all_goals omega
  · cases b <;> change 6 ≤ D t u ∧ (6 = 0 ∨ D t u ≤ 6)
    all_goals omega
  · cases b <;> change 5 ≤ D t c ∧ (5 = 0 ∨ D t c ≤ 5)
    all_goals omega
  · cases b <;> change 5 ≤ D t s ∧ (5 = 0 ∨ D t s ≤ 5)
    all_goals omega
  · cases b <;> change 5 ≤ D t q ∧ (6 = 0 ∨ D t q ≤ 6)
    unfold Minor at dq
    all_goals omega

theorem sendSeven {v j c u q r s : Fin (n+1)}
    (dv : D t v = 6) (dj : 7 ≤ D t j) (dc : D t c = 6) (du : D t u = 6) (dq : Minor t q) (dr : Minor t r) (ds : D t s = 5)
    (root : G.H v j) (h0 : Dir G b c j v) (h1 : Dir G b c v u) (h2 : Dir G b c u q) (h3 : Dir G b c q r) (h4 : Dir G b c r s) (h5 : Dir G b c s j) :
    fires t v j (seven b) := by
  let F := fun i : Nat => [v,j,c,u,q,r,s].getD (i-1) v
  refine match_of t (seven b) F b [(3,2,1),(3,1,4),(3,4,5),(3,5,6),(3,6,7),(3,7,2)]
    (by cases b <;> decide +kernel) root ?_ ⟨h0,h1,h2,h3,h4,h5,trivial⟩
  intro i hi
  have mem : i ∈ [1,2,3,4,5,6,7] := by cases b <;> exact hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · cases b <;> change 6 ≤ D t v ∧ (6 = 0 ∨ D t v ≤ 6)
    all_goals omega
  · cases b <;> change 7 ≤ D t j ∧ (0 = 0 ∨ D t j ≤ 0)
    all_goals omega
  · cases b <;> change 6 ≤ D t c ∧ (6 = 0 ∨ D t c ≤ 6)
    all_goals omega
  · cases b <;> change 6 ≤ D t u ∧ (6 = 0 ∨ D t u ≤ 6)
    all_goals omega
  · cases b <;> change 5 ≤ D t q ∧ (6 = 0 ∨ D t q ≤ 6)
    unfold Minor at dq
    all_goals omega
  · cases b <;> change 5 ≤ D t r ∧ (6 = 0 ∨ D t r ≤ 6)
    unfold Minor at dr
    all_goals omega
  · cases b <;> change 5 ≤ D t s ∧ (5 = 0 ∨ D t s ≤ 5)
    all_goals omega

theorem gotThree {c : Fin (n+1)} (turn : Dir G b v u c)
    (fire : fires t u v (three b)) :
    ∃ q, Minor t u ∧ Minor t c ∧ D t q = 5 ∧
      Dir G b c u q := by
  obtain ⟨F,m⟩ := fire
  have T : Dir G b (F 2) (F 1) (F 3) := by
    cases b
    · exact m.face false 2 1 (by decide) (by decide)
    · exact m.face true 2 1 (by decide) (by decide)
  have E : F 3 = c := by rw [m.source,m.target] at T; exact T.next t turn
  have d1 := m.degree 1
  change (three b |>.row 1).allows (D t (F 1)) at d1
  rw [m.source] at d1
  have d3 := m.degree 3
  change (three b |>.row 3).allows (D t (F 3)) at d3
  rw [E] at d3
  have d4 := m.degree 4
  change (three b |>.row 4).allows (D t (F 4)) at d4

  refine ⟨F 4,?_,?_,?_,?_⟩
  · cases b <;> change 5 ≤ D t u ∧ (6 = 0 ∨ D t u ≤ 6) at d1
    all_goals unfold Minor; omega
  · cases b <;> change 5 ≤ D t c ∧ (6 = 0 ∨ D t c ≤ 6) at d3
    all_goals unfold Minor; omega
  · cases b <;> change 5 ≤ D t (F 4) ∧ (5 = 0 ∨ D t (F 4) ≤ 5) at d4
    all_goals omega
  · rw [← E,← m.source]
    cases b
    · exact m.face false 3 1 (by decide) (by decide)
    · exact m.face true 3 1 (by decide) (by decide)


theorem gotFour {c : Fin (n+1)} (turn : Dir G b v u c)
    (fire : fires t u v (four b)) :
    ∃ q r, Minor t u ∧ Minor t c ∧ Minor t q ∧ D t r = 5 ∧
      Dir G b c u q ∧ Dir G b c q r := by
  obtain ⟨F,m⟩ := fire
  have T : Dir G b (F 2) (F 1) (F 3) := by
    cases b
    · exact m.face false 2 1 (by decide) (by decide)
    · exact m.face true 2 1 (by decide) (by decide)
  have E : F 3 = c := by rw [m.source,m.target] at T; exact T.next t turn
  have d1 := m.degree 1
  change (four b |>.row 1).allows (D t (F 1)) at d1
  rw [m.source] at d1
  have d3 := m.degree 3
  change (four b |>.row 3).allows (D t (F 3)) at d3
  rw [E] at d3
  have d4 := m.degree 4
  change (four b |>.row 4).allows (D t (F 4)) at d4

  have d5 := m.degree 5
  change (four b |>.row 5).allows (D t (F 5)) at d5

  refine ⟨F 4,F 5,?_,?_,?_,?_,?_,?_⟩
  · cases b <;> change 5 ≤ D t u ∧ (6 = 0 ∨ D t u ≤ 6) at d1
    all_goals unfold Minor; omega
  · cases b <;> change 5 ≤ D t c ∧ (6 = 0 ∨ D t c ≤ 6) at d3
    all_goals unfold Minor; omega
  · cases b <;> change 5 ≤ D t (F 4) ∧ (6 = 0 ∨ D t (F 4) ≤ 6) at d4
    all_goals unfold Minor; omega
  · cases b <;> change 5 ≤ D t (F 5) ∧ (5 = 0 ∨ D t (F 5) ≤ 5) at d5
    all_goals omega
  · rw [← E,← m.source]
    cases b
    · exact m.face false 3 1 (by decide) (by decide)
    · exact m.face true 3 1 (by decide) (by decide)
  · rw [← E]
    cases b
    · exact m.face false 3 4 (by decide) (by decide)
    · exact m.face true 3 4 (by decide) (by decide)


theorem gotFive {c : Fin (n+1)} (turn : Dir G b v u c)
    (fire : fires t u v (five b)) :
    ∃ q r s, D t u = 6 ∧ D t c = 6 ∧ Minor t q ∧ Minor t r ∧ D t s = 5 ∧
      Dir G b c u q ∧ Dir G b c q r ∧ Dir G b c r s := by
  obtain ⟨F,m⟩ := fire
  have T : Dir G b (F 2) (F 1) (F 3) := by
    cases b
    · exact m.face false 2 1 (by decide) (by decide)
    · exact m.face true 2 1 (by decide) (by decide)
  have E : F 3 = c := by rw [m.source,m.target] at T; exact T.next t turn
  have d1 := m.degree 1
  change (five b |>.row 1).allows (D t (F 1)) at d1
  rw [m.source] at d1
  have d3 := m.degree 3
  change (five b |>.row 3).allows (D t (F 3)) at d3
  rw [E] at d3
  have d4 := m.degree 4
  change (five b |>.row 4).allows (D t (F 4)) at d4

  have d5 := m.degree 5
  change (five b |>.row 5).allows (D t (F 5)) at d5

  have d6 := m.degree 6
  change (five b |>.row 6).allows (D t (F 6)) at d6

  refine ⟨F 4,F 5,F 6,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · cases b <;> change 6 ≤ D t u ∧ (6 = 0 ∨ D t u ≤ 6) at d1
    all_goals omega
  · cases b <;> change 6 ≤ D t c ∧ (6 = 0 ∨ D t c ≤ 6) at d3
    all_goals omega
  · cases b <;> change 5 ≤ D t (F 4) ∧ (6 = 0 ∨ D t (F 4) ≤ 6) at d4
    all_goals unfold Minor; omega
  · cases b <;> change 5 ≤ D t (F 5) ∧ (6 = 0 ∨ D t (F 5) ≤ 6) at d5
    all_goals unfold Minor; omega
  · cases b <;> change 5 ≤ D t (F 6) ∧ (5 = 0 ∨ D t (F 6) ≤ 5) at d6
    all_goals omega
  · rw [← E,← m.source]
    cases b
    · exact m.face false 3 1 (by decide) (by decide)
    · exact m.face true 3 1 (by decide) (by decide)
  · rw [← E]
    cases b
    · exact m.face false 3 4 (by decide) (by decide)
    · exact m.face true 3 4 (by decide) (by decide)
  · rw [← E]
    cases b
    · exact m.face false 3 5 (by decide) (by decide)
    · exact m.face true 3 5 (by decide) (by decide)

end DFlat.Rules.SmallCharge
