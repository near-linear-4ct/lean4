import ConfigurationBranch
import DFlat.Rules.Cycle

/-! Low-degree centers for the actual catalogue. The boundary order in
an Oriented spoke schedule follows the opposite direction to Turn. -/

namespace DFlat.Structure
open Plane Plane.Rotation Rules.Rotation
variable {n e f : Nat} {G : Rotation n e f} {x y a b c d : Fin (n+1)}

private theorem triangle_of_turn (t : G.Triangulated) (h : Turn G x a b) :
    G.Triangle x b a := by
  obtain ⟨p,hx,ha,hb⟩ := h
  refine ⟨G.step (rev p),by rw [G.follows,rev_rev,hx],hb,?_⟩
  exact (G.follows _).symm.trans ((congrArg G.tail (t.tri (rev p))).trans ha)

private theorem neighbors_complete (t : G.Triangulated) {l : List (Fin (n+1))}
    (nd : l.Nodup) (sub : ∀ v ∈ l, G.H x v) (sz : t.graph.degree x = l.length) :
    ∀ v, G.H x v ↔ v ∈ l := by
  intro v
  refine ⟨?_,sub v⟩
  intro h
  apply Classical.byContradiction
  intro no
  have le := (List.nodup_cons.mpr ⟨no,nd⟩).length_le_of_subset (l₂ := t.graph.nb x) (by
    intro w hw
    apply (t.adjacency _ _).mpr
    rcases List.mem_cons.mp hw with rfl|hm
    · exact h
    · exact sub w hm)
  change l.length + 1 ≤ t.graph.degree x at le
  omega

private theorem low_cycle (t : G.Triangulated) (small : t.graph.degree x ≤ 4) :
    (∃ a b c, [a,b,c].Nodup ∧ Turn G x a b ∧ Turn G x b c ∧ Turn G x c a ∧
      ∀ v, G.H x v ↔ v ∈ [a,b,c]) ∨
    (∃ a b c d, [a,b,c,d].Nodup ∧ Turn G x a b ∧ Turn G x b c ∧ Turn G x c d ∧
      Turn G x d a ∧ ∀ v, G.H x v ↔ v ∈ [a,b,c,d]) := by
  have lo := t.localTriangles.minDeg x
  have first : ∃ v, G.H x v := by
    change 3 ≤ (t.graph.nb x).length at lo
    cases h : t.graph.nb x with
    | nil => simp [h] at lo
    | cons y ys => exact ⟨y,(t.adjacency _ _).mp (by simp [h])⟩
  obtain ⟨a,p,hx,ha⟩ := first
  have ab : Turn G x a (G.head (G.step (rev p))) := ⟨p,hx,ha,rfl⟩
  generalize G.head (G.step (rev p)) = b at ab
  obtain ⟨c,bc⟩ := ab.again
  obtain ⟨d,cd⟩ := bc.again
  obtain ⟨u,du⟩ := cd.again
  have next : ∀ i j k, Turn G x i j → Turn G x i k → j = k := fun _ _ _ => Turn.next t
  have prev : ∀ i j k, Turn G x j i → Turn G x k i → j = k := fun _ _ _ => Turn.prev t
  have n1 : a ≠ b := by
    intro eq
    have low := closed t ab.edge (l := [a]) (by simp)
      (by intro i hi; simp at hi; subst i; exact ⟨b,by simp [eq],ab⟩)
    simp at low
    omega
  have n2 : a ≠ c := by
    intro eq
    have low := closed t ab.edge (l := [a,b]) (by simp) (by
      intro i hi; simp at hi; rcases hi with rfl|rfl
      · exact ⟨_,by simp,ab⟩
      · exact ⟨c,by simp [eq],bc⟩)
    simp at low
    omega
  have nd : [a,b,c].Nodup := by simp [not_or]; grind
  by_cases eq : d = a
  · subst d
    have low := closed t ab.edge (l := [a,b,c]) (by simp) (by
      intro i hi; simp at hi; rcases hi with rfl|rfl|rfl
      · exact ⟨_,by simp,ab⟩
      · exact ⟨_,by simp,bc⟩
      · exact ⟨_,by simp,cd⟩)
    exact .inl ⟨a,b,c,nd,ab,bc,cd,neighbors_complete t nd
      (by simp [ab.edge,bc.edge,cd.edge]) (Nat.le_antisymm low lo)⟩
  have nd4 : [a,b,c,d].Nodup := by simp [not_or]; grind
  have sub : ∀ v ∈ [a,b,c,d], G.H x v := by simp [ab.edge,bc.edge,cd.edge,du.edge]
  have ge : 4 ≤ t.graph.degree x := nd4.length_le_of_subset (l₂ := t.graph.nb x)
    (fun v hv => (t.adjacency _ _).mpr (sub v hv))
  have all := neighbors_complete t nd4 sub (Nat.le_antisymm small ge)
  have mem := (all u).mp du.again.choose_spec.edge
  have ua : u = a := by simp at mem; grind
  exact .inr ⟨a,b,c,d,nd4,ab,bc,cd,ua ▸ du,all⟩

private theorem singleton_appears {i : Fin 8202} {v : Nat → Fin (n+1)} {k : Nat}
    (inside : ∀ u, Internal (catalogue i) u ↔ u = k)
    (size : k < (catalogue i).ring + (catalogue i).inner)
    (neighbors : ∀ j, adjacent (catalogue i) k j ↔ j < k)
    (inject : ∀ a b, a < k → b < k → v a = v b → a = b)
    (complete : ∀ y, G.H (v k) y ↔ ∃ j, j < k ∧ v j = y)
    (orient : G.Oriented v (start i) (rest i ++ [start i])) :
    Appears G i v := by
  have none (a b) (ha : Internal (catalogue i) a) (hb : Internal (catalogue i) b)
      (adj : adjacent (catalogue i) a b) : False := by
    rw [(inside _).mp ha,(inside _).mp hb,neighbors] at adj
    exact Nat.lt_irrefl k adj
  refine ⟨⟨fun a b ha hb _ => ((inside _).mp ha).trans ((inside _).mp hb).symm,
    fun a b ha hb h => (none a b ha hb h).elim⟩,⟨?_,fun a b ha hb h => (none a b ha hb h).elim⟩,
    ?_,.inl orient⟩
  · intro a b c ha ab ac
    rw [(inside _).mp ha,neighbors] at ab ac
    exact inject b c ab ac
  · intro a ha y
    rw [(inside _).mp ha,complete]
    constructor
    · rintro ⟨j,hj,eq⟩
      exact ⟨j,Nat.lt_trans hj size,(neighbors _).mpr hj,eq⟩
    · rintro ⟨j,_,hj,eq⟩
      exact ⟨j,(neighbors _).mp hj,eq⟩

private def triple (x a b c : Fin (n+1)) : Nat → Fin (n+1)
  | 0 => a | 1 => c | 2 => b | _ => x

private def quad (x a b c d : Fin (n+1)) : Nat → Fin (n+1)
  | 0 => a | 1 => d | 2 => c | 3 => b | _ => x

theorem triangle_at (t : G.Triangulated) (nd : [a,b,c].Nodup)
    (ab : Turn G x a b) (bc : Turn G x b c) (ca : Turn G x c a)
    (all : ∀ v, G.H x v ↔ v ∈ [a,b,c]) :
    Appears G 8200 (triple x a b c) := by
  apply singleton_appears (k:=3)
  · intro u
    change Internal Small.triangle u ↔ _
    simp only [Internal,Small.triangle]
    omega
  · change 3 < 3+1
    decide
  · intro j
    change adjacent Small.triangle 3 j ↔ j < 3
    simp [adjacent,Small.triangle]
    omega
  · intro i j hi hj
    have e (l : Nat) (h : l < 3) : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    simp [not_or] at nd
    rcases e i hi with rfl|rfl|rfl <;> rcases e j hj with rfl|rfl|rfl <;> simp [triple] <;> grind
  · intro y
    change G.H x y ↔ _
    rw [all]
    constructor
    · intro h
      simp at h
      rcases h with rfl|rfl|rfl
      · exact ⟨0,by decide,rfl⟩
      · exact ⟨2,by decide,rfl⟩
      · exact ⟨1,by decide,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      have : j=0 ∨ j=1 ∨ j=2 := by omega
      rcases this with rfl|rfl|rfl <;> simp [triple]
  · exact ⟨triangle_of_turn t ca,triangle_of_turn t bc,triangle_of_turn t ab,trivial⟩

theorem square_at (t : G.Triangulated) (nd : [a,b,c,d].Nodup)
    (ab : Turn G x a b) (bc : Turn G x b c) (cd : Turn G x c d) (da : Turn G x d a)
    (all : ∀ v, G.H x v ↔ v ∈ [a,b,c,d]) :
    Appears G 8201 (quad x a b c d) := by
  apply singleton_appears (k:=4)
  · intro u
    change Internal Small.square u ↔ _
    simp only [Internal,Small.square]
    omega
  · change 4 < 4+1
    decide
  · intro j
    change adjacent Small.square 4 j ↔ j < 4
    simp [adjacent,Small.square]
    omega
  · intro i j hi hj
    have e (l : Nat) (h : l < 4) : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    simp [not_or] at nd
    rcases e i hi with rfl|rfl|rfl|rfl <;> rcases e j hj with rfl|rfl|rfl|rfl <;>
      simp [quad] <;> grind
  · intro y
    change G.H x y ↔ _
    rw [all]
    constructor
    · intro h
      simp at h
      rcases h with rfl|rfl|rfl|rfl
      · exact ⟨0,by decide,rfl⟩
      · exact ⟨3,by decide,rfl⟩
      · exact ⟨2,by decide,rfl⟩
      · exact ⟨1,by decide,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      have : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
      rcases this with rfl|rfl|rfl|rfl <;> simp [quad]
  · exact ⟨triangle_of_turn t da,triangle_of_turn t cd,triangle_of_turn t bc,triangle_of_turn t ab,trivial⟩

private theorem singleton_support {i : Fin 8202} {v : Nat → Fin (n+1)} {k : Nat}
    (t : G.Triangulated) (inside : ∀ j, Internal (catalogue i) j ↔ j = k)
    (center : v k = x) :
    Reflects (catalogue i) G v ∧ ∀ u, interior (catalogue i) v u ↔ u = x := by
  constructor
  · intro a b ha hb h
    rw [(inside _).mp ha,(inside _).mp hb] at h
    obtain ⟨p,e₁,e₂⟩ := h
    exact False.elim (t.noLoop _ (e₁.trans e₂.symm))
  · intro u
    constructor
    · rintro ⟨j,hj,hj',rfl⟩
      rw [(inside j).mp ⟨hj,hj'⟩,center]
    · rintro rfl
      have h := (inside k).mpr rfl
      exact ⟨k,h.1,h.2,center⟩

/-- Both singleton entries actually occur, with support exactly the center
and the correct cyclic order, at every vertex of the matching degree. -/
theorem low_appearance (t : G.Triangulated) (small : t.graph.degree x ≤ 4) :
    ∃ (i : Fin 8202) (v : Nat → Fin (n+1)),
      ((t.graph.degree x = 3 ∧ i = 8200) ∨ (t.graph.degree x = 4 ∧ i = 8201)) ∧
      Appears G i v ∧ Reflects (catalogue i) G v ∧
      ∀ u, interior (catalogue i) v u ↔ u = x := by
  have degree {l : List (Fin (n+1))} (nd : l.Nodup) (all : ∀ y, G.H x y ↔ y ∈ l) :
      t.graph.degree x = l.length := by
    apply Nat.le_antisymm
    · exact (t.graph.simple x).length_le_of_subset (fun y hy =>
        (all y).mp ((t.adjacency _ _).mp hy))
    · exact nd.length_le_of_subset (l₂ := t.graph.nb x) (fun y hy =>
        (t.adjacency _ _).mpr ((all y).mpr hy))
  rcases low_cycle t small with ⟨a,b,c,nd,ab,bc,ca,all⟩|⟨a,b,c,d,nd,ab,bc,cd,da,all⟩
  · refine ⟨8200,triple x a b c,.inl ⟨degree nd all,rfl⟩,triangle_at t nd ab bc ca all,
      singleton_support (k:=3) t ?_ rfl⟩
    intro j
    change Internal Small.triangle j ↔ j = 3
    simp only [Internal,Small.triangle]
    omega
  · refine ⟨8201,quad x a b c d,.inr ⟨degree nd all,rfl⟩,square_at t nd ab bc cd da all,
      singleton_support (k:=4) t ?_ rfl⟩
    intro j
    change Internal Small.square j ↔ j = 4
    simp only [Internal,Small.square]
    omega

/-- The single field of EdgeChecks. No additional charge hypothesis. -/
theorem low_single (t : G.Triangulated) :
    ∀ x, t.graph.degree x ≤ 4 →
      Charge.Graph.hit (support G) (shortCycle G) (configuration G) (t.graph.Ball x 2) := by
  intro x small
  obtain ⟨i,v,_,appears,_,at_x⟩ := low_appearance t small
  refine ⟨.inr (i,v),.inr appears,⟨x,(at_x x).mpr rfl⟩,?_⟩
  intro y hy
  rw [(at_x y).mp hy]
  exact ⟨.self _,.inl rfl⟩

#print axioms low_appearance
#print axioms low_single
end DFlat.Structure
