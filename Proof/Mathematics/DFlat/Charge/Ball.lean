import Std

/-! Definition 6.2 and Lemma 6.3. The graph assumptions record only the
pieces of triangulation theory used by the counting argument. In particular
the two triangles on an edge have distinct third vertices (n ≥ 4). -/

namespace DFlat.Charge
open Classical
noncomputable section
variable {n : Nat}

structure Graph (n : Nat) where
  nb : Fin n → List (Fin n)
  simple : ∀ x, (nb x).Nodup
  loopless : ∀ x, x ∉ nb x
  sym : ∀ {x y}, y ∈ nb x → x ∈ nb y

namespace Graph
variable (G : Graph n)
def degree (x : Fin n) := (G.nb x).length

structure LocalTriangles : Prop where
  minDeg : ∀ x, 3 ≤ G.degree x
  triangles : ∀ x y, y ∈ G.nb x → ∃ a b, a ≠ b ∧
    a ∈ G.nb x ∧ a ∈ G.nb y ∧ b ∈ G.nb x ∧ b ∈ G.nb y

/-- Ordinary ball, with no degree restriction. -/
inductive Near (x : Fin n) : Nat → Fin n → Prop
  | self (k) : Near x k x
  | step {k z y} : Near x k z → y ∈ G.nb z → Near x (k+1) y

/-- Extended ball. A walk of length ≤ k only extends across a vertex
of degree ≤ 8, with an exception at the center. -/
inductive Ext (x : Fin n) : Nat → Fin n → Prop
  | self (k) : Ext x k x
  | step {k z y} : Ext x k z → (z = x ∨ G.degree z ≤ 8) →
      y ∈ G.nb z → Ext x (k+1) y

def Ball (x : Fin n) (k : Nat) (y : Fin n) : Prop :=
  G.Ext x k y ∧ (y = x ∨ G.degree y ≤ 8)

variable {G} {k m : Nat} {x y z t : Fin n}

theorem Ext.mono (h : G.Ext x k y) (le : k ≤ m) : G.Ext x m y := by
  induction h generalizing m with
  | self => exact .self _
  | step h hz e ih =>
    cases m with
    | zero => omega
    | succ m => exact .step (ih (by omega)) hz e

theorem Ext.near (h : G.Ext x k y) : G.Near x k y := by
  induction h with
  | self => exact .self _
  | step _ _ e ih => exact .step ih e

theorem Near.mono (h : G.Near x k y) (le : k ≤ m) : G.Near x m y := by
  induction h generalizing m with
  | self => exact .self _
  | step h e ih =>
    cases m with
    | zero => omega
    | succ m => exact .step (ih (by omega)) e

theorem Ext.join (hx : G.Ball x m z) (hz : G.Ext z k y) :
    G.Ext x (m+k) y := by
  induction hz with
  | self => exact hx.1.mono (by omega)
  | step _ hu e ih =>
    apply Ext.step ih _ e
    rcases hu with rfl|lo
    · exact hx.2
    · exact .inr lo

theorem Ext.reverse (h : G.Ext x k y) : G.Ext y k x := by
  induction h with
  | self => exact .self _
  | @step k z y h hz e ih =>
    have q : G.Ext y 1 z := .step (.self 0) (.inl rfl) (G.sym e)
    rcases hz with rfl|lo
    · exact q.mono (by omega)
    · exact (Ext.join (show G.Ball y 1 z from ⟨q,.inr lo⟩) ih).mono (by omega)

theorem Ext.one (e : y ∈ G.nb x) : G.Ext x 1 y := .step (.self 0) (.inl rfl) e

/-- Two centers with touching (nonextended) balls can be joined inside
the extended ball of radius 2k+1. -/
theorem touch (a : G.Ball x k z) (b : G.Ball y k t) (e : z = t ∨ t ∈ G.nb z) :
    G.Ext x (2*k+1) y := by
  have h : G.Ext x (k+1) t := by
    rcases e with rfl|e
    · exact a.1.mono (by omega)
    · exact .step a.1 a.2 e
  exact (Ext.join b h.reverse).reverse.mono (by omega)

/-- A first failure along a walk is reachable in the extended ball. -/
theorem firstFailure (P : Fin n → Prop) (lo : ∀ u, P u → G.degree u ≤ 8)
    (p : G.Near x k y) (bad : ¬ P y) : ∃ z, ¬ P z ∧ G.Ext z k x := by
  suffices (∃ z, ¬ P z ∧ G.Ext x k z) ∨ (G.Ball x k y ∧ P y) by
    rcases this with ⟨z,h,e⟩|⟨_,h⟩
    · exact ⟨z,h,e.reverse⟩
    · exact False.elim (bad h)
  clear bad
  induction p with
  | self =>
    by_cases hp : P x
    · exact .inr ⟨⟨.self _,.inl rfl⟩,hp⟩
    · exact .inl ⟨x,hp,.self _⟩
  | @step k z y _ e ih =>
    rcases ih with ⟨u,h,e'⟩|⟨b,_⟩
    · exact .inl ⟨u,h,e'.mono (by omega)⟩
    have q := Ext.step b.1 b.2 e
    by_cases hp : P y
    · exact .inr ⟨⟨q,.inr (lo _ hp)⟩,hp⟩
    · exact .inl ⟨y,hp,q⟩

end Graph

def vertices (P : Fin n → Prop) : List (Fin n) :=
  (List.finRange n).filter fun x => decide (P x)

@[simp] theorem mem_vertices {P : Fin n → Prop} {x : Fin n} :
    x ∈ vertices P ↔ P x := by simp [vertices]

theorem nodup_vertices (P : Fin n → Prop) : (vertices P).Nodup :=
  List.filter_sublist.nodup (List.nodup_finRange n)

theorem flatBound {α β : Type} {s : List α} (f : α → List β) (d : Nat)
    (h : ∀ a ∈ s, (f a).length ≤ d) : (s.flatMap f).length ≤ d*s.length := by
  induction s with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    have := ih (fun b hb => h b (.tail _ hb))
    have := h a (.head _)
    omega

namespace Graph
variable (G : Graph n)
def extended (x : Fin n) (k : Nat) := vertices (G.Ext x k)
def front (x : Fin n) (k : Nat) :=
  vertices fun y => G.Ext x (k+1) y ∧ ¬G.Ext x k y

variable {G} {x y : Fin n} {k : Nat}

private theorem predecessor (h : y ∈ G.front x k) :
    ∃ z, G.Ball x k z ∧ y ∈ G.nb z := by
  obtain ⟨ext,miss⟩ := mem_vertices.mp h
  cases ext with
  | self => exact False.elim (miss (.self _))
  | step q hz e => exact ⟨_,⟨q,hz⟩,e⟩

private def fresh (G : Graph n) (x : Fin n) (k : Nat) (u : Fin n) :=
  (G.nb u).filter fun v => decide (G.degree u ≤ 8 ∧ ¬G.Ext x (k+1) v)

private theorem fresh_bound (tr : G.LocalTriangles) (h : y ∈ G.front x k) :
    (G.fresh x k y).length ≤ 5 := by
  by_cases lo : G.degree y ≤ 8
  case neg =>
    have em : G.fresh x k y = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro u hu
      exact lo (of_decide_eq_true (List.mem_filter.mp hu).2).1
    simp [em]
  obtain ⟨z,b,e⟩ := predecessor h
  obtain ⟨a,c,ne,az,ay,cz,cy⟩ := tr.triangles z y e
  have za : z ≠ a := by rintro rfl; exact G.loopless z az
  have zc : z ≠ c := by rintro rfl; exact G.loopless z cz
  have old : ∀ u ∈ [z,a,c], G.Ext x (k+1) u := by
    intro u hu
    simp only [List.mem_cons,List.mem_nil_iff, or_false] at hu
    rcases hu with rfl|rfl|rfl
    · exact b.1.mono (by omega)
    · exact .step b.1 b.2 az
    · exact .step b.1 b.2 cz
  have foo : ([z,a,c] ++ G.fresh x k y).Nodup := by
    rw [List.nodup_append]
    refine ⟨by simp [za,zc,ne], List.filter_sublist.nodup (G.simple y),?_⟩
    intro u hu u' hu' eq
    subst u'
    exact (of_decide_eq_true (List.mem_filter.mp hu').2).2 (old u hu)
  have sub : [z,a,c] ++ G.fresh x k y ⊆ G.nb y := by
    intro u hu
    rcases List.mem_append.mp hu with h1|h1
    · simp at h1
      rcases h1 with rfl|rfl|rfl
      · exact G.sym e
      · exact ay
      · exact cy
    · exact (List.mem_filter.mp h1).1
  have := foo.length_le_of_subset sub
  rw [List.length_append,show [z,a,c].length = 3 from rfl] at this
  unfold degree at lo
  omega

theorem front_bound (tr : G.LocalTriangles) (x : Fin n) (k : Nat) :
    (G.front x k).length ≤ 5^k * G.degree x := by
  induction k with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul]
    apply (nodup_vertices _).length_le_of_subset
    intro y hy
    obtain ⟨z,⟨e,_⟩,adj⟩ := predecessor (show y ∈ G.front x 0 from hy)
    cases e
    exact adj
  | succ k ih =>
    have sub : G.front x (k+1) ⊆ (G.front x k).flatMap (G.fresh x k) := by
      intro y hy
      obtain ⟨z,⟨ext,lo⟩,adj⟩ := predecessor hy
      have miss := (mem_vertices.mp hy).2
      have hz : ¬G.Ext x k z := fun e => miss (.step e lo adj)
      have small : G.degree z ≤ 8 := lo.resolve_left (by intro e; subst z; exact hz (.self _))
      apply List.mem_flatMap.mpr
      exact ⟨z,mem_vertices.mpr ⟨ext,hz⟩,List.mem_filter.mpr ⟨adj,decide_eq_true ⟨small,miss⟩⟩⟩
    have h := (nodup_vertices _).length_le_of_subset sub
    change (G.front x (k+1)).length ≤ _ at h
    have step := flatBound (G.fresh x k) 5 (s := G.front x k) (fun _ => fresh_bound tr)
    rw [Nat.pow_succ, Nat.mul_comm (5^k) 5, Nat.mul_assoc]
    omega

theorem extended_bound (tr : G.LocalTriangles) (x : Fin n) (k : Nat) :
    (G.extended x k).length < 5^k * G.degree x := by
  induction k with
  | zero =>
    have h : G.extended x 0 ⊆ [x] := by
      intro y e
      have q : G.Ext x 0 y := mem_vertices.mp e
      cases q
      exact .head _
    have b := (nodup_vertices _).length_le_of_subset h
    exact Nat.lt_of_le_of_lt b (show [x].length < 5^0 * G.degree x by
      simp; have := tr.minDeg x; omega)
  | succ k ih =>
    have h : G.extended x (k+1) ⊆ G.extended x k ++ G.front x k := by
      intro y e
      rw [List.mem_append]
      by_cases h : G.Ext x k y
      · exact .inl (mem_vertices.mpr h)
      · exact .inr (mem_vertices.mpr ⟨mem_vertices.mp e,h⟩)
    have b := (nodup_vertices _).length_le_of_subset h
    change (G.extended x (k+1)).length ≤ _ at b
    rw [List.length_append] at b
    have := front_bound tr x k
    rw [Nat.pow_succ, Nat.mul_comm (5^k) 5, Nat.mul_assoc]
    omega

end Graph
end
end DFlat.Charge
