import DFlat.Charge.Packing
/-! Greedy extraction from an enumerator which can list many copies
of the same occurrence. The used table has one flag per vertex. -/
namespace DFlat.Find
open Charge

variable {n : Nat} {α : Type} (G : Graph n) (vs : α → List (Fin n))

def mark (a : α) := (vs a).flatMap fun x => x :: G.nb x

def add (blocked : Fin n → Bool) (x : Fin n) :=
  fun y => if y = x then true else blocked y

theorem mem_add (xs : List (Fin n)) (used : Fin n → Bool) (y : Fin n) :
    xs.foldl add used y = true ↔ used y = true ∨ y ∈ xs := by
  induction xs generalizing used with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih,List.mem_cons,add]
    by_cases eq : y = x <;> simp [eq]

def greedy : List α → (Fin n → Bool) → List α
  | [], _ => []
  | a::as, used =>
    if (vs a).any used then greedy as used
    else a :: greedy as ((mark G vs a).foldl add used)

def pick (as : List α) := greedy G vs as (fun _ => false)

theorem subset (as : List α) (used) : greedy G vs as used ⊆ as := by
  induction as generalizing used with
  | nil => simp [greedy]
  | cons a as ih =>
    rw [greedy]
    split
    · exact fun _ m => List.mem_cons_of_mem _ (ih _ m)
    · exact List.cons_subset_cons _ (ih _)

theorem fresh (as : List α) (used) : ∀ b ∈ greedy G vs as used, ∀ y ∈ vs b, used y ≠ true := by
  induction as generalizing used with
  | nil => simp [greedy]
  | cons a as ih =>
    rw [greedy]
    split
    · exact ih _
    next no =>
      intro b m y h
      rcases List.mem_cons.mp m with rfl|m
      · exact fun k => no (List.any_eq_true.mpr ⟨_,h,k⟩)
      · exact fun k => ih _ _ m _ h ((mem_add _ _ _).mpr (.inl k))

theorem apart (as : List α) (used) :
    (greedy G vs as used).Pairwise
      (fun a b => G.apart (fun x => x ∈ vs a) (fun x => x ∈ vs b)) := by
  induction as generalizing used with
  | nil => simp [greedy]
  | cons a as ih =>
    rw [greedy]
    split
    · exact ih _
    rw [List.pairwise_cons]
    refine ⟨?_,ih _⟩
    intro b mb x y hx hy
    have no := fresh G vs as _ b mb y hy
    have off : y ∉ x :: G.nb x := fun h =>
      no ((mem_add _ _ _).mpr (.inr (List.mem_flatMap.mpr ⟨_,hx,h⟩)))
    exact ⟨fun e => off (List.mem_cons.mpr (.inl e.symm)),fun m => off (List.mem_cons_of_mem _ m)⟩

private theorem blocked (as : List α) (used)
    (ne : ∀ a ∈ as, ∃ x, x ∈ vs a) :
    ∀ a ∈ as, ∃ x ∈ vs a, used x = true ∨ x ∈ (greedy G vs as used).flatMap (mark G vs) := by
  induction as generalizing used with
  | nil => simp
  | cons a as ih =>
    have rest := fun b m => ne b (List.mem_cons_of_mem _ m)
    rw [greedy]
    split
    next yes =>
      intro b m
      rcases List.mem_cons.mp m with rfl|m
      · obtain ⟨x,h,z⟩ := List.any_eq_true.mp yes
        exact ⟨x,h,.inl z⟩
      · exact ih _ rest _ m
    · intro b m
      rw [List.flatMap_cons]
      rcases List.mem_cons.mp m with rfl|m
      · obtain ⟨x,h⟩ := ne b List.mem_cons_self
        exact ⟨x,h,.inr (List.mem_append_left _ (List.mem_flatMap.mpr ⟨x,h,List.mem_cons_self⟩))⟩
      · obtain ⟨x,h,k⟩ := ih _ rest b m
        refine ⟨x,h,?_⟩
        rw [mem_add] at k
        rw [List.mem_append]
        exact or_assoc.mp k

/-- No optimality assumption on the input family. A separate packing of
non-touching objects gives the lower bound on what greedy can find. -/
theorem many {support : α → Fin n → Prop} {P : α → Prop} {as : List α}
    (correct : ∀ a, ∀ x, x ∈ vs a ↔ support a x)
    (ok : ∀ a ∈ as, P a ∧ (∃ x, support a x) ∧ (vs a).length ≤ 19 ∧
      ∀ x, support a x → G.degree x ≤ 12)
    (complete : ∀ a, P a → ∃ b ∈ as, ∀ x, support b x → support a x)
    (pack : G.linearFamily support P) :
    let l := pick G vs as
    l.Nodup ∧ (∀ a ∈ l, P a) ∧ l.Pairwise (fun a b => G.apart (support a) (support b)) ∧
    n ≤ 2 * Graph.packingFactor * 247 * l.length := by
  classical
  let l := pick G vs as
  let table := l.flatMap (mark G vs)
  have sub : l ⊆ as := subset G vs as _
  have hit (a) (p : P a) : ∃ x ∈ table, support a x := by
    obtain ⟨b,m,q⟩ := complete a p
    have ne : ∀ a ∈ as, ∃ x, x ∈ vs a := by
      intro i h; obtain ⟨x,hx⟩ := (ok i h).2.1
      exact ⟨_,(correct i x).mpr hx⟩
    obtain ⟨x,hx,z⟩ := blocked G vs as (fun _ => false) ne b m
    exact ⟨x,z.resolve_left (by simp),q _ ((correct b x).mp hx)⟩
  have bound : table.length ≤ 247 * l.length := by
    apply flatBound
    intro a ha
    have c := (ok _ (sub ha)).2.2
    have l₁ : (mark G vs a).length ≤ 13 * (vs a).length := by
      apply flatBound
      intro x hx
      have d := c.2 _ ((correct _ _).mp hx)
      exact Nat.add_le_add_right d 1
    omega
  have pair : l.Pairwise (fun a b => G.apart (support a) (support b)) :=
    (apart G vs as _).imp fun {a b} h x y hx hy =>
      h x y ((correct a x).mpr hx) ((correct b y).mpr hy)
  have nd := List.Pairwise.imp_of_mem (S := fun a b => a ≠ b)
    (fun {a b} m _ h e => by
      subst b; obtain ⟨x,hx⟩ := (ok a (sub m)).2.1
      exact (h x x hx hx).1 rfl) pair
  refine ⟨nd,fun a ha => (ok a (sub ha)).1,pair,?_⟩
  obtain ⟨ys,_,valid,separated,size⟩ := pack
  have cover : ∀ z, z ∈ ys → ∃ x ∈ table, support z x := fun z h => hit z (valid z h)
  by_cases nz : n = 0
  · exact Nat.le_trans (Nat.le_of_eq nz) (Nat.zero_le _)
  let lookup := fun z => if h : z ∈ ys then (cover z h).choose else ⟨0,Nat.pos_of_ne_zero nz⟩
  have assign : ∀ z ∈ ys, lookup z ∈ table ∧ support z (lookup z) := by
    intro z m; simp only [lookup,dite_eq_left m]; exact (cover z m).choose_spec
  have distinct : (ys.map lookup).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ separated
    intro a b ma mb h
    exact (h _ _ (assign _ ma).2 (assign _ mb).2).1
  have card := distinct.length_le_of_subset (l₂ := table) fun x m => by
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    exact (assign _ mz).1
  rw [List.length_map] at card
  rw [Nat.mul_assoc (2 * Graph.packingFactor)]
  exact Nat.le_trans size (Nat.mul_le_mul_left _ (Nat.le_trans card bound))

end DFlat.Find
