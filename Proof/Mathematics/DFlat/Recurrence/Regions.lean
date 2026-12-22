import DFlat.Recurrence.Tree

/-! Build a rooted inclusion tree from the open regions and boundary
lists of disjoint separating cycles. Labels are the actual input cycles,
not just a count or an unlabelled tree. -/
namespace DFlat.Recurrence.Tree
open Classical
noncomputable section
variable {α β : Type}

structure Regions (α β : Type) where
  rim : β → Rim
  border : β → List α
  core : β → List α
  proper : ∀ i, rim i ≠ .root
  border_size : ∀ i, 3 ≤ (border i).length
  nd : ∀ i, (border i).Nodup
  inner : ∀ i, (core i).Nodup
  leaves : ∀ i, Floor (rim i) ≤ (core i).length
  separate : ∀ i, ∀ v ∈ border i, v ∉ core i

namespace Regions
variable (D : Regions α β) {a b c : β} {x : α}

def closed (a : β) := D.border a ++ D.core a
def below (a b : β) := D.closed a ⊆ D.core b
def apart (a b : β) := ∀ x ∈ D.closed a, x ∉ D.closed b
def laminar := ∀ a b, a ≠ b → D.below a b ∨ D.below b a ∨ D.apart a b

theorem first (a : β) : ∃ x, x ∈ D.border a :=
  List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos (by have := D.border_size a;omega))

theorem core_sub (a : β) : D.core a ⊆ D.closed a := fun _ h => List.mem_append_right _ h
theorem ring_sub (a : β) : D.border a ⊆ D.closed a := fun _ h => List.mem_append_left _ h

theorem irrefl (a : β) : ¬ D.below a a := by
  obtain ⟨x,hx⟩ := D.first a
  exact fun h => D.separate a x hx (h (D.ring_sub _ hx))

theorem trans (p : D.below a b) (q : D.below b c) : D.below a c :=
  fun _ h => q (D.core_sub _ (p h))

def family (a : β) (l : List β) := l.filter (fun i => decide (D.below i a))

@[simp] theorem family_mem {l : List β} :
    b ∈ D.family a l ↔ b ∈ l ∧ D.below b a := by simp [family]

def domain : Option β → List α → List α
  | none, all => all
  | some a, _ => D.core a

def remainder (l : List β) (vs : List α) :=
  vs.filter fun v => decide (∀ b ∈ l, v ∉ D.core b)

@[simp] theorem remainder_mem {l : List β} {vs : List α} :
    x ∈ D.remainder l vs ↔ x ∈ vs ∧ ∀ b ∈ l, x ∉ D.core b := by simp [remainder]

def Siblings (l : List β) := ∀ a ∈ l, ∀ b ∈ l, a ≠ b → D.apart a b

theorem disjoint_flat {l : List β} (nd : l.Nodup) (siblings : D.Siblings l) (f : β → List α)
    (distinct : ∀ a, (f a).Nodup) (sub : ∀ a, f a ⊆ D.closed a) :
    (l.flatMap f).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun a _ => distinct a,?_⟩
  apply List.Pairwise.imp_of_mem _ nd
  intro a b ha hb ne u hu v hv eq
  subst v
  exact siblings a ha b hb ne u (sub a hu) (sub b hv)

theorem partition {l : List β} (nd : l.Nodup) (siblings : D.Siblings l)
    {vs : List α} (ok : vs.Nodup) (inV : ∀ a ∈ l, D.closed a ⊆ vs) :
    (D.remainder l vs ++ l.flatMap D.core).Perm vs := by
  apply (List.perm_ext_iff_of_nodup _ ok).mpr
  · intro x
    rw [List.mem_append,D.remainder_mem,List.mem_flatMap]
    constructor
    · rintro (h|⟨b,m,v⟩)
      · exact h.1
      · exact inV b m (D.core_sub _ v)
    · intro h
      by_cases p : ∃ b ∈ l, x ∈ D.core b
      · exact .inr p
      · exact .inl ⟨h,fun b m v => p ⟨b,m,v⟩⟩
  · rw [List.nodup_append]
    refine ⟨List.filter_sublist.nodup ok,D.disjoint_flat nd siblings _ D.inner D.core_sub,?_⟩
    intro x hx y hy eq
    subst y
    obtain ⟨b,m,v⟩ := List.mem_flatMap.mp hy
    exact (D.remainder_mem.mp hx).2 b m v

theorem owned {l : List β} (nd : l.Nodup) (siblings : D.Siblings l)
    {vs : List α} (inV : ∀ a ∈ l, D.closed a ⊆ vs) :
    3*l.length ≤ (D.remainder l vs).length := by
  have three (xs : List β) : 3*xs.length ≤ (xs.flatMap D.border).length := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      rw [List.length_cons,List.flatMap_cons,List.length_append]
      have := D.border_size a
      omega
  apply Nat.le_trans (three l)
  apply (D.disjoint_flat nd siblings _ D.nd D.ring_sub).length_le_of_subset
  intro x hx
  obtain ⟨a,m,v⟩ := List.mem_flatMap.mp hx
  have c := D.ring_sub a v
  refine D.remainder_mem.mpr ⟨inV a m c,?_⟩
  intro b k hb
  by_cases eq : a = b
  · subst b;exact D.separate _ _ v hb
  exact siblings a m b k eq x c (D.core_sub _ hb)

end Regions
end
end DFlat.Recurrence.Tree
