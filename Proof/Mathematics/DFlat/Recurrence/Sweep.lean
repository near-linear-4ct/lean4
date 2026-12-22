import DFlat.Recurrence.Tree

/-! A sweep over cell keys. A write may depend on any previously
written neighbors. The trace explicitly records the value written at
each step, without an assumption that the update is functional. -/
namespace DFlat.Recurrence.Tree
variable {α β γ : Type}
abbrev Store (β γ : Type) := Option β → γ
open Classical
noncomputable section

def storeAt (s : Store β γ) (i : Option β) (v : γ) : Store β γ :=
  fun j => if j = i then v else s j

inductive Sweep (step : Cell α β → Store β γ → γ → Prop) :
    List (Cell α β) → Store β γ → Store β γ → Prop
  | nil (s) : Sweep step [] s s
  | cons {c cs s v t} (head : step c s v)
      (tail : Sweep step cs (storeAt s c.key v) t) : Sweep step (c::cs) s t

structure Pass (cells : List (Cell α β)) (needs : Cell α β → Cell α β → Prop)
    (ok : Cell α β → Store β γ → γ → Prop) : Prop where
  localize : ∀ c ∈ cells, ∀ s t, (∀ p ∈ cells, needs c p → s p.key = t p.key) →
    ∀ v, ok c s v → ok c t v
  noSelf : ∀ c ∈ cells, ¬needs c c
  produce : ∀ c ∈ cells, ∀ s, (∀ p ∈ cells, needs c p → ok p s (s p.key)) →
    ∃ v, ok c s v

namespace Pass
variable {cells : List (Cell α β)} {needs : Cell α β → Cell α β → Prop}
    {ok : Cell α β → Store β γ → γ → Prop}

private theorem runFrom (spec : Pass cells needs ok)
    (done todo : List (Cell α β)) (s : Store β γ)
    (all : (done ++ todo).Perm cells)
    (nd : ((done ++ todo).map Cell.key).Nodup)
    (order : (done ++ todo).Pairwise fun a b => ¬ needs a b)
    (inv : ∀ c ∈ done, ok c s (s c.key)) :
    ∃ t, Sweep ok todo s t ∧ ∀ c ∈ cells, ok c t (t c.key) := by
  induction todo generalizing done s with
  | nil =>
    simp only [List.append_nil] at all
    exact ⟨s,.nil s,fun c h => inv c (all.mem_iff.mpr h)⟩
  | cons c todo ih =>
    have mem : c ∈ cells := all.mem_iff.mp (List.mem_append_right _ List.mem_cons_self)
    have pos := List.pairwise_append.mp order
    have rest := (List.pairwise_cons.mp pos.2.1).1
    have prev : ∀ p ∈ cells, needs c p → p ∈ done := by
      intro p hp dep
      rcases List.mem_append.mp (all.mem_iff.mpr hp) with h|h
      · exact h
      rcases List.mem_cons.mp h with rfl|h
      · exact False.elim (spec.noSelf _ mem dep)
      exact False.elim (rest _ h dep)
    obtain ⟨v,step⟩ := spec.produce c mem s (fun p hp dep => inv p (prev p hp dep))
    let t := storeAt s c.key v
    have old (p) (hp : p ∈ done) : s p.key = t p.key := by
      rw [List.map_append,List.map_cons,List.nodup_append] at nd
      have ne : p.key ≠ c.key := nd.2.2 _ (List.mem_map_of_mem hp) _ List.mem_cons_self
      exact (ite_eq_right ne).symm
    have next : ∀ a ∈ done ++ [c], ok a t (t a.key) := by
      intro a ha
      rcases List.mem_append.mp ha with h|h
      · rw [← old a h]
        refine spec.localize a (all.mem_iff.mp (List.mem_append_left _ h)) s t ?_ _ (inv a h)
        intro p hp dep
        rcases List.mem_append.mp (all.mem_iff.mpr hp) with h'|h'
        · exact old _ h'
        exact False.elim (pos.2.2 _ h _ h' dep)
      · rw [List.mem_singleton.mp h,show t c.key = v from ite_eq_left rfl]
        exact spec.localize c mem s t (fun p hp dep => old _ (prev p hp dep)) v step
    obtain ⟨u,run,final⟩ := ih (done ++ [c]) t (by simpa using all) (by simpa using nd)
      (by simpa using order) next
    exact ⟨u,.cons step run,final⟩

theorem run (spec : Pass cells needs ok) (xs : List (Cell α β)) (s : Store β γ)
    (all : xs.Perm cells) (nd : (cells.map Cell.key).Nodup)
    (order : xs.Pairwise fun a b => ¬ needs a b) :
    ∃ t, Sweep ok xs s t ∧ ∀ c ∈ cells, ok c t (t c.key) :=
  spec.runFrom [] xs s (by simpa using all) (by simpa using (all.map Cell.key).nodup_iff.mpr nd)
    (by simpa using order) (by simp)
end Pass
end
end DFlat.Recurrence.Tree
