import DFlat.Recurrence.Regions
import DFlat.Recurrence.Outer
import DFlat.Recurrence.TreeCost

namespace DFlat.Recurrence.Tree
open Classical
noncomputable section
variable {α β : Type}

theorem Layout.join {rim : β → Rim} {as bs} {cs ds : List (Cell α β)}
    (p : Layout rim as cs) (q : Layout rim bs ds) :
    Layout rim (as ++ bs) (cs ++ ds) := by
  induction p with
  | nil => exact q
  | cons ok _ ih =>
    apply Layout.cons ok
    rw [List.append_assoc] at ih;exact ih

namespace Regions
variable (D : Regions α β) {l : List β} {a b c : β}

theorem siblings (lam : D.laminar) (l : List β) : D.Siblings (outer D.below l) := by
  intro a ma b mb ne
  have k := outer_incomparable ma mb
  exact ((lam _ _ ne).resolve_left k.1).resolve_left k.2

theorem cover (m : a ∈ l) : ∃ b ∈ outer D.below l, a = b ∨ D.below a b :=
  outer_cover (fun x _ => D.irrefl x) (fun _ _ _ _ _ _ => D.trans) m

theorem strict (m : a ∈ l) : (D.family a l).length < l.length := by
  have sub : (D.family a l).Sublist l := List.filter_sublist
  have le := sub.length_le
  apply Nat.lt_of_not_ge
  intro big
  have eq := sub.eq_of_length (Nat.le_antisymm le big)
  have p : a ∈ D.family a l := by rw [eq];exact m
  exact D.irrefl a (D.family_mem.mp p).2

theorem descendants (lam : D.laminar) (nd : l.Nodup) :
    let kids := outer D.below l
    (kids ++ kids.flatMap (fun a => D.family a l)).Perm l := by
  let kids := outer D.below l
  have simple := outer_nodup D.below nd
  have dis : D.Siblings kids := D.siblings lam l
  have no : (kids ++ kids.flatMap (fun a => D.family a l)).Nodup := by
    rw [List.nodup_append]
    refine ⟨simple,List.pairwise_flatMap.mpr ⟨fun _ _ => List.filter_sublist.nodup nd,?_⟩,?_⟩
    · apply List.Pairwise.imp_of_mem _ (show kids.Nodup from simple)
      intro a b ma mb ne x mx y my eq
      subst y
      obtain ⟨z,mz⟩ := D.first x
      have v := D.ring_sub x mz
      exact dis a ma b mb ne z (D.core_sub a ((D.family_mem.mp mx).2 v))
        (D.core_sub b ((D.family_mem.mp my).2 v))
    · intro x hx y hy eq
      subst y
      obtain ⟨a,ma,mx⟩ := List.mem_flatMap.mp hy
      exact (mem_outer.mp hx).2 _ (mem_outer.mp ma).1 (D.family_mem.mp mx).2
  apply (List.perm_ext_iff_of_nodup no nd).mpr
  intro x
  rw [List.mem_append,List.mem_flatMap]
  constructor
  · rintro (h|⟨_,_,h⟩)
    · exact (mem_outer.mp h).1
    · exact (D.family_mem.mp h).1
  · intro h
    obtain ⟨a,ma,rfl|p⟩ := D.cover h
    · exact .inl ma
    exact .inr ⟨a,ma,D.family_mem.mpr ⟨h,p⟩⟩

def under : Option β → β → Prop
  | none, _ => True
  | some a, i => D.below i a

/-- All and only the maximal strict descendants are direct children. -/
def Describes (all : List α) (c : Cell α β) :=
  (∀ b, b ∈ c.kids ↔ D.under c.key b ∧
    ∀ d, D.under c.key d → ¬ D.below b d) ∧
  c.own = D.remainder c.kids (D.domain c.key all)

theorem batch {all : List α} (kids : List β) (l : List β)
    (solve : ∀ a ∈ kids, ∃ cs : List (Cell α β),
      Layout D.rim [some a] cs ∧
      (cs.flatMap Cell.own).Perm (D.core a) ∧ (cs.flatMap Cell.kids).Perm (D.family a l) ∧
      ∀ c ∈ cs, D.Describes all c) :
    ∃ cs : List (Cell α β), Layout D.rim (kids.map some) cs ∧
      (cs.flatMap Cell.own).Perm (kids.flatMap D.core) ∧
      (cs.flatMap Cell.kids).Perm (kids.flatMap (fun a => D.family a l)) ∧
      ∀ c ∈ cs, D.Describes all c := by
  induction kids with
  | nil => exact ⟨[],.nil,.refl _,.refl _,by simp⟩
  | cons a kids ih =>
    obtain ⟨xs,hx,vx,kx,dx⟩ := solve a List.mem_cons_self
    obtain ⟨ys,hy,vy,ky,dy⟩ := ih (fun b m => solve b (.tail _ m))
    refine ⟨xs++ys,hx.join hy,?_,?_,?_⟩
    · rw [List.flatMap_append];exact vx.append vy
    · rw [List.flatMap_append];exact kx.append ky
    · intro c m;exact (List.mem_append.mp m).elim (dx c) (dy c)

theorem build (lam : D.laminar) (all : List α) (full : ∀ x, x ∈ all) (simple : all.Nodup)
    (fuel : Nat) (key : Option β) (l : List β)
    (sz : l.length < fuel) (nd : l.Nodup) (spec : ∀ i, i ∈ l ↔ D.under key i) :
    ∃ cs : List (Cell α β), Layout D.rim [key] cs ∧
      (cs.flatMap Cell.own).Perm (D.domain key all) ∧ (cs.flatMap Cell.kids).Perm l ∧
      ∀ c ∈ cs, D.Describes all c := by
  induction fuel generalizing key l with
  | zero => omega
  | succ k ih =>
    let kids := outer D.below l
    let vs := D.domain key all
    have fit : ∀ a ∈ kids, D.closed a ⊆ vs := by
      intro a m
      have h := (spec a).mp (mem_outer.mp m).1
      cases key with
      | none => exact fun x _ => full x
      | some i => exact h
    have nvs : vs.Nodup := by cases key with
      | none => exact simple
      | some i => exact D.inner i
    have good : kids.Nodup := outer_nodup _ nd
    have pair := D.siblings lam l
    have next (a) (m : a ∈ kids) :
        ∀ i, i ∈ D.family a l ↔ D.under (some a) i := by
      intro i
      rw [D.family_mem]
      refine ⟨fun h => h.2,fun p => ⟨(spec i).mpr ?_,p⟩⟩
      have h := (spec a).mp (mem_outer.mp m).1
      cases key with
      | none => trivial
      | some j => exact D.trans p h
    obtain ⟨cs,layout,verts,desc,precise⟩ := D.batch (all:=all) kids l
      (fun a m => ih (some a) (D.family a l)
        (by have := D.strict (mem_outer.mp m).1;omega) (List.filter_sublist.nodup nd) (next a m))
    let cell : Cell α β := ⟨key,D.remainder kids vs,kids⟩
    have ok : Valid D.rim cell := by
      refine ⟨fun a _ => D.proper a,D.owned good pair fit,?_⟩
      change kids = [] → Floor (tag D.rim key) ≤ (D.remainder kids vs).length
      intro empty
      have eq : D.remainder kids vs = vs := by simp [empty,remainder]
      rw [eq]
      cases key with
      | none => exact Nat.zero_le _
      | some a => exact D.leaves a
    refine ⟨cell::cs,.cons ok (by rw [List.append_nil];exact layout),?_,?_,?_⟩
    · exact ((List.Perm.refl cell.own).append verts).trans (D.partition good pair nvs fit)
    · exact ((List.Perm.refl cell.kids).append desc).trans (D.descendants lam nd)
    · intro c m
      rcases List.mem_cons.mp m with rfl|m
      · refine ⟨?_,rfl⟩
        intro b
        change b ∈ outer D.below l ↔ D.under key b ∧ ∀ d, D.under key d → ¬D.below b d
        simp only [mem_outer,spec]
      · exact precise c m

end Regions
end
end DFlat.Recurrence.Tree
