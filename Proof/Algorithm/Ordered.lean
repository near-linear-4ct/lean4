import RamGroups
import RamTwoPass
import SelectionPlan

/-! Counts for the vertex-major RAM traversal. Membership is the same
as in Discovery.patches. The tie breaking may differ, so the packing
argument is applied anew to the list in the traversal's actual order. -/
namespace DFlat.Ram.Local
open Plane Structure Structure.Restore GraphMinor.Compute
noncomputable section
variable {n m f : Nat} {G : Rotation n m f} (r : G.Rows) (t : G.Triangulated)

def book (i : Fin 8202) : Descriptor :=
  ⟨catalogue i,Structure.start i,Structure.rest i,catalogue_belt i⟩

theorem permuted (a : Object n m) :
    a ∈ (placements book r).map Sum.inr ↔ a ∈ Discovery.patches r := by
  rcases a with ds|⟨i,v⟩
  · simp [Discovery.patches]
  · simp only [Discovery.patches,List.mem_flatMap,List.mem_map,List.mem_finRange,
      Sum.inr.injEq,Prod.mk.injEq,true_and,exists_eq_right]
    rw [placements_iff]
    change v ∈ Discovery.maps r i ↔ _
    constructor
    · exact fun h => ⟨i,v,h,rfl,rfl⟩
    · rintro ⟨_,_,h,rfl,rfl⟩;exact h

def chosenCycles := Find.pick t.graph (fun ds => ds.map G.tail) r.search
def chosenPatches := Find.pick t.graph (supportOf book) (placements book r)

theorem map_pick {α β : Type} (A : Charge.Graph n) (vs : β → List (Fin n)) (j : α → β)
    (xs : List α) :
    Find.pick A vs (xs.map j) = (Find.pick A (vs ∘ j) xs).map j := by
  suffices ∀ used, Find.greedy A vs (xs.map j) used =
      (Find.greedy A (vs ∘ j) xs used).map j from this _
  intro used
  induction xs generalizing used with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,Find.greedy,Find.greedy]
    simp only [Function.comp_apply]
    split
    · exact ih _
    · rw [List.map_cons,ih];rfl

theorem cycles_pick :
    Find.pick t.graph (Discovery.used (G:=G)) (Discovery.cycles r) =
      (chosenCycles r t).map Sum.inl := by
  unfold Discovery.cycles
  rw [map_pick];rfl

theorem patches_pick :
    Find.pick t.graph (Discovery.used (G:=G)) ((placements book r).map Sum.inr) =
      (chosenPatches r t).map Sum.inr := by
  rw [map_pick];rfl

theorem density :
    n+1 ≤ factor*(chosenCycles r t).length ∨ n+1 ≤ factor*(chosenPatches r t).length := by
  rcases corollary3_4_count t with many|many
  · have hi := (Find.many t.graph (Discovery.used (G:=G)) Discovery.used_iff
      (Discovery.cycle_ok r t) (Discovery.cycle_complete r t) many).2.2.2
    rw [cycles_pick,List.length_map] at hi
    exact .inl hi
  · have hi := (Find.many t.graph (Discovery.used (G:=G)) (as:=(placements book r).map Sum.inr)
      Discovery.used_iff (fun a m => Discovery.patch_ok r t a ((permuted r a).mp m))
      (fun a h => by
        obtain ⟨b,m,fits⟩ := Discovery.patch_complete r t a h
        exact ⟨b,(permuted r b).mpr m,fits⟩) many).2.2.2
    rw [patches_pick,List.length_map] at hi
    exact .inr hi

theorem picked_cycles (size : n+1 ≤ factor*(chosenCycles r t).length) :
    CyclePlan G ((chosenCycles r t).map Sum.inl) := by
  apply cycle_plan t
  unfold Discovery.Output
  have dis := Find.apart t.graph (Discovery.used (G:=G)) (Discovery.cycles r) (fun _ => false)
  have apart : (Find.pick t.graph (Discovery.used (G:=G)) (Discovery.cycles r)).Pairwise
      (fun a b => t.graph.apart (support G a) (support G b)) :=
    dis.imp fun {_ _} h x y hx hy =>
      h x y ((Discovery.used_iff _ x).mpr hx) ((Discovery.used_iff _ y).mpr hy)
  have sub := Find.subset t.graph (Discovery.used (G:=G)) (Discovery.cycles r) (fun _ => false)
  change Find.pick _ _ _ ⊆ _ at sub
  rw [cycles_pick] at apart sub
  refine ⟨?_,fun a m => (Discovery.cycle_ok r t a (sub m)).1,apart,by rw [List.length_map];exact size⟩
  apply List.Pairwise.imp_of_mem _ apart
  intro a b m _ h eq
  subst b
  obtain ⟨x,hx⟩ := (Discovery.cycle_ok r t a (sub m)).2.1
  exact (h x x hx hx).1 rfl

theorem picked_patches (size : n+1 ≤ factor*(chosenPatches r t).length) :
    ConfigurationPlan t ((chosenPatches r t).map Sum.inr) := by
  have sub := Find.subset t.graph (Discovery.used (G:=G)) ((placements book r).map Sum.inr) (fun _ => false)
  change Find.pick _ _ _ ⊆ _ at sub
  rw [patches_pick] at sub
  have ok : ∀ p ∈ chosenPatches r t, patchOK t p := by
    intro p m
    have ent := (Discovery.patch_ok r t _ ((permuted r _).mp (sub (List.mem_map_of_mem m)))).1.1
    change Appears G p.1 p.2 ∧ Reflects (catalogue p.1) G p.2 at ent
    exact ⟨ent.1,catalogue_d3 _,fun _ h => ent.1.degree_eq t h,
      fun _ _ h k => ⟨ent.2 _ _ h k,ent.1.map.edge _ _ h k⟩⟩
  have sep : Separated G (chosenPatches r t) := by
    apply List.Pairwise.imp _ (Find.apart t.graph (supportOf book) (placements book r) (fun _ => false))
    intro a b h
    apply t.apart_iff.mp
    exact fun x y hx hy => h x y ((Discovery.used_iff (G:=G) (.inr a) x).mpr hx)
      ((Discovery.used_iff (G:=G) (.inr b) y).mpr hy)
  obtain ⟨step,bound,rest⟩ := branch ok sep size
  exact ⟨_,rfl,ok,sep,size,step,bound,residual_connected ok sep,rest⟩

#print axioms density
end
end DFlat.Ram.Local
