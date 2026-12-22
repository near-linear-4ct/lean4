import DFlat.Generic.Block
open Probe

namespace DFlat.Trit

/-! A key is an edge ID. A valuation f assigns nonzero XOR differences
f i + 1 to all keys. A check requires the XOR along a list of keys to
vanish. The finite relation of a move is computed just on the touched
keys. It never enumerates assignments of the whole frontier. -/

abbrev Values := Nat → Nat
abbrev Rules := List Vec
def bounded (f : Values) : Prop := ∀ i, f i < 3

def sum (f : Values) : Vec → Nat
  | [] => 0
  | a::xs => (f a + 1) ^^^ sum f xs

def satisfies (r : Rules) (f : Values) := ∀ xs ∈ r, sum f xs = 0

def model (r : Rules) (f : Values) := bounded f ∧ satisfies r f

theorem valid_map {f : Values} (hf : bounded f) (l : Vec) : valid (l.map f) := by
  intro a ha
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  exact hf i

theorem sum_congr {f g : Values} {xs : Vec} (h : ∀ i ∈ xs, f i = g i) :
    sum f xs = sum g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [sum,sum,h _ List.mem_cons_self,ih (fun i hi => h _ (List.mem_cons_of_mem _ hi))]

theorem sat_congr {f g : Values} {r : Rules} (hf : satisfies r f)
    (h : ∀ i ∈ r.flatten, g i = f i) : satisfies r g := by
  intro xs hm
  exact (sum_congr (fun i hi => h i (List.mem_flatten.mpr ⟨xs,hm,hi⟩))).trans (hf xs hm)

def choices : Vec → List Values
  | [] => [fun _ => 0]
  | a::xs => (choices xs).flatMap fun f =>
    [0,1,2].map (fun v i => if i=a then v else f i)

theorem choices_bound {f : Values} {l} (hf : f ∈ choices l) : bounded f := by
  induction l generalizing f with
  | nil =>
    simp [choices] at hf
    subst f; exact fun _ => Nat.zero_lt_succ _
  | cons a xs ih =>
    obtain ⟨g,hg,hf⟩ := List.mem_flatMap.mp hf
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hf
    intro i
    change (if i=a then v else g i) < 3
    split
    · simp at hv; omega
    · exact ih hg i

theorem choices_complete {f : Values} (hf : bounded f) (l : Vec) :
    ∃ g ∈ choices l, ∀ i ∈ l, g i = f i := by
  induction l with
  | nil => exact ⟨_,List.mem_cons_self,by simp⟩
  | cons a xs ih =>
    obtain ⟨g,hg,he⟩ := ih
    refine ⟨fun i => if i=a then f a else g i,
      List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr ⟨f a,?_,rfl⟩⟩,?_⟩
    · have := hf a
      simp; omega
    · intro i hi
      dsimp only
      split
      · subst i; rfl
      · exact he i ((List.mem_cons.mp hi).resolve_left (by assumption))

def relation (past future : Vec) (r : Rules) : List Move :=
  let vars := (past ++ future ++ r.flatten).eraseDups
  (((choices vars).filter fun f => r.all fun xs => sum f xs == 0).map
    fun f => (enc (past.map f),enc (future.map f))).eraseDups

theorem mem_relation {past future : Vec} {r : Rules} {a : Move} :
    a ∈ relation past future r ↔
      ∃ f, model r f ∧ (enc (past.map f),enc (future.map f)) = a := by
  unfold relation
  simp only [List.mem_eraseDups,List.mem_map,List.mem_filter,List.all_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨f,⟨h,hr⟩,he⟩
    exact ⟨f,⟨choices_bound h,hr⟩,he⟩
  · rintro ⟨f,⟨hf,hr⟩,rfl⟩
    obtain ⟨g,hg,he⟩ := choices_complete hf (past ++ future ++ r.flatten).eraseDups
    simp only [List.mem_eraseDups,List.mem_append] at he
    refine ⟨g,⟨hg,sat_congr hr (fun i hi => he _ (Or.inr hi))⟩,?_⟩
    rw [List.map_congr_left (f:=g) (g:=f) (l:=past) (fun i hi => he i (.inl (.inl hi))),
        List.map_congr_left (f:=g) (g:=f) (l:=future) (fun i hi => he i (.inl (.inr hi)))]

/-- Every shared variable must occur in the consumed part of the
frontier. Kept edges cannot be silently overwritten by the new relation. -/
def compatible (keep past future : Vec) (old r : Rules) :=
  ∀ i ∈ future ++ r.flatten, i ∈ keep ++ old.flatten → i ∈ past

theorem glue {keep past future : Vec} {old r : Rules} {f g : Values}
    (h : compatible keep past future old r) (hf : model old f) (hg : model r g)
    (he : past.map f = past.map g) :
    ∃ u, model (r ++ old) u ∧ (keep ++ future).map u = keep.map f ++ future.map g := by
  let u := fun i => if i ∈ future ++ r.flatten then g i else f i
  have hu (i) (hi : i ∈ keep ++ old.flatten) : u i = f i := by
    unfold u
    split
    · rename_i q
      exact (List.map_inj_left.mp he i (h i q hi)).symm
    · rfl
  have hv (i) (hi : i ∈ future ++ r.flatten) : u i = g i := ite_eq_left hi
  refine ⟨u,⟨?_,?_⟩,?_⟩
  · intro i; unfold u; split
    · exact hg.1 i
    · exact hf.1 i
  · intro xs hx
    rcases List.mem_append.mp hx with h'|h'
    · exact sat_congr hg.2 (fun i hi => hv _ (List.mem_append_right _ hi)) xs h'
    · exact sat_congr hf.2 (fun i hi => hu _ (List.mem_append_right _ hi)) xs h'
  · rw [List.map_append]
    rw [List.map_congr_left (l:=keep) (fun i hi => hu _ (List.mem_append_left _ hi)),
        List.map_congr_left (l:=future) (fun i hi => hv _ (List.mem_append_left _ hi))]

end DFlat.Trit
