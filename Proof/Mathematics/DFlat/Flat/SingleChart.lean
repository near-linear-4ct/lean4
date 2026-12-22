import DFlat.Flat.SingleSuite

namespace DFlat.Flat.Single
open Plane Rules Rules.Wheel Rules.Rotation Cartwheel Tree

variable {n e f d : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}
    {x : Fin (n+1)} {v F : Nat → Fin (n+1)} {l : List Nat}

private theorem near (center : F 0 = x)
    (first : ∀ i ∈ rim l.length, F i ∈ t.graph.nb x)
    (spin : ∀ p ∈ Fan.triangles l, Turn G (F p.1) (F p.2.1) (F p.2.2))
    (cap : t.graph.capped x 2 8) :
    ∀ p ∈ Fan.triangles l, t.graph.Ext x 2 (F p.1) ∧
      t.graph.Ext x 2 (F p.2.1) ∧ t.graph.Ext x 2 (F p.2.2) := by
  have all {i a b} (tri : (i,a,b) ∈ Fan.triangles l)
      (head : i = 0 ∨ i ∈ rim l.length) : t.graph.Ext x 2 (F i) ∧
        t.graph.Ext x 2 (F a) ∧ t.graph.Ext x 2 (F b) := by
    have path : t.graph.Ext x 1 (F i) := by
      rcases head with rfl|hi
      · rw [center]; exact .self _
      exact .one (first i hi)
    have de := cap _ ((path.mono (by decide : 1 ≤ 2)).near)
    have tr : Turn G (F i) (F a) (F b) := spin _ tri
    exact ⟨path.mono (by decide),.step path (.inr de) ((t.adjacency _ _).mpr tr.edge),
      .step path (.inr de) ((t.adjacency _ _).mpr tr.again.choose_spec.edge)⟩
  intro p hp
  rcases List.mem_append.mp hp with h|h
  · obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨i,j,k⟩ := all (i:=0) (a:=a.1) (b:=a.2)
      (List.mem_append_left _ (List.mem_flatMap.mpr ⟨a,ha,List.mem_cons_self⟩)) (.inl rfl)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl
    · exact ⟨i,j,k⟩
    · exact ⟨k,i,j⟩
    · exact ⟨j,k,i⟩
  · obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp h
    obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨i,j,k⟩ := all (i:=a) (a:=Fan.slot l.length a b.1) (b:=Fan.slot l.length a b.2)
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,ha,
        List.mem_flatMap.mpr ⟨b,hb,List.mem_cons_self⟩⟩)) (.inr ha)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl
    · exact ⟨i,j,k⟩
    · exact ⟨j,k,i⟩
    · exact ⟨k,i,j⟩

/-- Fill unused slots with the center. The displayed triangles survive
unchanged and every label now has actual degree between five and eight. -/
theorem chart (hd : d = 7 ∨ d = 8) (dg : t.graph.degree x = d) (root : v 0 = x)
    (perm : ((rim d).map v).Perm (t.graph.nb x))
    (spin : ∀ p ∈ turns (rim d), Turn G x (v p.1) (v p.2))
    (word : (rim d).map (stamp t ∘ v) = l)
    (cap : t.graph.capped x 2 8)
    (low : ∀ y, t.graph.Ext x 2 y → 5 ≤ t.graph.degree y) :
    ∃ F : Nat → Fin (n+1), F 0 = x ∧ (∀ i ∈ rim d, F i = v i) ∧
      (∀ p ∈ Fan.triangles l, Turn G (F p.1) (F p.2.1) (F p.2.2)) ∧
      ∀ i, 5 ≤ t.graph.degree (F i) ∧ t.graph.degree (F i) ≤ 8 := by
  classical
  have first (i) (hi : i ∈ rim d) : v i ∈ t.graph.nb x := perm.mem_iff.mp (List.mem_map_of_mem hi)
  obtain ⟨u,agree,angles⟩ := Minor.extend t hd dg root perm spin
    (fun i hi => low _ (.step (.self 1) (.inl rfl) (first i hi))) word
  have center := (agree 0 (Nat.zero_le _)).trans root
  have len : l.length = d := by rw [← word,List.length_map,rim,List.length_range']
  have same (i) (hi : i ∈ rim d) : u i = v i := by
    obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp hi
    exact agree _ (by omega)
  have present (i) (hi : i ∈ rim l.length) : u i ∈ t.graph.nb x := by
    rw [len] at hi
    rw [same _ hi]
    exact first _ hi
  have reach := near center present angles cap
  let F := fun i => if t.graph.Ext x 2 (u i) then u i else x
  have keep (i) (h : t.graph.Ext x 2 (u i)) : F i = u i := ite_eq_left h
  refine ⟨F,?_,?_,?_,?_⟩
  · simp [F,center]
  · intro i hi
    rw [keep i (.step (.self 1) (.inl rfl) (present _ (by rwa [len]))),same i hi]
  · intro p hp
    obtain ⟨a,b,c⟩ := reach _ hp
    rw [keep _ a,keep _ b,keep _ c]
    exact angles _ hp
  · intro i
    unfold F
    split
    · next h => exact ⟨low _ h,cap _ h.near⟩
    exact ⟨low _ (.self _),cap _ (.self _)⟩

end DFlat.Flat.Single
