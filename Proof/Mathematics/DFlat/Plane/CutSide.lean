import DFlat.Plane.SideOrder
import DFlat.Structure.Obstruction

/-! Cutting along a chordless obstructing cycle (§13).
The two subgraphs retain original vertex and edge numbers. The cycle
is deliberately retained in both lists. -/
namespace DFlat.Plane.Rotation
open Outside
variable {n e f : Nat} {G : Rotation n e f} {ds : List (Dart e)}

namespace Sides

def inside (s : G.Sides ds) (q : Bool) :=
  (List.finRange (n+1)).filter (fun v => !(ds.map G.tail).contains v && s.side v == q)

def vertices (s : G.Sides ds) (q : Bool) := ds.map G.tail ++ s.inside q

def faces (s : G.Sides ds) (q : Bool) :=
  (List.finRange (f+1)).filter (fun a => s.faceColor a == q)

def on (s : G.Sides ds) (q : Bool) (d : Dart e) := s.faceColor (G.face d) = q

def edgeIds (s : G.Sides ds) (q : Bool) :=
  (List.finRange e).filter (fun i =>
    s.faceColor (G.face (i,true)) == q || s.faceColor (G.face (i,false)) == q)

variable (s : G.Sides ds) {q : Bool} {u v : Fin (n+1)} {d : Dart e}

@[simp] theorem mem_inside : v ∈ s.inside q ↔ G.off ds v ∧ s.side v = q := by
  simp [inside,off]

@[simp] theorem mem_vertices : v ∈ s.vertices q ↔ s.region q v := by
  simp only [vertices,List.mem_append,mem_inside,region,off]
  grind

@[simp] theorem mem_faces {a : Fin (f+1)} : a ∈ s.faces q ↔ s.faceColor a = q := by
  simp [faces]

theorem mem_id : d.1 ∈ s.edgeIds q ↔ s.on q d ∨ s.on q (rev d) := by
  obtain ⟨i,b⟩ := d
  cases b <;> simp [edgeIds,on,rev,or_comm]

theorem separating (hu : u ∈ s.inside true) (hv : v ∈ s.inside false) :
    ¬Inside G.H (G.off ds) u v := by
  intro path
  have h := s.path path
  rw [(s.mem_inside.mp hu).2,(s.mem_inside.mp hv).2] at h
  contradiction

theorem inside_size (occupied : s.occupied q) :
    1 ≤ (s.inside q).length ∧ (ds.length = 5 → 2 ≤ (s.inside q).length) := by
  obtain ⟨x,hx,dx,extra⟩ := occupied
  have mem := s.mem_inside.mpr ⟨hx,dx⟩
  refine ⟨List.length_pos_of_mem mem,?_⟩
  intro len
  obtain ⟨y,hy,dy,ne⟩ := extra len
  have sub : [y,x] ⊆ s.inside q := by
    simp [List.cons_subset,hy,dy,hx,dx]
  exact (show [y,x].Nodup by simp [ne]).length_le_of_subset sub

theorem vertex_nodup (c : G.Cycle ds) (q : Bool) : (s.vertices q).Nodup := by
  rw [vertices,List.nodup_append]
  refine ⟨c.simple,List.filter_sublist.nodup (List.nodup_finRange _),?_⟩
  rintro a ha b hb rfl
  exact (s.mem_inside.mp hb).1 ha

theorem edge_nodup (q : Bool) : (s.edgeIds q).Nodup :=
  List.filter_sublist.nodup (List.nodup_finRange _)

theorem face_nodup (q : Bool) : (s.faces q).Nodup :=
  List.filter_sublist.nodup (List.nodup_finRange _)

theorem inside_count (c : G.Cycle ds) :
    (s.inside true).length + (s.inside false).length + ds.length = n+1 := by
  let l := s.vertices true ++ s.inside false
  have unique : l.Nodup := by
    rw [List.nodup_append]
    refine ⟨s.vertex_nodup c _,List.filter_sublist.nodup (List.nodup_finRange _),?_⟩
    rintro a ha b hb rfl
    have t := s.mem_vertices.mp ha
    have p := s.mem_inside.mp hb
    exact (Bool.false_ne_true (p.2.symm.trans (t.resolve_left p.1)))
  have perm : l.Perm (List.finRange (n+1)) := by
    apply (List.perm_ext_iff_of_nodup unique (List.nodup_finRange _)).mpr
    intro a
    simp only [l,List.mem_append,mem_vertices,mem_inside,List.mem_finRange,iff_true,off,region]
    grind
  have card := perm.length_eq
  simp only [l,vertices,List.length_append,List.length_map,List.length_finRange] at card
  omega

theorem vertex_count (c : G.Cycle ds) :
    (s.vertices true).length + (s.vertices false).length = n+1 + ds.length := by
  have := s.inside_count c
  simp only [vertices,List.length_append,List.length_map]
  omega

theorem shorter (c : G.Cycle ds) (occupied : ∀ q, s.occupied q) (q : Bool) :
    ds.length + 1 ≤ (s.vertices q).length ∧ (s.vertices q).length < n+1 ∧
    (ds.length = 5 → (s.vertices q).length + 1 < n+1) := by
  have m := s.inside_count c
  have a := s.inside_size (occupied true)
  have b := s.inside_size (occupied false)
  simp only [vertices,List.length_append,List.length_map]
  cases q <;> grind

theorem shared_vertices :
    u ∈ s.vertices true ∧ u ∈ s.vertices false ↔ u ∈ ds.map G.tail := by
  simp only [mem_vertices,region]
  grind

theorem edge_union :
    s.restrict true u v ∨ s.restrict false u v ↔ G.H u v := by
  constructor
  · rintro (h|h) <;> exact h.1
  intro edge
  have same := s.edge u v
  unfold restrict region off at *
  grind

theorem shared_edges (cy : G.Cycle ds) (free : G.Chordless ds) :
    s.restrict true (G.tail d) (G.head d) ∧ s.restrict false (G.tail d) (G.head d) ↔
      d ∈ ds ∨ rev d ∈ ds := by
  constructor
  · rintro ⟨a,b⟩
    exact free d (s.shared_vertices.mp ⟨s.mem_vertices.mpr a.2.1,s.mem_vertices.mpr b.2.1⟩)
      (s.shared_vertices.mp ⟨s.mem_vertices.mpr a.2.2,s.mem_vertices.mpr b.2.2⟩)
  · intro m
    have b : G.tail d ∈ ds.map G.tail ∧ G.head d ∈ ds.map G.tail := by
      rcases m with h|h
      · exact ⟨List.mem_map_of_mem h,cy.head_on h⟩
      exact ⟨by simpa only [head,rev_rev] using cy.head_on h,List.mem_map_of_mem h⟩
    exact ⟨⟨⟨d,rfl,rfl⟩,.inl b.1,.inl b.2⟩,⟨⟨d,rfl,rfl⟩,.inl b.1,.inl b.2⟩⟩

theorem tail_side (h : s.on q d) : s.region q (G.tail d) := by
  by_cases m : G.tail d ∈ ds.map G.tail
  · exact .inl m
  exact .inr ((s.at_tail d m).trans h)

theorem head_side (h : s.on q d) : s.region q (G.head d) := by
  rw [show G.head d = G.tail (G.step d) from (G.follows _).symm]
  exact s.tail_side (show s.on q (G.step d) by rwa [on,G.stays])

theorem edge_iff (free : G.Chordless ds) :
    d.1 ∈ s.edgeIds q ↔ s.restrict q (G.tail d) (G.head d) := by
  rw [s.mem_id]
  constructor
  · rintro (a|b)
    · exact ⟨⟨d,rfl,rfl⟩,s.tail_side a,s.head_side a⟩
    exact ⟨⟨d,rfl,rfl⟩,by simpa only [head,rev_rev] using s.head_side b,s.tail_side b⟩
  · rintro ⟨_,hq,hr⟩
    by_cases a : G.off ds (G.tail d)
    · exact .inl ((s.at_tail d a).symm.trans (hq.resolve_left a))
    by_cases b : G.off ds (G.head d)
    · exact .inr ((s.at_tail (rev d) b).symm.trans (hr.resolve_left b))
    rcases free d (Classical.byContradiction a) (Classical.byContradiction b) with m|m
    · cases q
      · exact .inr (s.against _ m)
      · exact .inl (s.along _ m)
    · cases q
      · exact .inl (by simpa only [on,rev_rev] using s.against _ m)
      · exact .inr (s.along _ m)

private theorem ids {a b : Dart e} (eq : a.1 = b.1) : a = b ∨ a = rev b := by
  obtain ⟨i,k⟩ := a
  obtain ⟨j,l⟩ := b
  change i = j at eq
  subst j
  cases k <;> cases l <;> first | exact .inl rfl | exact .inr rfl

theorem cycle_nodup (c : G.Cycle ds) : (ds.map Prod.fst).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (List.pairwise_map.mp c.simple)
  intro a b ha hb ne eq
  rcases ids eq with rfl|rfl
  · exact ne rfl
  exact c.no_reverse hb ha

theorem face_count :
    (s.faces true).length + (s.faces false).length = f+1 := by
  have p := (List.filter_append_perm s.faceColor (List.finRange (f+1))).length_eq
  rw [List.length_append,List.length_finRange] at p
  simpa [faces] using p

private theorem count_both {α : Type} (f g : α → Bool) (l : List α) :
    (l.filter (fun x => f x || g x)).length +
    (l.filter (fun x => !f x || !g x)).length =
    l.length + (l.filter (fun x => f x != g x)).length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases a : f x <;> cases b : g x <;>
      simp only [List.filter_cons,a,b] <;> simp <;> omega

theorem edge_count (cy : G.Cycle ds) (ex : s.Exact) :
    (s.edgeIds true).length + (s.edgeIds false).length = e + ds.length := by
  let l := fun i : Fin e => s.faceColor (G.face (i,true))
  let r := fun i : Fin e => s.faceColor (G.face (i,false))
  have perm : ((List.finRange e).filter fun i => l i != r i).Perm (ds.map Prod.fst) := by
    apply (List.perm_ext_iff_of_nodup
      (List.filter_sublist.nodup (List.nodup_finRange _)) (cycle_nodup cy)).mpr
    intro i
    simp only [List.mem_filter,List.mem_finRange,true_and,bne_iff_ne,List.mem_map]
    change (s.faceColor (G.face (i,true)) ≠ s.faceColor (G.face (rev (i,true)))) ↔ _
    rw [ex]
    constructor
    · rintro (m|m)
      · exact ⟨_,m,rfl⟩
      · exact ⟨_,m,rfl⟩
    · rintro ⟨⟨j,b⟩,m,h⟩
      change j = i at h
      subst j
      cases b
      · exact .inr m
      · exact .inl m
  have result := count_both l r (List.finRange e)
  rw [List.length_finRange,perm.length_eq,List.length_map] at result
  simpa [edgeIds,l,r] using result

end Sides
end DFlat.Plane.Rotation
