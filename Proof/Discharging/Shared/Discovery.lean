import DFlat.Find.Pack
import DFlat.Find.Candidates
import Reduction

namespace DFlat.Structure.Discovery
open Plane Plane.Rotation Find Trace

variable {n e f : Nat} {G : Rotation n e f}
  {g : Patch} {u v : MapV n} {i : Fin 8202} (r : G.Rows)

theorem clean_entry (i : Fin 8202) : Find.clean (catalogue i) := by
  unfold catalogue
  split
  · exact fun _ m _ h => ((bounds _).simple _ m).2 _ h |>.2
  · split
    · intro x _ y h
      simp [adjacent,Small.triangle] at h
      simp [Small.triangle]; omega
    · intro x _ y h
      simp [adjacent,Small.square] at h
      simp [Small.square]; omega

def checkInduced (g : Patch) (v : MapV n) :=
  (vertices g).all fun i => (vertices g).all fun j =>
    !(neighborsAt r (v i)).contains (v j) || (neighbors g i).contains j

theorem induced_iff : checkInduced r g v = true ↔ Reflects g G v := by
  simp only [checkInduced,List.all_eq_true,mem_vertices,Bool.or_eq_true,Bool.not_eq_true',
    Bool.eq_false_iff,ne_eq,List.contains_iff_mem,at_iff,mem_neighbors,Reflects]
  grind

noncomputable def used : Object n e → List (Fin (n+1))
  | .inl ds => ds.map G.tail
  | .inr (i,v) => (vertices (catalogue i)).map v

theorem used_iff (o : Object n e) (x) : x ∈ used (G:=G) o ↔ support G o x := by
  rcases o with ds|⟨i,v⟩
  · rfl
  · simp only [used,support,interior,List.mem_map,mem_vertices,Internal,and_assoc]

noncomputable def maps (i : Fin 8202) :=
  (candidates r (catalogue i) (start i) (rest i)).filter (checkInduced r (catalogue i))

noncomputable def patches : List (Object n e) :=
  (List.finRange 8202).flatMap fun i => (maps r i).map fun v => .inr (i,v)

def cycles : List (Object n e) := r.search.map .inl

theorem cycle_count : (cycles r).length ≤ 271296 * (n+1) := by
  rw [cycles,List.length_map]; exact r.output_bound

theorem patch_count : (patches r).length ≤ (12^36 * 8202)*(n+1) := by
  have bound (i) (_ : i ∈ List.finRange 8202) :
      ((maps r i).map fun v => (Sum.inr (i,v) : Object n e)).length ≤ 12^36 * (n+1) := by
    rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _)
      (Find.linear r (clean_entry i) (catalogue_belt i) (catalogue_properties i).size)
  simpa only [patches,List.length_finRange,Nat.mul_right_comm (12^36) 8202] using
    Charge.flatBound _ _ bound

variable (t : G.Triangulated)
include t

theorem cycle_ok (a) (ha : a ∈ cycles r) :
    t.graph.bounded (support G) (chordless G) a ∧ (∃ x, support G a x) ∧
      (used (G:=G) a).length ≤ 19 ∧ ∀ x, support G a x → t.graph.degree x ≤ 12 := by
  obtain ⟨ds,m,rfl⟩ := List.mem_map.mp ha
  obtain ⟨obs,free,cap⟩ := (r.search_iff t).mp m
  refine ⟨⟨⟨obs,free⟩,cap⟩,?_,?_,cap⟩
  · have le := obs.1.length
    cases ds with
    | nil => simp at le
    | cons z ds => exact ⟨G.tail z,List.mem_cons_self⟩
  · rw [used,List.length_map]
    exact Nat.le_trans obs.2.1 (by decide)

theorem cycle_complete (a) (h : t.graph.bounded (support G) (chordless G) a) :
    ∃ b ∈ cycles r, ∀ x, support G b x → support G a x := by
  rcases a with ds|a
  · exact ⟨.inl ds,List.mem_map.mpr ⟨ds,(r.search_iff t).mpr
      ⟨h.1.1,h.1.2,h.2⟩,rfl⟩,fun _ => id⟩
  · exact False.elim h.1

theorem patch_ok (a) (ha : a ∈ patches r) :
    t.graph.bounded (support G) (induced G) a ∧ (∃ x, support G a x) ∧
      (used (G:=G) a).length ≤ 19 ∧ ∀ x, support G a x → t.graph.degree x ≤ 12 := by
  obtain ⟨i,_,p⟩ := List.mem_flatMap.mp ha
  obtain ⟨v,m,rfl⟩ := List.mem_map.mp p
  obtain ⟨m,ref⟩ := List.mem_filter.mp m
  obtain ⟨map,stars,nb,turn,lo⟩ :=
    (check_iff r t (clean_entry i)).mp (List.mem_filter.mp m).2
  have shape := (catalogue_belt i).linked _ (List.mem_append_right _ List.mem_cons_self)
  refine ⟨⟨⟨⟨map,stars,nb,turn⟩,(induced_iff r).mp ref⟩,lo⟩,
    ⟨_,(start i).1,shape.1.1,shape.1.2,rfl⟩,?_,lo⟩
  rw [used,List.length_map,vertices,List.length_range']
  exact (catalogue_properties i).size.1

theorem patch_complete (a) (h : t.graph.bounded (support G) (induced G) a) :
    ∃ b ∈ patches r, ∀ x, support G b x → support G a x := by
  rcases a with ds|⟨i,v⟩
  · exact False.elim h.1
  have p : Appears G i v := h.1.1
  obtain ⟨u,m,eq,agree⟩ := Find.complete r (clean_entry i) (catalogue_belt i)
    (catalogue_properties i).diameter
    (t:=t) (v:=v) ⟨p.map,p.stars,p.neighbor,p.turns,h.2⟩
  have ref : Reflects (catalogue i) G u := by
    intro x y hx hy ed
    rw [agree _ hx.2,agree _ hy.2] at ed
    exact h.1.2 x y hx hy ed
  refine ⟨.inr (i,u),List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr
    ⟨u,List.mem_filter.mpr ⟨m,(induced_iff r).mpr ref⟩,rfl⟩⟩,?_⟩
  exact fun x hx => (congrFun eq x).mp hx


def Output (G : Rotation n e f) (t : G.Triangulated) (P : Object n e → Prop) (l : List (Object n e)) :=
  l.Nodup ∧ (∀ a ∈ l, t.graph.bounded (support G) P a) ∧
  l.Pairwise (fun a b => t.graph.apart (support G a) (support G b)) ∧
  n+1 ≤ 2 * Charge.Graph.packingFactor * 247 * l.length

noncomputable def choose (r : G.Rows) (h : G.Triangulated) :=
  let a := Find.pick h.graph (used (G:=G)) (cycles r)
  let b := Find.pick h.graph (used (G:=G)) (patches r)
  if a.length < b.length then b else a

private theorem ok_pick (P : Object n e → Prop) (l : List (Object n e))
    (ok : ∀ a ∈ l, t.graph.bounded (support G) P a ∧ (∃ x, support G a x) ∧
      (used (G:=G) a).length ≤ 19 ∧ ∀ x, support G a x → t.graph.degree x ≤ 12)
    (size : n+1 ≤ 2 * Charge.Graph.packingFactor * 247 *
      (Find.pick t.graph (used (G:=G)) l).length) :
    Output G t P (Find.pick t.graph (used (G:=G)) l) := by
  have sub := Find.subset t.graph (used (G:=G)) l (fun _ => false)
  have pair : (Find.pick t.graph (used (G:=G)) l).Pairwise
      (fun a b => t.graph.apart (support G a) (support G b)) :=
    (Find.apart t.graph (used (G:=G)) l (fun _ => false)).imp fun {a b} h x y hx hy =>
      h x y ((used_iff a x).mpr hx) ((used_iff b y).mpr hy)
  refine ⟨?_,fun a m => (ok a (sub m)).1,pair,size⟩
  apply List.Pairwise.imp_of_mem _ pair
  intro a b m _ h eq
  subst b
  obtain ⟨x,hx⟩ := (ok a (sub m)).2.1
  exact (h _ _ hx hx).1 rfl

/-- Applied to the existence dichotomy this yields one fixed selection
procedure. Its linear candidate count is separate from compilation to RAM. -/
theorem selection (many :
    Charge.Graph.linearFamily (support G) t.graph (t.graph.bounded (support G) (chordless G)) ∨
    Charge.Graph.linearFamily (support G) t.graph (t.graph.bounded (support G) (induced G))) :
    Output G t (chordless G) (choose r t) ∨ Output G t (induced G) (choose r t) := by
  let as := Find.pick t.graph (used (G:=G)) (cycles r)
  let bs := Find.pick t.graph (used (G:=G)) (patches r)
  let K := 2 * Charge.Graph.packingFactor * 247
  have le : n+1 ≤ K * as.length ∨ n+1 ≤ K * bs.length := by
    rcases many with h|h
    · exact .inl (Find.many t.graph (used (G:=G)) used_iff
        (cycle_ok r t) (cycle_complete r t) h).2.2.2
    · exact .inr (Find.many t.graph (used (G:=G)) used_iff
        (patch_ok r t) (patch_complete r t) h).2.2.2
  change Output G t _ (if as.length < bs.length then bs else as) ∨
    Output G t _ (if as.length < bs.length then bs else as)
  split
  next m =>
    exact .inr (ok_pick t _ _ (patch_ok r t) (le.elim
      (fun h => Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.le_of_lt m))) id))
  next m =>
    exact .inl (ok_pick t _ _ (cycle_ok r t) (le.elim id
      (fun h => Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.le_of_not_lt m)))))

#print axioms selection
#print axioms patch_count
#print axioms cycle_count
end DFlat.Structure.Discovery
