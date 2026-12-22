import DFlat.Cycles.Merge
import DFlat.Plane.Mask

namespace DFlat.Plane.Rotation
open Outside
variable {n e f : Nat} {G : Rotation n e f} {ds l : List (Dart e)}
  {x y : Fin (n+1)} {a b c d : Dart e}

def Chordless (G : Rotation n e f) (ds : List (Dart e)) :=
  ∀ a, G.tail a ∈ ds.map G.tail → G.head a ∈ ds.map G.tail → a ∈ ds ∨ rev a ∈ ds

theorem Walk.split {p t : List (Dart e)} (h : G.Walk x (p ++ a :: (l ++ c::t)) y) :
    G.Walk (G.head a) (l ++ [c]) (G.head c) := by
  obtain ⟨_,_,after⟩ := walk_concat.mp h
  rw [Walk] at after
  obtain ⟨u,left,right⟩ := walk_concat.mp after.2
  exact walk_concat.mpr ⟨u,left,by simpa [Walk] using right.1⟩

private theorem member_end (p : G.Walk x l y) (u) (hx : u ≠ x) (hy : u ≠ y) :
    u ∈ l.map G.head ↔ u ∈ l.map G.tail := by
  have eq : x :: l.map G.head = l.map G.tail ++ [y] := by
    clear hx hy
    induction l generalizing x with
    | nil => exact congrArg (fun z => [z]) p
    | cons d ds ih =>
      rw [Walk] at p
      rw [List.map_cons,List.map_cons,List.cons_append,p.1]
      exact congrArg (List.cons _) (ih p.2)
  have h : u ∈ x :: l.map G.head ↔ u ∈ l.map G.tail ++ [y] := by rw [eq]
  simpa [hx,hy] using h

namespace Cycle
def segment (G : Rotation n e f) (l : List (Dart e)) (v : Fin (n+1)) :=
  decide (v ∈ l.map G.tail)

theorem segment_tail (cy : G.Cycle ds) (sub : l ⊆ ds) (ha : a ∈ ds) :
    segment G l (G.tail a) = mark l a := by
  apply decide_eq_decide.mpr
  constructor
  · intro m
    obtain ⟨d,hd,eq⟩ := List.mem_map.mp m
    exact (inj_map cy.simple (sub hd) ha eq) ▸ hd
  · exact List.mem_map_of_mem

theorem segment_head (cy : G.Cycle ds) (sub : l ⊆ ds) (ha : a ∈ ds)
    (w : G.Walk x l y) (hx : G.head a ≠ x) (hy : G.head a ≠ y) :
    segment G l (G.head a) = mark l a := by
  apply decide_eq_decide.mpr
  rw [← member_end w _ hx hy]
  constructor
  · intro m
    obtain ⟨d,hd,eq⟩ := List.mem_map.mp m
    have nd := cy.head_perm.nodup_iff.mpr cy.simple
    exact (inj_map nd (sub hd) ha eq) ▸ hd
  · exact List.mem_map_of_mem

end Cycle

namespace Sides
variable {q : Bool} {s : G.Sides ds}

private theorem lift_region {A : Fin (n+1) → Prop} (p : Inside (s.restrict q) A x y)
    (hx : s.region q x) :
    Inside G.H (fun u => A u ∧ s.region q u) x y := by
  suffices (s.region q x → s.region q y ∧ Inside G.H (fun u => A u ∧ s.region q u) x y) ∧
      (s.region q y → s.region q x ∧ Inside G.H (fun u => A u ∧ s.region q u) y x) from
    (this.1 hx).2
  clear hx
  induction p with
  | stay h => exact ⟨fun j => ⟨j,.stay ⟨h,j⟩⟩,fun j => ⟨j,.stay ⟨h,j⟩⟩⟩
  | edge h a b =>
    have t := Inside.edge (H := G.H) (A := fun u => A u ∧ s.region q u)
      h.1 ⟨a,h.2.1⟩ ⟨b,h.2.2⟩
    exact ⟨fun _ => ⟨h.2.2,t⟩,fun _ => ⟨h.2.1,t.rev⟩⟩
  | rev _ ih => exact ih.symm
  | trans _ _ ih jh =>
    constructor
    · intro h
      obtain ⟨i,p⟩ := ih.1 h
      obtain ⟨j,q⟩ := jh.1 i
      exact ⟨j,p.trans q⟩
    · intro h
      obtain ⟨i,p⟩ := jh.2 h
      obtain ⟨j,q⟩ := ih.2 i
      exact ⟨j,p.trans q⟩

private theorem lifted_paint {A : Fin (n+1) → Prop} {g : Dart e → Bool}
    (edge : ∀ a, A (G.tail a) → A (G.head a) → s.region q (G.tail a) →
      s.region q (G.head a) → g a = g (rev a))
    (around : ∀ a, A (G.tail a) → g a = g (G.step (rev a)))
    (p : Inside (s.restrict q) A x y) :
    ∀ a b, G.tail a = x → G.tail b = y → g a = g b := by
  have eq (u) (m : A u) (a b) (ha : G.tail a = u) (hb : G.tail b = u) : g a = g b :=
    G.side_at_vertex (fun d hd => around d (hd.symm ▸ m)) ha hb
  induction p with
  | stay h => exact eq _ h
  | edge h m k =>
    obtain ⟨⟨d,rfl,rfl⟩,left,right⟩ := h
    intro a b ha hb
    exact (eq _ m a d ha rfl).trans ((edge d m k left right).trans (eq _ k (rev d) b rfl hb))
  | rev _ ih => exact fun a b ha hb => (ih b a hb ha).symm
  | @trans x y z _ _ ih jh =>
    obtain ⟨a,ha⟩ : ∃ a, G.tail a = y := by
      obtain ⟨a,_⟩ := G.hasFace 0
      have ex {u v} (path : Inside G.H (fun _ => True) u v) :
          (∃ a, G.tail a = u) ↔ ∃ a, G.tail a = v := by
        induction path with
        | stay => rfl
        | edge h =>
          obtain ⟨d,h,k⟩ := h
          exact ⟨fun _ => ⟨rev d,k⟩,fun _ => ⟨d,h⟩⟩
        | rev _ ih => exact ih.symm
        | trans _ _ ih jh => exact ih.trans jh
      exact (ex (G.connected _ _ trivial trivial)).mp ⟨a,rfl⟩
    exact fun b c hb hc => (ih b a hb ha).trans (jh a c ha hc)

/-- A dart with both incident faces on the other side has at least
one endpoint strictly there. The chordless hypothesis is essential for
using the vertex-induced side graph at this step. -/
private theorem other (ex : s.Exact) (free : G.Chordless ds)
    (u : Dart e) (a : s.faceColor (G.face u) ≠ q) (b : s.faceColor (G.face (rev u)) ≠ q) :
    ¬ s.region q (G.tail u) ∨ ¬ s.region q (G.head u) := by
  by_cases ha : G.tail u ∈ ds.map G.tail
  · have hb : G.off ds (G.head u) := by
      intro hb
      have e := (ex u).mpr (free u ha hb)
      exact e ((show ∀ x y z : Bool, x ≠ z → y ≠ z → x = y by decide) _ _ _ a b)
    exact .inr fun h => b ((s.at_tail (rev u) hb).symm.trans (h.resolve_left hb))
  · exact .inl fun h => a ((s.at_tail u ha).symm.trans (h.resolve_left ha))

private theorem cut_cross (cy : G.Cycle ds) (sub : l ⊆ ds)
    (w : G.Walk x l y) (u : Dart e) (hx : G.tail u ≠ x) (hy : G.tail u ≠ y) :
    across (mark l) u.1 =
      (Cycle.segment G l (G.tail u) && decide (u ∈ ds ∨ rev u ∈ ds)) := by
  rw [across_rev _ u]
  by_cases hu : u ∈ ds
  · have no := cy.no_reverse hu
    have no' : rev u ∉ l := fun m => no (sub m)
    rw [cy.segment_tail sub hu]
    simp [mark,hu,no']
  by_cases hr : rev u ∈ ds
  · have e := cy.segment_head sub hr w (by simpa [head]) (by simpa [head])
    simp only [head,rev_rev] at e
    have no : u ∉ l := fun h => hu (sub h)
    simp [e,hr,mark,no]
  · have no : u ∉ l := fun h => hu (sub h)
    have no' : rev u ∉ l := fun h => hr (sub h)
    simp [mark,hu,hr,no,no']

private theorem arc_separates (cy : G.Cycle ds) (ex : s.Exact)
    (sphere : G.Spherical) (free : G.Chordless ds)
    {A B : Fin (n+1) → Prop} (dis : ∀ v, A v → B v → False)
    (sub : l ⊆ ds) (nd : l.Nodup) (w : G.Walk x l y)
    (px : x ∈ ds.map G.tail) (ax : A x) (ay : A y)
    (path : Inside (s.restrict q) A x y)
    (pb : b ∈ l) (pd : d ∈ ds) (no : d ∉ l)
    (bb : B (G.head b)) (bd : B (G.head d))
    (link : Inside (s.restrict q) B (G.head b) (G.head d)) : False := by
  classical
  obtain ⟨z,hz,supp⟩ := G.edge_set (lift_region path (.inl px))
  have even (i) : G.boundary (fun j => z j ^^ across (mark l) j) i = false := by
    rw [G.boundary_add,hz,walk_boundary w nd,Bool.xor_self]
  obtain ⟨L,cut⟩ := G.even_is_cut sphere _ even
  have coeff (u : Dart e) : (L (G.face u) ^^ L (G.face (rev u))) =
      (z u.1 ^^ across (mark l) u.1) := by
    have h := congrFun cut u.1
    unfold Rotation.cut at h
    rwa [across_rev _ u] at h
  have opp (u : Dart e) (ha : s.faceColor (G.face u) ≠ q)
      (hb : s.faceColor (G.face (rev u)) ≠ q) : L (G.face u) = L (G.face (rev u)) := by
    have out := other ex free u ha hb
    have z0 : z u.1 = false := by
      rcases out with h|h
      · exact supp u (fun m => h m.2)
      · exact supp (rev u) (fun m => h m.2)
    have n : ¬ (u ∈ ds ∨ rev u ∈ ds) := by rw [← ex u]; exact fun k => k ((show ∀ x y z : Bool, x ≠ z → y ≠ z → x = y by decide) _ _ _ ha hb)
    have n1 : u ∉ l := fun h => n (.inl (sub h))
    have n2 : rev u ∉ l := fun h => n (.inr (sub h))
    have e := coeff u
    rw [across_rev _ u] at e
    simpa [mark,n1,n2,z0] using e
  let paint := fun u => L (G.face u) ^^
      (Cycle.segment G l (G.tail u) && (s.faceColor (G.face u) != q))
  have base (u : Dart e) (h : B (G.tail u)) :
      (L (G.face u) ^^ L (G.face (rev u))) =
      (Cycle.segment G l (G.tail u) && decide (s.faceColor (G.face u) ≠ s.faceColor (G.face (rev u)))) := by
    rw [coeff,supp u (fun m => dis _ m.1 h),Bool.false_xor,
      cut_cross cy sub w u (fun e => dis _ ax (e ▸ h)) (fun e => dis _ ay (e ▸ h))]
    simp only [ex u]
  have algebra : ∀ a b c d e q : Bool,
      (a ^^ b) = (c && decide (d ≠ e)) →
      (a ^^ (c && (d != q))) = (b ^^ (c && (e != q))) := by decide
  have around (u) (h : B (G.tail u)) : paint u = paint (G.step (rev u)) := by
    simp only [paint,G.stays,G.follows,rev_rev]
    exact algebra _ _ _ _ _ _ (base u h)
  have edge (u) (h : B (G.tail u)) (k : B (G.head u))
      (r1 : s.region q (G.tail u)) (r2 : s.region q (G.head u)) : paint u = paint (rev u) := by
    have first := algebra _ _ _ _ _ q (base u h)
    have second := algebra _ _ _ _ _ q (base (rev u) k)
    rw [rev_rev] at second
    by_cases e : s.faceColor (G.face (rev u)) = q
    · simpa [paint,e] using first
    · have a : s.faceColor (G.face u) = q := Classical.byContradiction fun ne =>
        (other ex free u ne e).elim (fun n => n r1) (fun n => n r2)
      simpa [paint,a] using second.symm
  have same := lifted_paint edge around link (rev b) (rev d) rfl rfl
  have val (u) (m : u ∈ ds) (h : B (G.head u)) :
      paint (rev u) = (L (if q then G.face (rev u) else G.face u) ^^ mark l u) := by
    have eu := cy.segment_head sub m w (fun e => dis _ ax (e ▸ h)) (fun e => dis _ ay (e ▸ h))
    have eq := base (rev u) h
    rw [rev_rev] at eq
    change (L (G.face (rev u)) ^^ (Cycle.segment G l (G.head u) && (s.faceColor (G.face (rev u)) != q))) = _
    change _ = (Cycle.segment G l (G.head u) && _) at eq
    rw [eu,s.against _ m,s.along _ m] at eq
    rw [eu,s.against _ m]
    have alg : ∀ x y z q : Bool, (x ^^ y) = (z && decide (false ≠ true)) →
        (x ^^ (z && (false != q))) = ((if q then x else y) ^^ z) := by decide
    cases q <;> exact alg _ _ _ _ eq
  have far (u) (hu : u ∈ ds) : s.faceColor (if q then G.face (rev u) else G.face u) ≠ q := by
    cases q <;> simp [s.against _ hu,s.along _ hu]
  rw [val _ (sub pb) bb,val _ pd bd, Sides.constant ex cy q L opp (far _ (sub pb)) (far _ pd)] at same
  simp [mark,pb,no] at same

private theorem splitAtDart {p : List (Dart e)}
    (sub : (a::p).Sublist ds) : ∃ pre post, ds = pre ++ a::post ∧ p.Sublist post := by
  induction ds with
  | nil => simp at sub
  | cons d ds ih =>
    rcases List.sublist_cons_iff.mp sub with old|⟨l,e,h⟩
    · obtain ⟨u,v,rfl,m⟩ := ih old
      exact ⟨d::u,v,rfl,m⟩
    · obtain ⟨rfl,rfl⟩ := List.cons.inj e
      exact ⟨[],ds,rfl,h⟩

theorem disk (cy : G.Cycle ds) (ex : s.Exact) (sphere : G.Spherical)
    (free : G.Chordless ds) (q : Bool) :
    DiskOrder (s.restrict q) (ds.map G.arc) := by
  intro A B ca cb dis a b c d h ha hb hc hd
  obtain ⟨l,hs,eq⟩ := List.sublist_map_iff.mp h
  obtain _|⟨i,_|⟨j,_|⟨k,_|⟨m,_|⟨_,_⟩⟩⟩⟩⟩ := l <;> simp only [List.map_cons,List.map_nil,
    List.cons.injEq, List.cons_ne_nil,reduceCtorEq,and_false] at eq
  obtain ⟨rfl,rfl,rfl,rfl,_⟩ := eq
  have hp := cy.head_on (hs.subset (by simp : i ∈ [i,j,k,m]))
  have hm := hs.subset (by simp : m ∈ [i,j,k,m])
  obtain ⟨p,l1,rfl,s1⟩ := splitAtDart hs
  obtain ⟨u,l2,rfl,s2⟩ := splitAtDart s1
  obtain ⟨v,t,rfl,sub⟩ := splitAtDart s2
  let mid := u ++ j::v
  let arc := mid ++ [k]
  have eq : u ++ j::(v ++ k::t) = arc ++ t := by simp [arc,mid]
  have nd : (p ++ i::(u ++ j::(v ++ k::t))).Nodup := by
    exact (List.pairwise_map.mp cy.simple).imp (fun {a b} h e => h (congrArg _ e))
  rw [eq,List.nodup_append,List.nodup_cons,List.nodup_append] at nd
  have no : m ∉ arc := fun h => nd.2.1.2.2.2 m h m (List.singleton_sublist.mp sub) rfl
  have inc : arc ⊆ p ++ i::(u ++ j::(v ++ k::t)) := by
    rw [eq]
    exact fun a h => List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ h))
  obtain ⟨x,w⟩ := cy.closed
  have trail : G.Walk (G.head i) arc (G.head k) := by
    apply Walk.split (p:=p) (t:=t) (x:=x) (y:=x)
    simpa [mid] using w
  exact arc_separates cy ex sphere free dis inc nd.2.1.2.1 trail hp ha hc
    (ca _ _ ha hc) (by simp [arc,mid] : j ∈ arc) hm no hb hd (cb _ _ hb hd)

theorem edges (cy : G.Cycle ds) (s : G.Sides ds) (q : Bool) :
    Edges (s.restrict q) (ds.map G.arc) := by
  intro x h
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  exact ⟨⟨a,rfl,rfl⟩,.inl (List.mem_map_of_mem ha),.inl (cy.head_on ha)⟩

end Sides
end DFlat.Plane.Rotation
