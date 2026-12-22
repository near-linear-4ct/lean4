import DFlat.Charge.Reduction
import DFlat.Plane.Rotation

/-! Deriving the finite graph assumptions of §6 from a simple triangular
spherical rotation system. We count darts by tail and by face. If the two
triangles along an edge had the same third vertex, both of their dart
orbits together would be closed under reversal. Connectedness would then
force at most two faces, contrary to Euler's formula for n ≥ 4. -/

namespace DFlat.Plane.Rotation
open Outside Charge
variable {n e f : Nat} {G : Rotation n e f}

structure Triangulated (G : Rotation n e f) : Prop where
  sphere : G.Spherical
  order : 4 ≤ n+1
  noLoop : ∀ d, G.tail d ≠ G.head d
  unique : ∀ a b, G.tail a = G.tail b → G.head a = G.head b → a = b
  tri : ∀ d, G.step (G.step (G.step d)) = d

private def darts (e : Nat) : List (Dart e) :=
  ((List.finRange e).map fun i => (i,false)) ++ ((List.finRange e).map fun i => (i,true))

private theorem darts_mem (d : Dart e) : d ∈ darts e := by
  obtain ⟨x,_|_⟩ := d <;> simp [darts]

private theorem darts_simple (e : Nat) : (darts e).Nodup := by
  unfold darts
  rw [List.nodup_append]
  refine ⟨mapped _ (by simp) (List.nodup_finRange _), mapped _ (by simp) (List.nodup_finRange _),?_⟩
  rintro a ha b hb rfl
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  simp at hb

private def fiber {m : Nat} (label : Dart e → Fin m) (u : Fin m) :=
  (darts e).filter fun d => decide (label d = u)

private theorem fiber_mem {m : Nat} {label : Dart e → Fin m} {u : Fin m} {d : Dart e} :
    d ∈ fiber label u ↔ label d = u := by simp [fiber,darts_mem]

private theorem fiber_count {m : Nat} (label : Dart e → Fin m) :
    ((List.finRange m).map fun u => (fiber label u).length).sum = 2*e := by
  have nd : ((List.finRange m).flatMap (fiber label)).Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun _ _ => List.filter_sublist.nodup (darts_simple _),?_⟩
    apply List.Pairwise.imp _ (List.nodup_finRange m)
    intro u v h a ha b hb eq
    subst b
    exact h ((fiber_mem.mp ha).symm.trans (fiber_mem.mp hb))
  have sub : (List.finRange m).flatMap (fiber label) ⊆ darts e :=
    fun d _ => darts_mem d
  have sup : darts e ⊆ (List.finRange m).flatMap (fiber label) := by
    intro d _
    exact List.mem_flatMap.mpr ⟨label d,List.mem_finRange _,fiber_mem.mpr rfl⟩
  have h := Nat.le_antisymm (nd.length_le_of_subset sub) ((darts_simple _).length_le_of_subset sup)
  rw [List.length_flatMap] at h
  exact h.trans (by simp [darts,Nat.two_mul])

namespace Triangulated
variable (h : G.Triangulated)

def graph (h : G.Triangulated) : Graph (n+1) where
  nb x := (fiber G.tail x).map G.head
  simple x := by
    apply List.pairwise_map.mpr
    have nd : (fiber G.tail x).Nodup := List.filter_sublist.nodup (darts_simple _)
    apply List.Pairwise.imp_of_mem _ nd
    intro a b ha hb ne eq
    exact ne (h.unique a b ((fiber_mem.mp ha).trans (fiber_mem.mp hb).symm) eq)
  loopless x := by
    intro hx
    obtain ⟨d,m,e⟩ := List.mem_map.mp hx
    exact h.noLoop d ((fiber_mem.mp m).trans e.symm)
  sym := by
    intro x y e
    obtain ⟨d,m,rfl⟩ := List.mem_map.mp e
    exact List.mem_map.mpr ⟨rev d,fiber_mem.mpr rfl,by
      rw [head,rev_rev]; exact fiber_mem.mp m⟩

@[simp] theorem adjacency (x y : Fin (n+1)) : y ∈ h.graph.nb x ↔ G.H x y := by
  change y ∈ (fiber G.tail x).map G.head ↔ _
  simp only [List.mem_map,fiber_mem,head,H,adj]

theorem handshaking : h.graph.degreeSum (List.finRange (n+1)) = 2 * e := by
  have eq : h.graph.degree = fun x => (fiber G.tail x).length := by
    funext x
    exact List.length_map G.head
  rw [Graph.degreeSum,eq,fiber_count]

include h
private theorem next_ne (d : Dart e) : d ≠ G.step d := by
  intro p
  exact h.noLoop d ((congrArg G.tail p).trans (G.follows d))

private theorem before_ne (d : Dart e) : d ≠ G.step (G.step d) := by
  intro p
  exact h.next_ne d ((congrArg G.step p).trans (h.tri d)).symm

private theorem face_orbit {a b : Dart e} (p : G.face b = G.face a) :
    b = a ∨ b = G.step a ∨ b = G.step (G.step a) := by
  have o := G.faceCycle a b p.symm
  clear p
  induction o with
  | refl => exact .inl rfl
  | next _ ih =>
    rcases ih with rfl|rfl|rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
    · exact .inl (h.tri _)

private theorem face_length (x : Fin (f+1)) : (fiber G.face x).length = 3 := by
  obtain ⟨a,rfl⟩ := G.hasFace x
  let ds := [a,G.step a,G.step (G.step a)]
  have n1 : ds.Nodup := by simp [ds,h.next_ne a,h.before_ne a,h.next_ne (G.step a)]
  have n2 : (fiber G.face (G.face a)).Nodup := List.filter_sublist.nodup (darts_simple _)
  have hs : ds ⊆ fiber G.face (G.face a) := by
    intro b hb
    apply fiber_mem.mpr
    simp [ds] at hb
    rcases hb with rfl|rfl|rfl <;> simp [G.stays]
  have ht : fiber G.face (G.face a) ⊆ ds := by
    intro b hb
    simpa [ds] using h.face_orbit (fiber_mem.mp hb)
  exact Nat.le_antisymm (n2.length_le_of_subset ht) (n1.length_le_of_subset hs)

theorem three_faces : 3*(f+1) = 2*e := by
  have q (l : List (Fin (f+1))) :
      (l.map fun x => (fiber G.face x).length).sum = 3*l.length := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.map_cons,List.sum_cons,h.face_length,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]
  have t := q (List.finRange _)
  rw [List.length_finRange,fiber_count] at t
  exact t.symm

theorem euler : h.graph.degreeSum (List.finRange (n+1)) + 12 = 6*(n+1) := by
  have := h.three_faces
  have s := h.sphere
  unfold Spherical at s
  rw [h.handshaking]
  omega

private theorem back (d : Dart e) : G.head (G.step (G.step d)) = G.tail d := by
  exact (G.follows _).symm.trans (congrArg G.tail (h.tri d))

private theorem match_step (d : Dart e) (eq : G.head (G.step d) = G.head (G.step (rev d))) :
    rev (G.step d) = G.step (G.step (rev d)) := by
  apply h.unique
  · exact eq.trans (G.follows _).symm
  · rw [h.back,head,rev_rev,G.follows]

private theorem other_face (d : Dart e) (eq : G.head (G.step d) = G.head (G.step (rev d)))
    {b : Dart e} (p : G.face b = G.face d) : G.face (rev b) = G.face (rev d) := by
  rcases h.face_orbit p with rfl|rfl|rfl
  · rfl
  · rw [h.match_step d eq,G.stays,G.stays]
  · have e := h.match_step (rev d) (by rw [rev_rev]; exact eq.symm)
    rw [rev_rev] at e
    rw [← e,rev_rev,G.stays]

theorem third_distinct (d : Dart e) : G.head (G.step d) ≠ G.head (G.step (rev d)) := by
  intro eq
  let mark := fun b => decide (G.face b = G.face d ∨ G.face b = G.face (rev d))
  have across : ∀ b, mark b = true → mark (rev b) = true := by
    intro b hb
    apply decide_eq_true
    rcases of_decide_eq_true hb with l|r
    · exact .inr (h.other_face d eq l)
    · left
      have g := h.other_face (rev d) (by rw [rev_rev]; exact eq.symm) r
      simpa only [rev_rev] using g
  have edge : ∀ b, True → mark b = mark (rev b) := by
    intro b _
    apply Bool.eq_iff_iff.mpr
    exact ⟨across b,fun q => by simpa only [rev_rev] using across _ q⟩
  have around : ∀ b, True → mark b = mark (G.step (rev b)) := by
    intro b _
    rw [edge b trivial]
    simp only [mark,G.stays]
  have cover : List.finRange (f+1) ⊆ [G.face d,G.face (rev d)] := by
    intro i _
    obtain ⟨a,rfl⟩ := G.hasFace i
    have eq := G.propagate (g := mark) (A := fun _ => True) edge around
      (G.connected (G.tail a) (G.tail d) trivial trivial) a d rfl rfl
    have m : mark a = true := eq.trans (decide_eq_true (.inl rfl))
    simpa using of_decide_eq_true m
  have bound := (List.nodup_finRange _).length_le_of_subset cover
  rw [List.length_finRange,show [G.face d,G.face (rev d)].length = 2 from rfl] at bound
  have := h.three_faces
  have := h.order
  have s := h.sphere
  unfold Spherical at s
  omega

private theorem common (d : Dart e) : G.head (G.step d) ∈ h.graph.nb (G.tail d) ∧
    G.head (G.step d) ∈ h.graph.nb (G.head d) := by
  rw [h.adjacency,h.adjacency]
  constructor
  · exact ⟨rev (G.step (G.step d)),h.back _,by rw [rev_rev,G.follows]⟩
  · exact ⟨G.step d,G.follows _,rfl⟩

omit h in
private theorem incident (x : Fin (n+1)) : ∃ d, G.tail d = x := by
  obtain ⟨a,_⟩ := G.hasFace 0
  have p := G.connected (G.tail a) x trivial trivial
  suffices (∃ d, G.tail d = G.tail a) ↔ (∃ d, G.tail d = x) from this.mp ⟨a,rfl⟩
  generalize G.tail a = y at p ⊢
  induction p with
  | stay => exact Iff.rfl
  | edge q _ _ =>
    obtain ⟨d,e,r⟩ := q
    exact ⟨fun _ => ⟨rev d,r⟩, fun _ => ⟨d,e⟩⟩
  | rev _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

theorem localTriangles : h.graph.LocalTriangles := by
  have pair (x y : Fin (n+1)) (e : y ∈ h.graph.nb x) :
      ∃ a b, a ≠ b ∧ a ∈ h.graph.nb x ∧ a ∈ h.graph.nb y ∧
        b ∈ h.graph.nb x ∧ b ∈ h.graph.nb y := by
    obtain ⟨d,rfl,rfl⟩ := (h.adjacency x y).mp e
    obtain ⟨u,v⟩ := h.common d
    obtain ⟨p,q⟩ := h.common (rev d)
    rw [head,rev_rev] at q
    exact ⟨_,_,h.third_distinct d,u,v,q,p⟩
  refine ⟨?_,pair⟩
  intro x
  obtain ⟨d,rfl⟩ := incident (G := G) x
  have m : G.head d ∈ h.graph.nb (G.tail d) := (h.adjacency _ _).mpr ⟨d,rfl,rfl⟩
  obtain ⟨a,b,ne,ax,ay,bx,by'⟩ := pair _ _ m
  have ya : G.head d ≠ a := fun eq => h.graph.loopless _ (eq.symm ▸ ay)
  have yb : G.head d ≠ b := fun eq => h.graph.loopless _ (eq.symm ▸ by')
  have nd : [G.head d,a,b].Nodup := by simp [ya,yb,ne]
  have sub : [G.head d,a,b] ⊆ h.graph.nb (G.tail d) := by
    intro u hu
    simp at hu
    rcases hu with rfl|rfl|rfl
    · exact m
    · exact ax
    · exact bx
  exact nd.length_le_of_subset sub

variable {Obj : Type} {support : Obj → Fin (n+1) → Prop} {C D C' D' : Obj → Prop}
  {φ : Fin (n+1) → Fin (n+1) → Int}
  {rim Tri : Fin (n+1) → Fin (n+1) → Fin (n+1) → Prop}
  {gap : Fin (n+1) → Fin (n+1) → Fin (n+1) → Nat} {X : Fin (n+1) → Prop}

theorem apart_iff {A B : Fin (n+1) → Prop} :
    h.graph.apart A B ↔ ∀ x y, A x → B y → x ≠ y ∧ ¬G.H x y := by
  simp only [Graph.apart,h.adjacency]

/-- The geometric input to the conditional version of Corollary 3.4
can now be given as a simple spherical rotation with triangular faces. -/
theorem extract (a : h.graph.EdgeChecks φ support C D rim)
    (b : h.graph.FlatChecks (h.graph.finalCharge φ) (Graph.hit support C D) gap X Tri)
    (cycle : ∀ o, C o → C' o)
    (induce : ∀ o, D o → ¬Graph.contains support C' (support o) → D' o) :
    Graph.linearFamily support h.graph (h.graph.bounded support C') ∨
      Graph.linearFamily support h.graph (h.graph.bounded support D') :=
  Graph.linear_induced h.localTriangles h.euler a b cycle induce

end Triangulated
end DFlat.Plane.Rotation
