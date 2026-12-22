import DFlat.Plane.Separation

namespace DFlat.Plane
open Outside

/-- A connected component represented by a rotation system. Edge reflection
at each vertex ensures that a path starting in this component cannot escape
to a vertex missing from the map. The ambient graph may have isolated vertices. -/
structure Component {n e f : Nat} {V : Type} (G : Rotation n e f)
    (H : V → V → Prop) where
  vertex : Fin (n+1) → V
  inj : ∀ a b, vertex a = vertex b → a = b
  edge : ∀ a b, G.H a b → H (vertex a) (vertex b)
  lift : ∀ a y, H (vertex a) y ∨ H y (vertex a) → ∃ b, G.H a b ∧ vertex b = y

namespace Component
variable {n e f : Nat} {V : Type} {G : Rotation n e f} {H : V → V → Prop}
    (C : Component G H) {A : V → Prop}

private theorem lift_path {x y : V} (p : Inside H A x y) :
    (∀ a, C.vertex a = x → ∃ b, C.vertex b = y ∧ Inside G.H (A ∘ C.vertex) a b) ∧
    (∀ b, C.vertex b = y → ∃ a, C.vertex a = x ∧ Inside G.H (A ∘ C.vertex) b a) := by
  induction p with
  | stay hx =>
    have r : ∀ a, C.vertex a = _ → ∃ b, C.vertex b = _ ∧ Inside G.H (A ∘ C.vertex) a b :=
      fun a ha => ⟨a,ha,.stay (show A (C.vertex a) from ha.symm ▸ hx)⟩
    exact ⟨r,r⟩
  | @edge x y ex hx hy =>
    constructor
    · intro a ha
      obtain ⟨b,hb,eb⟩ := C.lift a y (Or.inl (ha.symm ▸ ex))
      exact ⟨b,eb,.edge hb (show A (C.vertex a) from ha.symm ▸ hx)
        (show A (C.vertex b) from eb.symm ▸ hy)⟩
    · intro b eb
      obtain ⟨a,ha,ea⟩ := C.lift b x (Or.inr (eb.symm ▸ ex))
      exact ⟨a,ea,.edge ha (show A (C.vertex b) from eb.symm ▸ hy)
        (show A (C.vertex a) from ea.symm ▸ hx)⟩
  | rev _ ih => exact ih.symm
  | trans _ _ ih jh =>
    constructor
    · intro a ea
      obtain ⟨b,eb,h1⟩ := ih.1 a ea
      obtain ⟨c,ec,h2⟩ := jh.1 b eb
      exact ⟨c,ec,h1.trans h2⟩
    · intro c ec
      obtain ⟨b,eb,h2⟩ := jh.2 c ec
      obtain ⟨a,ea,h1⟩ := ih.2 b eb
      exact ⟨a,ea,h2.trans h1⟩

theorem preconnected (h : Connected H A) : Connected G.H (A ∘ C.vertex) := by
  intro u v hu hv
  obtain ⟨w,eq,hw⟩ := (C.lift_path (h (C.vertex u) (C.vertex v) hu hv)).1 u rfl
  exact C.inj w v eq ▸ hw

def arc (d : Dart e) : V × V := (C.vertex (G.tail d),C.vertex (G.head d))

theorem edges (l : List (Dart e)) : Edges H (l.map C.arc) := by
  intro a ha
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp ha
  exact C.edge _ _ ⟨d,rfl,rfl⟩

theorem order {ds : List (Dart e)} (h : G.Spherical) (hf : G.Face ds) :
    DiskOrder H (ds.map C.arc) := by
  intro A B ca cb dis a b c d sub ha hb hc hd
  obtain ⟨l,hs,eq⟩ := List.sublist_map_iff.mp sub
  obtain _|⟨u,_|⟨v,_|⟨w,_|⟨z,_|⟨_,_⟩⟩⟩⟩⟩ := l <;>
    simp only [List.map_cons,List.map_nil,List.cons.injEq,List.cons_ne_nil,reduceCtorEq,and_false] at eq
  obtain ⟨rfl,rfl,rfl,rfl,_⟩ := eq
  exact Rotation.face_separates h hf (C.preconnected ca) (C.preconnected cb)
    (fun v => dis (C.vertex v)) hs ha hb hc hd

end Component

/-- The boundary walk is the image of one facial dart orbit, in order,
in a component with Euler characteristic two. -/
def Facial {V : Type} (H : V → V → Prop) (es : List (V × V)) : Prop :=
  ∃ (n e f : Nat) (G : Rotation n e f) (C : Component G H) (ds : List (Dart e)),
    G.Spherical ∧ G.Face ds ∧ es = ds.map C.arc

theorem Facial.properties {V : Type} {H : V → V → Prop} {es : List (V × V)}
    (p : Facial H es) : Edges H es ∧ DiskOrder H es := by
  obtain ⟨_,_,_,G,C,ds,h,hf,rfl⟩ := p
  exact ⟨C.edges ds,C.order h hf⟩

theorem Rotation.facial {n e f} {G : Rotation n e f} {ds : List (Dart e)}
    (h : G.Spherical) (hf : G.Face ds) : Facial G.H (ds.map G.arc) := by
  let C : Component G G.H := {
    vertex := id
    inj := fun _ _ h => h
    edge := fun _ _ h => h
    lift := by
      intro a y e
      refine ⟨y,?_,rfl⟩
      rcases e with h|⟨x,e1,e2⟩
      · exact h
      · exact ⟨rev x,e2,by rw [rev_rev]; exact e1⟩
  }
  exact ⟨_,_,_,G,C,ds,h,hf,rfl⟩

end DFlat.Plane
