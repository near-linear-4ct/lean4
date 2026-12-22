import DFlat.Components

/-! A contraction with connected fibers preserves the separation property
of a disk boundary, even when the boundary repeats an image vertex. -/

namespace DFlat.Outside

variable {V W : Type} {H : V → V → Prop} {φ : V → W} {A : W → Prop}

def imageGraph (H : V → V → Prop) (φ : V → W) (a b : W) : Prop :=
  a ≠ b ∧ ∃ x y, H x y ∧ φ x = a ∧ φ y = b

private theorem weaken_inside {P Q : V → Prop} (sub : ∀ x, P x → Q x)
    {u v : V} (path : Inside H P u v) : Inside H Q u v := by
  induction path with
  | stay hx => exact .stay (sub _ hx)
  | edge e hx hy => exact .edge e (sub _ hx) (sub _ hy)
  | rev _ ih => exact ih.rev
  | trans _ _ ih jh => exact ih.trans jh

/-- A path transports existence of a preimage from either endpoint to
the other. This also supplies a preimage of each intermediate vertex. -/
private theorem lift_inside (fibers : ∀ a, Connected H (fun x => φ x = a))
    {a b : W} (path : Inside (imageGraph H φ) A a b) :
    (∀ x y, φ x = a → φ y = b → Inside H (fun x => A (φ x)) x y) ∧
      ((∃ x, φ x = a) ↔ ∃ y, φ y = b) := by
  have fiber (z : W) (hz : A z) (x y : V) (hx : φ x = z) (hy : φ y = z) :
      Inside H (fun u => A (φ u)) x y :=
    weaken_inside (fun _ h => h.symm ▸ hz) (fibers z x y hx hy)
  induction path with
  | @stay a ha => exact ⟨fiber a ha, Iff.rfl⟩
  | @edge a b ab ha hb =>
    obtain ⟨_,u,v,e,hu,hv⟩ := ab
    refine ⟨?_,⟨fun _ => ⟨v,hv⟩,fun _ => ⟨u,hu⟩⟩⟩
    intro x y hx hy
    have across : Inside H (fun t => A (φ t)) u v := .edge e (hu.symm ▸ ha) (hv.symm ▸ hb)
    exact (fiber a ha x u hx hu).trans (across.trans (fiber b hb v y hv hy))
  | rev _ ih => exact ⟨fun x y hx hy => (ih.1 y x hy hx).rev,ih.2.symm⟩
  | trans _ _ left right =>
    refine ⟨?_,left.2.trans right.2⟩
    intro x y hx hy
    obtain ⟨z,hz⟩ := left.2.mp ⟨x,hx⟩
    exact (left.1 x z hx hz).trans (right.1 z y hz hy)

theorem Inside.fromImage {x y : V} (path : Inside (imageGraph H φ) A (φ x) (φ y))
    (fibers : ∀ a, Connected H (fun u => φ u = a)) : Inside H (fun u => A (φ u)) x y :=
  (lift_inside fibers path).1 x y rfl rfl

theorem Connected.preimageImage (connected : Connected (imageGraph H φ) A)
    (fibers : ∀ a, Connected H (fun u => φ u = a)) : Connected H (fun u => A (φ u)) :=
  fun x y hx hy => (connected (φ x) (φ y) hx hy).fromImage fibers

theorem DiskOrder.image {es : List (V × V)} (order : DiskOrder H es) (φ : V → W)
    (fibers : ∀ a, Connected H (fun x => φ x = a)) :
    DiskOrder (imageGraph H φ) (es.map fun a => (φ a.1,φ a.2)) := by
  intro A B ca cb dis a b c d sub ha hb hc hd
  obtain ⟨l,hs,eq⟩ := List.sublist_map_iff.mp sub
  obtain _|⟨u,_|⟨v,_|⟨w,_|⟨z,_|⟨_,_⟩⟩⟩⟩⟩ := l <;>
    simp only [List.map_cons,List.map_nil,List.cons.injEq,List.cons_ne_nil,reduceCtorEq,and_false] at eq
  obtain ⟨rfl,rfl,rfl,rfl,_⟩ := eq
  exact order _ _ (ca.preimageImage fibers) (cb.preimageImage fibers)
    (fun x => dis (φ x)) u v w z hs ha hb hc hd

theorem Edges.image {es : List (V × V)} (edges : Edges H es) (φ : V → W)
    (noncollapse : ∀ a ∈ es, φ a.1 ≠ φ a.2) :
    Edges (imageGraph H φ) (es.map fun a => (φ a.1,φ a.2)) := by
  intro e he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  exact ⟨noncollapse a ha,a.1,a.2,edges a ha,rfl,rfl⟩

end DFlat.Outside
