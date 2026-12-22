import Corollary

/-! The graph passed to the recursive coloring call has precisely the
surviving vertices, numbered consecutively. Isolated interior vertices
are only used in the proof connecting the existing simultaneous path. -/

namespace DFlat.Structure.Restore
open Plane Plane.Rotation Outside Simultaneous

variable {n e f : Nat} {G : Rotation n e f}
    {xs : List (PlacementData n)}

noncomputable def remaining (xs : List (PlacementData n)) :=
  Charge.vertices (fun x => ¬ ∃ p ∈ xs, patchSupport p x)

abbrev Vertex (xs : List (PlacementData n)) := Fin (remaining xs).length

noncomputable def embed (xs : List (PlacementData n)) (i : Vertex xs) :=
  (remaining xs).get i

noncomputable def residual (G : Rotation n e f) (xs : List (PlacementData n))
    (i j : Vertex xs) : Prop := G.H (embed xs i) (embed xs j)

theorem embed_inj {i j : Vertex xs} (eq : embed xs i = embed xs j) : i = j :=
  Fin.ext ((Charge.nodup_vertices _).getElem_inj.mp eq)

theorem embed_iff {x : Fin (n+1)} :
    (∃ i : Vertex xs, embed xs i = x) ↔ ¬ ∃ a ∈ xs, patchSupport a x := by
  rw [← Charge.mem_vertices (P := fun z => ¬ ∃ a ∈ xs, patchSupport a z) (x := x)]
  constructor
  · rintro ⟨i,rfl⟩
    exact (remaining xs).get_mem i
  · intro m
    obtain ⟨k,h,rfl⟩ := List.mem_iff_getElem.mp m
    exact ⟨⟨k,h⟩,rfl⟩

/-- Any extra edges used to triangulate the child can be discarded. -/
theorem forget_edges {H : Vertex xs → Vertex xs → Prop}
    (sub : ∀ i j, residual G xs i j → H i j) {c}
    (hc : Coloring H c) : Coloring (residual G xs) c :=
  fun i j h => hc i j (sub i j h)

def suspended (G : Rotation n e f) (xs : List (PlacementData n)) :=
  remove G.H patchSupport xs

noncomputable def inflate (xs : List (PlacementData n)) (c : Vertex xs → Color) (x : Fin (n+1)) :=
  if h : (remaining xs).idxOf x < (remaining xs).length then
    c ⟨(remaining xs).idxOf x,h⟩ else 0

theorem restrict_inflate (xs : List (PlacementData n)) (c : Vertex xs → Color) :
    inflate xs c ∘ embed xs = c := by
  funext i
  have h : (remaining xs).idxOf (embed xs i) < (remaining xs).length :=
    List.idxOf_lt_length_iff.mpr ((remaining xs).get_mem i)
  have eq : (⟨_,h⟩ : Vertex xs) = i := embed_inj (List.getElem_idxOf h)
  rw [Function.comp_apply,inflate,dite_eq_left h,eq]

theorem inflate_ok {c : Vertex xs → Color} (hc : Coloring (residual G xs) c) :
    Coloring (suspended G xs) (inflate xs c) := by
  intro x y edge
  obtain ⟨i,rfl⟩ := (embed_iff (xs:=xs)).mpr edge.2.1
  obtain ⟨j,rfl⟩ := (embed_iff (xs:=xs)).mpr edge.2.2
  exact fun eq => hc i j edge.1 (by
    have h : (inflate xs c ∘ embed xs) i = (inflate xs c ∘ embed xs) j := eq
    rwa [restrict_inflate] at h)

/-- Restrict each component exchange to the initial exterior. Insertion
itself does not consume a move. At that point we only require that
exterior vertices have retained at least one incident edge. -/
theorem project {k : Nat} {A V : Type} {H : List A → Graph k} {r : A → Ring k}
    {J : V → V → Prop} {emb : V → Fin k} {zs ys : List A} {m : Nat} {c d : Paint k}
    (path : Path H r m zs c ys d)
    (sub : ∀ ws, List.Sublist ws zs → ∀ x y, J x y → H ws (emb x) (emb y))
    (nonisolated : ∀ x, ∃ y, J x y) :
    Reaches J m (c ∘ emb) (d ∘ emb) := by
  induction path with
  | done => exact rfl
  | @insert _ us ws _ c c' _ smaller _ keep _ _ ih =>
    have eq : c ∘ emb = c' ∘ emb := by
      funext x
      obtain ⟨y,edge⟩ := nonisolated x
      exact (keep _ _ (sub us (List.Sublist.refl _) x y edge)).1
    rw [eq]
    exact ih (fun ts p => sub _ (p.trans smaller))
  | @change _ us _ c c' _ kempe proper _ ih =>
    obtain ⟨pair,take,inv,ne,sync,sw⟩ := kempe
    have edge := sub us (List.Sublist.refl _)
    exact ⟨c' ∘ emb,
      ⟨pair,take ∘ emb,inv,ne,fun _ _ e => sync _ _ (edge _ _ e),fun _ => sw _⟩,
      fun _ _ e => proper _ _ (edge _ _ e),ih sub⟩

end DFlat.Structure.Restore
