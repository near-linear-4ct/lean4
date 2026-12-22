import DFlat.Plane.Glue
import DFlat.Plane.Mirror
import DFlat.Structure.Bounds

namespace DFlat.Plane
open Outside Trace Structure

variable {n e f : Nat} {G : Rotation n e f} {I : Fin (n+1) → Prop}
    {g : Patch} {a : Fin (n+1)} {vs : List (Fin (n+1))}

namespace Rotation
/-- Traverse successive faces along the cut. A triangle containing two
internal vertices contributes no edge of the new boundary. A triangle
containing just one contributes its opposite edge. -/
inductive Strip (G : Rotation n e f) :
    Dart e → List (Dart e) → List (Fin (n+1) × Fin (n+1)) → Prop
  | stop (x) : Strip G x [] []
  | skip {x y ds es} : G.step x = rev y → Strip G y ds es → Strip G x (y::ds) es
  | emit {x y ds es} : G.step (G.step x) = rev y → Strip G y ds es →
      Strip G x (y::ds) ((G.head x,G.head y)::es)

private theorem Strip.trace {x : Dart e} {ds es} (p : G.Strip x ds es)
    (hx : G.Crossing I x) (cut : ∀ u ∈ ds, G.Crossing I u) :
    G.Thread (x::ds) ∧ Edges (delete G.H I) es ∧
      (es.map Prod.snd).Sublist (ds.map G.head) := by
  induction p with
  | stop => exact ⟨trivial,by simp [Edges],.slnil⟩
  | @skip x y ds es eq _ ih =>
    obtain ⟨th,ed,sub⟩ := ih (cut y (by simp)) (fun z h => cut z (List.mem_cons_of_mem _ h))
    exact ⟨⟨by rw [← eq,G.stays],th⟩,ed,.cons _ sub⟩
  | @emit x y ds es eq _ ih =>
    have hy := cut y (by simp)
    obtain ⟨th,ed,sub⟩ := ih hy (fun z h => cut z (List.mem_cons_of_mem _ h))
    refine ⟨⟨by rw [← eq,G.stays,G.stays],th⟩,?_,.cons_cons _ sub⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|h
    · have endpoint := G.follows (G.step x)
      rw [eq] at endpoint
      exact ⟨⟨G.step x,G.follows x,endpoint.symm⟩,hx.2,hy.2⟩
    · exact ed b h

/-- Local dart data witnessing an occurrence of the completed patch in
a rotation system. Ring vertices and even ring edges may be identified. -/
structure Occurrence (G : Rotation n e f) (I : Fin (n+1) → Prop)
    (g : Patch) (a : Fin (n+1)) (vs : List (Fin (n+1))) where
  place : Attachment G.H I g (a::vs)
  internal : ∀ i j, Internal g i → Internal g j → adjacent g i j →
    G.H (place.vertex i) (place.vertex j)
  start : Dart e
  rest : List (Dart e)
  cut : ∀ u ∈ rest ++ [start], G.Crossing I u
  unique : (rest ++ [start]).Nodup
  strip : G.Strip start (rest ++ [start]) (chain a vs a) ∨
    G.mirror.Strip start (rest ++ [start]) (chain a vs a)

namespace Occurrence
variable (p : G.Occurrence I g a vs)
include p

theorem connected (diam : BoundedDiameter g 4) : Connected G.H I := by
  have mem (i) (hi : Internal g i) : I (p.place.vertex i) :=
    (p.place.image _).mpr ⟨i,hi.1,hi.2,rfl⟩
  have path {i j k} (h : Within g k i j) :
      Inside G.H I (p.place.vertex i) (p.place.vertex j) := by
    induction h with
    | stay h => exact .stay (mem _ h)
    | step h adj rest ih =>
      exact (Inside.edge (p.internal _ _ h rest.first adj) (mem _ h)
        (mem _ rest.first)).trans ih
  intro u v hu hv
  obtain ⟨i,h1,h2,rfl⟩ := (p.place.image _).mp hu
  obtain ⟨j,h3,h4,rfl⟩ := (p.place.image _).mp hv
  exact path (diam i j ⟨h1,h2⟩ ⟨h3,h4⟩)

theorem neighbor {v} (hv : v ∈ a::vs) : ∃ u, I u ∧ G.H u v := by
  have heads (b : Fin (n+1)) (l : List (Fin (n+1))) :
      (chain a l b).map Prod.snd = l ++ [a] := by
    induction l generalizing b with
    | nil => rfl
    | cons x xs ih => simp [chain,ih]
  have h : v ∈ (chain a vs a).map Prod.snd := by
    rw [heads]
    simpa [or_comm] using hv
  have sub : ((chain a vs a).map Prod.snd).Sublist ((p.rest ++ [p.start]).map G.head) := by
    rcases p.strip with st|st
    · exact (st.trace (I:=I) (p.cut _ (by simp)) p.cut).2.2
    · exact (st.trace (I:=I) (p.cut _ (by simp)) p.cut).2.2
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (sub.subset h)
  exact ⟨G.tail d,(p.cut d hd).1,d,rfl,rfl⟩

theorem exterior (sphere : G.Spherical) (diam : BoundedDiameter g 4) :
    Edges (delete G.H I) (chain a vs a) ∧ DiskOrder (delete G.H I) (chain a vs a) := by
  rcases p.strip with st|st
  · obtain ⟨thread,edges,order⟩ := st.trace (p.cut _ (by simp)) p.cut
    exact ⟨edges,deletion_order sphere (p.connected diam) p.cut p.unique thread.tail order⟩
  · obtain ⟨thread,edges,order⟩ := st.trace (I:=I) (p.cut _ (by simp)) p.cut
    exact ⟨edges,deletion_order (G:=G.mirror) (I:=I) sphere
      (p.connected diam) p.cut p.unique thread.tail order⟩

/-- A successful extension is a coloring of the original graph. During
the Kempe moves the deleted vertices are isolated. -/
theorem restore {m : Nat} (sphere : G.Spherical) (diam : BoundedDiameter g 4)
    (red : DReducible g m) {c} (hc : Coloring (delete G.H I) c) :
    ∃ d, Reaches (delete G.H I) m c d ∧ Coloring (delete G.H I) d ∧
      ∃ full, Coloring G.H full ∧ ∀ v, ¬ I v → full v = d v := by
  obtain ⟨he,hd⟩ := p.exterior sphere diam
  obtain ⟨d,path,col,ext⟩ := (red.start p.place.length he hc).play he hd hc
  exact ⟨d,path,col,p.place.glue (fun _ _ h => h) col ext⟩

end Occurrence
end Rotation
end DFlat.Plane
