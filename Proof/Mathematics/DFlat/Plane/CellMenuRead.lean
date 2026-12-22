import DFlat.Plane.CellMenuCert

/-! Transport chosen quotient palettes to the original cell. -/
namespace DFlat.Plane.Rotation.Laminar.CellModes
open Outside DFlat.Cycles Tile
variable {n e f : Nat} {G : Rotation n e f} {ds : List (Dart e)}
  {ok : Palette n → Prop} {q : RingRequest (Fin (n+1))} {l r : List (Palette n)}

theorem Menu.permute (h : Menu G ds ok q l) (p : l.Perm r) : Menu G ds ok q r := by
  refine ⟨h.valid,h.star,p.length_eq ▸ h.bound,fun u hu => h.good u (p.mem_iff.mpr hu),?_⟩
  intro right proper allows
  obtain ⟨u,mem,f,perm,agree⟩ := h.cover right proper allows
  exact ⟨u,p.mem_iff.mp mem,f,perm,agree⟩

end DFlat.Plane.Rotation.Laminar.CellModes

namespace DFlat.Plane.Rotation.Laminar.CellLayout
open Outside Recurrence.Tree Classical Tile CellModes DFlat.Cycles
variable {n e f m k l : Nat} {G : Rotation n e f} {H : Rotation m k l}
  {L : List (List (Dart e))} {root : Fin (n+1)} {D : Domains n L}
  {c : Part n L} {v : Fin (m+1) → Fin (n+1)} {keep : Fin e → Prop}
  {cuts : ∀ i : Label L, Cut G root i.val} {r : G.Restriction H v keep}
  {p : Placement G c} {cs : List (Part n L)}
  (t : CellLayout p r cuts) (F : t.board.Filling) (q : Requests p)
  (apart : Apart G L) (j : Fin (l+1))

theorem paint_full (faces : CellFaces D c cuts r)
    (image : ∀ x, x ∈ piece D c ↔ ∃ j, v j = x) (adj : ∀ a b, H.H a b ↔ G.H (v a) (v b))
    {plans : Plans n L} (installed : ∀ i ∈ c.kids, ofRequests q i = plans i)
    (u : Fin (t.remaining F q-1+1) → Color)
    (valid : t.Solution F q (u ∘ t.project F q apart)) :
    LocalPaint G D c plans (u ∘ t.read F q apart) := by
  change LocalPaint G D c plans (t.pull F (u ∘ t.project F q apart))
  refine ⟨?_,?_⟩
  · intro x hx y hy edge
    obtain ⟨a,rfl⟩ := (image _).mp hx
    obtain ⟨b,rfl⟩ := (image _).mp hy
    exact t.pull_proper F q valid _ _ ((adj _ _).mpr edge)
  · intro z kid
    rw [← installed z kid,ofRequests_rule]
    exact t.pull_allows F q valid faces apart z (.inr kid)

theorem root_reply_cert (faces : CellFaces D c cuts r) (key : c.key = none)
    (image : ∀ x, x ∈ piece D c ↔ ∃ j, v j = x) (adj : ∀ a b, H.H a b ↔ G.H (v a) (v b))
    {plans : Plans n L} (installed : ∀ i ∈ c.kids, ofRequests q i = plans i)
    (u : Fin (t.remaining F q-1+1) → Color) (valid : t.Solution F q (u ∘ t.project F q apart)) :
    Reply G D c plans ⟨0,0,none⟩ [u ∘ t.read F q apart] := by
  unfold Reply
  rw [key]
  exact ⟨_,rfl,t.paint_full F q apart faces image adj installed u valid⟩

theorem triangle_reply_cert (d : Decomposition G L root D cs) (faces : CellFaces D c cuts r)
    {i : Label L} (key : c.key = some i) (size : i.val.length = 3)
    {base : Fin (n+1)} (on : base ∈ i.val.map G.tail)
    (image : ∀ x, x ∈ piece D c ↔ ∃ j, v j = x) (adj : ∀ a b, H.H a b ↔ G.H (v a) (v b))
    {plans : Plans n L} (installed : ∀ i ∈ c.kids, ofRequests q i = plans i)
    (u : Fin (t.remaining F q-1+1) → Color) (valid : t.Solution F q (u ∘ t.project F q apart)) :
    Reply G D c plans ⟨0,base,none⟩ [u ∘ t.read F q apart] := by
  have good := t.paint_full F q apart faces image adj installed u valid
  have onPiece {x} (hx : x ∈ i.val.map G.tail) : x ∈ piece D c :=
    List.mem_append_right _ (mem_parentRing.mpr ⟨i,key,by rwa [d.boundary]⟩)
  unfold Reply
  rw [key]
  exact triangle_menu_certified (cuts i).cycle size on good
    (fun x hx y hy => good.1 x (onPiece hx) y (onPiece hy))

theorem paint_disk (d : Decomposition G L root D cs) (hc : c ∈ cs)
    (faces : CellFaces D c cuts r) {i : Label L}
    (on : BoundaryFace r i.val (pieceSide c (cuts i)) j)
    (key : c.key = some i) (star : hub (t.board.kind j) = true)
    (image : ∀ x, x ∈ piece D c ↔ ∃ j, v j = x) (adj : ∀ a b, H.H a b ↔ G.H (v a) (v b))
    {plans : Plans n L} (installed : ∀ i ∈ c.kids, ofRequests q i = plans i)
    (u : Fin (t.remaining F q-1+1) → Color) (proper : Coloring (t.diskGraph F q apart j) u) :
    LocalPaint G D c plans (u ∘ t.read F q apart) := by
  have S := t.open_solution F q apart j faces star proper
  change LocalPaint G D c plans (t.pull F (u ∘ t.project F q apart))
  refine ⟨?_,?_⟩
  · intro x hx y hy edge
    obtain ⟨a,rfl⟩ := (image _).mp hx
    obtain ⟨b,rfl⟩ := (image _).mp hy
    exact t.pull_open_proper F q S _ _ ((adj _ _).mpr edge)
  · intro z kid
    rw [← installed z kid,ofRequests_rule]
    apply t.open_allows F q apart j faces star on proper (.inr kid)
    rintro rfl
    have same := ((d.direct c hc).1 i |>.mp kid).1
    rw [key] at same
    exact D.irrefl i same

theorem square_reply_cert (d : Decomposition G L root D cs) (hc : c ∈ cs)
    (faces : CellFaces D c cuts r) {i : Label L}
    (on : BoundaryFace r i.val (pieceSide c (cuts i)) j)
    (key : c.key = some i) (star : hub (t.board.kind j) = true)
    (size : rim (t.board.kind j) = 4)
    (image : ∀ x, x ∈ piece D c ↔ ∃ j, v j = x) (adj : ∀ a b, H.H a b ↔ G.H (v a) (v b))
    {plans : Plans n L} (installed : ∀ i ∈ c.kids, ofRequests q i = plans i)
    {u v' : Fin (t.remaining F q-1+1) → Color}
    (paint : Coloring (t.diskGraph F q apart j) u) (changed : Coloring (t.diskGraph F q apart j) v')
    (z : Four.Diagonal) (m' : Four.Mode)
    (cover : let w := t.read F q apart ∘ t.original j
      Four.covers (w 0) (w 1) (w 2) (w 3) u v' z m') :
    Reply G D c plans
      (square (t.original j 0) (t.original j 1) (t.original j 2) (t.original j 3) z m')
      [u ∘ t.read F q apart,v' ∘ t.read F q apart] := by
  have eq := (t.atRing faces on).1
  have lengths := (congrArg rim eq).trans (p.size i (.inl key))
  obtain ⟨cy,free,bd,len,mem,_⟩ := on.polygon_cycle (cuts i).cycle (cuts i).chordless
    (t.board.poly j) lengths
  rw [size] at bd
  have menu := square_menu_certified (read:=t.read F q apart) cy free bd paint changed
    (fun g h => t.paint_disk F q apart j d hc faces on key star image adj installed g h) z m' cover
  unfold Reply
  rw [key]
  exact menu.transport len mem

theorem pentagon_reply_cert (d : Decomposition G L root D cs) (hc : c ∈ cs)
    (faces : CellFaces D c cuts r) {i : Label L}
    (on : BoundaryFace r i.val (pieceSide c (cuts i)) j)
    (key : c.key = some i) (star : hub (t.board.kind j) = true)
    (size : rim (t.board.kind j) = 5)
    (image : ∀ x, x ∈ piece D c ↔ ∃ j, v j = x) (adj : ∀ a b, H.H a b ↔ G.H (v a) (v b))
    {plans : Plans n L} (installed : ∀ i ∈ c.kids, ofRequests q i = plans i)
    {palettes : List (Fin (t.remaining F q-1+1) → Color)} (short : palettes.length ≤ 7)
    (legal : ∀ u ∈ palettes, Coloring (t.diskGraph F q apart j) u)
    {shifted : Five.Ring (Fin (n+1))} (shift : Five.Shift (t.indexRing j) shifted) (m' : Five.Mode)
    (cover : Five.Covers (transport (t.read F q apart) shifted) palettes m') :
    Reply G D c plans (pentagon shifted m') (palettes.map (· ∘ t.read F q apart)) := by
  have eq := (t.atRing faces on).1
  have lengths := (congrArg rim eq).trans (p.size i (.inl key))
  obtain ⟨cy,free,bd,len,mem,_⟩ := on.polygon_cycle (cuts i).cycle (cuts i).chordless
    (t.board.poly j) lengths
  rw [size] at bd
  have border : (polygonDarts r (t.board.poly j)).map G.tail = (t.indexRing j).vertices := by
    simpa [indexRing,Five.Ring.vertices,original,List.range_succ] using bd
  have menu := pentagon_menu_certified (read:=t.read F q apart) cy free border
    (t.disk_five F q apart j faces star size)
    (fun g h => t.paint_disk F q apart j d hc faces on key star image adj installed g h)
    short legal shift m' cover
  unfold Reply
  rw [key]
  exact menu.transport len mem

end DFlat.Plane.Rotation.Laminar.CellLayout
