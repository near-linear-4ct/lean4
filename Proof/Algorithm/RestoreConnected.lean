import Restore

/-! Connectivity of the actual induced child in the configuration branch.
Replace every deleted vertex of a patch by the same boundary position.
An edge entering the patch is routed to that position along its boundary.
No simple-cycle hypothesis on a boundary is needed. -/

namespace DFlat.Structure.Restore
open Plane Plane.Rotation Outside Simultaneous
variable {n e f : Nat} {G : Rotation n e f} {t : G.Triangulated}
    {xs : List (PlacementData n)} {p : PlacementData n}
    {x y z u w : Fin (n+1)}

def survives (xs : List (PlacementData n)) (x : Fin (n+1)) :=
  ¬ ∃ p ∈ xs, patchSupport p x

theorem embed_survives (xs : List (PlacementData n)) (i : Vertex xs) :
    survives xs (embed xs i) := embed_iff.mp ⟨i,rfl⟩

theorem chain_path {V : Type} {H : V → V → Prop} {A : V → Prop}
    {a z y : V} {vs : List V} (edges : Edges H (chain a vs z))
    (allowed : ∀ u ∈ z::vs, A u) (mem : y ∈ z::vs) : Inside H A z y := by
  induction vs generalizing z with
  | nil =>
    have eq := List.mem_singleton.mp mem
    subst y
    exact .stay (allowed z List.mem_cons_self)
  | cons b vs ih =>
    have ok := allowed z List.mem_cons_self
    rcases List.mem_cons.mp mem with rfl|tail
    · exact .stay ok
    exact (Inside.edge (edges (z,b) List.mem_cons_self) ok (allowed b (by simp))).trans
      (ih (z:=b) (fun e h => edges e (List.mem_cons_of_mem _ h))
        (fun a h => allowed a (List.mem_cons_of_mem _ h)) tail)

theorem border_survives (ok : ∀ p ∈ xs, patchOK t p) (sep : Separated G xs)
    (hp : p ∈ xs) (mem : x ∈ (ring p).border) : survives xs x := by
  have disk := (exteriors ok sep).disk xs (List.Sublist.refl _) p hp
  obtain ⟨y,e⟩ := boundary_edge disk.1 mem
  exact e.2.1

theorem boundary_connected (ok : ∀ p ∈ xs, patchOK t p) (sep : Separated G xs)
    (hp : p ∈ xs) (hx : x ∈ (ring p).border) (hy : y ∈ (ring p).border) :
    Inside G.H (survives xs) x y := by
  have disk := (exteriors ok sep).disk xs (List.Sublist.refl _) p hp
  have edges : Edges G.H (chain (ring p).a (ring p).vs (ring p).a) :=
    fun e h => (disk.1 e h).1
  have stay : ∀ z ∈ (ring p).border, survives xs z := fun _ h => border_survives ok sep hp h
  exact (chain_path edges stay hx).rev.trans (chain_path edges stay hy)

/-- An outside neighbor of an interior vertex is a boundary vertex.
The index k is in the free completion; it need not be unique on the ring. -/
theorem entry_position (ok : patchOK t p) (edge : G.H y x)
    (inside : patchSupport p y) (outside : ¬ patchSupport p x) :
    ∃ k, k < (catalogue p.1).ring ∧ p.2 k = x ∧ x ∈ (ring p).border := by
  obtain ⟨j,lo,hi,rfl⟩ := inside
  obtain ⟨k,lt,_,eq⟩ := (ok.1.neighbor j ⟨lo,hi⟩ x).mp edge
  have h : k < (catalogue p.1).ring :=
    Nat.lt_of_not_ge fun ge => outside ⟨k,ge,lt,eq⟩
  refine ⟨k,h,eq,?_⟩
  change x ∈ p.2 0 :: (List.range' 1 ((catalogue p.1).ring-1)).map p.2
  by_cases e : k=0
  · subst k; exact List.mem_cons.mpr (.inl eq.symm)
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k,List.mem_range'.mpr
    ⟨k-1,by omega,by omega⟩,eq⟩)

/-- Images of original vertices when routing paths in the complement. -/
def Replaces (xs : List (PlacementData n)) (y z : Fin (n+1)) :=
  (survives xs y ∧ z = y) ∨
  ∃ p ∈ xs, patchSupport p y ∧ z = (ring p).a

theorem replacement (xs : List (PlacementData n)) (y : Fin (n+1)) :
    ∃ z, Replaces xs y z := by
  by_cases h : ∃ p ∈ xs, patchSupport p y
  · obtain ⟨p,hp,i⟩ := h
    exact ⟨_,.inr ⟨p,hp,i,rfl⟩⟩
  exact ⟨y,.inl ⟨h,rfl⟩⟩

theorem Replaces.kept (ok : ∀ p ∈ xs, patchOK t p) (sep : Separated G xs)
    (h : Replaces xs x u) : survives xs u := by
  rcases h with ⟨hx,rfl⟩|⟨p,hp,_,rfl⟩
  · exact hx
  exact border_survives ok sep hp List.mem_cons_self

theorem Replaces.unique (t : G.Triangulated) (sep : Separated G xs)
    (a : Replaces xs x u) (b : Replaces xs x w) : u=w := by
  rcases a with ⟨outside,rfl⟩|⟨p,hp,h,rfl⟩ <;>
    rcases b with ⟨surv,rfl⟩|⟨q,hq,m,rfl⟩
  · rfl
  · exact (outside ⟨q,hq,m⟩).elim
  · exact (surv ⟨p,hp,h⟩).elim
  · by_cases eq : p=q
    · subst p; rfl
    exact ((apart t sep p hp q hq eq _ _ h m).1 rfl).elim

theorem route_edge (ok : ∀ p ∈ xs, patchOK t p) (sep : Separated G xs)
    (h : G.H x y) (a : Replaces xs x u) (b : Replaces xs y w) :
    Inside G.H (survives xs) u w := by
  rcases a with ⟨hx,rfl⟩|⟨p,hp,i,rfl⟩ <;> rcases b with ⟨hy,rfl⟩|⟨q,hq,j,rfl⟩
  · exact .edge h hx hy
  · obtain ⟨d,dx,dy⟩ := h
    have back : G.H y u := ⟨rev d,dy,by rw [rev_rev]; exact dx⟩
    obtain ⟨_,_,_,xmem⟩ := entry_position (ok q hq) back j (fun m => hx ⟨q,hq,m⟩)
    exact boundary_connected ok sep hq xmem List.mem_cons_self
  · obtain ⟨_,_,_,ymem⟩ := entry_position (ok p hp) h i (fun m => hy ⟨p,hp,m⟩)
    exact boundary_connected ok sep hp List.mem_cons_self ymem
  · by_cases eq : p=q
    · subst q; exact .stay (border_survives ok sep hp List.mem_cons_self)
    exact ((apart t sep p hp q hq eq _ _ i j).2 h).elim

theorem route (ok : ∀ p ∈ xs, patchOK t p) (sep : Separated G xs)
    {A : Fin (n+1) → Prop} (h : Inside G.H A x y)
    (a : Replaces xs x u) (b : Replaces xs y w) :
    Inside G.H (survives xs) u w := by
  induction h generalizing u w with
  | stay =>
    rw [a.unique t sep b]
    exact .stay (b.kept ok sep)
  | edge edge _ _ => exact route_edge ok sep edge a b
  | rev _ ih => exact (ih b a).rev
  | @trans _ z _ _ _ ih jh =>
    obtain ⟨_,r⟩ := replacement xs z
    exact (ih a r).trans (jh r b)

theorem survivors_connected (ok : ∀ p ∈ xs, patchOK t p) (sep : Separated G xs) :
    Connected G.H (survives xs) :=
  fun x y a b => route ok sep (G.connected x y trivial trivial) (.inl ⟨a,rfl⟩) (.inl ⟨b,rfl⟩)

/-- Shrink a surviving path to its consecutive indices. -/
theorem compress_path (h : Inside G.H (survives xs) x y) :
    ∃ i j, embed xs i = x ∧ embed xs j = y ∧
      Inside (residual G xs) (fun _ => True) i j := by
  induction h with
  | stay h =>
    obtain ⟨i,rfl⟩ := embed_iff.mpr h
    exact ⟨i,i,rfl,rfl,.stay trivial⟩
  | edge edge a b =>
    obtain ⟨i,rfl⟩ := embed_iff.mpr a
    obtain ⟨j,rfl⟩ := embed_iff.mpr b
    exact ⟨i,j,rfl,rfl,.edge edge trivial trivial⟩
  | rev _ ih =>
    obtain ⟨i,j,hi,hj,p⟩ := ih
    exact ⟨j,i,hj,hi,p.rev⟩
  | trans _ _ ih jh =>
    obtain ⟨i,j,hi,hj,p⟩ := ih
    obtain ⟨k,l,hk,hl,q⟩ := jh
    have := embed_inj (hj.trans hk.symm)
    subst k
    exact ⟨i,l,hi,hl,p.trans q⟩

theorem path_iff {i j : Vertex xs} :
    Inside (residual G xs) (fun _ => True) i j ↔
      Inside G.H (survives xs) (embed xs i) (embed xs j) := by
  constructor
  · intro p
    induction p with
    | stay => exact .stay (embed_survives _ _)
    | edge e _ _ => exact .edge e (embed_survives _ _) (embed_survives _ _)
    | rev _ ih => exact ih.rev
    | trans _ _ ih jh => exact ih.trans jh
  · intro p
    obtain ⟨a,b,u,v,q⟩ := compress_path p
    rw [embed_inj u,embed_inj v] at q
    exact q

/-- The vertex set of the packed child is connected, without any
extra edges used later to triangulate it. -/
theorem residual_connected (ok : ∀ p ∈ xs, patchOK t p) (sep : Separated G xs) :
    Connected (residual G xs) (fun _ => True) :=
  fun i j _ _ => path_iff.mpr (survivors_connected ok sep _ _
    (embed_survives _ i) (embed_survives _ j))

theorem realized_connected (ok : ∀ p ∈ xs, realized t p) (sep : Separated G xs) :
    Connected (residual G xs) (fun _ => True) :=
  residual_connected (t:=t) (fun a h => (ok a h).1) sep

#print axioms survivors_connected
#print axioms residual_connected
#print axioms realized_connected
end DFlat.Structure.Restore
