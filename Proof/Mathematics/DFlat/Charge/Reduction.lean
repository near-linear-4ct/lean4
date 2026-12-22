import DFlat.Charge.Flat

/-! Interfaces for the still needed finite local checks. In particular,
ordinary Lemma 7.2 alone does not impose the degree-12 condition from
Theorem 3.3 on a separating cycle when the center has degree above 12.
We localize the obstruction to the image of the blocking configuration
from §10.2. This only matters for transfers above five. -/

namespace DFlat.Charge.Graph
variable {n : Nat} {Obj : Type} {G : Graph n} {φ : Fin n → Fin n → Int}
  {support : Obj → Fin n → Prop} {C D : Obj → Prop}

def bounded (G : Graph n) (support : Obj → Fin n → Prop) (P : Obj → Prop) (o : Obj) :=
  P o ∧ ∀ x, support o x → G.degree x ≤ 12

def hit (support : Obj → Fin n → Prop) (C D : Obj → Prop) :=
  contains support (fun o => C o ∨ D o)

theorem hit.mono {A B : Fin n → Prop} (sub : ∀ x, A x → B x)
    (h : hit support C D A) : hit support C D B := by
  obtain ⟨o,p,ne,m⟩ := h
  exact ⟨o,p,ne,fun x hx => sub x (m x hx)⟩

theorem hit.boundedOn {A : Fin n → Prop} (h : hit support C D A)
    (b : ∀ x, A x → G.degree x ≤ 12) :
    hit support (G.bounded support C) (G.bounded support D) A := by
  obtain ⟨o,p,ne,m⟩ := h
  have bound : ∀ x, support o x → G.degree x ≤ 12 := fun x hx => b x (m x hx)
  exact ⟨o,p.imp (fun c => ⟨c,bound⟩) (fun d => ⟨d,bound⟩),ne,m⟩

/-- The map and degree labels come from a configuration used to block
a combined rule. The two alternatives are exactly the uses of embedding
and of Lemma 9.2 on its image, respectively. -/
structure Blocker (G : Graph n) (support : Obj → Fin n → Prop) (C D : Obj → Prop)
    (v : Fin n) where
  size : Nat
  image : Fin size → Fin n
  δ : Fin size → Nat
  deg : ∀ u, G.degree (image u) = δ u
  cap : ∀ u, δ u ≤ 12
  centered : ∀ u, G.Ball v 2 (image u)
  embed : (∀ a b, image a = image b → a = b) →
    contains support D (fun x => ∃ u, image u = x)
  collapse : ∀ a b, a ≠ b → image a = image b →
    contains support C (fun x => ∃ u, image u = x)

theorem Blocker.object {v : Fin n} (B : Blocker G support C D v) :
    hit support (G.bounded support C) (G.bounded support D) (G.Ball v 2) := by
  let A := fun x => ∃ u, B.image u = x
  have h : hit support C D A := by
    by_cases inj : ∀ a b, B.image a = B.image b → a = b
    · obtain ⟨o,p,r,s⟩ := B.embed inj
      exact ⟨o,.inr p,r,s⟩
    · obtain ⟨a,q⟩ := Classical.not_forall.mp inj
      obtain ⟨b,e⟩ := Classical.not_forall.mp q
      obtain ⟨same,diff⟩ := Classical.not_imp.mp e
      obtain ⟨o,p,r,s⟩ := B.collapse a b diff same
      exact ⟨o,.inl p,r,s⟩
  have sub : ∀ x, A x → G.Ball v 2 x := by
    rintro _ ⟨u,rfl⟩
    exact B.centered u
  have bound : ∀ x, A x → G.degree x ≤ 12 := by
    rintro _ ⟨u,rfl⟩
    rw [B.deg]
    exact B.cap u
  exact hit.mono sub (h.boundedOn bound)

structure EdgeChecks (G : Graph n) (φ : Fin n → Fin n → Int)
    (support : Obj → Fin n → Prop) (C D : Obj → Prop) (rim : Fin n → Fin n → Fin n → Prop)
    : Prop where
  sign : G.nonnegative φ
  eight : ∀ a b, b ∈ G.nb a → φ a b ≤ 8
  block : ∀ v u, u ∈ G.nb v → 5 < φ u v → Nonempty (Blocker G support C D v)
  firstFive : ∀ v, G.degree v = 12 → ¬hit support C D (G.Ball v 2) →
    ∀ u ∈ G.nb v, φ u v = 5 → ∃ w ∈ G.nb v, rim v u w ∧ G.degree w = 5
  nextFive : ∀ v, G.degree v = 12 → ¬hit support C D (G.Ball v 2) →
    ∀ u ∈ G.nb v, ∀ w ∈ G.nb v, rim v u w →
      G.degree w = 5 → φ w v = 5 → G.degree u = 5
  allFive : ∀ v, G.degree v = 12 → (∀ u ∈ G.nb v, G.degree u = 5) →
    hit support C D (G.Ball v 2)
  single : ∀ v, G.degree v ≤ 4 → hit support C D (G.Ball v 2)
  steinberger : ∀ v, 5 ≤ G.degree v → G.degree v ≤ 6 → 0 < G.finalCharge φ v →
    hit support C D (G.Ball v 2)
  medium : ∀ v, 7 ≤ G.degree v → G.degree v ≤ 11 → G.U (G.finalCharge φ) v →
    hit support C D (G.Ball v 2)

variable {rim : Fin n → Fin n → Fin n → Prop}
  {gap : Fin n → Fin n → Fin n → Nat} {X : Fin n → Prop} {Tri : Fin n → Fin n → Fin n → Prop}

theorem EdgeChecks.active (e : EdgeChecks G φ support C D rim)
    (v : Fin n) (u : G.U (G.finalCharge φ) v) :
    hit support (G.bounded support C) (G.bounded support D) (G.Ball v 2) := by
  have pos : 0 ≤ G.finalCharge φ v := by unfold U at u; omega
  by_cases b : ∃ w ∈ G.nb v, 5 < φ w v
  · obtain ⟨w,m,h⟩ := b
    exact (e.block v w m h).elim (fun B => B.object)
  have five : ∀ w ∈ G.nb v, φ w v ≤ 5 := by
    intro w m
    exact Int.le_of_not_gt (fun q => b ⟨w,m,q⟩)
  have d : G.degree v ≤ 12 := by
    have := (transfer_bound e.sign 5 five).1
    omega
  have cap : ∀ w, G.Ball v 2 w → G.degree w ≤ 12 := by
    intro w hw
    rcases hw.2 with rfl|lo <;> omega
  apply hit.boundedOn _ cap
  by_cases big : G.degree v = 12
  · exact large_vertex _ (rim v) e.sign (by omega) pos (fun _ => five)
      (e.firstFive v big) (e.nextFive v big) (e.allFive v)
  by_cases small : G.degree v ≤ 4
  · exact e.single _ small
  by_cases md : G.degree v ≤ 6
  · exact e.steinberger v (by omega) md (by unfold U at u; omega)
  exact e.medium v (by omega) (by omega) u

/-- The local form used when extracting either family. -/
theorem local_of_checks
    (e : EdgeChecks G φ support C D rim)
    (f : FlatChecks G (G.finalCharge φ) (hit support C D) gap X Tri) :
    LocalObjects support G (G.finalCharge φ) (G.bounded support C) (G.bounded support D) := by
  constructor
  · exact fun v p => e.active v (.inl p)
  · exact fun v h z => e.active v (.inr ⟨z,h⟩)
  · intro v _ h
    have cap : G.capped v 12 8 := fun y p => (h y p).1
    have zero : G.zeroAt (G.finalCharge φ) v 10 := fun y p => (h y (p.mono (by decide))).2
    exact hit.boundedOn (f.flat cap zero) (fun y p => Nat.le_trans (cap y p) (by decide))

/-- Structural, degree-bounded part of Theorem 3.3 conditional on the
indicated finite geometry and discharging lemmas. -/
theorem linear_of_checks (tr : G.LocalTriangles)
    (euler : G.degreeSum (List.finRange n) + 12 = 6*n)
    (e : EdgeChecks G φ support C D rim)
    (f : FlatChecks G (G.finalCharge φ) (hit support C D) gap X Tri) :
    linearFamily support G (G.bounded support C) ∨ linearFamily support G (G.bounded support D) :=
  linear_of_local tr euler (upper_of_eight e.sign e.eight) (local_of_checks e f)

/-- Change the local object before taking the larger family, so that
the constant of the packing bound is unaffected. -/
theorem hit.refine {C' D' : Obj → Prop}
    (cycle : ∀ o, C o → C' o)
    (induce : ∀ o, D o → ¬contains support C' (support o) → D' o)
    {A : Fin n → Prop}
    (h : hit support (G.bounded support C) (G.bounded support D) A) :
    hit support (G.bounded support C') (G.bounded support D') A := by
  obtain ⟨o,co|do',ne,sub⟩ := h
  · exact ⟨o,.inl ⟨cycle o co.1,co.2⟩,ne,sub⟩
  by_cases p : contains support C' (support o)
  · obtain ⟨o',c,nz,m⟩ := p
    exact ⟨o',.inl ⟨c,fun x hx => do'.2 x (m x hx)⟩,nz,fun x hx => sub x (m x hx)⟩
  · exact ⟨o,.inr ⟨induce o do'.1 p,do'.2⟩,ne,sub⟩

/-- Counting part of Corollary 3.4. `cycle` is the inclusion of the
short separating cycles into obstructing cycles. `induce` is the
conclusion of Lemma 3.1 specialized to the catalogue. -/
theorem linear_induced {C' D' : Obj → Prop} (tr : G.LocalTriangles)
    (euler : G.degreeSum (List.finRange n) + 12 = 6*n)
    (e : EdgeChecks G φ support C D rim)
    (f : FlatChecks G (G.finalCharge φ) (hit support C D) gap X Tri)
    (cycle : ∀ o, C o → C' o)
    (induce : ∀ o, D o → ¬contains support C' (support o) → D' o) :
    linearFamily support G (G.bounded support C') ∨ linearFamily support G (G.bounded support D') := by
  have l := local_of_checks e f
  apply linear_of_local tr euler (upper_of_eight e.sign e.eight)
  exact {
    positive := fun v p => hit.refine cycle induce (l.positive v p)
    high := fun v h z => hit.refine cycle induce (l.high v h z)
    flat := fun v h p => hit.refine cycle induce (l.flat v h p)
  }

end DFlat.Charge.Graph
