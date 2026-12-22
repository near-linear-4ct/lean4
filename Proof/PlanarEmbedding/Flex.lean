module

public import GraphMinor.LRPlanarity.ContourFork
public import GraphMinor.LRPlanarity.ContourTree

/-! Adapted from GraphMinor.LRPlanarity.{DefsContour,Statements,ForkOrder,
ContourSignedOrder,ContourSigned} by MohammadTaghi Hajiaghayi and
Mahdi JafariRaviz, Apache License 2.0 (GraphMinor/LICENSE).

Modification: the highest return and ties in key order can now be
chosen by the implementation. GraphMinor's original choices are made
with Classical.choose and Finset.toList, respectively. The comparison
proofs require neither particular choice. -/

@[expose] public section
namespace DFlat.Ram.Flex
open GraphMinor.LRPlanarity GraphMinor.LRPlanarity.SearchTree
open GraphMinor.LRPlanarity.ContourWord

def orderedBy {N : ℕ} (T : Forest N) (G : SimpleGraph (Fin N))
    (sign : Arc N → Color) (e f : Arc N) : Prop :=
  match sign e, sign f with
  | .left, .right => True
  | .right, .left => False
  | .left, .left => T.key G f ≤ T.key G e
  | .right, .right => T.key G e ≤ T.key G f

class Routing (N : ℕ) where
  orientation : Forest N → SimpleGraph (Fin N) → Coloring N → Arc N → Color
  selected : Forest N → SimpleGraph (Fin N) → Coloring N → Fin N → List (Arc N)
  high : ∀ T G color e, (T.returns G e).Nonempty →
    ∃ m ∈ T.returns G e, (∀ c ∈ T.returns G e, T.depth c.2 ≤ T.depth m.2) ∧
      orientation T G color e = color m
  mem : ∀ T G color v e, e ∈ selected T G color v ↔ T.Outgoing G v e
  nd : ∀ T G color v, (selected T G color v).Nodup
  ordered : ∀ T G color v, (selected T G color v).Pairwise
    (orderedBy T G (orientation T G color))

open Routing

abbrev cmp {N : ℕ} [Routing N] (T : Forest N) (G : SimpleGraph (Fin N))
    (color : Coloring N) := orderedBy T G (orientation T G color)

section
open Classical

/-- Part IV, Section 1: depth-first source enumeration ignores incoming back edges. -/
noncomputable def traceEnumeration {N : ℕ} [Routing N] (T : Forest N) (G : SimpleGraph (Fin N))
    (color : Coloring N) : ℕ → Fin N → List (Arc N)
  | 0, _ => []
  | fuel + 1, v => (selected T G color v).flatMap fun e =>
    if T.TreeEdge e then traceEnumeration T G color fuel e.2 else [e]

/-- Part IV, Section 1: source ranks in all components. -/
noncomputable def traceRanks {N : ℕ} [Routing N] (T : Forest N) (G : SimpleGraph (Fin N))
    (color : Coloring N) : List (Arc N) :=
  ((Finset.univ.filter (fun v => T.parent v = none)).sort (· ≤ ·)).flatMap
    (traceEnumeration T G color (N + 1))

/-- Part IV, Section 2: a target list has a fixed color and decreasing source rank. -/
noncomputable def targetsOf {N : ℕ} [Routing N] (T : Forest N) (G : SimpleGraph (Fin N))
    (color : Coloring N) (v w : Fin N) (side : Color) : List (ContourEvent N) := by
  classical
  let returns := Finset.univ.filter (fun b : Arc N =>
    T.BackEdge G b ∧ b.2 = v ∧ T.Ancestor w b.1 ∧ color b = side)
  let ranks := traceRanks T G color
  exact (returns.toList.mergeSort (fun b c => decide (ranks.idxOf c ≤ ranks.idxOf b))).map
    (fun b => .port ⟨b, false⟩)

/-- Part IV, Section 2: "target ports L_e ; child w ; target ports R_e,"
with a source port in place of an outgoing back edge. -/
noncomputable def traceOrder {N : ℕ} [Routing N] (T : Forest N) (G : SimpleGraph (Fin N))
    (color : Coloring N) : ContourOrder N := fun v =>
  (selected T G color v).flatMap fun e =>
    if T.TreeEdge e then targetsOf T G color v e.2 .left ++ [.child e.2] ++
      targetsOf T G color v e.2 .right
    else [.port ⟨e, true⟩]


end

/-- Part IV, Section 3, Lemma (A): when the first head is deeper, its color
specifies the source fork order. Membership in the two distinct return branches
expresses the local situation of the lemma. -/
def FlexA : Prop :=
  ∀ (N : ℕ) [Routing N] (G : SimpleGraph (Fin N)) (T : Forest N) (color : Coloring N),
    T.IsDFS G → T.ForkConstraints G color → T.WeakAlignment G color →
    ∀ v e f b c, T.Outgoing G v e → T.Outgoing G v f → e ≠ f →
      b ∈ T.returns G e → c ∈ T.returns G f → T.depth c.2 < T.depth b.2 →
      ((selected T G color v).idxOf e < (selected T G color v).idxOf f ↔
        color b = .left)

/-- Part IV, Section 3, Lemma (B): opposite colors at the same head put L first. -/
def FlexB : Prop :=
  ∀ (N : ℕ) [Routing N] (G : SimpleGraph (Fin N)) (T : Forest N) (color : Coloring N),
    T.IsDFS G → T.ForkConstraints G color → T.WeakAlignment G color →
    ∀ v e f b c, T.Outgoing G v e → T.Outgoing G v f → e ≠ f →
      b ∈ T.returns G e → c ∈ T.returns G f → b.2 = c.2 →
      color b = .left → color c = .right →
      (selected T G color v).idxOf e < (selected T G color v).idxOf f

/-- Part IV, Sections 2 to 4: the explicit signed contour is a valid contour
and no matched port pairs alternate. -/
def FlexSigned : Prop :=
  ∀ (N : ℕ) [Routing N] (G : SimpleGraph (Fin N)) (T : Forest N) (color : Coloring N),
    T.IsDFS G → T.ForkConstraints G color → T.WeakAlignment G color →
    let order := traceOrder T G color
    ValidContourOrder T G order ∧ IsPortWord T G (contourWord T order) ∧
      Nonalternating (contourWord T order)


namespace Order

variable {N : ℕ} [Routing N] {T : Forest N} {G : SimpleGraph (Fin N)}

/-! ### The signed order -/

theorem signedLE_total (color : Coloring N) (e f : Arc N) :
    cmp T G color e f ∨ cmp T G color f e := by
  unfold cmp orderedBy
  generalize orientation T G color e = x
  generalize orientation T G color f = y
  cases x <;> cases y <;> simp <;> omega

theorem signedLE_trans (color : Coloring N) {e f g : Arc N} (h₁ : cmp T G color e f)
    (h₂ : cmp T G color f g) : cmp T G color e g := by
  revert h₁ h₂
  unfold cmp orderedBy
  generalize orientation T G color e = x
  generalize orientation T G color f = y
  generalize orientation T G color g = z
  cases x <;> cases y <;> cases z <;> simp <;> omega

theorem mem_signedOutgoing (color : Coloring N) (v : Fin N) (e : Arc N) :
    e ∈ selected T G color v ↔ T.Outgoing G v e := by
  exact Routing.mem T G color v e

theorem nodup_signedOutgoing (color : Coloring N) (v : Fin N) :
    (selected T G color v).Nodup := by
  exact Routing.nd T G color v

theorem pairwise_signedOutgoing (color : Coloring N) (v : Fin N) :
    (selected T G color v).Pairwise (cmp T G color) := by
  exact Routing.ordered T G color v

/-- An outgoing edge that is strictly smaller in the signed order comes first. -/
theorem idxOf_lt_of_not_signedLE (color : Coloring N) {v : Fin N} {e f : Arc N}
    (he : T.Outgoing G v e) (hf : T.Outgoing G v f) (h : ¬ cmp T G color f e) :
    (selected T G color v).idxOf e < (selected T G color v).idxOf f := by
  have hef : e ≠ f := by
    rintro rfl
    rcases signedLE_total (T := T) (G := G) color e e with h' | h' <;> exact h h'
  have he' := (mem_signedOutgoing color v e).mpr he
  have hf' := (mem_signedOutgoing color v f).mpr hf
  rcases Nat.lt_trichotomy ((selected T G color v).idxOf e)
    ((selected T G color v).idxOf f) with hlt | heq | hgt
  · exact hlt
  · exact absurd ((List.idxOf_inj he').mp heq) hef
  · exfalso
    apply h
    have hpw := pairwise_signedOutgoing (T := T) (G := G) color v
    rw [List.pairwise_iff_getElem] at hpw
    have hfl := List.idxOf_lt_length_of_mem hf'
    have hel := List.idxOf_lt_length_of_mem he'
    have := hpw _ _ hfl hel hgt
    rwa [List.getElem_idxOf, List.getElem_idxOf] at this

theorem not_signedLE_right_left (color : Coloring N) {e f : Arc N}
    (he : orientation T G color e = .left) (hf : orientation T G color f = .right) :
    ¬ cmp T G color f e := by
  unfold cmp orderedBy
  rw [he, hf]
  simp

theorem not_signedLE_left_left (color : Coloring N) {e f : Arc N}
    (he : orientation T G color e = .left) (hf : orientation T G color f = .left)
    (hk : T.key G f < T.key G e) : ¬ cmp T G color f e := by
  unfold cmp orderedBy
  rw [he, hf]
  simp only [not_le]
  exact hk

theorem not_signedLE_right_right (color : Coloring N) {e f : Arc N}
    (he : orientation T G color e = .right) (hf : orientation T G color f = .right)
    (hk : T.key G e < T.key G f) : ¬ cmp T G color f e := by
  unfold cmp orderedBy
  rw [he, hf]
  simp only [not_le]
  exact hk

/-! ### Edge colors and keys -/

/-- The edge color is the color of a highest return. -/
theorem exists_edgeColor_eq (color : Coloring N) {e : Arc N} (h : (T.returns G e).Nonempty) :
    ∃ m ∈ T.returns G e, (∀ c ∈ T.returns G e, T.depth c.2 ≤ T.depth m.2) ∧
      orientation T G color e = color m := by
  exact Routing.high T G color e h

/-- If a return `b` of `e` lies in a fork set `I(e,g)`, the edge color of `e` is the color
of `b`. "In particular its highest return does, so sigma(e1) is the color of b1." -/
theorem edgeColor_eq_of_forkSet {color : Coloring N} (hFC : T.ForkConstraints G color)
    {v : Fin N} {e g b : Arc N} (he : T.Outgoing G v e) (hg : T.Outgoing G v g) (heg : e ≠ g)
    (hb : b ∈ T.forkSet G e g) : orientation T G color e = color b := by
  obtain ⟨m, hm, hmax, hσ⟩ := exists_edgeColor_eq color ⟨b, hb.1⟩
  have hmF : m ∈ T.forkSet G e g := ⟨hm, lt_of_lt_of_le hb.2 (hmax b hb.1)⟩
  rw [hσ]
  exact (hFC v e g he hg heg).1 m hmF b hb

omit [Routing N] in
theorem key_lt_of_low_lt {e f : Arc N} (h : T.low G f < T.low G e) : T.key G f < T.key G e := by
  unfold Forest.key
  have := Bool.toNat_le (T.thick G f)
  omega

omit [Routing N] in
/-- An edge with returns at two depths is thick. -/
theorem thick_of_lt {e b c : Arc N} (hb : b ∈ T.returns G e) (hc : c ∈ T.returns G e)
    (h : T.depth b.2 < T.depth c.2) : T.thick G e = true :=
  (thick_eq_true_iff e).mpr ⟨b, hb, c, hc, Nat.ne_of_lt h⟩

omit [Routing N] in
/-- An edge whose returns all have one head depth is thin. -/
theorem thick_eq_false {e : Arc N} {d : ℕ} (h : ∀ c ∈ T.returns G e, T.depth c.2 = d) :
    T.thick G e = false := by
  rw [Bool.eq_false_iff, ne_eq, thick_eq_true_iff]
  rintro ⟨b, hb, c, hc, hne⟩
  rw [h b hb, h c hc] at hne
  exact hne rfl

/-! ### Lemma (A) -/

/-- Part IV, Section 3, Lemma (A), the case of equal edge colors: then `k(f) < k(e)`.
"Then the two opposite fork sets cannot both contain their highest returns, so
high(e2)<=low(e1)." -/
theorem key_lt_of_edgeColor_eq {color : Coloring N} (hFC : T.ForkConstraints G color)
    {v : Fin N} {e f b c : Arc N} (he : T.Outgoing G v e) (hf : T.Outgoing G v f) (hef : e ≠ f)
    (hb : b ∈ T.returns G e) (hc : c ∈ T.returns G f) (hd : T.depth c.2 < T.depth b.2)
    (hσ : orientation T G color f = orientation T G color e) : T.key G f < T.key G e := by
  have hcl := low_le_of_returns hc
  have hbF : b ∈ T.forkSet G e f := ⟨hb, by omega⟩
  obtain ⟨m, hm, hmmax, hσf⟩ := exists_edgeColor_eq color ⟨c, hc⟩
  -- The highest return `m` of `f` is not above `low e`.
  have hmlow : T.depth m.2 ≤ T.low G e := by
    by_contra hlt
    have hmF : m ∈ T.forkSet G f e := ⟨hm, Nat.lt_of_not_le hlt⟩
    have hne := (hFC v e f he hf hef).2.2 b hbF m hmF
    rw [← hσf, hσ, edgeColor_eq_of_forkSet hFC he hf hef hbF] at hne
    exact hne rfl
  have hcm := hmmax c hc
  rcases Nat.lt_or_ge (T.low G f) (T.low G e) with hlt | hge
  · exact key_lt_of_low_lt hlt
  · -- Equal lows: `f` is thin and `e` is thick.
    have heq : T.low G f = T.low G e := by omega
    have hthin : T.thick G f = false := by
      refine thick_eq_false (d := T.low G e) fun c' hc' => ?_
      have := low_le_of_returns hc'
      have := hmmax c' hc'
      omega
    have hbv := (returns_spec hb).2.2
    obtain ⟨c₀, hc₀, hc₀d⟩ := exists_returns_of_low_lt (T := T) (G := G) (e := e) (by omega)
    have hthick : T.thick G e = true := thick_of_lt hc₀ hb (by omega)
    unfold Forest.key
    rw [hthin, hthick, heq]
    simp

/-! ### Lemma (B) -/

omit [Routing N] in
/-- A back edge leaving the subtree of `v` lies in the return set of an outgoing edge at `v`:
the back edge itself when its source is `v`, and otherwise the tree edge to the child above its
source. -/
theorem exists_outgoing_returns {v : Fin N} {d : Arc N}
    (hd : T.BackEdge G d) (hvd : T.Ancestor v d.1) (hdv : T.depth d.2 < T.depth v) :
    ∃ g, T.Outgoing G v g ∧ d ∈ T.returns G g := by
  by_cases h : v = d.1
  · exact ⟨d, ⟨h.symm, Or.inr hd⟩, hd, Or.inl ⟨hd, rfl⟩⟩
  · obtain ⟨y, hy, hyd⟩ := exists_child_of_ancestor hvd h
    exact ⟨(v, y), ⟨rfl, Or.inl hy⟩, hd, Or.inr ⟨hy, hyd, hdv⟩⟩

omit [Routing N] in
/-- Part IV, Section 3, Lemma (B), last case: "Let (p,v) be the incoming tree edge of v. If its
weak minimum head depth were h(u), alignment would force b1 and b2 to have the same color.
Therefore that weak minimum is strictly below h(u). Since h(p)>=h(u), both b1 and b2 are weak
returns of (p,v), so some third outgoing edge e0 of v has low(e0)<h(u)." -/
theorem exists_low_lt_of_weakAlignment (hT : T.IsDFS G) {color : Coloring N}
    (hWA : T.WeakAlignment G color) {v : Fin N} {e f b c : Arc N} (he : T.Outgoing G v e)
    (hf : T.Outgoing G v f) (hb : b ∈ T.returns G e) (hc : c ∈ T.returns G f)
    (hbc : b.2 = c.2) (hcol : color b ≠ color c) :
    ∃ g, T.Outgoing G v g ∧ T.low G g < T.depth b.2 := by
  obtain ⟨hbv, hne⟩ := head_ancestor_of_returns hT hb
  rw [he.1] at hbv hne
  obtain ⟨hbb, hvb, _⟩ := returns_spec hb
  obtain ⟨hcb, hvc, _⟩ := returns_spec hc
  rw [he.1] at hvb
  rw [hf.1] at hvc
  rcases ancestor_cases_tail hbv with h | ⟨p, hbp, hvp⟩
  · exact absurd h.symm hne
  have hpd := depth_le_of_ancestor hT hbp
  have hvd := depth_of_parent hT hvp
  have hbW : b ∈ T.weakReturns G (p, v) := ⟨hbb, hvb, hpd⟩
  have hcW : c ∈ T.weakReturns G (p, v) := ⟨hcb, hvc, hbc ▸ hpd⟩
  by_contra hno
  push Not at hno
  have hmin : ∀ d ∈ T.weakReturns G (p, v), T.depth b.2 ≤ T.depth d.2 := by
    intro d hd
    obtain ⟨hdb, hvd', hdp⟩ := hd
    simp only at hvd' hdp
    by_contra hlt
    push Not at hlt
    obtain ⟨g, hg, hdg⟩ := exists_outgoing_returns hdb hvd' (by omega)
    have := hno g hg
    have := low_le_of_returns hdg
    omega
  exact hcol (hWA (p, v) hvp b ⟨hbW, hmin⟩ c ⟨hcW, hbc ▸ hmin⟩)

end Order
open DFlat.Ram.Flex.Order

/-- Part IV, Section 3, Lemma (A): "Suppose that h(u1)>h(u2). Then e1 precedes e2 in the
outgoing order if and only if b1 is L." -/
theorem forkOrderA_proved : FlexA := by
  intro N _ G T color _ hFC _ v e f b c he hf hef hb hc hd
  have hbF : b ∈ T.forkSet G e f := ⟨hb, lt_of_le_of_lt (low_le_of_returns hc) hd⟩
  have hσe := edgeColor_eq_of_forkSet hFC he hf hef hbF
  by_cases hσ : orientation T G color f = orientation T G color e
  · have hk := key_lt_of_edgeColor_eq hFC he hf hef hb hc hd hσ
    cases hcol : color b
    · rw [hcol] at hσe
      rw [hσe] at hσ
      exact iff_of_true (idxOf_lt_of_not_signedLE color he hf
        (not_signedLE_left_left color hσe hσ hk)) rfl
    · rw [hcol] at hσe
      rw [hσe] at hσ
      refine iff_of_false (Nat.lt_asymm (idxOf_lt_of_not_signedLE color hf he
        (not_signedLE_right_right color hσ hσe hk))) (by simp)
  · cases hcol : color b
    · rw [hcol] at hσe
      have hσf : orientation T G color f = .right := by
        cases h : orientation T G color f
        · exact absurd (h.trans hσe.symm) hσ
        · rfl
      exact iff_of_true (idxOf_lt_of_not_signedLE color he hf
        (not_signedLE_right_left color hσe hσf)) rfl
    · rw [hcol] at hσe
      have hσf : orientation T G color f = .left := by
        cases h : orientation T G color f
        · rfl
        · exact absurd (h.trans hσe.symm) hσ
      refine iff_of_false (Nat.lt_asymm (idxOf_lt_of_not_signedLE color hf he
        (not_signedLE_right_left color hσf hσe))) (by simp)

/-- Part IV, Section 3, Lemma (B): "Suppose that u1=u2=u, that b1 is L and that b2 is R. Then
e1 precedes e2." -/
theorem forkOrderB_proved : FlexB := by
  intro N _ G T color hT hFC hWA v e f b c he hf hef hb hc hbc hbL hcR
  apply idxOf_lt_of_not_signedLE color he hf
  have hbl := low_le_of_returns hb
  have hcl := low_le_of_returns hc
  rw [← hbc] at hcl
  have hσe : T.low G f < T.depth b.2 → orientation T G color e = .left := fun h =>
    (edgeColor_eq_of_forkSet hFC he hf hef ⟨hb, h⟩).trans hbL
  have hσf : T.low G e < T.depth b.2 → orientation T G color f = .right := fun h =>
    (edgeColor_eq_of_forkSet hFC hf he (Ne.symm hef) ⟨hc, hbc ▸ h⟩).trans hcR
  rcases Nat.lt_or_ge (T.low G e) (T.depth b.2) with h₁ | h₁ <;>
    rcases Nat.lt_or_ge (T.low G f) (T.depth b.2) with h₂ | h₂
  · -- "If both li<h(u), the fork constraints force sigma(e1)=L and sigma(e2)=R."
    exact not_signedLE_right_left color (hσe h₂) (hσf h₁)
  · -- "If l1<h(u)=l2, they force sigma(e2)=R, and key(e1)<key(e2)."
    have hfR := hσf h₁
    have hk : T.key G e < T.key G f := key_lt_of_low_lt (by omega)
    cases hE : orientation T G color e
    · exact not_signedLE_right_left color hE hfR
    · exact not_signedLE_right_right color hE hfR hk
  · -- "If l2<h(u)=l1, then symmetrically sigma(e1)=L and key(e2)<key(e1)"
    have heL := hσe h₂
    have hk : T.key G f < T.key G e := key_lt_of_low_lt (by omega)
    cases hF : orientation T G color f
    · exact not_signedLE_left_left color heL hF hk
    · exact not_signedLE_right_left color heL hF
  · -- "Suppose l1=l2=h(u)." A third edge `g` has a lower lowpoint.
    obtain ⟨g, hg, hgl⟩ := exists_low_lt_of_weakAlignment hT hWA he hf hb hc hbc
      (by rw [hbL, hcR]; simp)
    have heg : e ≠ g := by rintro rfl; omega
    have hfg : f ≠ g := by rintro rfl; omega
    have hE := (edgeColor_eq_of_forkSet hFC he hg heg ⟨hb, hgl⟩).trans hbL
    have hF := (edgeColor_eq_of_forkSet hFC hf hg hfg ⟨hc, hbc ▸ hgl⟩).trans hcR
    exact not_signedLE_right_left color hE hF


section

variable {N : ℕ} [Routing N] {T : Forest N} {G : SimpleGraph (Fin N)} {color : Coloring N}

open Classical in
/-- Part IV, Section 2: the block of an outgoing edge in the local order. A tree edge
`e = (v, w)` gives "target ports L_e ; child w ; target ports R_e", and an outgoing back edge
gives its source port. -/
noncomputable def edgeBlock (T : Forest N) (G : SimpleGraph (Fin N))
    (color : Coloring N) (v : Fin N) (e : Arc N) : List (ContourEvent N) :=
  if T.TreeEdge e then targetsOf T G color v e.2 .left ++ [.child e.2] ++
    targetsOf T G color v e.2 .right
  else [.port ⟨e, true⟩]

theorem traceOrder_eq (v : Fin N) :
    traceOrder T G color v =
      (selected T G color v).flatMap (edgeBlock T G color v) := rfl

theorem edgeBlock_tree {v : Fin N} {e : Arc N} (he : T.TreeEdge e) :
    edgeBlock T G color v e = targetsOf T G color v e.2 .left ++ [.child e.2] ++
      targetsOf T G color v e.2 .right := by
  unfold edgeBlock
  simp only [he, ↓reduceIte]

theorem edgeBlock_back {v : Fin N} {e : Arc N} (he : ¬ T.TreeEdge e) :
    edgeBlock T G color v e = [.port ⟨e, true⟩] := by
  unfold edgeBlock
  simp only [he, ↓reduceIte]

/-! ### Target lists -/

theorem mem_targetsOf {v w : Fin N} {side : Color} {ev : ContourEvent N} :
    ev ∈ targetsOf T G color v w side ↔ ∃ b, T.BackEdge G b ∧ b.2 = v ∧ T.Ancestor w b.1 ∧
      color b = side ∧ ev = .port ⟨b, false⟩ := by
  unfold targetsOf
  simp only [List.mem_map, List.mem_mergeSort, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨b, ⟨h₁, h₂, h₃, h₄⟩, rfl⟩
    exact ⟨b, h₁, h₂, h₃, h₄, rfl⟩
  · rintro ⟨b, h₁, h₂, h₃, h₄, rfl⟩
    exact ⟨b, ⟨h₁, h₂, h₃, h₄⟩, rfl⟩

theorem port_mem_targetsOf {v w : Fin N} {side : Color} {b : Arc N} :
    ContourEvent.port ⟨b, false⟩ ∈ targetsOf T G color v w side ↔
      T.BackEdge G b ∧ b.2 = v ∧ T.Ancestor w b.1 ∧ color b = side := by
  rw [mem_targetsOf]
  constructor
  · rintro ⟨c, h₁, h₂, h₃, h₄, h⟩
    simp only [ContourEvent.port.injEq, Port.mk.injEq, and_true] at h
    subst h
    exact ⟨h₁, h₂, h₃, h₄⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨b, h₁, h₂, h₃, h₄, rfl⟩

theorem nodup_targetsOf (v w : Fin N) (side : Color) :
    (targetsOf T G color v w side).Nodup := by
  unfold targetsOf
  refine List.Nodup.map (fun b c h => ?_) (List.nodup_mergeSort.mpr (Finset.nodup_toList _))
  simp only [ContourEvent.port.injEq, Port.mk.injEq, and_true] at h
  exact h

/-- Part IV, Section 2: "In each list, we order the edges by decreasing source rank." -/
theorem rank_le_of_targetsOf {v w : Fin N} {side : Color} {b c : Arc N}
    (hb : ContourEvent.port ⟨b, false⟩ ∈ targetsOf T G color v w side)
    (hc : ContourEvent.port ⟨c, false⟩ ∈ targetsOf T G color v w side)
    (hlt : (targetsOf T G color v w side).idxOf (.port ⟨b, false⟩) <
      (targetsOf T G color v w side).idxOf (.port ⟨c, false⟩)) :
    (traceRanks T G color).idxOf c ≤ (traceRanks T G color).idxOf b := by
  have hpw : (targetsOf T G color v w side).Pairwise (fun x y => ∀ b c : Arc N,
      x = .port ⟨b, false⟩ → y = .port ⟨c, false⟩ →
        (traceRanks T G color).idxOf c ≤ (traceRanks T G color).idxOf b) := by
    unfold targetsOf
    rw [List.pairwise_map]
    refine (List.pairwise_mergeSort (fun a b c hab hbc => ?_) (fun a b => ?_) _).imp ?_
    · simp only [decide_eq_true_eq] at hab hbc ⊢
      omega
    · simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega
    · intro a b h b' c' hb' hc'
      simp only [ContourEvent.port.injEq, Port.mk.injEq, and_true] at hb' hc'
      subst hb' hc'
      simpa only [decide_eq_true_eq] using h
  exact rel_of_idxOf_lt hpw hb hc hlt b c rfl rfl

/-! ### Validity -/

theorem mem_edgeBlock_tree {v : Fin N} {e : Arc N} (he : T.TreeEdge e) {ev : ContourEvent N} :
    ev ∈ edgeBlock T G color v e ↔ ev = .child e.2 ∨
      ∃ b, T.BackEdge G b ∧ b.2 = v ∧ T.Ancestor e.2 b.1 ∧ ev = .port ⟨b, false⟩ := by
  rw [edgeBlock_tree he, List.mem_append, List.mem_append, List.mem_singleton, mem_targetsOf,
    mem_targetsOf]
  constructor
  · rintro ((⟨b, h₁, h₂, h₃, _, rfl⟩ | rfl) | ⟨b, h₁, h₂, h₃, _, rfl⟩)
    · exact Or.inr ⟨b, h₁, h₂, h₃, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨b, h₁, h₂, h₃, rfl⟩
  · rintro (rfl | ⟨b, h₁, h₂, h₃, rfl⟩)
    · exact Or.inl (Or.inr rfl)
    · cases hcol : color b
      · exact Or.inl (Or.inl ⟨b, h₁, h₂, h₃, hcol, rfl⟩)
      · exact Or.inr ⟨b, h₁, h₂, h₃, hcol, rfl⟩

theorem nodup_edgeBlock (v : Fin N) (e : Arc N) : (edgeBlock T G color v e).Nodup := by
  by_cases he : T.TreeEdge e
  · rw [edgeBlock_tree he, List.nodup_append, List.nodup_append]
    refine ⟨⟨nodup_targetsOf _ _ _, List.nodup_singleton _, fun a ha b hb => ?_⟩,
      nodup_targetsOf _ _ _, fun a ha b hb => ?_⟩
    · obtain ⟨c, -, -, -, -, rfl⟩ := mem_targetsOf.mp ha
      rw [List.mem_singleton] at hb
      subst hb
      simp
    · obtain ⟨c, -, -, -, hc, rfl⟩ := mem_targetsOf.mp hb
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨d, -, -, -, hd, rfl⟩ := mem_targetsOf.mp ha
        intro h
        simp only [ContourEvent.port.injEq, Port.mk.injEq, and_true] at h
        subst h
        rw [hd] at hc
        cases hc
      · rw [List.mem_singleton] at ha
        subst ha
        simp
  · rw [edgeBlock_back he]
    exact List.nodup_singleton _

/-- Events of the blocks of distinct outgoing edges at `v` are distinct. -/
theorem edgeBlock_disjoint (hT : T.IsDFS G) {v : Fin N} {e e' : Arc N} (he : T.Outgoing G v e)
    (he' : T.Outgoing G v e') (hne : e ≠ e') :
    List.Disjoint (edgeBlock T G color v e) (edgeBlock T G color v e') := by
  intro ev h h'
  by_cases ht : T.TreeEdge e <;> by_cases ht' : T.TreeEdge e'
  · rcases (mem_edgeBlock_tree ht).mp h with rfl | ⟨b, -, -, hb, rfl⟩ <;>
      rcases (mem_edgeBlock_tree ht').mp h' with h' | ⟨b', -, -, hb', h'⟩
    · rw [ContourEvent.child.injEq] at h'
      exact hne (Prod.ext (he.1.trans he'.1.symm) h')
    · cases h'
    · cases h'
    · simp only [ContourEvent.port.injEq, Port.mk.injEq, and_true] at h'
      subst h'
      have hc : T.parent e.2 = some v := he.1 ▸ ht
      have hc' : T.parent e'.2 = some v := he'.1 ▸ ht'
      exact hne (Prod.ext (he.1.trans he'.1.symm) (child_unique hT hc hc' hb hb'))
  · rw [edgeBlock_back ht', List.mem_singleton] at h'
    subst h'
    rcases (mem_edgeBlock_tree ht).mp h with h | ⟨b, -, -, -, h⟩
    · cases h
    · simp at h
  · rw [edgeBlock_back ht, List.mem_singleton] at h
    subst h
    rcases (mem_edgeBlock_tree ht').mp h' with h | ⟨b, -, -, -, h⟩
    · cases h
    · simp at h
  · rw [edgeBlock_back ht, List.mem_singleton] at h
    rw [edgeBlock_back ht', List.mem_singleton, h] at h'
    simp only [ContourEvent.port.injEq, Port.mk.injEq, and_true] at h'
    exact hne h'

/-- Part IV, Section 2: "These rules give a rotation at every original vertex." -/
theorem validContourOrder_signed (hT : T.IsDFS G) (color : Coloring N) :
    ValidContourOrder T G (traceOrder T G color) := by
  intro v
  refine ⟨?_, fun event => ?_⟩
  · rw [traceOrder_eq, List.nodup_flatMap]
    refine ⟨fun e _ => nodup_edgeBlock v e,
      (nodup_signedOutgoing color v).pairwise_of_forall_ne fun e he e' he' hne => ?_⟩
    exact edgeBlock_disjoint hT ((mem_signedOutgoing color v e).mp he)
      ((mem_signedOutgoing color v e').mp he') hne
  rw [traceOrder_eq, List.mem_flatMap]
  simp only [mem_signedOutgoing]
  cases event with
  | child w =>
    constructor
    · rintro ⟨e, he, h⟩
      by_cases ht : T.TreeEdge e
      · rcases (mem_edgeBlock_tree ht).mp h with h | ⟨b, -, -, -, h⟩
        · rw [ContourEvent.child.injEq] at h
          rw [h, ← he.1]
          exact ht
        · cases h
      · rw [edgeBlock_back ht, List.mem_singleton] at h
        cases h
    · intro hw
      exact ⟨(v, w), ⟨rfl, Or.inl hw⟩, (mem_edgeBlock_tree (e := (v, w)) hw).mpr (Or.inl rfl)⟩
  | port p =>
    obtain ⟨b, source⟩ := p
    cases source with
    | true =>
      simp only [ite_true]
      constructor
      · rintro ⟨e, he, h⟩
        by_cases ht : T.TreeEdge e
        · rcases (mem_edgeBlock_tree ht).mp h with h | ⟨c, -, -, -, h⟩
          · cases h
          · simp at h
        · rw [edgeBlock_back ht, List.mem_singleton] at h
          simp only [ContourEvent.port.injEq, Port.mk.injEq, and_true] at h
          subst h
          exact ⟨he.2.resolve_left ht, he.1⟩
      · rintro ⟨hb, hbv⟩
        refine ⟨b, ⟨hbv, Or.inr hb⟩, ?_⟩
        rw [edgeBlock_back (not_treeEdge_of_backEdge hT hb)]
        exact List.mem_singleton_self _
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      constructor
      · rintro ⟨e, he, h⟩
        by_cases ht : T.TreeEdge e
        · rcases (mem_edgeBlock_tree ht).mp h with h | ⟨c, hc, hcv, -, h⟩
          · cases h
          · simp only [ContourEvent.port.injEq, Port.mk.injEq, and_true] at h
            subst h
            exact ⟨hc, hcv⟩
        · rw [edgeBlock_back ht, List.mem_singleton] at h
          simp at h
      · rintro ⟨hb, hbv⟩
        have hvb : T.Ancestor v b.1 := hbv ▸ ancestor_of_backEdge hb
        have hne : v ≠ b.1 := hbv ▸ ne_of_backEdge hb
        obtain ⟨y, hy, hyb⟩ := exists_child_of_ancestor hvb hne
        exact ⟨(v, y), ⟨rfl, Or.inl hy⟩, (mem_edgeBlock_tree (e := (v, y)) hy).mpr (Or.inr ⟨b, hb, hbv, hyb, rfl⟩)⟩

/-! ### Colors and the order of fork edges -/

/-- The block of an outgoing edge is a contiguous part of the local order. -/
theorem edgeBlock_infix {v : Fin N} {e : Arc N} (he : T.Outgoing G v e) :
    edgeBlock T G color v e <:+: traceOrder T G color v := by
  rw [traceOrder_eq]
  exact List.infix_of_mem_flatten
    (List.mem_map_of_mem ((mem_signedOutgoing color v e).mpr he))

/-- Part IV, Section 2: the contour color of a back edge in the signed contour is its own
color, since `L_e` precedes `child w` and `R_e` follows it. -/
theorem contourColor_signed (hT : T.IsDFS G) (color : Coloring N) {b : Arc N}
    (hb : T.BackEdge G b) : contourColor T (traceOrder T G color) b = color b := by
  obtain ⟨w, hw, hwb⟩ := exists_child_of_ancestor (ancestor_of_backEdge hb) (ne_of_backEdge hb)
  have he : T.Outgoing G b.2 (b.2, w) := ⟨rfl, Or.inl hw⟩
  have hO := validContourOrder_signed hT color
  obtain ⟨off, hin, -⟩ := idxOf_of_infix (hO b.2).1 (edgeBlock_infix (color := color) he)
  have hblk : edgeBlock T G color b.2 (b.2, w) = targetsOf T G color b.2 w .left ++
      [.child w] ++ targetsOf T G color b.2 w .right := edgeBlock_tree (e := (b.2, w)) hw
  have hcB : ContourEvent.child w ∈ edgeBlock T G color b.2 (b.2, w) :=
    (mem_edgeBlock_tree (e := (b.2, w)) hw).mpr (Or.inl rfl)
  have htB : ContourEvent.port ⟨b, false⟩ ∈ edgeBlock T G color b.2 (b.2, w) :=
    (mem_edgeBlock_tree (e := (b.2, w)) hw).mpr (Or.inr ⟨b, hb, rfl, hwb, rfl⟩)
  refine color_eq_of_iff (contourColor_eq_left_iff hT hw hwb) ?_
  rw [hin _ hcB, hin _ htB, Nat.add_lt_add_iff_left, hblk]
  have hcL : ContourEvent.child w ∉ targetsOf T G color b.2 w .left := by
    intro h
    obtain ⟨c, -, -, -, -, h⟩ := mem_targetsOf.mp h
    cases h
  rw [List.append_assoc, List.singleton_append, List.idxOf_append_of_notMem hcL,
    List.idxOf_cons_self]
  cases hcol : color b
  · have htL : ContourEvent.port ⟨b, false⟩ ∈ targetsOf T G color b.2 w .left :=
      port_mem_targetsOf.mpr ⟨hb, rfl, hwb, hcol⟩
    rw [List.idxOf_append_of_mem htL]
    exact iff_of_true rfl (by simpa using List.idxOf_lt_length_of_mem htL)
  · have htL : ContourEvent.port ⟨b, false⟩ ∉ targetsOf T G color b.2 w .left := by
      intro h
      rw [(port_mem_targetsOf.mp h).2.2.2] at hcol
      cases hcol
    rw [List.idxOf_append_of_notMem htL, List.idxOf_cons_ne _ (by simp)]
    exact iff_of_false (by simp) (by omega)

theorem outEvent_mem_edgeBlock (v : Fin N) (e : Arc N) :
    outEvent T e ∈ edgeBlock T G color v e := by
  unfold outEvent
  split_ifs with ht
  · exact (mem_edgeBlock_tree ht).mpr (Or.inl rfl)
  · rw [edgeBlock_back ht]
    exact List.mem_singleton_self _

/-- At a fork, the events of distinct outgoing edges come in the signed order of the edges. -/
theorem outEvent_lt_iff_signed (hT : T.IsDFS G) {v : Fin N} {e f : Arc N}
    (he : T.Outgoing G v e) (hf : T.Outgoing G v f) (hef : e ≠ f) :
    (traceOrder T G color v).idxOf (outEvent T e) <
        (traceOrder T G color v).idxOf (outEvent T f) ↔
      (selected T G color v).idxOf e < (selected T G color v).idxOf f := by
  have hnd := ((validContourOrder_signed hT color) v).1
  rw [traceOrder_eq] at hnd ⊢
  have he' := (mem_signedOutgoing color v e).mpr he
  have hf' := (mem_signedOutgoing color v f).mpr hf
  constructor
  · intro h
    rcases idxOf_lt_or_gt he' hef with h' | h'
    · exact h'
    · exact absurd (idxOf_flatMap_lt hnd hf' he' h' (outEvent_mem_edgeBlock v f)
        (outEvent_mem_edgeBlock v e)) (Nat.lt_asymm h)
  · intro h
    exact idxOf_flatMap_lt hnd he' hf' h (outEvent_mem_edgeBlock v e)
      (outEvent_mem_edgeBlock v f)

/-! ### Source ranks -/

/-- The edge of a source port. -/
def sourceEdge (p : Port N) : Option (Arc N) := if p.source then some p.edge else none

omit [Routing N] in
theorem sourceEdge_inj (p q : Port N) (b : Arc N) (hp : sourceEdge p = some b)
    (hq : sourceEdge q = some b) : p = q := by
  obtain ⟨p, sp⟩ := p
  obtain ⟨q, sq⟩ := q
  cases sp <;> cases sq <;> simp_all [sourceEdge]

theorem traceEnumeration_eq (color : Coloring N) : ∀ (k : ℕ) (v : Fin N),
    traceEnumeration T G color k v =
      (vertexContour (traceOrder T G color) k v).filterMap sourceEdge
  | 0, v => by simp [traceEnumeration, vertexContour]
  | k + 1, v => by
    rw [vertexContour_succ, traceOrder_eq, List.flatMap_assoc, List.filterMap_flatMap,
      traceEnumeration]
    refine List.flatMap_congr fun e _ => ?_
    by_cases ht : T.TreeEdge e
    · have hnil : ∀ side, ((targetsOf T G color v e.2 side).flatMap
          (expand (vertexContour (traceOrder T G color) k))).filterMap sourceEdge = [] := by
        intro side
        refine List.filterMap_eq_nil_iff.mpr fun a ha => ?_
        obtain ⟨ev, hev, ha⟩ := List.mem_flatMap.mp ha
        obtain ⟨c, -, -, -, -, rfl⟩ := mem_targetsOf.mp hev
        rw [expand, List.mem_singleton] at ha
        subst ha
        rfl
      simp only [ht, ↓reduceIte]
      rw [edgeBlock_tree ht, List.flatMap_append, List.flatMap_append, List.filterMap_append,
        List.filterMap_append, hnil, hnil, List.flatMap_singleton, traceEnumeration_eq color k e.2]
      simp [expand]
    · simp only [ht, ↓reduceIte]
      rw [edgeBlock_back ht]
      simp [expand, sourceEdge]

/-- Part IV, Section 2: "the source ranks used to build the lists are exactly the order of the
source ports in W." -/
theorem traceRanks_eq (color : Coloring N) :
    traceRanks T G color =
      (contourWord T (traceOrder T G color)).filterMap sourceEdge := by
  unfold traceRanks contourWord
  rw [List.filterMap_flatMap]
  exact List.flatMap_congr fun r _ => traceEnumeration_eq color (N + 1) r

theorem rank_lt_iff (hT : T.IsDFS G) (color : Coloring N) {b c : Arc N} (hb : T.BackEdge G b)
    (hc : T.BackEdge G c) :
    (traceRanks T G color).idxOf b < (traceRanks T G color).idxOf c ↔
      (contourWord T (traceOrder T G color)).idxOf (⟨b, true⟩ : Port N) <
        (contourWord T (traceOrder T G color)).idxOf (⟨c, true⟩ : Port N) := by
  have hO := validContourOrder_signed hT color
  rw [traceRanks_eq]
  exact (idxOf_filterMap_lt_iff sourceEdge_inj ((mem_contourWord hT hO _).mpr hb)
    ((mem_contourWord hT hO _).mpr hc) rfl rfl).symm

/-! ### Edge blocks in the word -/

/-- The ports of the block `L_e W(w) R_e` of an outgoing edge `e`. -/
noncomputable def edgeBlockWord (T : Forest N) (G : SimpleGraph (Fin N)) (color : Coloring N)
    (v : Fin N) (e : Arc N) : List (Port N) :=
  (edgeBlock T G color v e).flatMap
    (expand (subtreeWord T (traceOrder T G color)))

/-- Part IV, Section 2: "For a tree edge e=(v,w), its whole block L_e W(w) R_e is
contiguous." -/
theorem edgeBlockWord_infix (hT : T.IsDFS G) {v : Fin N} {e : Arc N}
    (he : T.Outgoing G v e) :
    edgeBlockWord T G color v e <:+: contourWord T (traceOrder T G color) := by
  have hO := validContourOrder_signed hT color
  refine List.IsInfix.trans ?_ (subtreeWord_infix hT hO v)
  rw [subtreeWord_eq hT hO v, traceOrder_eq, List.flatMap_assoc]
  exact List.infix_of_mem_flatten
    (List.mem_map_of_mem ((mem_signedOutgoing color v e).mpr he))

/-- A port in the block of a tree edge `(v, w)` has its home below `w`, or is a target port
at `v` of a back edge from below `w`. -/
theorem mem_edgeBlockWord (hT : T.IsDFS G) {v : Fin N} {e : Arc N} (he : T.TreeEdge e)
    {p : Port N} (hp : p ∈ edgeBlockWord T G color v e) :
    T.Ancestor e.2 (portHome p) ∨
      (p.source = false ∧ p.edge.2 = v ∧ T.Ancestor e.2 p.edge.1) := by
  have hO := validContourOrder_signed hT color
  obtain ⟨ev, hev, hp⟩ := List.mem_flatMap.mp hp
  rcases (mem_edgeBlock_tree he).mp hev with rfl | ⟨b, -, hbv, hb, rfl⟩
  · exact Or.inl ((mem_subtreeWord hT hO _ _).mp hp).2
  · rw [expand, List.mem_singleton] at hp
    subst hp
    exact Or.inr ⟨rfl, hbv, hb⟩



variable {N : ℕ} [Routing N] {T : Forest N} {G : SimpleGraph (Fin N)} {color : Coloring N}

theorem alternatingIndices_comm {a b c d : ℕ} :
    AlternatingIndices a b c d ↔ AlternatingIndices c d a b := by
  unfold AlternatingIndices
  omega

omit [Routing N] in
/-- Two port pairs separated by a contiguous subword do not alternate. "In all cases one pair
is in a contiguous subword that contains neither port of the other, which excludes alternation." -/
theorem not_alternating_of_infix {W S : List (Port N)} (hnd : W.Nodup) (hS : S <:+: W)
    {x y p q : Port N} (hx : x ∈ S) (hy : y ∈ S) (hp : p ∈ W) (hq : q ∈ W) (hpS : p ∉ S)
    (hqS : q ∉ S) :
    ¬ AlternatingIndices (W.idxOf p) (W.idxOf q) (W.idxOf x) (W.idxOf y) ∧
      ¬ AlternatingIndices (W.idxOf x) (W.idxOf y) (W.idxOf p) (W.idxOf q) := by
  obtain ⟨off, hin, hout⟩ := idxOf_of_infix hnd hS
  have h₁ := hin x hx
  have h₂ := hin y hy
  have h₃ := List.idxOf_lt_length_of_mem hx
  have h₄ := List.idxOf_lt_length_of_mem hy
  have h₅ := hout p hp hpS
  have h₆ := hout q hq hqS
  unfold AlternatingIndices
  omega

omit [Routing N] in
/-- The ports of a pair that is not a back edge are absent from the word, so they cannot
alternate with anything. -/
theorem not_alternating_of_not_mem {W : List (Port N)} {p q x y : Port N} (hp : p ∉ W)
    (hq : q ∉ W) :
    ¬ AlternatingIndices (W.idxOf p) (W.idxOf q) (W.idxOf x) (W.idxOf y) := by
  rw [List.idxOf_eq_length hp, List.idxOf_eq_length hq]
  have := List.idxOf_le_length (l := W) (a := x)
  have := List.idxOf_le_length (l := W) (a := y)
  unfold AlternatingIndices
  omega

omit [Routing N] in
/-- Part IV, Section 2: "At the lowest common ancestor v of two sources, the order of their
source ports is the order of their distinct outgoing fork edges at v. If a source is v itself,
we use the corresponding back edge as that outgoing fork edge." Below a common ancestor `w` of the
two sources, and above `w` for both heads, such a fork exists. -/
theorem exists_fork (hT : T.IsDFS G) {b c : Arc N} (hbc : b ≠ c) (hb : T.BackEdge G b)
    (hc : T.BackEdge G c) {w : Fin N} (hwb : T.Ancestor w b.1) (hwc : T.Ancestor w c.1)
    (hbw : T.depth b.2 < T.depth w) (hcw : T.depth c.2 < T.depth w) :
    ∃ v e f, T.Outgoing G v e ∧ T.Outgoing G v f ∧ e ≠ f ∧ b ∈ T.returns G e ∧
      c ∈ T.returns G f := by
  classical
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun a => T.Ancestor a b.1 ∧ T.Ancestor a c.1)) T.depth
    ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwb, hwc⟩⟩
  obtain ⟨-, hvb, hvc⟩ := Finset.mem_filter.mp hv
  have hwv := hmax w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwb, hwc⟩)
  obtain ⟨e, he, hbe⟩ := exists_outgoing_returns hb hvb (by omega)
  obtain ⟨f, hf, hcf⟩ := exists_outgoing_returns hc hvc (by omega)
  refine ⟨v, e, f, he, hf, ?_, hbe, hcf⟩
  rintro rfl
  obtain ⟨-, ⟨heb, rfl⟩ | ⟨ht, hyb, -⟩⟩ := hbe
  · obtain ⟨-, ⟨-, rfl⟩ | ⟨ht, -, -⟩⟩ := hcf
    · exact hbc rfl
    · exact not_treeEdge_of_backEdge hT heb ht
  · obtain ⟨-, ⟨hec, rfl⟩ | ⟨-, hyc, -⟩⟩ := hcf
    · exact not_treeEdge_of_backEdge hT hec ht
    · have := hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyb, hyc⟩)
      rw [depth_of_parent hT ht, he.1] at this
      omega

/-- Part IV, Section 4, paths sharing an edge with `h(u1)>h(u2)`: "Both possibilities
contradict Lemma (A)." -/
theorem not_alternating_deeper (hT : T.IsDFS G) (hFC : T.ForkConstraints G color)
    (hWA : T.WeakAlignment G color) {b c : Arc N} (hbc : b ≠ c) (hb : T.BackEdge G b)
    (hc : T.BackEdge G c) {w : Fin N} (hw : T.parent w = some b.2) (hwb : T.Ancestor w b.1)
    (hwc : T.Ancestor w c.1) (hd : T.depth c.2 < T.depth b.2) :
    ¬ AlternatingIndices ((contourWord T (traceOrder T G color)).idxOf ⟨b, true⟩)
      ((contourWord T (traceOrder T G color)).idxOf ⟨b, false⟩)
      ((contourWord T (traceOrder T G color)).idxOf ⟨c, true⟩)
      ((contourWord T (traceOrder T G color)).idxOf ⟨c, false⟩) := by
  have hO := validContourOrder_signed hT color
  have hdw := depth_of_parent hT hw
  obtain ⟨v, e, f, he, hf, hef, hbe, hcf⟩ := exists_fork hT hbc hb hc hwb hwc (by omega)
    (by omega)
  refine (not_alternating_iff hT hO hb hc hw hwb hwc hd).mpr ?_
  rw [contourColor_signed hT color hb, source_lt_iff hT hO he hf hef hbe hcf,
    outEvent_lt_iff_signed hT he hf hef]
  exact (forkOrderA_proved N G T color hT hFC hWA v e f b c he hf hef hbe hcf hd).symm

/-- In the signed contour, a target port of color `L` comes before every source port below the
child block, and one of color `R` comes after. -/
theorem target_source_order (hT : T.IsDFS G) {b c : Arc N} (hb : T.BackEdge G b)
    (hc : T.BackEdge G c) {w : Fin N} (hw : T.parent w = some b.2) (hwb : T.Ancestor w b.1)
    (hwc : T.Ancestor w c.1) :
    (color b = .left → (contourWord T (traceOrder T G color)).idxOf ⟨b, false⟩ <
        (contourWord T (traceOrder T G color)).idxOf ⟨c, true⟩) ∧
      (color b = .right → (contourWord T (traceOrder T G color)).idxOf ⟨c, true⟩ <
        (contourWord T (traceOrder T G color)).idxOf ⟨b, false⟩) := by
  have hO := validContourOrder_signed hT color
  have hL : color b = .left ↔ (traceOrder T G color b.2).idxOf (.port ⟨b, false⟩) <
      (traceOrder T G color b.2).idxOf (.child w) := by
    rw [← contourColor_signed hT color hb]
    exact contourColor_eq_left_iff hT hw hwb
  have htO : ContourEvent.port ⟨b, false⟩ ∈ traceOrder T G color b.2 :=
    (mem_order_port hO).mpr ⟨hb, portHome_target b⟩
  have hwO : ContourEvent.child w ∈ traceOrder T G color b.2 := (mem_order_child hO).mpr hw
  have hs : (⟨c, true⟩ : Port N) ∈ expand (subtreeWord T (traceOrder T G color))
      (.child w) := (mem_subtreeWord hT hO w _).mpr ⟨hc, by rw [portHome_source]; exact hwc⟩
  have ht : (⟨b, false⟩ : Port N) ∈ expand (subtreeWord T (traceOrder T G color))
      (.port ⟨b, false⟩) := List.mem_singleton_self _
  refine ⟨fun h => idxOf_lt_of_order hT hO htO hwO (hL.mp h) ht hs, fun h => ?_⟩
  have hnot : ¬ (traceOrder T G color b.2).idxOf (.port ⟨b, false⟩) <
      (traceOrder T G color b.2).idxOf (.child w) := by
    rw [← hL, h]
    simp
  rcases idxOf_lt_or_gt htO (by simp : ContourEvent.port ⟨b, false⟩ ≠ .child w) with h' | h'
  · exact absurd h' hnot
  · exact idxOf_lt_of_order hT hO hwO htO h' hs ht

/-- A target list of the block of `(u, w)` is a contiguous part of the local order at `u`. -/
theorem targetsOf_infix {u w : Fin N} (hw : T.parent w = some u)
    (side : Color) : targetsOf T G color u w side <:+: traceOrder T G color u := by
  refine List.IsInfix.trans ?_ (edgeBlock_infix (e := (u, w)) ⟨rfl, Or.inl hw⟩)
  have hblk : edgeBlock T G color u (u, w) = targetsOf T G color u w .left ++
      [.child w] ++ targetsOf T G color u w .right := edgeBlock_tree (e := (u, w)) hw
  rw [hblk]
  cases side
  · exact ⟨[], [.child w] ++ targetsOf T G color u w .right, by simp⟩
  · exact ⟨targetsOf T G color u w .left ++ [.child w], [], by simp⟩

/-- Part IV, Section 4, equal heads and equal colors: "If their colors agree, their target ports are
in one list on the same side, ordered in reverse order of their source ports. Their four ports
are therefore nested, not alternating." -/
theorem not_alternating_same_side (hT : T.IsDFS G) {b c : Arc N} (hb : T.BackEdge G b)
    (hc : T.BackEdge G c) (hbc : b.2 = c.2) {w : Fin N} (hw : T.parent w = some b.2)
    (hwb : T.Ancestor w b.1) (hwc : T.Ancestor w c.1) (hcol : color b = color c)
    (hlt : (traceOrder T G color b.2).idxOf (.port ⟨b, false⟩) <
      (traceOrder T G color b.2).idxOf (.port ⟨c, false⟩)) :
    ¬ AlternatingIndices ((contourWord T (traceOrder T G color)).idxOf ⟨b, true⟩)
      ((contourWord T (traceOrder T G color)).idxOf ⟨b, false⟩)
      ((contourWord T (traceOrder T G color)).idxOf ⟨c, true⟩)
      ((contourWord T (traceOrder T G color)).idxOf ⟨c, false⟩) := by
  have hO := validContourOrder_signed hT color
  have hw' : T.parent w = some c.2 := hbc ▸ hw
  have htbL : ContourEvent.port ⟨b, false⟩ ∈ targetsOf T G color b.2 w (color b) :=
    port_mem_targetsOf.mpr ⟨hb, rfl, hwb, rfl⟩
  have htcL : ContourEvent.port ⟨c, false⟩ ∈ targetsOf T G color b.2 w (color b) :=
    port_mem_targetsOf.mpr ⟨hc, hbc.symm, hwc, hcol.symm⟩
  -- The target ports come in the order of the target list.
  have htt := idxOf_lt_of_order hT hO ((mem_order_port hO).mpr ⟨hb, portHome_target b⟩)
    ((mem_order_port hO).mpr ⟨hc, by rw [portHome_target]; exact hbc.symm⟩) hlt
    (List.mem_singleton_self _) (List.mem_singleton_self _)
  -- Their source ports come in the reverse order.
  obtain ⟨off, hin, -⟩ := idxOf_of_infix (hO b.2).1 (targetsOf_infix hw (color b))
  rw [hin _ htbL, hin _ htcL, Nat.add_lt_add_iff_left] at hlt
  have hrank := rank_le_of_targetsOf htbL htcL hlt
  have hbc' : b ≠ c := by
    rintro rfl
    exact lt_irrefl _ hlt
  have hsrc : ¬ (contourWord T (traceOrder T G color)).idxOf (⟨b, true⟩ : Port N) <
      (contourWord T (traceOrder T G color)).idxOf ⟨c, true⟩ := fun h => by
    have := (rank_lt_iff hT color hb hc).mpr h
    omega
  have hne : (contourWord T (traceOrder T G color)).idxOf (⟨b, true⟩ : Port N) ≠
      (contourWord T (traceOrder T G color)).idxOf ⟨c, true⟩ := fun h => by
    have := (List.idxOf_inj ((mem_contourWord hT hO _).mpr hb)).mp h
    simp only [Port.mk.injEq, and_true] at this
    exact hbc' this
  have h₁ := target_source_order (color := color) hT hb hb hw hwb hwb
  have h₂ := target_source_order (color := color) hT hb hc hw hwb hwc
  have h₃ := target_source_order (color := color) hT hc hb hw' hwc hwb
  have h₄ := target_source_order (color := color) hT hc hc hw' hwc hwc
  rw [← hcol] at h₃ h₄
  unfold AlternatingIndices
  cases hcb : color b
  · have := h₁.1 hcb
    have := h₂.1 hcb
    have := h₃.1 hcb
    have := h₄.1 hcb
    omega
  · have := h₁.2 hcb
    have := h₂.2 hcb
    have := h₃.2 hcb
    have := h₄.2 hcb
    omega

/-- Part IV, Section 4, equal heads and different colors: "the target of b1 precedes the shared
child block and the target of b2 follows it. Alternation would require the source of b2 to come
before the source of b1, contrary to Lemma (B)." -/
theorem not_alternating_opposite (hT : T.IsDFS G) (hFC : T.ForkConstraints G color)
    (hWA : T.WeakAlignment G color) {b c : Arc N} (hb : T.BackEdge G b) (hc : T.BackEdge G c)
    (hbc : b.2 = c.2) {w : Fin N} (hw : T.parent w = some b.2) (hwb : T.Ancestor w b.1)
    (hwc : T.Ancestor w c.1) (hbL : color b = .left) (hcR : color c = .right) :
    ¬ AlternatingIndices ((contourWord T (traceOrder T G color)).idxOf ⟨b, true⟩)
      ((contourWord T (traceOrder T G color)).idxOf ⟨b, false⟩)
      ((contourWord T (traceOrder T G color)).idxOf ⟨c, true⟩)
      ((contourWord T (traceOrder T G color)).idxOf ⟨c, false⟩) := by
  have hO := validContourOrder_signed hT color
  have hw' : T.parent w = some c.2 := hbc ▸ hw
  have hdw := depth_of_parent hT hw
  have hbc' : b ≠ c := by
    rintro rfl
    rw [hbL] at hcR
    cases hcR
  obtain ⟨v, e, f, he, hf, hef, hbe, hcf⟩ := exists_fork hT hbc' hb hc hwb hwc (by omega)
    (by rw [← hbc]; omega)
  have hidx := forkOrderB_proved N G T color hT hFC hWA v e f b c he hf hef hbe hcf hbc hbL hcR
  have hsrc := (source_lt_iff hT hO he hf hef hbe hcf).mpr
    ((outEvent_lt_iff_signed hT he hf hef).mpr hidx)
  have h₁ := (target_source_order (color := color) hT hb hb hw hwb hwb).1 hbL
  have h₂ := (target_source_order (color := color) hT hc hc hw' hwc hwc).2 hcR
  unfold AlternatingIndices
  omega

/-- Part IV, Section 4, heads strictly comparable. -/
theorem not_alternating_strict (hT : T.IsDFS G) (hFC : T.ForkConstraints G color)
    (hWA : T.WeakAlignment G color) {b c : Arc N} (hbc : b ≠ c) (hb : T.BackEdge G b)
    (hc : T.BackEdge G c) (hcb : T.Ancestor c.2 b.2) (hne : c.2 ≠ b.2) :
    ¬ AlternatingIndices ((contourWord T (traceOrder T G color)).idxOf ⟨b, true⟩)
      ((contourWord T (traceOrder T G color)).idxOf ⟨b, false⟩)
      ((contourWord T (traceOrder T G color)).idxOf ⟨c, true⟩)
      ((contourWord T (traceOrder T G color)).idxOf ⟨c, false⟩) := by
  have hO := validContourOrder_signed hT color
  have hnd := nodup_contourWord hT hO
  have hpW : (⟨c, true⟩ : Port N) ∈ contourWord T (traceOrder T G color) :=
    (mem_contourWord hT hO _).mpr hc
  have hqW : (⟨c, false⟩ : Port N) ∈ contourWord T (traceOrder T G color) :=
    (mem_contourWord hT hO _).mpr hc
  obtain ⟨w, hw, hwb⟩ := exists_child_of_ancestor (ancestor_of_backEdge hb) (ne_of_backEdge hb)
  have hd := depth_lt_of_ancestor hT hcb hne
  have hc2 : ¬ T.Ancestor b.2 c.2 := fun h => hne (ancestor_antisymm hT hcb h)
  by_cases h₁ : T.Ancestor w c.1
  · -- "Now suppose that their paths share an edge."
    exact not_alternating_deeper hT hFC hWA hbc hb hc hw hwb h₁ hd
  by_cases h₂ : T.Ancestor b.2 c.1
  · -- The sources diverge at the head of `b`, or `c` starts there.
    have he : T.Outgoing G b.2 (b.2, w) := ⟨rfl, Or.inl hw⟩
    have hx : (⟨b, true⟩ : Port N) ∈ edgeBlockWord T G color b.2 (b.2, w) :=
      List.mem_flatMap.mpr ⟨.child w, (mem_edgeBlock_tree (e := (b.2, w)) hw).mpr (Or.inl rfl),
        (mem_subtreeWord hT hO w _).mpr ⟨hb, by rw [portHome_source]; exact hwb⟩⟩
    have hy : (⟨b, false⟩ : Port N) ∈ edgeBlockWord T G color b.2 (b.2, w) :=
      List.mem_flatMap.mpr ⟨.port ⟨b, false⟩,
        (mem_edgeBlock_tree (e := (b.2, w)) hw).mpr (Or.inr ⟨b, hb, rfl, hwb, rfl⟩),
        List.mem_singleton_self _⟩
    have hp : (⟨c, true⟩ : Port N) ∉ edgeBlockWord T G color b.2 (b.2, w) := by
      intro h
      rcases mem_edgeBlockWord hT (e := (b.2, w)) hw h with h | ⟨h, -⟩
      · rw [portHome_source] at h
        exact h₁ h
      · cases h
    have hq : (⟨c, false⟩ : Port N) ∉ edgeBlockWord T G color b.2 (b.2, w) := by
      intro h
      rcases mem_edgeBlockWord hT (e := (b.2, w)) hw h with h | ⟨-, h, -⟩
      · rw [portHome_target] at h
        exact hc2 (ancestor_trans (ancestor_of_parent hw) h)
      · exact hne h
    exact (not_alternating_of_infix hnd (edgeBlockWord_infix hT he) hx hy hpW hqW hp hq).2
  · -- The source of `c` lies outside the subtree of the head of `b`.
    have hx : (⟨b, true⟩ : Port N) ∈ subtreeWord T (traceOrder T G color) b.2 :=
      (mem_subtreeWord hT hO _ _).mpr ⟨hb, by rw [portHome_source]; exact ancestor_of_backEdge hb⟩
    have hy : (⟨b, false⟩ : Port N) ∈ subtreeWord T (traceOrder T G color) b.2 :=
      (mem_subtreeWord hT hO _ _).mpr ⟨hb, by rw [portHome_target]; exact ancestor_refl _⟩
    have hp : (⟨c, true⟩ : Port N) ∉ subtreeWord T (traceOrder T G color) b.2 := by
      rw [mem_subtreeWord hT hO, portHome_source]
      exact fun h => h₂ h.2
    have hq : (⟨c, false⟩ : Port N) ∉ subtreeWord T (traceOrder T G color) b.2 := by
      rw [mem_subtreeWord hT hO, portHome_target]
      exact fun h => hc2 h.2
    exact (not_alternating_of_infix hnd (subtreeWord_infix hT hO _) hx hy hpW hqW hp hq).2

/-- Part IV, Section 4, equal heads: "If u1=u2 and the sources diverge immediately, the pairs
lie in disjoint outgoing child blocks." Otherwise the paths share their first edge. -/
theorem not_alternating_same_head (hT : T.IsDFS G) (hFC : T.ForkConstraints G color)
    (hWA : T.WeakAlignment G color) {b c : Arc N} (hbc : b ≠ c) (hb : T.BackEdge G b)
    (hc : T.BackEdge G c) (heq : b.2 = c.2) :
    ¬ AlternatingIndices ((contourWord T (traceOrder T G color)).idxOf ⟨b, true⟩)
      ((contourWord T (traceOrder T G color)).idxOf ⟨b, false⟩)
      ((contourWord T (traceOrder T G color)).idxOf ⟨c, true⟩)
      ((contourWord T (traceOrder T G color)).idxOf ⟨c, false⟩) := by
  have hO := validContourOrder_signed hT color
  have hnd := nodup_contourWord hT hO
  obtain ⟨w, hw, hwb⟩ := exists_child_of_ancestor (ancestor_of_backEdge hb) (ne_of_backEdge hb)
  by_cases hwc : T.Ancestor w c.1
  · have hw' : T.parent w = some c.2 := heq ▸ hw
    by_cases hcol : color b = color c
    · have htb : ContourEvent.port ⟨b, false⟩ ∈ traceOrder T G color b.2 :=
        (mem_order_port hO).mpr ⟨hb, portHome_target b⟩
      rcases idxOf_lt_or_gt htb (by simpa using hbc) (a' := .port ⟨c, false⟩) with h | h
      · exact not_alternating_same_side hT hb hc heq hw hwb hwc hcol h
      · rw [alternatingIndices_comm]
        rw [heq] at h
        exact not_alternating_same_side hT hc hb heq.symm hw' hwc hwb hcol.symm h
    · cases hbL : color b <;> cases hcR : color c <;> rw [hbL, hcR] at hcol
      · exact absurd rfl hcol
      · exact not_alternating_opposite hT hFC hWA hb hc heq hw hwb hwc hbL hcR
      · rw [alternatingIndices_comm]
        exact not_alternating_opposite hT hFC hWA hc hb heq.symm hw' hwc hwb hcR hbL
      · exact absurd rfl hcol
  · -- The sources diverge immediately: `c` is outside the block of `(b.2, w)`.
    have he : T.Outgoing G b.2 (b.2, w) := ⟨rfl, Or.inl hw⟩
    have hpW : (⟨c, true⟩ : Port N) ∈ contourWord T (traceOrder T G color) :=
      (mem_contourWord hT hO _).mpr hc
    have hqW : (⟨c, false⟩ : Port N) ∈ contourWord T (traceOrder T G color) :=
      (mem_contourWord hT hO _).mpr hc
    have hx : (⟨b, true⟩ : Port N) ∈ edgeBlockWord T G color b.2 (b.2, w) :=
      List.mem_flatMap.mpr ⟨.child w, (mem_edgeBlock_tree (e := (b.2, w)) hw).mpr (Or.inl rfl),
        (mem_subtreeWord hT hO w _).mpr ⟨hb, by rw [portHome_source]; exact hwb⟩⟩
    have hy : (⟨b, false⟩ : Port N) ∈ edgeBlockWord T G color b.2 (b.2, w) :=
      List.mem_flatMap.mpr ⟨.port ⟨b, false⟩,
        (mem_edgeBlock_tree (e := (b.2, w)) hw).mpr (Or.inr ⟨b, hb, rfl, hwb, rfl⟩),
        List.mem_singleton_self _⟩
    have hp : (⟨c, true⟩ : Port N) ∉ edgeBlockWord T G color b.2 (b.2, w) := by
      intro h
      rcases mem_edgeBlockWord hT (e := (b.2, w)) hw h with h | ⟨h, -⟩
      · rw [portHome_source] at h
        exact hwc h
      · cases h
    have hq : (⟨c, false⟩ : Port N) ∉ edgeBlockWord T G color b.2 (b.2, w) := by
      intro h
      rcases mem_edgeBlockWord hT (e := (b.2, w)) hw h with h | ⟨-, -, h⟩
      · rw [portHome_target, ← heq] at h
        have := depth_le_of_ancestor hT h
        rw [depth_of_parent hT hw] at this
        omega
      · exact hwc h
    exact (not_alternating_of_infix hnd (edgeBlockWord_infix hT he) hx hy hpW hqW hp hq).2

/-- Part IV, Section 4, incomparable heads: "If the heads are incomparable in the rooted tree,
both pairs occur in disjoint subtree words." -/
theorem not_alternating_incomparable (hT : T.IsDFS G) {b c : Arc N} (hb : T.BackEdge G b)
    (hc : T.BackEdge G c) (h₁ : ¬ T.Ancestor c.2 b.2) (h₂ : ¬ T.Ancestor b.2 c.2) :
    ¬ AlternatingIndices ((contourWord T (traceOrder T G color)).idxOf ⟨b, true⟩)
      ((contourWord T (traceOrder T G color)).idxOf ⟨b, false⟩)
      ((contourWord T (traceOrder T G color)).idxOf ⟨c, true⟩)
      ((contourWord T (traceOrder T G color)).idxOf ⟨c, false⟩) := by
  have hO := validContourOrder_signed hT color
  have hx : (⟨c, true⟩ : Port N) ∈ subtreeWord T (traceOrder T G color) c.2 :=
    (mem_subtreeWord hT hO _ _).mpr ⟨hc, by rw [portHome_source]; exact ancestor_of_backEdge hc⟩
  have hy : (⟨c, false⟩ : Port N) ∈ subtreeWord T (traceOrder T G color) c.2 :=
    (mem_subtreeWord hT hO _ _).mpr ⟨hc, by rw [portHome_target]; exact ancestor_refl _⟩
  have hp : (⟨b, true⟩ : Port N) ∉ subtreeWord T (traceOrder T G color) c.2 := by
    rw [mem_subtreeWord hT hO, portHome_source]
    intro h
    rcases ancestor_total h.2 (ancestor_of_backEdge hb) with h' | h'
    · exact h₁ h'
    · exact h₂ h'
  have hq : (⟨b, false⟩ : Port N) ∉ subtreeWord T (traceOrder T G color) c.2 := by
    rw [mem_subtreeWord hT hO, portHome_target]
    exact fun h => h₁ h.2
  exact (not_alternating_of_infix (nodup_contourWord hT hO) (subtreeWord_infix hT hO _) hx hy
    ((mem_contourWord hT hO _).mpr hb) ((mem_contourWord hT hO _).mpr hb) hp hq).1

/-- Part IV, Section 4: "No two back-edge port pairs alternate in W". -/
theorem nonalternating_signed (hT : T.IsDFS G) (hFC : T.ForkConstraints G color)
    (hWA : T.WeakAlignment G color) :
    Nonalternating (contourWord T (traceOrder T G color)) := by
  have hO := validContourOrder_signed hT color
  intro b c hbc
  by_cases hb : T.BackEdge G b
  swap
  · exact not_alternating_of_not_mem (fun h => hb ((mem_contourWord hT hO _).mp h))
      (fun h => hb ((mem_contourWord hT hO _).mp h))
  by_cases hc : T.BackEdge G c
  swap
  · rw [alternatingIndices_comm]
    exact not_alternating_of_not_mem (fun h => hc ((mem_contourWord hT hO _).mp h))
      (fun h => hc ((mem_contourWord hT hO _).mp h))
  by_cases h₁ : T.Ancestor c.2 b.2
  · by_cases h₂ : c.2 = b.2
    · exact not_alternating_same_head hT hFC hWA hbc hb hc h₂.symm
    · exact not_alternating_strict hT hFC hWA hbc hb hc h₁ h₂
  · by_cases h₃ : T.Ancestor b.2 c.2
    · rw [alternatingIndices_comm]
      exact not_alternating_strict hT hFC hWA (Ne.symm hbc) hc hb h₃
        (fun h => h₁ (h ▸ ancestor_refl _))
    · exact not_alternating_incomparable hT hb hc h₁ h₃



end

theorem valid : FlexSigned := by
  intro N _ G T color hT hFC hWA
  have hO := validContourOrder_signed hT color
  exact ⟨hO,isPortWord hT hO,nonalternating_signed hT hFC hWA⟩

end DFlat.Ram.Flex
