import RamTriangulated
import DFlat.Plane.Exact

/-! Sparsity of arbitrary vertex subsets of a spherical map. Restrict the
edge mask to a chosen set S. Its boundary together with one bit per active
dual region encodes the mask. Every active region has at least three
boundary darts, and each edge of S pays for at most two darts. -/
namespace DFlat.Plane.Rotation.Sparse
open Classical
noncomputable section
variable {n e f : ℕ} (G : Rotation n e f) (S : Finset (Fin e))

abbrev Label := { y : Bits (f+1) // ∀ i, i ∉ S → G.cut y i = false }

def tag (a : Dart e) : Label G S → Bool := fun y => y.1 (G.face a)

def Cross (a : Dart e) := tag G S a ≠ tag G S (rev a)

def active := (Finset.univ.filter (Cross G S)).image (tag G S)

theorem cross_mem {a : Dart e} (p : Cross G S a) : a.1 ∈ S := by
  by_contra ha
  apply p
  funext y
  have eq := y.2 _ ha
  unfold cut at eq
  rw [across_rev _ a] at eq
  exact (show ∀ a b : Bool, (a ^^ b) = false → a = b by decide) _ _ eq

theorem active_of {a : Dart e} (p : Cross G S a) : tag G S a ∈ active G S :=
  Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩,rfl⟩

theorem cross_rev {a} (p : Cross G S a) : Cross G S (rev a) := by
  unfold Cross
  rw [rev_rev]
  exact Ne.symm p

def border (z : Label G S → Bool) :=
  Finset.univ.filter fun a => tag G S a = z ∧ tag G S (rev a) ≠ z

theorem other (z : Label G S → Bool) {a : Dart e}
    (ha : (tag G S a = z) ≠ (tag G S (rev a) = z)) :
    ∃ b, G.tail b = G.tail a ∧ b ≠ a ∧ ((tag G S b = z) ≠ (tag G S (rev b) = z)) := by
  by_contra missing
  apply ha
  suffices ∀ b, Orbit (fun x => G.step (rev x)) (G.step (rev a)) b →
      G.tail b = G.tail a ∧ (tag G S b = z) = (tag G S (rev a) = z) from
    (this a (G.rotation _ _ (by simp [G.follows]))).2
  intro b p
  have around (x) : tag G S (G.step (rev x)) = tag G S (rev x) := by
    funext y; simp [tag,G.stays]
  induction p with
  | refl => simp [G.follows,around]
  | @next b _ ih =>
    refine ⟨by simp [G.follows,ih.1],?_⟩
    rw [around]
    by_cases eq : b = a
    · rw [eq]
    have k : (tag G S b = z) = (tag G S (rev b) = z) :=
      Classical.byContradiction fun h => missing ⟨b,ih.1,eq,h⟩
    exact k.symm.trans ih.2

theorem oriented (z : Label G S → Bool) {a : Dart e}
    (p : (tag G S a = z) ≠ (tag G S (rev a) = z)) :
    ∃ b ∈ border G S z, b = a ∨ b = rev a := by
  by_cases eq : tag G S a = z
  · exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq,fun h => p (by simp [eq,h])⟩,.inl rfl⟩
  · have h : tag G S (rev a) = z := Classical.byContradiction fun ne => p (by simp [ne,eq])
    exact ⟨rev a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,by rwa [rev_rev]⟩,.inr rfl⟩

theorem three (h : G.Triangulated) (z) (mem : z ∈ active G S) : 3 ≤ (border G S z).card := by
  obtain ⟨a,m,rfl⟩ := Finset.mem_image.mp mem
  have ha := (Finset.mem_filter.mp m).2
  have neq : tag G S (rev a) ≠ tag G S a := Ne.symm ha
  have p : (tag G S a = tag G S a) ≠ (tag G S (rev a) = tag G S a) := by simp [neq]
  obtain ⟨b,b₁,b₂,q⟩ := other G S _ p
  obtain ⟨c,c₁,c₂,r⟩ := other G S (tag G S a) (a:=rev a) (by rw [rev_rev];exact Ne.symm p)
  obtain ⟨x,xm,xe⟩ := oriented G S _ q
  obtain ⟨y,ym,ye⟩ := oriented G S _ r
  have ab : G.tail a ≠ G.tail (rev a) := h.noLoop _
  have ac : c ≠ rev b := by
    intro eq
    have d : G.head b = G.head a := by rw [eq] at c₁;exact c₁
    exact b₂ (h.unique b a b₁ d)
  have ax : a ≠ x := by
    rcases xe with rfl | rfl
    · exact b₂.symm
    · intro eq
      have := congrArg rev eq
      rw [rev_rev] at this
      exact ab (b₁.symm.trans (congrArg G.tail this.symm))
  have ay : a ≠ y := by
    rcases ye with rfl | rfl
    · exact fun eq => ab ((congrArg G.tail eq).trans c₁)
    · intro eq
      have := congrArg rev eq
      rw [rev_rev] at this
      exact c₂ this.symm
  have xy : x ≠ y := by
    have bc : b ≠ c := fun eq => ab (b₁.symm.trans ((congrArg G.tail eq).trans c₁))
    rcases xe with rfl | rfl <;> rcases ye with rfl | rfl
    · exact bc
    · intro eq;apply ac;rw [eq,rev_rev]
    · exact ac.symm
    · intro eq;apply bc;simpa using congrArg rev eq
  have sub : ({a,x,y} : Finset (Dart e)) ⊆ border G S (tag G S a) := by
    have am : a ∈ border G S (tag G S a) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,neq⟩
    exact Finset.insert_subset am (Finset.insert_subset xm (Finset.singleton_subset_iff.mpr ym))
  simpa [ax,ay,xy] using Finset.card_le_card sub

theorem active_bound (h : G.Triangulated) : 3 * (active G S).card ≤ 2 * S.card := by
  let D := Finset.univ.filter (Cross G S)
  have sub : D ⊆ S ×ˢ (Finset.univ : Finset Bool) := by
    intro a ha
    exact Finset.mem_product.mpr ⟨cross_mem G S (Finset.mem_filter.mp ha).2,Finset.mem_univ _⟩
  have lo (z) (hz : z ∈ active G S) : 3 ≤ (D.filter fun a => tag G S a = z).card := by
    apply (three G S h z hz).trans
    apply Finset.card_le_card
    intro a ha
    obtain ⟨_,rfl,ne⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne.symm⟩,rfl⟩
  have count := Finset.sum_fiberwise_of_maps_to
    (s:=D) (t:=active G S) (g:=tag G S)
    (fun a ha => active_of G S (Finset.mem_filter.mp ha).2) (fun _ => 1 : Dart e → ℕ)
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at count
  have lower := Finset.sum_le_sum lo
  rw [count] at lower
  simpa [Nat.mul_comm] using lower.trans (Finset.card_le_card sub)

def extend (z : S → Bool) (i : Fin e) : Bool := if hi : i ∈ S then z ⟨i,hi⟩ else false

theorem encode (h : G.Triangulated) (V : Finset (Fin (n+1)))
    (ends : ∀ a : Dart e, a.1 ∈ S → G.tail a ∈ V) :
    S.card ≤ V.card + (active G S).card := by
  let B := fun (z : S → Bool) (i : V) => G.boundary (extend S z) i.1
  let R := fun z => (⟨B z,z,rfl⟩ : Set.range B)
  let base := fun z => Classical.choose (R z).property
  have same (z) (v) : G.boundary (extend S (base z)) v = G.boundary (extend S z) v := by
    by_cases m : v ∈ V
    · exact congrFun (Classical.choose_spec (R z).property) ⟨v,m⟩
    have out (x : S → Bool) : G.boundary (extend S x) v = false := by
      have zero : (fun i => extend S x i && G.incident (i,false) v) = (fun _ => false) := by
        funext i
        by_cases mi : i ∈ S
        · have ne (b) : G.tail (i,b) ≠ v := fun eq => m (eq ▸ ends (i,b) mi)
          simp [incident,head,rev,ne]
        · simp [extend,mi]
      rw [boundary,zero,parity_zero]
    rw [out,out]
  have exists_label (z) : ∃ y : Label G S, G.cut y.val =
      fun i => extend S z i ^^ extend S (base z) i := by
    obtain ⟨y,eq⟩ := G.even_is_cut h.sphere (fun i => extend S z i ^^ extend S (base z) i)
      (fun v => by rw [G.boundary_add,same];simp)
    exact ⟨⟨y,fun i hi => by rw [eq];simp [extend,hi]⟩,eq⟩
  let Y := fun z => Classical.choose (exists_label z)
  let code := fun z => (B z,fun a : active G S => a.1 (Y z))
  have inj : Function.Injective code := by
    intro x y eq
    have rb : R x = R y := Subtype.ext (congrArg Prod.fst eq)
    have bb : base x = base y := by unfold base;rw [rb]
    have cut : G.cut (Y x).val = G.cut (Y y).val := by
      funext i
      let a : Dart e := (i,false)
      change G.cut _ a.1 = G.cut _ a.1
      unfold Rotation.cut
      rw [across_rev _ a,across_rev _ a]
      change (tag G S a (Y x) ^^ tag G S (rev a) (Y x)) =
        (tag G S a (Y y) ^^ tag G S (rev a) (Y y))
      by_cases edge : Cross G S a
      · have t {d} (p : Cross G S d) : tag G S d (Y x) = tag G S d (Y y) :=
          congrFun (congrArg Prod.snd eq) ⟨_,active_of G S p⟩
        rw [t edge,t (cross_rev G S edge)]
      · have p := not_not.mp edge
        simp [p]
    have ex : G.cut (Y x).val = _ := Classical.choose_spec (exists_label x)
    have ey : G.cut (Y y).val = _ := Classical.choose_spec (exists_label y)
    rw [ex,ey,bb] at cut
    funext i
    simpa [extend,i.property] using Bool.xor_left_inj.mp (congrFun cut i.val)
  have bound := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,← pow_add] at bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

theorem sparse (h : G.Triangulated) (V : Finset (Fin (n+1)))
    (ends : ∀ a : Dart e, a.1 ∈ S → G.tail a ∈ V) : S.card ≤ 3 * V.card := by
  have := encode G S h V ends
  have := active_bound G S h
  omega


def weight (v : Fin (n+1) → ℕ) (i : Fin e) :=
  min (v (G.tail (i,false))) (v (G.tail (i,true)))

theorem layers {α : Type} [Fintype α] (d : α → ℕ) (K : ℕ) (lim : ∀ a, d a ≤ K) :
    (∑ a, d a) = ∑ k ∈ Finset.range K, (Finset.univ.filter fun a => k < d a).card := by
  have one (a) : d a = ∑ k ∈ Finset.range K, if k < d a then 1 else 0 := by
    rw [← Finset.sum_filter]
    have eq : (Finset.range K).filter (fun k => k < d a) = Finset.range (d a) := by
      ext k
      simp only [Finset.mem_filter,Finset.mem_range,and_iff_right_iff_imp]
      exact fun h => h.trans_le (lim a)
    simp [eq]
  calc
    _ = ∑ a, ∑ k ∈ Finset.range K, if k < d a then 1 else 0 :=
      Finset.sum_congr rfl fun a _ => one a
    _ = _ := by rw [Finset.sum_comm];simp

/-- The smaller endpoint is cheap in aggregate, even for highly
nonuniform degrees. This works for arbitrary nonnegative integer scores. -/
theorem weighted (h : G.Triangulated) (v : Fin (n+1) → ℕ) :
    (∑ i, weight G v i) ≤ 3 * ∑ x, v x := by
  let K := ∑ x, v x
  have lim (x) : v x ≤ K := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
  have low (i) : weight G v i ≤ K := (min_le_left _ _).trans (lim _)
  rw [layers _ K low,layers _ K lim,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  apply sparse G _ h
  rintro ⟨i,b⟩ m
  have both := lt_min_iff.mp (Finset.mem_filter.mp m).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by cases b; exact both.1;exact both.2⟩

def degree (x : Fin (n+1)) := (Finset.univ.filter fun d => G.tail d = x).card

theorem total : (∑ x, degree G x) = 2 * e := by
  have eq := Finset.sum_fiberwise (Finset.univ : Finset (Dart e)) G.tail (fun _ => 1 : Dart e → ℕ)
  simpa [degree,Dart,Nat.mul_comm] using eq

theorem min_degree (h : G.Triangulated) :
    (∑ i, weight G (degree G) i) ≤ 6 * e := by
  have v := weighted G h (degree G)
  rw [total] at v
  omega

#print axioms sparse
#print axioms min_degree
end
end DFlat.Plane.Rotation.Sparse
