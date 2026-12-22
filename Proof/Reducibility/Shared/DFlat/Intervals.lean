import DFlat.Noncrossing

/-! Pair cuts around a cyclically alternating boundary. Each requirement
[a,b) is an even interval of cuts on which a coordinated move must have
even parity. Nested requirements may share either endpoint. -/
namespace DFlat

abbrev Requirements := Nat → Nat → Prop

structure Laminar (n : Nat) (R : Requirements) : Prop where
  bounds : ∀ {a b}, R a b → a < b ∧ b ≤ n
  even : ∀ {a b}, R a b → (b-a)%2 = 0
  nest : ∀ {a b c d}, R a b → R c d → a < c → c < b → d ≤ b

def Balanced (R : Requirements) (l r : Nat) : Prop :=
  ∀ a b, R a b → (min r b - max l a)%2 = 0

def Together (R : Requirements) (i j : Nat) : Prop :=
  ∀ a b, R a b → (a ≤ i ∧ i < b ↔ a ≤ j ∧ j < b)

variable {n l r : Nat} {R : Requirements}

private theorem maximal {P : Nat → Prop} {a : Nat} (h : P a)
    (bound : ∀ k, P k → k ≤ n) :
    ∃ b, P b ∧ ∀ k, P k → k ≤ b := by
  by_cases done : ∀ k, P k → k ≤ a
  · exact ⟨a,h,done⟩
  have next : ∃ k, P k ∧ a < k := by
    apply Classical.byContradiction
    intro no
    apply done
    intro k hk
    exact Nat.le_of_not_gt (fun lt => no ⟨k,hk,lt⟩)
  obtain ⟨k,hk,hlt⟩ := next
  have hkn := bound k hk
  exact maximal hk bound
termination_by n-a
decreasing_by omega

/-- Search for the mate of l. If an inner interval begins at j, skip
the longest one. Its even length preserves the parity of the candidate. -/
private theorem seek (hr : Laminar n R) (hb : Balanced R l r)
    (he : (r-l)%2=0) (j : Nat)
    (hj : l < j) (hjr : j ≤ r) (odd : (j-l)%2=1)
    (past : ∀ a b, R a b → l < a → a < j → b ≤ j)
    (front : ∀ a b, R a b → a ≤ l → l < b → j ≤ b) :
    ∃ t, l < t ∧ t < r ∧ (t-l)%2=1 ∧ Together R l t := by
  have hj' : j < r := by omega
  have strict (a b : Nat) (h : R a b) (ha : a ≤ l) (hl : l < b) : j < b := by
    have q := front a b h ha hl
    have hbal := hb a b h
    omega
  by_cases hit : ∃ b, R j b
  · obtain ⟨b,h⟩ := hit
    obtain ⟨v,hv,hmax⟩ := maximal h (fun _ g => (hr.bounds g).2)
    have hjv := (hr.bounds hv).1
    have hlen := hr.even hv
    have hv' := hb _ _ hv
    have hvr : v ≤ r := by omega
    refine seek hr hb he v (by omega) hvr (by omega) ?_ ?_
    · intro a b hab ha hav
      rcases Nat.lt_trichotomy a j with al|eq|ag
      · exact Nat.le_trans (past _ _ hab ha al) (Nat.le_of_lt hjv)
      · exact hmax b (eq ▸ hab)
      · exact hr.nest hv hab ag hav
    · intro a b hab ha hl
      exact hr.nest hab hv (by omega) (strict _ _ hab ha hl)
  · refine ⟨j,hj,hj',odd,?_⟩
    intro a b h
    constructor
    · rintro ⟨ha,hl⟩
      exact ⟨by omega, strict a b h ha hl⟩
    · rintro ⟨ha,hj2⟩
      refine ⟨?_,by omega⟩
      apply Nat.le_of_not_gt
      intro hla
      have hh : a ≠ j := fun e => hit ⟨b,e ▸ h⟩
      have := past _ _ h hla (by omega)
      omega
termination_by r-j
decreasing_by omega

theorem find_partner (hr : Laminar n R) (hb : Balanced R l r)
    (hlt : l < r) (he : (r-l)%2=0) :
    ∃ t, l < t ∧ t < r ∧ (t-l)%2=1 ∧ Together R l t :=
  seek hr hb he (l+1) (by omega) (by omega) (by omega)
    (fun _ _ _ _ _ => by omega) (fun _ _ _ _ _ => by omega)

theorem balanced_split {j : Nat} (hr : Laminar n R) (hb : Balanced R l r)
    (hl : l < j) (hj : j < r) (odd : (j-l)%2=1) (ht : Together R l j) :
    Balanced R (l+1) j ∧ Balanced R (j+1) r := by
  constructor <;> intro a b h
  all_goals
    have := hr.even h
    have hpos := (hr.bounds h).1
    have hbal := hb a b h
    have hsame := ht a b h
    omega

/-- A matching on a subinterval; values outside the interval are ignored. -/
structure OnInterval (R : Requirements) (l r : Nat) (p : Nat → Nat) : Prop where
  closed : Closed p l r
  inv : ∀ i, l ≤ i → i < r → p (p i) = i
  ne : ∀ i, l ≤ i → i < r → p i ≠ i
  same : ∀ i, l ≤ i → i < r → Together R i (p i)
  planar : ∀ a c, l ≤ a → a < c → c < p a → c < r → p a < p c → False

private def glue (l j : Nat) (p q : Nat → Nat) (x : Nat) : Nat :=
  if x=l then j else if x=j then l else if x<j then p x else q x

private theorem join {j : Nat} {p q : Nat → Nat}
    (hl : l < j) (hj : j < r) (ht : Together R l j)
    (hp : OnInterval R (l+1) j p) (hq : OnInterval R (j+1) r q) :
    OnInterval R l r (glue l j p q) := by
  have left (i : Nat) (h : l+1 ≤ i) (g : i < j) : glue l j p q i = p i := by
    simp [glue, g, show i≠l by omega,show i≠j by omega]
  have right (i : Nat) (h : j+1 ≤ i) : glue l j p q i = q i := by
    simp [glue, show ¬i<j by omega, show i≠l by omega,show i≠j by omega]
  have l0 : glue l j p q l = j := by simp [glue]
  have j0 : glue l j p q j = l := by simp [glue,Nat.ne_of_gt hl]
  have bound (i : Nat) (a : l ≤ i) (b : i < r) :
      (i=l ∧ glue l j p q i=j) ∨ (i=j ∧ glue l j p q i=l) ∨
      (l < i ∧ i < j ∧ l < glue l j p q i ∧ glue l j p q i < j) ∨
      (j < i ∧ j < glue l j p q i ∧ glue l j p q i < r) := by
    by_cases e : i=l
    · exact Or.inl ⟨e,e.symm ▸ l0⟩
    by_cases g : i=j
    · exact Or.inr (Or.inl ⟨g,g.symm ▸ j0⟩)
    by_cases k : i<j
    · rw [left i (by omega) k]
      have := hp.closed i (by omega) k
      omega
    · rw [right i (by omega)]
      have := hq.closed i (by omega) b
      omega
  constructor
  · intro i a b
    have := bound i a b
    omega
  · intro i a b
    rcases bound i a b with ⟨rfl,e⟩|⟨rfl,e⟩|⟨u,v,w,x⟩|⟨u,v,w⟩
    · rwa [e]
    · rwa [e]
    · rw [left _ (by omega) x, left i (by omega) v, hp.inv i (by omega) v]
    · rw [right _ (by omega : j+1 ≤ glue l j p q i), right i (by omega), hq.inv i (by omega) b]
  · intro i a b
    rcases bound i a b with h|h|⟨u,v,_⟩|⟨u,_⟩
    · omega
    · omega
    · rw [left i (by omega) v]; exact hp.ne _ (by omega) v
    · rw [right i (by omega)]; exact hq.ne _ (by omega) b
  · intro i a b
    rcases bound i a b with ⟨rfl,e⟩|⟨rfl,e⟩|⟨u,v,_⟩|⟨u,_⟩
    · rw [e]; exact ht
    · rw [e]; exact fun _ _ g => (ht _ _ g).symm
    · rw [left i (by omega) v]; exact hp.same _ (by omega) v
    · rw [right i (by omega)]; exact hq.same _ (by omega) b
  · intro a c ha hac hc hcr hpc
    have h1 := bound a ha (by omega)
    have h2 := bound c (by omega) hcr
    by_cases h : c<j
    · have al : l<a := by omega
      rw [left a (by omega) (by omega)] at hc hpc
      rw [left c (by omega) h] at hpc
      exact hp.planar a c (by omega) hac hc h hpc
    · have aj : j<a := by omega
      rw [right a (by omega)] at hc hpc
      rw [right c (by omega)] at hpc
      exact hq.planar a c (by omega) hac hc hcr hpc

theorem pair_interval {l r : Nat} (hr : Laminar n R) (hb : Balanced R l r)
    (he : (r-l)%2=0) : ∃ p, OnInterval R l r p := by
  by_cases h : l < r
  · obtain ⟨j,hl,hj,odd,ht⟩ := find_partner hr hb h he
    obtain ⟨h1,h2⟩ := balanced_split hr hb hl hj odd ht
    obtain ⟨p,hp⟩ := pair_interval hr h1 (by omega)
    obtain ⟨q,hq⟩ := pair_interval hr h2 (by omega)
    exact ⟨_,join hl hj ht hp hq⟩
  · refine ⟨id,?_⟩
    constructor <;> first | (unfold Closed; intros; omega) | (intros; omega)
termination_by r-l
decreasing_by all_goals omega

/-- A common planar pairing exists for all the interval constraints.
No triangulation or maximality of the exterior is assumed. -/
theorem pair_cuts (hr : Laminar n R) (he : n%2=0) :
    ∃ p, Noncrossing n p ∧ ∀ a b, R a b → Closed p a b := by
  have hbal : Balanced R 0 n := by
    intro a b h
    simpa [Nat.min_eq_right (hr.bounds h).2] using hr.even h
  obtain ⟨p,hp⟩ := pair_interval hr hbal (by simpa)
  refine ⟨p,⟨fun i h => (hp.closed i (Nat.zero_le _) h).2,
    fun i h => hp.inv i (Nat.zero_le _) h,fun i h => hp.ne i (Nat.zero_le _) h,?_⟩,?_⟩
  · intro a b c d hab hbc hcd hd e f
    exact hp.planar a b (Nat.zero_le _) hab (by omega) (by omega) (by omega)
  · intro a b h i ha hb
    exact (hp.same i (Nat.zero_le _) (Nat.lt_of_lt_of_le hb (hr.bounds h).2) a b h).mp ⟨ha,hb⟩

end DFlat
