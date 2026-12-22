import DFlat.Intervals
namespace DFlat

/-- A ring's consecutive runs lie alternately in the two complementary color
pairs. Equal labels mean that the exterior joins the runs in one Kempe
component. The noninterleaving condition only excludes *distinct* components. -/
structure Exterior (m : Nat) (owner : Nat → Nat) : Prop where
  parity : ∀ a b, a < b → b < m → owner a = owner b → (b-a)%2 = 0
  nc : ∀ a b c d, a < b → b < c → c < d → d < m →
    owner a = owner c → owner b = owner d → owner a = owner b

/-- Cut k immediately precedes run k. Use links between consecutive
occurrences of each component; using *all* links need not be laminar. -/
def links (m : Nat) (owner : Nat → Nat) (a b : Nat) : Prop :=
  0 < a ∧ a < b ∧ b ≤ m ∧ owner (a-1) = owner (b-1) ∧
    ∀ i, a ≤ i → i+1 < b → owner (a-1) ≠ owner i

variable {m : Nat} {owner p : Nat → Nat} {s z : Row}

theorem Exterior.laminar (h : Exterior m owner) : Laminar m (links m owner) := by
  constructor
  · exact fun g => ⟨g.2.1,g.2.2.1⟩
  · intro a b g
    obtain ⟨ha,hb,hc,he,_⟩ := g
    have := h.parity _ _ (by omega) (by omega) he
    omega
  · intro a b c d g k ac cb
    obtain ⟨ha,hb,hc,he,hmin⟩ := g
    obtain ⟨_,_,hd,hf,_⟩ := k
    apply Nat.le_of_not_gt
    intro bd
    exact hmin (c-1) (by omega) (by omega)
      (h.nc _ _ _ _ (by omega) (by omega) (by omega) (by omega) he hf)

def phase (choose : Row) : Nat → Bool
  | 0 => false
  | i+1 => phase choose i ^^ choose i

theorem Noncrossing.phase_eq (hp : Noncrossing m p) {choose : Row}
    (hc : ∀ a, a < m → choose a = choose (p a)) (a b : Nat)
    (ha : a ≤ b) (hb : b ≤ m) (h : Closed p a b) :
    phase choose a = phase choose b := by
  by_cases e : a = b
  · rw [e]
  cases b with
  | zero => omega
  | succ i =>
    obtain ⟨h1,h2,hl,hr⟩ := hp.split (by omega) (by omega : i < m) h
    have el := hp.phase_eq hc a (p i) h1 (by omega) hl
    have er := hp.phase_eq hc (p i+1) i (by omega) (by omega) hr
    rw [phase, ← er, phase, hc i (by omega), el]
    cases choose (p i) <;> simp
termination_by b
decreasing_by all_goals omega

theorem phase_same {choose : Row}
    (hl : ∀ a b, links m owner a b → phase choose a = phase choose b)
    (i j : Nat) (hij : i ≤ j) (hj : j < m) (h : owner i = owner j) :
    phase choose (i+1) = phase choose (j+1) := by
  by_cases e : i=j
  · rw [e]
  by_cases mid : ∃ k, i < k ∧ k < j ∧ owner i = owner k
  · obtain ⟨k,hik,hkj,hk⟩ := mid
    exact (phase_same hl i k (by omega) (by omega) hk).trans
      (phase_same hl k j (by omega) hj (hk.symm.trans h))
  · apply hl
    refine ⟨by omega,by omega,by omega,by simpa,?_⟩
    intro k hik hkj h'
    exact mid ⟨k,by omega,by omega,by simpa using h'⟩
termination_by j-i
decreasing_by all_goals omega

def jump (m : Nat) (move : Row) (k : Nat) :=
  move (if k = 0 then m-1 else k-1) ^^ move k

/-- Restore vertex decisions by integrating the bit changes along the ring.
The cyclic seam is included even though the first bit is implicit. -/
theorem integrate {choose : Row} (hp : Noncrossing m p)
    (hc : ∀ a, a < m → choose a = choose (p a))
    (closed : ∀ a b, links m owner a b → Closed p a b) :
    ∃ move : Row,
      (∀ i j, i < m → j < m → owner i = owner j → move i = move j) ∧
      ∀ i, i < m → jump m move i = choose i := by
  have he : ∀ a b, links m owner a b → phase choose a = phase choose b :=
    fun a b h => hp.phase_eq hc a b (Nat.le_of_lt h.2.1) h.2.2.1 (closed a b h)
  have seam : phase choose 0 = phase choose m :=
    hp.phase_eq hc 0 m (Nat.zero_le _) (Nat.le_refl _)
      (fun i _ h => ⟨Nat.zero_le _, hp.bound i h⟩)
  refine ⟨fun i => phase choose (i+1), ?_, ?_⟩
  · intro i j hi hj hij
    rcases Nat.le_total i j with a|a
    · exact phase_same he i j a hj hij
    · exact (phase_same he j i a hi hij.symm).symm
  · intro i hi
    unfold jump
    by_cases e : i=0
    · subst i
      simp only [ite_true, Nat.sub_add_cancel (by omega : 1 ≤ m), ← seam]
      simp [phase]
    · simp only [ite_eq_right e, Nat.sub_add_cancel (by omega : 1 ≤ i)]
      rw [phase]
      cases phase choose i <;> simp

/-- Algebraic interface to actual boundary changes. The choice is constant
on each component. It flips the stored edge precisely across a transition. -/
def RunMove (m : Nat) (owner : Nat → Nat) (s z : Row) :=
  ∃ move : Row, (∀ i j, i < m → j < m → owner i = owner j → move i = move j) ∧
    ∀ i, z i = if 0 < i ∧ i < m ∧ jump m move i then !(s i) else s i

theorem exterior_transfer (h : Exterior m owner) (he : m%2=0) :
    ∃ p, Noncrossing m p ∧ ∀ s z, CanSwitch m p s z → RunMove m owner s z := by
  obtain ⟨p,hp,hc⟩ := pair_cuts h.laminar he
  refine ⟨p,hp,?_⟩
  rintro s z ⟨choose,hchoose,hz⟩
  obtain ⟨move,hs,hm⟩ := integrate hp hchoose hc
  refine ⟨move,hs,?_⟩
  intro i
  rw [hz i]
  by_cases hi : i < m
  · rw [hm i hi]
  · simp [hi]

/-- A fixed class has a prescribed parity for its m edge differences.
The first bit is recovered by XOR of this parity and the explicit bits. -/
def restore (m : Nat) (parity : Bool) (s : Row) (i : Nat) : Bool :=
  if i = 0 then phase (fun k => if k = 0 then parity else s k) m else s i

theorem seam_xor (move : Row) (hm : 0 < m) (u : Row) :
    phase (fun i => if i = 0 then u i else (u i ^^ jump m move i)) m =
      (phase u m ^^ jump m move 0) := by
  have pref (n : Nat) : phase (fun i => if i = 0 then u i else (u i ^^ jump m move i)) (n+1) =
      ((phase u (n+1) ^^ move 0) ^^ move n) := by
    induction n with
    | zero => simp [phase]
    | succ n ih =>
      rw [phase, ih, phase.eq_2 u (n+1)]
      simp only [Nat.succ_ne_zero, ite_false, jump, Nat.add_sub_cancel]
      cases move 0 <;> cases move n <;> cases move (n+1) <;>
        cases u (n+1) <;> cases phase u (n+1) <;> rfl
  cases m with
  | zero => omega
  | succ n =>
    rw [pref]
    simp only [jump, ite_true, Nat.add_sub_cancel]
    cases move 0 <;> cases move n <;> cases phase u (n+1) <;> rfl

theorem RunMove.decoded (h : RunMove m owner s z) :
    ∃ move : Row, (∀ i j, i < m → j < m → owner i = owner j → move i = move j) ∧
      ∀ parity i, i < m → restore m parity z i = (restore m parity s i ^^ jump m move i) := by
  obtain ⟨move,hc,hz⟩ := h
  refine ⟨move,hc,?_⟩
  intro parity i hi
  by_cases e : i = 0
  · subst i
    simp only [restore, ite_true]
    refine Eq.trans ?_ (seam_xor move hi (fun k => if k=0 then parity else s k))
    have eq (n : Nat) (hn : n ≤ m) :
        phase (fun k => if k = 0 then parity else z k) n =
        phase (fun k => if k = 0 then (if k = 0 then parity else s k)
          else ((if k = 0 then parity else s k) ^^ jump m move k)) n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [phase, phase, ih (by omega)]
        by_cases en : n = 0
        · simp [en]
        · simp only [ite_eq_right en, hz n, Nat.pos_of_ne_zero en, show n < m by omega, true_and]
          cases jump m move n <;> simp
    exact eq _ (Nat.le_refl _)
  · simp only [restore, ite_eq_right e, hz i, Nat.pos_of_ne_zero e, hi, true_and]
    cases jump m move i <;> simp

/-- At each round the exterior may choose a new component pattern, even
depending on previous moves. The representation of the seed and the three
orientations remains a parameter of this boundary-only game. -/
def BoundaryWins (gs : List Probe.Feasible.Shape) (net : List Probe.Layer) (seed : Nat) :
    Nat → Nat → Prop
  | 0, v => seed.testBit v = true
  | n+1, v =>
    ∃ m pos s, Slot gs m pos ∧
      (v = pos s ∨ source net v = pos s ∨ source net.reverse v = pos s) ∧
      ∀ owner, Exterior m owner → ∃ z, RunMove m owner s z ∧ BoundaryWins gs net seed n (pos z)

theorem Wins.boundary {gs net seed n v} (h : Wins gs net seed n v) (hg : Good gs) :
    BoundaryWins gs net seed n v := by
  induction n generalizing v with
  | zero => exact h
  | succ n ih =>
    rw [Wins] at h
    obtain ⟨m,pos,a,hs,link,hk⟩ := h
    rw [BoundaryWins]
    refine ⟨m,pos,a,hs,link,?_⟩
    intro ext he
    obtain ⟨p,hp,ok⟩ := exterior_transfer he (hs.even hg)
    obtain ⟨b,g,w⟩ := hk p hp
    exact ⟨b,ok a b g,ih w⟩

end DFlat
