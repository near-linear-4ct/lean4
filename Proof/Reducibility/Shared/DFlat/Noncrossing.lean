import DFlat.Step

namespace DFlat

/-- A fixed-point-free involution on 0,...,m−1, with no two crossing chords.
The extension beyond this interval is immaterial. -/
structure Noncrossing (m : Nat) (p : Nat → Nat) : Prop where
  bound : ∀ i, i < m → p i < m
  inv : ∀ i, i < m → p (p i) = i
  ne : ∀ i, i < m → p i ≠ i
  planar : ∀ a b c d, a < b → b < c → c < d → d < m → p a = c → p b ≠ d

def Closed (p : Nat → Nat) (a b : Nat) :=
  ∀ v, a ≤ v → v < b → a ≤ p v ∧ p v < b

variable {m : Nat} {p : Nat → Nat}

theorem Noncrossing.split (hp : Noncrossing m p) {a i : Nat}
    (ha : a ≤ i) (hi : i < m) (h : Closed p a (i+1)) :
    a ≤ p i ∧ p i < i ∧ Closed p a (p i) ∧ Closed p (p i+1) i := by
  have h1 := h i ha (by omega)
  have h2 := hp.ne i hi
  have h3 := hp.inv i hi
  have h4 : p i < i := by omega
  refine ⟨h1.1,h4,?_,?_⟩
  · intro v hlow hhigh
    obtain ⟨a1,a2⟩ := h v hlow (by omega)
    have hi' := hp.inv v (by omega)
    refine ⟨a1,?_⟩
    by_cases e : p v = i
    · rw [e] at hi'; omega
    by_cases e' : p v = p i
    · rw [e', h3] at hi'; omega
    apply Nat.lt_of_not_ge
    intro he
    exact hp.planar v (p i) (p v) i hhigh (by omega) (by omega) hi rfl h3
  · intro v hlow hhigh
    obtain ⟨a1,a2⟩ := h v (by omega) (by omega)
    have hi' := hp.inv v (by omega)
    by_cases e : p v = i
    · rw [e] at hi'; omega
    by_cases e' : p v = p i
    · rw [e', h3] at hi'; omega
    have : ¬ p v < p i := by
      intro hc
      exact hp.planar (p v) (p i) v i hc (by omega) hhigh hi hi' h3
    omega

/-- The parity condition on the mate in the enumerator is a consequence
of noncrossing, not an extra premise on the exterior. -/
theorem Noncrossing.even (hp : Noncrossing m p) (a b : Nat)
    (ha : a ≤ b) (hb : b ≤ m) (h : Closed p a b) : (b-a)%2 = 0 := by
  by_cases e : a = b
  · omega
  cases b with
  | zero => omega
  | succ i =>
    obtain ⟨h1,h2,hl,hr⟩ := hp.split (by omega) (by omega : i < m) h
    have el := hp.even a (p i) h1 (by omega) hl
    have er := hp.even (p i+1) i (by omega) (by omega) hr
    omega
termination_by b
decreasing_by all_goals omega

/-- Every pending interval consists of complete pairs. -/
def Ready (m : Nat) (p : Nat → Nat) : Probe.Work → Prop
  | [] => True
  | (i,k)::tail => i < m ∧ 0 < k ∧ 2*k ≤ i+1 ∧
      Closed p (i+1-2*k) (i+1) ∧ Ready m p tail

def Agrees (m : Nat) (p : Nat → Nat) (cs : Probe.Work) :=
  ∀ c ∈ cs, c.1 < m ∧ c.2 < c.1 ∧ p c.1 = c.2

theorem matching_exists (hp : Noncrossing m p) (f : Nat) {w : Probe.Work}
    (h : Ready m p w) : ∃ cs, Matching f w cs ∧ Agrees m p cs := by
  induction f generalizing w with
  | zero => exact ⟨[], .stop _, by simp [Agrees]⟩
  | succ f ih =>
    cases w with
    | nil => exact ⟨[], .done _, by simp [Agrees]⟩
    | cons v tail =>
      obtain ⟨i,k⟩ := v
      rw [Ready] at h
      obtain ⟨hi,hk,hw,hc,htail⟩ := h
      obtain ⟨h1,h2,h3,h4⟩ := hp.split (by omega) hi hc
      have he := hp.even (p i+1) i (by omega) (by omega) h4
      let t := (i-(p i+1))/2
      have ht : t < k := by omega
      have hj : i-(2*t+1) = p i := by omega
      have r : Ready m p (next i k t tail) := by
        unfold next Probe.push
        simp only [hj, beq_iff_eq]
        have lo : Ready m p (if k-1-t = 0 then tail else (p i-1,k-1-t)::tail) := by
          split
          · exact htail
          · rw [Ready]
            refine ⟨by omega, by omega, by omega, ?_, htail⟩
            rwa [show p i-1+1 = p i by omega, show p i-2*(k-1-t) = i+1-2*k by omega]
        split
        · exact lo
        · rw [Ready]
          refine ⟨by omega,by omega,by omega,?_,lo⟩
          rwa [show i-1+1 = i by omega, show i-2*t = p i+1 by omega]
      obtain ⟨cs,hcs,agree⟩ := ih r
      refine ⟨_,.pair ht hcs,?_⟩
      intro c hm
      rcases List.mem_cons.mp hm with rfl|hc
      · exact ⟨hi,by dsimp; omega,hj.symm⟩
      · exact agree c hc

theorem initial_matching (hp : Noncrossing m p) (he : m % 2 = 0) :
    ∃ cs, Matching (m/2) [(m-1,m/2)] cs ∧ Agrees m p cs := by
  by_cases e : m=0
  · subst m; exact ⟨[],.stop _,by simp [Agrees]⟩
  apply matching_exists hp
  rw [Ready]
  refine ⟨by omega,by omega,by omega,?_,trivial⟩
  rw [show m-1+1=m by omega, show m-2*(m/2)=0 by omega]
  exact fun v _ h => ⟨Nat.zero_le _,hp.bound v h⟩

/-- A simultaneous decision at each endpoint, constant on every pair.
Index zero is implicit in the packed representation. -/
def CanSwitch (m : Nat) (p : Nat → Nat) (s z : Row) : Prop :=
  ∃ choose : Row, (∀ a, a < m → choose a = choose (p a)) ∧
    ∀ a, z a = if 0 < a ∧ a < m ∧ choose a then !(s a) else s a

theorem switches_legal {s z : Row} {cs : Probe.Work}
    (hp : Noncrossing m p) (ha : Agrees m p cs) (hz : switches cs s z) :
    CanSwitch m p s z := by
  induction cs generalizing z with
  | nil =>
    change z = s at hz
    subst z
    exact ⟨fun _ => false,by simp,by simp⟩
  | cons c tail ih =>
    obtain ⟨i,j⟩ := c
    have h := ha (i,j) (by simp)
    change i < m ∧ j < i ∧ p i = j at h
    obtain ⟨hi,hj,hij⟩ := h
    have hji := hp.inv i hi
    rw [hij] at hji
    rw [switches] at hz
    obtain ⟨a,hs,hz⟩ := hz
    have ht := ih (fun c h => ha c (List.mem_cons_of_mem _ h)) hs
    rcases hz with rfl|rfl
    · exact ht
    obtain ⟨b,hb,he⟩ := ht
    refine ⟨fun k => if k=i ∨ k=j then !(b k) else b k,?_,?_⟩
    · intro k hk
      have inv := hp.inv k hk
      have eq := hb k hk
      dsimp
      grind
    · intro k
      simp only [toggle]
      rw [he k]
      by_cases ki : k = i
      · subst k
        have h0 : 0 < i := by omega
        by_cases q : b i = true <;> simp [q, hi, h0, Nat.ne_of_gt h0, Nat.ne_of_gt hj] <;> grind
      by_cases kj : k = j
      · subst k
        by_cases e : j = 0
        · simp [e, Nat.ne_of_lt (show 0 < i by omega)]
        · by_cases q : b j = true <;> simp [q, ki, e, Nat.pos_of_ne_zero e, Nat.lt_trans hj hi] <;> grind
      · simp [ki, kj]

/-- A statement independent of the search order: the opponent may give
any mathematical noncrossing perfect matching. -/
def Wins (gs : List Probe.Feasible.Shape) (net : List Probe.Layer) (seed : Nat) :
    Nat → Nat → Prop
  | 0, v => seed.testBit v = true
  | n+1, v =>
    ∃ m pos s, Slot gs m pos ∧
      (v = pos s ∨ source net v = pos s ∨ source net.reverse v = pos s) ∧
      ∀ p, Noncrossing m p → ∃ z, CanSwitch m p s z ∧ Wins gs net seed n (pos z)

theorem Slot.even {gs pos} (h : Slot gs m pos) (hg : Good gs) : m % 2 = 0 := by
  induction h with
  | here => rw [Good] at hg; exact hg.1
  | later _ ih => rw [Good] at hg; exact ih hg.2.2.2

theorem Reach.wins {gs net seed n v} (h : Reach gs net seed n v) (hg : Good gs) :
    Wins gs net seed n v := by
  induction n generalizing v with
  | zero => exact h
  | succ n ih =>
    rw [Reach] at h
    obtain ⟨m,pos,s,hslot,link,moves⟩ := h
    rw [Wins]
    refine ⟨m,pos,s,hslot,link,?_⟩
    intro p hp
    obtain ⟨cs,hcs,ha⟩ := initial_matching hp (hslot.even hg)
    obtain ⟨z,hz,next⟩ := moves cs hcs
    exact ⟨z,switches_legal hp ha hz,ih next⟩

end DFlat
