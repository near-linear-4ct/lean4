import DFlat.Boundary

/-! Specification with no dependence on batch widths, bit positions, or
the generated network. A word records XOR differences on successive
ring edges. Vertex 0 has color zero, up to translating all four colors. -/
namespace DFlat.Trace

abbrev Word := List Nat

structure Patch where
  ring : Nat
  inner : Nat
  edges : List (Nat × Nat)

def closed (w : Word) : Bool := w.foldl (· ^^^ ·) 0 == 0

def colors (w : Word) : List Nat := (w.scanl (· ^^^ ·) 0).dropLast

def proper (g : Patch) (w extra : Word) : Bool :=
  let c := colors w ++ extra
  w.length == g.ring && closed w && extra.length == g.inner &&
  c.all (· < 4) && g.edges.all (fun (a,b) =>
    a < c.length && b < c.length && c[a]! != c[b]!)

def rotate (w : Word) := w.map (fun v => v % 3 + 1)

/-- A set bit in the pattern means an edge between successive runs.
Their order is that of the original ring. -/
def arity (pat : List Bool) := pat.count true

def emit (bits : Row) : Nat → List Bool → Word
  | _, [] => []
  | i, false::xs => 1::emit bits i xs
  | i, true::xs => (if bits i then 3 else 2)::emit bits (i+1) xs

def word (pat : List Bool) (s : Row) : Word :=
  emit (restore (arity pat) (pat.length%2 == 1) s) 0 pat

def rotates (x y : Word) : Bool :=
  x == y || rotate x == y || rotate (rotate x) == y

/-- The player may relabel the three nonzero differences cyclically.
The opponent chooses how runs are joined, then each component may be
switched as a whole. Terminal positions require a proper coloring. -/
def Game (g : Patch) : Nat → Word → Prop
  | 0, w => ∃ extra, proper g w extra = true
  | k+1, w =>
    ∃ pat s, pat.length = g.ring ∧ rotates w (word pat s) = true ∧
      ∀ owner, Exterior (arity pat) owner → ∃ z, RunMove (arity pat) owner s z ∧
        Game g k (word pat z)

def words : Nat → List Word
  | 0 => [[]]
  | r+1 => (words r).flatMap fun w => [1::w,2::w,3::w]

theorem mem_words {r : Nat} {w : Word} :
    w ∈ words r ↔ w.length = r ∧ ∀ x ∈ w, x = 1 ∨ x = 2 ∨ x = 3 := by
  induction r generalizing w with
  | zero => simp [words]; grind
  | succ r ih =>
    cases w with
    | nil => simp [words]
    | cons x xs =>
      simp only [words, List.mem_flatMap, List.mem_cons, List.not_mem_nil, List.cons.injEq,
        List.length_cons, Nat.succ.injEq]
      constructor
      · rintro ⟨u,h,ha⟩
        have := (ih (w := u)).mp h
        grind
      · intro h
        have hx := h.2 x (Or.inl rfl)
        exact ⟨xs, (ih (w := xs)).mpr (by grind), by grind⟩

def Certified (g : Patch) (n : Nat) : Prop :=
  ∀ w : Word, w.length = g.ring → (∀ x ∈ w, x = 1 ∨ x = 2 ∨ x = 3) →
    closed w = true → Game g n w

/-- Agreement only on the explicit bits, with no hypotheses on padding. -/
theorem word_congr {s t : Row} {pat : List Bool}
    (h : ∀ i, 0 < i → i < arity pat → s i = t i) : word pat s = word pat t := by
  have eq (i : Nat) (hi : i < arity pat) :
      restore (arity pat) (pat.length%2 == 1) s i =
      restore (arity pat) (pat.length%2 == 1) t i := by
    unfold restore
    split
    · suffices ∀ n, n ≤ arity pat →
          phase (fun k => if k = 0 then (pat.length%2 == 1) else s k) n =
          phase (fun k => if k = 0 then (pat.length%2 == 1) else t k) n from
        this _ (Nat.le_refl _)
      intro n hn
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [phase, phase, ih (by omega)]
        by_cases e : n=0
        · simp [e]
        · simp [e,h n (by omega) (by omega)]
    · exact h i (by omega) hi
  suffices ∀ xs i, i + arity xs = arity pat →
      emit (restore (arity pat) (pat.length%2 == 1) s) i xs =
      emit (restore (arity pat) (pat.length%2 == 1) t) i xs from
    this pat 0 (Nat.zero_add _)
  intro xs
  induction xs with
  | nil => intros; rfl
  | cons a xs ih =>
    intro i hi
    cases a
    · simp [emit]; apply ih; simpa [arity] using hi
    · have hcount : i + (arity xs + 1) = arity pat := by simpa [arity] using hi
      rw [emit, emit, eq i (by omega), ih _ (by omega)]

end DFlat.Trace
