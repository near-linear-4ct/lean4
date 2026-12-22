import DFlat.Trace

/-! Colors on the exterior graph. Its vertex type is arbitrary; the boundary
walk may visit a vertex more than once. No drawing is supplied to this layer. -/
namespace DFlat.Outside
open DFlat.Trace

abbrev Color := Fin 4
variable {V : Type} {H : V → V → Prop} {c : V → Color}

def Coloring (H : V → V → Prop) (c : V → Color) :=
  ∀ u v, H u v → c u ≠ c v

def delta (a b : Color) : Nat := a.val ^^^ b.val
def turn (a : Color) : Color := if a = 0 then 0 else ⟨a.val % 3 + 1, by omega⟩
def flipOne (a : Color) : Color := ⟨(a.val ^^^ 1)%4, by omega⟩
def switched (c : V → Color) (take : V → Bool) (v : V) : Color :=
  if take v then flipOne (c v) else c v

theorem delta_ne : ∀ a b : Color, a ≠ b → delta a b = 1 ∨ delta a b = 2 ∨ delta a b = 3 := by
  decide
theorem turn_inj : ∀ a b : Color, turn a = turn b → a = b := by decide
theorem delta_turn : ∀ a b : Color, a ≠ b → delta (turn a) (turn b) = delta a b % 3 + 1 := by
  decide
theorem turn_three : ∀ a : Color, turn (turn (turn a)) = a := by decide

def Sync (H : V → V → Prop) (c : V → Color) (take : V → Bool) :=
  ∀ u v, H u v → delta (c u) (c v) = 1 → take u = take v

private theorem local_proper :
    ∀ (a b : Color) (i j : Bool), a ≠ b → (delta a b = 1 → i = j) →
      (if i then flipOne a else a) ≠ (if j then flipOne b else b) := by decide

theorem switched_proper {take : V → Bool} (hc : Coloring H c) (hs : Sync H c take) :
    Coloring H (switched c take) :=
  fun u v e => local_proper _ _ _ _ (hc _ _ e) (hs u v e)

def diffList (c : V → Color) (es : List (V × V)) : Word :=
  es.map fun (u,v) => delta (c u) (c v)

def Edges (H : V → V → Prop) (es : List (V × V)) :=
  ∀ e ∈ es, H e.1 e.2

/-- A cyclic vertex sequence is given by a start and a list of subsequent
vertices. Always include the last edge returning to the start. -/
def chain (a : V) : List V → V → List (V × V)
  | [], z => [(z,a)]
  | b::rest, z => (z,b)::chain a rest b

theorem chain_length (a z : V) (vs : List V) :
    (chain a vs z).length = vs.length + 1 := by
  induction vs generalizing z <;> simp_all [chain]

theorem chain_xor (c : V → Color) (a z : V) (vs : List V) (x : Nat) :
    (diffList c (chain a vs z)).foldl (· ^^^ ·) x = x ^^^ delta (c z) (c a) := by
  induction vs generalizing z x with
  | nil => rfl
  | cons b vs ih =>
    change (diffList c (chain a vs b)).foldl _ (x ^^^ delta (c z) (c b)) = _
    rw [ih]
    simp [delta, Nat.xor_assoc, ← Nat.xor_assoc (c b).val (c b).val]

variable {es : List (V × V)}
theorem turn_word (hc : Coloring H c) (he : Edges H es) :
    diffList (turn ∘ c) es = rotate (diffList c es) := by
  unfold rotate diffList
  rw [List.map_map]
  apply List.map_congr_left
  rintro ⟨u,v⟩ e
  exact delta_turn _ _ (hc _ _ (he _ e))

theorem turn_proper (hc : Coloring H c) : Coloring H (turn ∘ c) :=
  fun a b hab e => hc a b hab (turn_inj _ _ e)

def relabel (c : V → Color) : Nat → V → Color
  | 0 => c
  | n+1 => turn ∘ relabel c n

theorem relabel_exists (hc : Coloring H c) (he : Edges H es)
    {w : Word} (hr : rotates (diffList c es) w = true) :
    ∃ k, k < 3 ∧ Coloring H (relabel c k) ∧ diffList (relabel c k) es = w := by
  simp only [rotates,Bool.or_eq_true,beq_iff_eq] at hr
  rcases hr with (h | h) | h
  · exact ⟨0,by decide,hc,h⟩
  · exact ⟨1,by decide,turn_proper hc,(turn_word hc he).trans h⟩
  · refine ⟨2,by decide,turn_proper (turn_proper hc),?_⟩
    rw [relabel,relabel, relabel, turn_word (turn_proper hc) he, turn_word hc he, h]

/-- Total number of cuts of the two complementary pairs {0,1} | {2,3}. -/
def cuts (c : V → Color) (es : List (V × V)) :=
  ((diffList c es).filter (· != 1)).length

theorem cut_arity (pat : List Bool) (bits : Row) (i : Nat) :
    ((emit bits i pat).filter (· != 1)).length = arity pat := by
  induction pat generalizing i with
  | nil => rfl
  | cons a rest ih =>
    cases a
    · simp [emit, ih, arity]
    · cases h : bits i <;> simp [emit, h, ih, arity]

/-- The labels on the endpoints of the k-th cut must match the labels
of the two adjacent runs. Equal labels on all edges of difference 1 are
enough to make a decision constant along each bicolored component. -/
def Aligned (c : V → Color) (tag : V → Nat) (m : Nat) (owner : Nat → Nat) :
    Nat → List (V × V) → Prop
  | _, [] => True
  | k, (u,v)::tail =>
    if delta (c u) (c v) = 1 then Aligned c tag m owner k tail
    else tag u = owner (if k=0 then m-1 else k-1) ∧ tag v = owner k ∧
      Aligned c tag m owner (k+1) tail

/-- The geometric interface still to be discharged for plane exteriors.
Quantification over all colorings matters because the solver recolors H. -/
def Noninterleaving (H : V → V → Prop) (es : List (V × V)) : Prop :=
  ∀ c, Coloring H c → ∃ (tag : V → Nat) (owner : Nat → Nat),
    (∀ u v, H u v → delta (c u) (c v) = 1 → tag u = tag v) ∧
    Exterior (cuts c es) owner ∧ Aligned c tag (cuts c es) owner 0 es

end DFlat.Outside
