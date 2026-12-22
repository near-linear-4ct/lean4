module

public import Mathlib.SetTheory.Cardinal.NatCard
public import GraphMinor.LRPlanarity.DefsContour

/-! Counting face labels after contracting the DFS tree. Gaps before
and after the contour are identified. Paired ports are glued with
reversed orientation. Each non-tree edge contributes one independent
bit. The constant bit is the color of the external gap. -/

@[expose] public section
namespace DFlat.Ram.PortEuler
open GraphMinor.LRPlanarity
variable {n : ℕ} {T : Forest n} {G : SimpleGraph (Fin n)} {word : List (Port n)}

abbrev Back (T : Forest n) (G : SimpleGraph (Fin n)) := {b : Arc n // T.BackEdge G b}

def loc (word : List (Port n)) (b : Back T G) (p : Bool) := word.idxOf ⟨b.val,p⟩

theorem inWord (ok : IsPortWord T G word) (b : Back T G) (p : Bool) :
    (⟨b.val,p⟩ : Port n) ∈ word := (ok.2 _).mpr b.property

theorem loc_lt (ok : IsPortWord T G word) (b : Back T G) (p : Bool) :
    loc word b p < word.length := List.idxOf_lt_length_of_mem (inWord ok b p)

theorem distinct (ok : IsPortWord T G word) (b c : Back T G) (p q : Bool)
    (h : loc word b p = loc word c q) : b = c ∧ p = q := by
  have eq := (List.idxOf_inj (inWord ok b p)).mp
    (show word.idxOf ⟨b.val,p⟩ = word.idxOf ⟨c.val,q⟩ from h)
  obtain ⟨a,r⟩ := Port.mk.inj eq
  exact ⟨Subtype.ext a,r⟩

def inside (word : List (Port n)) (c : Back T G) (i : ℕ) : Bool :=
  decide (min (loc word c true) (loc word c false) < i ∧
    i ≤ max (loc word c true) (loc word c false))

theorem toggle (ok : IsPortWord T G word) (b c : Back T G) (p : Bool) :
    (inside word c (loc word b p) ^^ inside word c (loc word b p+1)) = decide (b = c) := by
  have ne : loc word c true ≠ loc word c false :=
    fun h => (show true ≠ false by decide) (distinct ok _ _ _ _ h).2
  unfold inside
  by_cases e : b = c
  · subst b
    cases p <;> rw [decide_eq_true rfl] <;> grind
  · have h (q) : loc word b p ≠ loc word c q := fun t => e (distinct ok _ _ _ _ t).1
    have := h true
    have := h false
    rw [decide_eq_false e]
    grind

theorem glued (ok : IsPortWord T G word) (na : Nonalternating word)
    (b c : Back T G) (p : Bool) :
    inside word c (loc word b p) = inside word c (loc word b (!p)+1) := by
  have ne : loc word c true ≠ loc word c false :=
    fun h => (show true ≠ false by decide) (distinct ok _ _ _ _ h).2
  unfold inside
  apply decide_eq_decide.mpr
  by_cases e : b = c
  · subst b
    cases p <;> simp only [Bool.not_false,Bool.not_true] <;> omega
  have sep (i j) : loc word b i ≠ loc word c j := fun t => e (distinct ok _ _ _ _ t).1
  have h1 := sep true true
  have h2 := sep true false
  have h3 := sep false true
  have h4 := sep false false
  have h : ¬AlternatingIndices (loc word b true) (loc word b false)
      (loc word c true) (loc word c false) := na _ _ (fun h => e (Subtype.ext h))
  unfold AlternatingIndices at h
  cases p <;> simp only [Bool.not_false,Bool.not_true] <;> omega

def Label (T : Forest n) (G : SimpleGraph (Fin n)) (word : List (Port n)) :=
  {L : ℕ → Bool // (∀ i, word.length ≤ i → L i = L 0) ∧
    ∀ (b : Back T G) (p : Bool), L (loc word b p) = L (loc word b (!p)+1)}

def total (word : List (Port n)) (bits : Back T G → Bool) (i : ℕ)
    (es : List (Back T G)) :=
  es.foldr (fun c y => (bits c && inside word c i) ^^ y) false

theorem total_change (ok : IsPortWord T G word) (bits : Back T G → Bool) (b : Back T G)
    (p : Bool) (es : List (Back T G)) (nd : es.Nodup) :
    (total word bits (loc word b p) es ^^ total word bits (loc word b p+1) es) =
    (decide (b ∈ es) && bits b) := by
  induction es with
  | nil => simp [total]
  | cons c es ih =>
    obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp nd
    have add : ∀ a i j u v : Bool,
        ((a && i) ^^ u ^^ ((a && j) ^^ v)) = ((a && (i ^^ j)) ^^ (u ^^ v)) := by decide
    simp only [total,List.foldr_cons]
    rw [add,toggle ok]
    unfold total at ih
    rw [ih nodup]
    by_cases eq : b = c
    · subst b; simp [fresh]
    · simp [eq]

theorem total_glued (ok : IsPortWord T G word) (na : Nonalternating word)
    (bits : Back T G → Bool) (b : Back T G) (p : Bool) (es : List (Back T G)) :
    total word bits (loc word b p) es = total word bits (loc word b (!p)+1) es := by
  induction es with
  | nil => rfl
  | cons c es ih => simp only [total,List.foldr_cons,glued ok na b c p] at *;rw [ih]

theorem totals_zero (ok : IsPortWord T G word) (bits : Back T G → Bool)
    (i : ℕ) (hi : i = 0 ∨ word.length ≤ i) (es : List (Back T G)) :
    total word bits i es = false := by
  induction es with
  | nil => rfl
  | cons c es ih =>
    have h : inside word c i = false := by
      have := loc_lt ok c true
      have := loc_lt ok c false
      unfold inside
      apply decide_eq_false
      omega
    unfold total at *
    simp [h,ih]

def read (L : Label T G word) : Bool × (Back T G → Bool) :=
  (L.val 0, fun b => L.val (loc word b true) ^^ L.val (loc word b true + 1))

theorem both_ends (L : Label T G word) (b : Back T G) (p : Bool) :
    (L.val (loc word b p) ^^ L.val (loc word b p+1)) = (read L).2 b := by
  cases p with
  | true => rfl
  | false =>
    have r := L.property.2 b true
    have t := L.property.2 b false
    simp only [Bool.not_true,Bool.not_false] at r t
    simp only [read,t,r,Bool.xor_comm]

theorem read_injective (ok : IsPortWord T G word) :
    Function.Injective (read (T := T) (G := G) (word := word)) := by
  intro A B eq
  have root : A.val 0 = B.val 0 := congrArg Prod.fst eq
  apply Subtype.ext
  funext i
  induction i with
  | zero => exact root
  | succ i ih =>
    by_cases h : i < word.length
    · let p := word[i]
      let b : Back T G := ⟨p.edge,(ok.2 _).mp (List.getElem_mem h)⟩
      have atPort : loc word b p.source = i := by
        change word.idxOf ⟨p.edge,p.source⟩ = i
        exact ok.1.idxOf_getElem i h
      have e := (both_ends A b p.source).trans
        ((congrArg (fun z => z.2 b) eq).trans (both_ends B b p.source).symm)
      rw [atPort,ih] at e
      exact Bool.xor_right_inj.mp e
    · rw [A.property.1 _ (by omega),B.property.1 _ (by omega),root]

theorem read_surjective (ok : IsPortWord T G word) (na : Nonalternating word) :
    Function.Surjective (read (T := T) (G := G) (word := word)) := by
  classical
  rintro ⟨init,bits⟩
  let es := (Finset.univ : Finset (Back T G)).toList
  let L := fun i => init ^^ total word bits i es
  have zero : L 0 = init := by simp [L,totals_zero ok bits _ (.inl rfl)]
  have cycle : ∀ i, word.length ≤ i → L i = L 0 := by
    intro i h
    rw [zero]
    simp [L,totals_zero ok bits _ (.inr h)]
  have matchPair : ∀ b : Back T G, ∀ p, L (loc word b p) = L (loc word b (!p)+1) := by
    intro b p
    exact congrArg (fun y => init ^^ y) (total_glued ok na bits b p es)
  refine ⟨⟨L,cycle,matchPair⟩,Prod.ext zero ?_⟩
  funext b
  have cancel : ∀ i x y : Bool, (i ^^ x ^^ (i ^^ y)) = (x ^^ y) := by decide
  simp only [read,L,cancel,total_change ok bits b true es (Finset.nodup_toList _)]
  simp [es]

theorem card_labels (ok : IsPortWord T G word) (na : Nonalternating word) :
    Nat.card (Label T G word) = 2^(Nat.card (Back T G)+1) := by
  classical
  let e := Equiv.ofBijective _ ⟨read_injective ok,read_surjective ok na⟩
  rw [Nat.card_congr e,Nat.card_prod,Nat.card_fun,
    show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card],Nat.pow_succ,Nat.mul_comm]

end DFlat.Ram.PortEuler
