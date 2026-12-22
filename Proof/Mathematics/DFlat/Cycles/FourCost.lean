import DFlat.Cycles.Four
import DFlat.Cycles.FiveProbe

/-! A determined square schedule. The first component query decides
whether to use that component or the component from the next vertex. -/
namespace DFlat.Cycles.Four
open Outside Classical
variable {V : Type} {H : V → V → Prop} {paint : V → Color}
variable {a b c d : V} {p : Fin 3}

def separates (p : Fin 3) (x y z w : Color) : Bool :=
  decide (inPair p x z ∧ inPair p y w ∧ ¬inPair p x y)

def partition (x y z w : Color) : Fin 3 :=
  if separates 0 x y z w then 0 else if separates 1 x y z w then 1 else 2

theorem partition_ok : ∀ x y z w : Color, Proper x y z w →
    inPair (partition x y z w) x z ∧ inPair (partition x y z w) y w ∧
      ¬inPair (partition x y z w) x y := by
  decide +kernel

theorem exchange_five (H : V → V → Prop) (paint : V → Color) (p : Fin 3) (x : V) :
    exchange H paint p x = Five.flip H paint (paint x) (pair p (paint x)) x := by
  funext y
  unfold exchange Five.flip
  have same : comp H paint p x y = Five.Joined H paint (paint x) (pair p (paint x)) x y := rfl
  by_cases joined : comp H paint p x y
  · rw [ite_eq_left joined,ite_eq_left (same ▸ joined)]
    have inBoth := member joined
    rcases inBoth with eq|eq <;> simp [Five.exchange,eq,involutive,changes]
  · rw [ite_eq_right joined,ite_eq_right (same ▸ joined)]

private theorem connected_comp (x : V) : Connected H (comp H paint p x) := by
  have extend {y z} (path : Inside H (inPair p (paint x) ∘ paint) y z)
      (root : comp H paint p x y) : Inside H (comp H paint p x) y z := by
    induction path with
    | stay => exact .stay root
    | edge e a b => exact .edge e root (root.trans (.edge e a b))
    | rev q ih => exact (ih (root.trans q.rev)).rev
    | trans q _ ih jh => exact (ih root).trans (jh (root.trans q))
  intro y z hy hz
  exact extend (hy.rev.trans hz) hy

private theorem toggle_same {x y : V} (h : ¬comp H paint p x y)
    (memberY : inPair p (paint x) (paint y)) :
    exchange H paint p x x = exchange H paint p x y ↔ paint x ≠ paint y := by
  rw [exchange,ite_eq_left (root H paint p x),exchange,ite_eq_right h]
  rcases memberY with eq|eq
  · simp [eq,changes]
  · simp [eq,Ne.symm (changes p (paint x))]

private theorem stay_other {x y z : V} (sep : ¬inPair p (paint x) (paint y))
    (hy : inPair p (paint y) (paint z)) :
    exchange H paint p x z = paint z := by
  exact ite_eq_right (fun h => disjoint _ _ _ _ sep (member h) hy)

def mode (x y : Color) : Mode := if x = y then .equal else .different

theorem determined (edges : Edges H [(a,b),(b,c),(c,d),(d,a)])
    (disk : DiskOrder H [(a,b),(b,c),(c,d),(d,a)]) (hc : Coloring H paint)
    (first : inPair p (paint a) (paint c)) (second : inPair p (paint b) (paint d))
    (sep : ¬inPair p (paint a) (paint b)) :
    let hit := decide (comp H paint p a c)
    let after := exchange H paint p (if hit then b else a)
    let j := if hit then Diagonal.first else Diagonal.second
    let m := if hit then mode (paint a) (paint c) else mode (paint b) (paint d)
    Coloring H after ∧ covers a b c d paint after j m ∧
      ((after a = after c ↔ paint a = paint c) ↔ hit = true) := by
  have recolored (x : V) : Coloring H (exchange H paint p x) := by
    rw [exchange_five]
    exact Five.Single.proper ⟨_,_,x,Ne.symm (changes p (paint x)),.inl rfl,rfl⟩ hc
  have boundaries {u : V → Color} (proper : Coloring H u) : Proper (u a) (u b) (u c) (u d) :=
    ⟨proper _ _ (edges (a,b) (by simp)),proper _ _ (edges (b,c) (by simp)),
      proper _ _ (edges (c,d) (by simp)),proper _ _ (edges (d,a) (by simp))⟩
  have cert (u : V → Color) (proper : Coloring H u) (j : Diagonal) (m : Mode)
      (allowed : accepts j m (paint a) (paint b) (paint c) (paint d))
      (also : accepts j m (u a) (u b) (u c) (u d))
      (matchEither : ∀ x y z w, accepts j m x y z w →
        ((paint a = paint c ↔ x = z) ∧ (paint b = paint d ↔ y = w)) ∨
        ((u a = u c ↔ x = z) ∧ (u b = u d ↔ y = w))) :
      covers a b c d paint u j m := by
    refine ⟨allowed,also,?_⟩
    intro x y z w h ok
    rcases matchEither x y z w ok with ⟨ax,by'⟩|⟨ax,by'⟩
    · exact .inl (match_of_diagonals (boundaries hc) h ax by')
    · exact .inr (match_of_diagonals (boundaries proper) h ax by')
  dsimp only
  by_cases hit : comp H paint p a c
  · have miss : ¬comp H paint p b d := by
      intro other
      exact disk (comp H paint p b) (comp H paint p a) (connected_comp b) (connected_comp a)
        (fun x q h => disjoint _ _ _ _ sep (member h) (member q))
        (a,b) (b,c) (c,d) (d,a) (List.Sublist.refl _) (root _ _ _ _) hit other (root _ _ _ _)
    have rev : ¬inPair p (paint b) (paint a) := disjoint _ _ _ _ sep (.inl rfl)
    have same : exchange H paint p b a = exchange H paint p b c ↔ paint a = paint c := by
      rw [stay_other rev (.inl rfl),stay_other rev first]
    have toggle := toggle_same miss second
    rw [decide_eq_true hit]
    simp only [↓reduceIte]
    refine ⟨recolored b,cert _ (recolored b) _ _ ?_ ?_ ?_,by simp [same]⟩
    all_goals unfold mode; split <;> simp only [accepts] <;> grind
  · have same : exchange H paint p a b = exchange H paint p a d ↔ paint b = paint d := by
      rw [stay_other sep (.inl rfl),stay_other sep second]
    have toggle := toggle_same hit first
    rw [decide_eq_false hit]
    simp only [Bool.false_eq_true,↓reduceIte]
    refine ⟨recolored a,cert _ (recolored a) _ _ ?_ ?_ ?_,?_⟩
    · unfold mode; split <;> simp only [accepts] <;> grind
    · unfold mode; split <;> simp only [accepts] <;> grind
    · unfold mode; split <;> simp only [accepts] <;> grind
    · simpa only [Bool.false_eq_true,iff_false] using
        (show ¬(exchange H paint p a a = exchange H paint p a c ↔ paint a = paint c) by grind)

end DFlat.Cycles.Four
