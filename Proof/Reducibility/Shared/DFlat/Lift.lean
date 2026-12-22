import DFlat.Outside
namespace DFlat.Outside
open DFlat.Trace

variable {V : Type} {H : V → V → Prop} {c : V → Color}
  {es : List (V × V)} {owner : Nat → Nat} {m : Nat} {s z : Row}

/-- Turn one choice per run into a choice on component labels. Labels that
do not meet the boundary are assigned false. -/
def select (m : Nat) (owner : Nat → Nat) (move : Row) (label : Nat) : Bool :=
  (List.range m).any fun i => owner i == label && move i

theorem select_owner {move : Row}
    (h : ∀ i j, i < m → j < m → owner i = owner j → move i = move j)
    {k : Nat} (hk : k < m) : select m owner move (owner k) = move k := by
  apply Bool.eq_iff_iff.mpr
  simp only [select,List.any_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨i,hi,e,hx⟩
    rw [← h i k hi hk e, hx]
  · exact fun hx => ⟨k,hk,rfl,hx⟩

private theorem unchanged : ∀ (x y : Color) (v : Bool),
    delta (if v then flipOne x else x) (if v then flipOne y else y) = delta x y := by
  decide

private theorem crossed : ∀ (x y : Color) (a u v : Bool),
    delta x y = (if a then 3 else 2) →
    delta (if u then flipOne x else x) (if v then flipOne y else y) =
      if (a ^^ (u ^^ v)) then 3 else 2 := by
  decide

private theorem lift_emit {take : V → Bool} {tag : V → Nat} {bits newBits move : Row}
    (syn : Sync H c take) (agrees : ∀ v k, k < m → tag v = owner k → take v = move k)
    (chg : ∀ i, i < m → newBits i = (bits i ^^ jump m move i))
    (pat : List Bool) (k : Nat) (hk : k + arity pat = m)
    (he : Edges H es) (ha : Aligned c tag m owner k es)
    (orig : diffList c es = emit bits k pat) :
    diffList (switched c take) es = emit newBits k pat := by
  induction pat generalizing k es with
  | nil =>
    cases es
    · rfl
    · simp [diffList,emit] at orig
  | cons b pat ih =>
    cases es with
    | nil => cases b <;> simp [diffList,emit] at orig
    | cons e es =>
      obtain ⟨u,v⟩ := e
      have edge : H u v := he _ List.mem_cons_self
      have het : Edges H es := fun _ h => he _ (List.mem_cons_of_mem _ h)
      rw [Aligned] at ha
      change delta (c u) (c v) :: diffList c es = _ at orig
      change delta (switched c take u) (switched c take v) :: diffList (switched c take) es = _
      cases b with
      | false =>
        rw [emit,List.cons.injEq] at orig
        rw [ite_eq_left orig.1] at ha
        have e := syn u v edge orig.1
        rw [emit, ih k (by simpa [arity] using hk) het ha orig.2]
        simp only [switched,e,unchanged,orig.1]
      | true =>
        rw [emit,List.cons.injEq] at orig
        have hne : delta (c u) (c v) ≠ 1 := by rw [orig.1]; split <;> decide
        rw [ite_eq_right hne] at ha
        have q : k + (arity pat + 1) = m := by simpa [arity] using hk
        have lt : k < m := by omega
        have hprev : (if k=0 then m-1 else k-1) < m := by split <;> omega
        rw [emit, ih (k+1) (by omega) het ha.2.2 orig.2,chg k lt]
        simp only [switched, agrees u _ hprev ha.1, agrees v _ lt ha.2.1,
          crossed _ _ _ _ _ orig.1,jump]
        rfl

/-- A legal run decision produces a legal Kempe change on the entire
exterior, with exactly the claimed edge differences at the boundary. -/
theorem lift_move {tag : V → Nat} {pat : List Bool}
    (he : Edges H es)
    (same : ∀ u v, H u v → delta (c u) (c v) = 1 → tag u = tag v)
    (ha : Aligned c tag (arity pat) owner 0 es)
    (orig : diffList c es = word pat s)
    (h : RunMove (arity pat) owner s z) :
    ∃ take, Sync H c take ∧ diffList (switched c take) es = word pat z := by
  obtain ⟨move,hmove,hchg⟩ := h.decoded
  let take := fun v => select (arity pat) owner move (tag v)
  have syn : Sync H c take := by
    intro u v e hd
    unfold take; rw [same u v e hd]
  have eq (v k) (hlt : k < arity pat) (ht : tag v = owner k) : take v = move k := by
    unfold take; rw [ht, select_owner hmove hlt]
  exact ⟨take,syn,lift_emit syn eq (hchg (pat.length%2 == 1)) pat 0 (Nat.zero_add _) he ha orig⟩

end DFlat.Outside
