import DFlat.Plane.BoardSpin
import DFlat.Plane.Diagonal

/-! Simplicity and incidence of the combined map. No old edge can
duplicate a fan diagonal because the original boundary is chordless.
An added edge is local to a single incident face. -/
namespace DFlat.Plane.Tile
open Outside

theorem diagonal (k : Kind) (i : Nat) (h : i < span k) (extra : rim k ≤ i) :
    k ≠ 0 ∧ (fromV k i < rim k → toV k i < rim k →
      successor k (fromV k i) ≠ toV k i ∧ successor k (toV k i) ≠ fromV k i) := by
  have test : ∀ k : Kind, ∀ i : Fin 15, i.val < span k → rim k ≤ i.val →
    k ≠ 0 ∧ (fromV k i < rim k → toV k i < rim k →
      successor k (fromV k i) ≠ toV k i ∧ successor k (toV k i) ≠ fromV k i) := by decide +kernel
  exact test _ ⟨i,by have := (counts k).2.2.1;omega⟩ h extra

theorem ends {k : Kind} {i} (h : i < span k) :
    toV k i < rim k ∨ (toV k i = 5 ∧ hub k) := by
  rw [←(edge _ _ h).2.2.1]
  exact (edge _ _ (edge _ _ h).1).2.2.2.2.2.1

namespace Board
variable {n e f : Nat} {G : Rotation n e f} (B : Board G)
  {j p : J f} {i l : Nat} {x y : A e f}
noncomputable section

theorem original_or_new (h : B.valid x.1) :
    (∃ a, x = old a) ∨ ∃ j i, i < span (B.kind j) ∧ rim (B.kind j) ≤ i ∧ x = B.atD j i := by
  obtain ⟨hi,eq⟩ := B.slot x h
  by_cases lo : (B.locate x).2 < rim (B.kind (B.locate x).1)
  · rw [atD,ite_eq_left lo] at eq;exact .inl ⟨_,eq.symm⟩
  exact .inr ⟨_,_,hi,Nat.le_of_not_lt lo,eq.symm⟩

theorem new_distinct (hi : i < span (B.kind j)) (hi' : rim (B.kind j) ≤ i)
    (hl : l < span (B.kind p)) (hl' : rim (B.kind p) ≤ l)
    (eq : B.vertex j (fromV (B.kind j) i) = B.vertex p (fromV (B.kind p) l)) : j = p := by
  rcases (edge _ _ hi).2.2.2.2.2.1 with a|⟨a,_⟩ <;>
    rcases (edge _ _ hl).2.2.2.2.2.1 with b|⟨b,_⟩
  · rw [B.rim_vertex a,B.rim_vertex b] at eq
    exact B.apart _ _ (diagonal _ _ hi hi').1 (diagonal _ _ hl hl').1 _ _ a b (Sum.inl.inj eq)
  · rw [B.rim_vertex a,b,vertex,ite_eq_left rfl] at eq;contradiction
  · rw [B.rim_vertex b,a,vertex,ite_eq_left rfl] at eq;contradiction
  · rw [a,b,vertex,vertex,ite_eq_left rfl,ite_eq_left rfl] at eq
    exact Sum.inr.inj eq

theorem no_old (hi : i < span (B.kind j)) (hi' : rim (B.kind j) ≤ i)
    (a : Dart e) (start : B.tail (B.atD j i) = B.tail (old a))
    (stop : B.tail (Cut.flip (B.atD j i)) = B.tail (Cut.flip (old a))) : False := by
  rw [B.tail_at hi,tail_old] at start
  rw [B.head_at hi,old_flip,tail_old] at stop
  have source := (edge _ _ hi).2.2.2.2.2.1
  have dest := ends hi
  rcases source with src|⟨h,_⟩
  · rcases dest with dst|⟨h,_⟩
    · rw [B.rim_vertex src] at start
      rw [B.rim_vertex dst] at stop
      have p := (B.poly j).free _ _ src dst ⟨a,(Sum.inl.inj start).symm,(Sum.inl.inj stop).symm⟩
      have ⟨ne,other⟩ := (diagonal _ _ hi hi').2 src dst
      exact p.elim ne other
    · rw [h,vertex,ite_eq_left rfl] at stop;contradiction
  · rw [h,vertex,ite_eq_left rfl] at start;contradiction

theorem unique (h : G.Simple) (a : B.valid x.1) (b : B.valid y.1)
    (src : B.tail x = B.tail y) (dst : B.tail (Cut.flip x) = B.tail (Cut.flip y)) :
    x = y := by
  rcases B.original_or_new a with ⟨s,rfl⟩|⟨j,i,hi,hi',rfl⟩ <;>
    rcases B.original_or_new b with ⟨t,rfl⟩|⟨p,l,hl,hl',rfl⟩
  · rw [tail_old,tail_old] at src
    rw [old_flip,old_flip,tail_old,tail_old] at dst
    exact congrArg old (h.unique s t (Sum.inl.inj src) (Sum.inl.inj dst))
  · exact False.elim (B.no_old hl hl' s src.symm dst.symm)
  · exact False.elim (B.no_old hi hi' t src dst)
  rw [B.tail_at hi,B.tail_at hl] at src
  rw [B.head_at hi,B.head_at hl] at dst
  obtain rfl := B.new_distinct hi hi' hl hl' src
  have eq := (pair _ _ _ hi hl).2.1
    (B.vertex_inj (edge _ _ hi).2.2.2.2.2.1 (edge _ _ hl).2.2.2.2.2.1 src)
    (B.vertex_inj (ends hi) (ends hl) dst)
  rw [eq]

theorem loopless (h : B.valid x.1) : B.tail x ≠ B.tail (Cut.flip x) := by
  obtain ⟨hi,eq⟩ := B.slot x h
  generalize B.locate x = p at hi eq
  obtain ⟨j,i⟩ := p
  change i < span (B.kind j) at hi
  change B.atD j i = x at eq
  subst x
  rw [B.head_at hi,B.tail_at hi]
  exact fun k => (edge _ _ hi).2.2.2.2.2.2.1
    (B.vertex_inj (edge _ _ hi).2.2.2.2.2.1 (ends hi) k)

theorem orbit (a : B.valid x.1) (b : B.valid y.1) (eq : B.label x = B.label y) :
    Orbit B.next x y := by
  obtain ⟨hx,xe⟩ := B.slot x a
  obtain ⟨hy,ye⟩ := B.slot y b
  generalize B.locate x = p at hx xe
  generalize B.locate y = r at hy ye
  obtain ⟨j,i⟩ := p
  obtain ⟨t,l⟩ := r
  change i < span (B.kind j) at hx
  change l < span (B.kind t) at hy
  change B.atD j i = x at xe
  change B.atD t l = y at ye
  subst x y
  rw [B.label_at hx,B.label_at hy] at eq
  obtain rfl := (Prod.mk.inj eq).1
  rcases (pair _ _ _ hx hy).1 (Prod.mk.inj eq).2 with rfl|rfl|rfl
  · exact .refl
  · rw [← B.next_at hx];exact .next .refl
  · rw [← B.next_at (edge _ _ hx).1,← B.next_at hx]
    exact .next (.next .refl)

end
end Board
end DFlat.Plane.Tile
