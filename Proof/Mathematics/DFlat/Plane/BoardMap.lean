import DFlat.Plane.Board

/-! Embed the local dart tables into one global edge numbering. Base
edges are shared by the incident faces, while each added edge belongs
to a single face. -/
namespace DFlat.Plane.Tile
open Cut
variable {n e f : Nat} {G : Rotation n e f}
abbrev J (f : Nat) := Fin (f+1)
abbrev V (n f : Nat) := Fin (n+1) ⊕ J f
abbrev E (e f : Nat) := Fin e ⊕ (J f × Nat)
abbrev A (e f : Nat) := Cut.Arc (E e f)
def old (a : Dart e) : A e f := (.inl a.1,a.2)
@[simp] theorem old_flip (a : Dart e) : Cut.flip (old a : A e f) = old (rev a) := rfl
@[simp] theorem old_inj {a b : Dart e} : (old a : A e f) = old b ↔ a = b := by
  simp [old,Prod.ext_iff]

namespace Board
variable (B : Board G)
noncomputable section

def vertex (j : J f) (i : Nat) : V n f :=
  if i = 5 then .inr j else .inl (G.tail ((B.poly j).dart i))

def atD (j : J f) (i : Nat) : A e f :=
  if i < rim (B.kind j) then old ((B.poly j).dart i)
  else (.inr (j,number (B.kind j) i),back (B.kind j) i)

def pos (a : Dart e) := ((B.poly (G.face a)).onto a rfl).choose
theorem position (a : Dart e) :
    B.pos a < rim (B.kind (G.face a)) ∧ (B.poly (G.face a)).dart (B.pos a) = a :=
  ((B.poly (G.face a)).onto a rfl).choose_spec

def locate : A e f → J f × Nat
  | (.inl i,b) => (G.face (i,b),B.pos (i,b))
  | (.inr (j,i),b) => (j,extra (B.kind j) i b)

def valid : E e f → Prop
  | .inl _ => True
  | .inr (j,i) => i < added (B.kind j)

theorem slot (a : A e f) (h : B.valid a.1) :
    (B.locate a).2 < span (B.kind (B.locate a).1) ∧ B.atD (B.locate a).1 (B.locate a).2 = a := by
  rcases a with ⟨i|⟨j,i⟩,b⟩
  · have p := B.position (i,b)
    simp only [locate,atD,ite_eq_left p.1,p.2,old,and_true]
    unfold span;omega
  · obtain ⟨lo,fit,key,bit⟩ := extra_ok (B.kind j) i b
    simp only [locate,atD,ite_eq_right (Nat.not_lt_of_ge lo),key,bit]
    exact ⟨fit.mpr h,trivial⟩

theorem locate_old (a : Dart e) :
    B.locate (old a) = (G.face a,B.pos a) := by cases a; rfl

theorem old_at (a : Dart e) : B.atD (G.face a) (B.pos a) = old a := by
  rw [atD,ite_eq_left (B.position a).1,(B.position a).2]

theorem locate_at {j i} (h : i < span (B.kind j)) :
    B.locate (B.atD j i) = (j,i) ∧ B.valid (B.atD j i).1 := by
  by_cases inner : i < rim (B.kind j)
  · rw [atD,ite_eq_left inner,locate_old]
    generalize eq : (B.poly j).dart i = a
    have atF := (B.poly j).onFace i inner
    rw [eq] at atF
    have u := B.position a
    rw [atF] at u ⊢
    have p := (B.poly j).simple _ _ u.1 inner (congrArg G.tail (u.2.trans eq.symm))
    rw [p]; exact ⟨rfl,trivial⟩
  · rw [atD,ite_eq_right inner]
    change (j,extra (B.kind j) (number _ i) (back _ i)) = _ ∧ number (B.kind j) i < added _
    rw [extra_decode (Nat.le_of_not_gt inner)]
    unfold number;unfold span at h
    exact ⟨rfl,by omega⟩

theorem rim_vertex {j i} (h : i < rim (B.kind j)) :
    B.vertex j i = .inl (G.tail ((B.poly j).dart i)) := by
  rw [vertex,ite_eq_right (by have := (counts (B.kind j)).2.1;omega)]

theorem vertex_inj {j i l} (hi : i < rim (B.kind j) ∨ (i = 5 ∧ hub (B.kind j)))
    (hl : l < rim (B.kind j) ∨ (l = 5 ∧ hub (B.kind j)))
    (eq : B.vertex j i = B.vertex j l) : i = l := by
  rcases hi with hi | ⟨rfl,_⟩ <;> rcases hl with hl | ⟨rfl,_⟩
  · rw [B.rim_vertex hi,B.rim_vertex hl] at eq
    exact (B.poly j).simple i l hi hl (Sum.inl.inj eq)
  · rw [B.rim_vertex hi,vertex,ite_eq_left rfl] at eq;contradiction
  · rw [B.rim_vertex hl,vertex,ite_eq_left rfl] at eq;contradiction
  · rfl

def tail (a : A e f) := let p := B.locate a; B.vertex p.1 (fromV (B.kind p.1) p.2)
def next (a : A e f) := let p := B.locate a; B.atD p.1 (step (B.kind p.1) p.2)
def label (a : A e f) := let p := B.locate a; (p.1,face (B.kind p.1) p.2)

theorem tail_at {j i} (h : i < span (B.kind j)) :
    B.tail (B.atD j i) = B.vertex j (fromV (B.kind j) i) := by
  simp only [tail,(B.locate_at h).1]

theorem next_at {j i} (h : i < span (B.kind j)) :
    B.next (B.atD j i) = B.atD j (step (B.kind j) i) := by
  simp only [next,(B.locate_at h).1]

theorem label_at {j i} (h : i < span (B.kind j)) :
    B.label (B.atD j i) = (j,face (B.kind j) i) := by
  simp only [label,(B.locate_at h).1]

@[simp] theorem tail_old (a : Dart e) : B.tail (old a) = .inl (G.tail a) := by
  obtain ⟨h,p⟩ := B.position a
  rw [← B.old_at a,B.tail_at (show B.pos a < span (B.kind (G.face a)) by unfold span;omega),fromV,ite_eq_left h,B.rim_vertex h,p]

theorem flip_at {j i} (h : rim (B.kind j) ≤ i) :
    Cut.flip (B.atD j i) = B.atD j (flip (B.kind j) i) := by
  have hl := extra_ok (B.kind j) (number (B.kind j) i) (!(back (B.kind j) i))
  simp only [atD,ite_eq_right (Nat.not_lt_of_ge h),flip,ite_eq_right (Nat.not_lt_of_ge hl.1),
    Cut.flip,hl.2.2.1,hl.2.2.2]

theorem head_at {j i} (h : i < span (B.kind j)) :
    B.tail (Cut.flip (B.atD j i)) = B.vertex j (toV (B.kind j) i) := by
  by_cases r : i < rim (B.kind j)
  · rw [atD,ite_eq_left r,old_flip,tail_old,toV,ite_eq_left r,
      B.rim_vertex (around _ _ r).2.2.2,← (B.poly j).next _ r,G.follows]
  have hi := Nat.le_of_not_gt r
  rw [B.flip_at hi,B.tail_at ((edge _ _ h).2.2.2.2.2.2.2 hi).1,toV,ite_eq_right r]

end
end Board
end DFlat.Plane.Tile
