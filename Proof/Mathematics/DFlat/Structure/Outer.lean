import DFlat.Structure.Path
import DFlat.Plane.Rotation

/-!
Lemma 3.1(ii) on an actual rotation system for the completed patch.
A directed edge uv of the inner graph follows the exterior boundary on
its chosen side when the triangle to that side meets the ring. Continue
from v by taking the first internal neighbor in cyclic order, skipping
only ring neighbors. No injectivity of the boundary walk is assumed.

Only the adjacency implication from darts to patch edges and triangularity
of the faces at internal vertices are used. In particular no choice of
an orientation of the plane, nor a choice of outer-face base dart, is fixed.
-/
namespace DFlat.Structure
open Trace Plane

namespace Outer

variable {n e f : Nat} {g : Patch} {G : Rotation n e f}

structure Completion (g : Patch) (G : Rotation n e f) : Prop where
  order : n + 1 = g.ring + g.inner
  edge : ∀ d, adjacent g (G.tail d).val (G.head d).val
  triangular : ∀ d, Internal g (G.tail d).val → G.step (G.step (G.step d)) = d

/-- One rotation at the tail of a dart, from an incoming edge's reverse
to the outgoing edge on its incident face. -/
def around (G : Rotation n e f) (p : Dart e) : Dart e := G.step (rev p)

theorem around_tail (p : Dart e) : G.tail (around G p) = G.tail p := by
  simp [around,G.follows]

/-- Select the next dart after suppressing the edges to the ring.
At a cut vertex we may not skip over any intervening inner edge. -/
inductive First (g : Patch) (G : Rotation n e f) : Dart e → Dart e → Prop where
  | found {p} : Internal g (G.head p).val → First g G p p
  | pass {p q} : (G.head p).val < g.ring → First g G (around G p) q → First g G p q

def third (G : Rotation n e f) (d : Dart e) : Nat := (G.head (G.step d)).val

theorem triangle (C : Completion g G) {p : Dart e} (h : Internal g (G.tail p).val) :
    G.head (G.step (G.step p)) = G.tail p := by
  unfold Rotation.head
  rw [← G.follows,C.triangular p h]

theorem triangle_end (C : Completion g G) {p : Dart e} (h : Internal g (G.tail p).val) :
    G.head (G.step (around G p)) = G.head p := by
  have tri := C.triangular (around G p) (by rw [around_tail]; exact h)
  have eq := G.injective _ (rev p) tri
  unfold Rotation.head
  rw [← G.follows,eq]

theorem First.tail {p q : Dart e} (h : First g G p q) : G.tail q = G.tail p := by
  induction h with
  | found => rfl
  | pass _ _ ih => exact ih.trans (around_tail _)

/-- If the third vertex of the ring-side triangle changes, the turn
passes a triangle incident with a ring edge at this vertex. -/
theorem First.transfer (C : Completion g G) {p q : Dart e} (h : First g G p q)
    (hi : Internal g (G.tail p).val) (hr : (G.head p).val < g.ring) :
    third G q < g.ring ∧ ((G.head p).val ≠ third G q → Corner g (G.tail p).val) := by
  induction h with
  | found i => exact False.elim (Nat.not_le.mpr hr i.1)
  | @pass p q hp rest ih =>
    have eq : third G (around G p) = (G.head p).val := congrArg Fin.val (triangle_end C hi)
    cases rest with
    | found => exact ⟨by rw [eq]; exact hp, fun h => False.elim (h eq.symm)⟩
    | pass hy r =>
      obtain ⟨hq,hc⟩ := ih (by rw [around_tail]; exact hi) hy
      rw [around_tail] at hc
      refine ⟨hq,?_⟩
      intro h
      by_cases ne : (G.head p).val = (G.head (around G p)).val
      · exact hc (ne ▸ h)
      · refine ⟨_,_,mem_outside.mpr ⟨C.edge p,hp⟩,mem_outside.mpr ⟨?_,hy⟩,ne,?_⟩
        · simpa only [around_tail] using C.edge (around G p)
        · have edge := C.edge (G.step (around G p))
          rw [G.follows,triangle_end C hi] at edge
          exact Or.symm edge

theorem side (C : Completion g G) {p : Dart e} (h : Internal g (G.tail p).val) :
    adjacent g (third G p) (G.tail p).val ∧ adjacent g (third G p) (G.head p).val := by
  have a := C.edge (G.step (G.step p))
  rw [G.follows,triangle C h] at a
  have b := C.edge (G.step p)
  rw [G.follows] at b
  exact ⟨a,Or.symm b⟩

/-- Four successive darts of the outer walk of the configuration. -/
def Along (g : Patch) (G : Rotation n e f) (u a b c v : Nat) : Prop :=
  ∃ p q r s : Dart e, (G.tail p).val = u ∧ (G.head p).val = a ∧
    (G.head q).val = b ∧ (G.head r).val = c ∧ (G.head s).val = v ∧
    third G p < g.ring ∧ First g G (G.step p) q ∧ First g G (G.step q) r ∧
    First g G (G.step r) s

theorem Along.traces (C : Completion g G) {u a b c v : Nat}
    (hp : Along g G u a b c v) (hu : Internal g u) (ha : Internal g a)
    (hb : Internal g b) (hc : Internal g c) :
    OuterTrace g u a b c v ∧ OuterTrace g v c b a u := by
  obtain ⟨p,q,r,s,rfl,rfl,rfl,rfl,rfl,hx,pq,qr,rs⟩ := hp
  have eq := pq.tail.trans (G.follows p)
  have er := qr.tail.trans (G.follows q)
  have es := rs.tail.trans (G.follows r)
  have ⟨hy,a⟩ := pq.transfer C (by rw [G.follows]; exact ha) hx
  have ⟨hz,b⟩ := qr.transfer C (by rw [G.follows]; exact hb) hy
  have ⟨ht,c⟩ := rs.transfer C (by rw [G.follows]; exact hc) hz
  have e1 := side C hu
  have e2 := side C (p := q) (by rw [eq]; exact ha)
  have e3 := side C (p := r) (by rw [er]; exact hb)
  have e4 := side C (p := s) (by rw [es]; exact hc)
  rw [eq] at e2
  rw [er] at e3
  rw [es] at e4
  rw [G.follows] at a b c
  constructor
  · exact ⟨_,_,_,_,hx,e1.1,e1.2,e2.1,e2.2,e3.1,e3.2,e4.1,e4.2,a,b,c⟩
  · exact ⟨_,_,_,_,ht,e4.2,e4.1,e3.2,e3.1,e2.2,e2.1,e1.2,e1.1,
      fun h => c (Ne.symm h),fun h => b (Ne.symm h),fun h => a (Ne.symm h)⟩

/-- Traversal in either orientation. -/
def Boundary (g : Patch) (G : Rotation n e f) (u a b c v : Nat) : Prop :=
  Along g G u a b c v ∨ Along g G v c b a u

theorem Boundary.trace (C : Completion g G) {u a b c v : Nat}
    (p : Boundary g G u a b c v) (hu : Internal g u) (ha : Internal g a)
    (hb : Internal g b) (hc : Internal g c) (hv : Internal g v) :
    OuterTrace g u a b c v := by
  rcases p with h|h
  · exact (h.traces C hu ha hb hc).1
  · exact (h.traces C hv hc hb ha).2

theorem path_condition (C : Completion g G) (p : PathCriterion g)
    {u v : Nat} (dist : Within g 4 u v) (far : ¬ Within g 3 u v) :
    ∃ a b c, Internal g a ∧ Internal g b ∧ Internal g c ∧
      adjacent g u a ∧ adjacent g a b ∧ adjacent g b c ∧ adjacent g c v ∧
      [u,a,b,c,v].Nodup ∧
      (Boundary g G u a b c v → Good g a ∨ Good g b ∨ Good g c) := by
  obtain ⟨a,b,c,ha,hb,hc,ua,ab,bc,cv,nd,good⟩ := p u v dist far
  exact ⟨a,b,c,ha,hb,hc,ua,ab,bc,cv,nd,fun h =>
    good (h.trace C dist.first ha hb hc dist.symm.first)⟩

end Outer
end DFlat.Structure
