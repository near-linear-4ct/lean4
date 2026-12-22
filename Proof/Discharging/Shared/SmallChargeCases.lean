import Fifth
import Six
import DFlat.Rules.SmallChargeWheels

/-! Degree-five and degree-six hubs of positive final charge.
The exceptional fans in Mayer's transfer argument have the following
witnesses, with both orientations checked against the actual catalogue. -/

namespace DFlat.Structure
open Plane Plane.Rotation Charge Rules Rules.Wheel Rules.SmallCharge
def earlyOrSingleton {n e f : Nat} (G : Plane.Rotation n e f) : Object n e → Prop
  | .inl _ => False
  | .inr (i,v) => Appears G i v ∧ (i.val ≤ 32 ∨ 8200 ≤ i.val)

namespace MinorHub
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

private def r0 : Star.Rows := [[3,4,9,7,2],[2,6,9,8,1],[1,7,9,5,0],[5,8,7,6,4]]
private def r1 : Star.Rows := [[1,10,8,6,0],[5,6,7,10,9,4],[3,4,8,10,2],[2,9,8,7,1]]
private def r3 : Star.Rows := [[2,3,11,12,1],[1,12,10,7,0],[6,7,9,12,11,5],[4,5,10,12,8,3],[8,11,10,9,1]]
private def r4 : Star.Rows := [[3,4,10,9,2],[2,8,10,11,12,1],[5,11,9,8,4],[6,7,12,9,10,5],[1,9,11,7,0]]
private def r6 : Star.Rows := [[4,5,10,11,12,3],[6,7,11,9,5],[8,13,12,9,10,7],[2,3,9,11,13,1],[1,12,11,8,0]]
private def r7 : Star.Rows := [[2,3,10,13,9,1],[1,8,13,11,7,0],[4,5,12,13,8,3],[7,9,13,12,6],[6,11,13,10,5],[8,10,12,11,9]]
private def r14 : Star.Rows := [[7,8,12,14,10,6],[5,6,9,14,13,4],[2,13,14,12,1],[1,11,14,9,8,0],[3,4,10,14,11,2],[9,12,11,13,10]]
private def r9 : Star.Rows := [[7,8,12,10,6],[5,6,9,12,11,4],[4,10,12,13,3],[8,14,13,11,10,9],[2,3,11,12,14,1],[1,13,12,8,0]]
private def r16 : Star.Rows := [[6,7,11,12,5],[8,9,15,12,10,7],[10,11,15,13,14,5],[2,3,14,12,15,1],[4,5,12,13,3],[1,13,12,11,9,0]]
private def r23 : Star.Rows := [[4,5,12,11,14,3],[12,13,15,16,14,10],[6,13,11,10,5],[7,15,11,12,6],[2,3,10,11,16,1],[8,9,16,11,13,7],[1,14,11,15,9,0]]
private def r32 : Star.Rows := [[7,8,15,13,12,6],[5,6,11,13,16,4],[11,15,17,14,16,12],[2,16,13,17,1],[9,10,17,13,11,8],[3,4,12,13,14,2],[1,14,13,15,10,0]]

private def witnesses : List (List Nat × Stamp) := [
  ([5,5,5,5,5],⟨0,r0,[2,0,4,3]⟩),
  ([5,5,5,6,5],⟨1,r1,[4,3,2,0]⟩),
  ([5,5,6,5,5],⟨1,r1.map List.reverse,[1,2,3,0]⟩),
  ([5,5,6,6,5],⟨3,r3,[1,4,3,2,0]⟩),
  ([6,5,5,5,5],⟨1,r1,[1,0,3,2]⟩),
  ([6,5,5,6,5],⟨4,r4,[1,0,2,3,4]⟩),
  ([6,5,6,5,5],⟨4,r4.map List.reverse,[4,0,3,2,1]⟩),
  ([6,5,6,6,5],⟨6,r6.map List.reverse,[2,1,0,3,4]⟩),
  ([5,5,6,5,5,5],⟨0,r0.map List.reverse,[5,0,3,4]⟩),
  ([5,5,6,5,6,5],⟨1,r1.map List.reverse,[3,4,5,0]⟩),
  ([5,5,6,6,5,5],⟨0,r0.map List.reverse,[1,0,4,5]⟩),
  ([5,5,6,6,6,5],⟨7,r7,[3,2,4,1,5,0]⟩),
  ([5,6,6,5,5,5],⟨0,r0.map List.reverse,[5,0,3,4]⟩),
  ([5,6,6,5,6,5],⟨1,r1.map List.reverse,[3,4,5,0]⟩),
  ([5,6,6,6,5,5],⟨7,r7,[2,1,3,5,4,0]⟩),
  ([5,6,6,6,6,5],⟨14,r14.map List.reverse,[2,3,5,1,4,0]⟩),
  ([6,5,6,5,5,5],⟨1,r1,[3,0,5,4]⟩),
  ([6,5,6,5,6,5],⟨9,r9,[5,4,3,0,2,1]⟩),
  ([6,5,6,6,5,5],⟨6,r6.map List.reverse,[2,1,0,3,4]⟩),
  ([6,5,6,6,6,5],⟨16,r16,[1,2,0,4,5,3]⟩),
  ([5,5,5,5],⟨0,r0.map List.reverse,[3,0,1,2]⟩),
  ([5,5,6,5],⟨1,r1.map List.reverse,[1,2,3,0]⟩),
  ([6,5,6,6,5,5,5],⟨1,r1,[4,0,6,5]⟩),
  ([6,5,6,6,5,6,5],⟨4,r4.map List.reverse,[1,0,6,5,4]⟩),
  ([6,5,6,6,6,5,5],⟨1,r1,[5,0,1,6]⟩),
  ([6,5,6,6,6,6,5],⟨23,r23.map List.reverse,[2,0,1,6,3,5,4]⟩),
  ([6,6,6,6,5,5,5],⟨1,r1,[4,0,6,5]⟩),
  ([6,6,6,6,5,6,5],⟨16,r16.map List.reverse,[4,3,0,1,6,2]⟩),
  ([6,6,6,6,6,5,5],⟨23,r23,[4,0,5,6,3,1,2]⟩),
  ([6,6,6,6,6,6,5],⟨32,r32,[3,2,0,6,4,1,5]⟩)]

private def turnStamp (b : Bool) (m : Stamp) :=
  if b then { m with order := m.order.map List.reverse } else m

private noncomputable def valid (d : List Nat) (b : Bool) (m : Stamp) :=
  Wheel.check (catalogue m.id) (start m.id) (rest m.id) m d (faces b d)

private theorem verified :
    (witnesses.all fun p => [false,true].all fun b =>
      valid p.1 b (turnStamp b p.2)) = true := by
  decide +kernel

private theorem covered {d : List Nat} (pat : Pattern d) :
    d ∈ witnesses.map Prod.fst := by
  cases pat with
  | end3 h =>
    rcases h with rfl|rfl <;> decide +kernel
  | end4 a b c =>
    rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> rcases c with rfl|rfl <;> decide +kernel
  | end5 a b c d =>
    rcases b with rfl|⟨rfl,rfl⟩
    · rcases a with rfl|rfl <;> rcases c with rfl|rfl <;> rcases d with rfl|rfl <;> decide +kernel
    · rcases c with rfl|rfl <;> rcases d with rfl|rfl <;> decide +kernel
  | end6 a b c =>
    rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> rcases c with rfl|rfl <;> decide +kernel

variable {n e f : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}
    {x : Fin (n+1)} {degs : List Nat} {b : Bool}

private theorem early : (witnesses.all fun p => p.2.id.val ≤ 32) = true := by decide +kernel

theorem realizes (pattern : Pattern degs) (picture : Pictured t x b degs) :
    Graph.hit (support G) (shortCycle G) (earlyOrSingleton G) (t.graph.Ball x 2) := by
  obtain ⟨⟨d,m⟩,mem,rfl⟩ := List.mem_map.mp (covered pattern)
  have ok : valid d b (turnStamp b m) :=
    List.all_eq_true.mp (List.all_eq_true.mp verified _ mem) b (by cases b <;> simp)
  let cert := turnStamp b m
  obtain ⟨F,model,near⟩ := picture
  have pr : Wheel.check (catalogue cert.id) (start cert.id) (rest cert.id) cert d (faces b d) = true := ok
  obtain ⟨w,al,within⟩ := Wheel.realizeOn model pr (P:=t.graph.Ball x 2) near
  have check := (Bool.and_eq_true_iff.mp pr).1
  have sub (y) (h : interior (catalogue cert.id) w y) : t.graph.Ball x 2 y := by
    obtain ⟨i,lo,hi,rfl⟩ := h
    exact within i ⟨lo,hi⟩
  by_cases h : ShortIn (catalogue cert.id) G w
  · obtain ⟨ds,obs,short,incl⟩ := h
    refine ⟨.inl ds,.inl ⟨obs,short⟩,?_,fun u hm => sub u (incl u hm)⟩
    have l := obs.1.length
    cases ds with
    | nil => simp at l
    | cons a ds => exact ⟨G.tail a,by simp [support]⟩
  have imm := al.immersion check
  have app : Appears G cert.id w := ⟨imm.embed t h (catalogue_properties cert.id).diameter,
    imm.toStars,fun _ => al.neighbor check,al.direction check (catalogue_belt cert.id)⟩
  have first := (catalogue_belt cert.id).linked _
    (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have small : m.id.val ≤ 32 := of_decide_eq_true (List.all_eq_true.mp early _ mem)
  have bound : cert.id.val ≤ 32 := by unfold cert turnStamp; split <;> exact small
  exact ⟨.inr (cert.id,w),.inr ⟨app,.inl bound⟩,⟨_,(start cert.id).1,first.1.1,first.1.2,rfl⟩,sub⟩

end MinorHub

/-- Lemma 6.5(i), minor hubs. No lower bound is imposed on the neighbors.
A neighbor of degree at most four itself gives the conclusion. -/
theorem small_strong {n e f : Nat} {G : Plane.Rotation n e f} (t : G.Triangulated) :
    ∀ v, 5 ≤ t.graph.degree v → t.graph.degree v ≤ 6 →
      0 < t.graph.finalCharge (phi t) v →
        Graph.hit (support G) (shortCycle G) (earlyOrSingleton G) (t.graph.Ball v 2) := by
  intro v lo hi positive
  apply Classical.byContradiction
  intro no
  apply Int.not_le_of_gt positive
  apply no_positive (by unfold Minor D; omega)
  · intro y edge
    apply Classical.byContradiction
    intro small
    have le : t.graph.degree y ≤ 4 := by unfold D at small; omega
    obtain ⟨i,F,choice,app,_,sing⟩ := low_appearance t le
    apply no
    have bound : 8200 ≤ i.val := by rcases choice with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
    refine ⟨.inr (i,F),.inr ⟨app,.inr bound⟩,⟨y,(sing y).mpr rfl⟩,?_⟩
    intro u hu
    rw [(sing u).mp hu]
    exact ⟨.step (.self 1) (.inl rfl) ((t.adjacency _ _).mpr edge),.inr (by omega)⟩
  · exact fun _ p _ diagram => no (MinorHub.realizes p diagram)

theorem small_positive {n e f : Nat} {G : Plane.Rotation n e f} (t : G.Triangulated) :
    ∀ v, 5 ≤ t.graph.degree v → t.graph.degree v ≤ 6 →
      0 < t.graph.finalCharge (phi t) v → found G (t.graph.Ball v 2) := by
  intro v lo hi pos
  obtain ⟨obj,proof,mem,sub⟩ := small_strong t v lo hi pos
  refine ⟨obj,proof.imp_right ?_,mem,sub⟩
  rcases obj with ds|⟨i,u⟩
  · exact False.elim
  · exact And.left

#print axioms small_strong
#print axioms small_positive
end DFlat.Structure
