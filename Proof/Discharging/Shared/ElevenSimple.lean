import Six
import Fifth
import DFlat.Cartwheel.BasicWheel
import DFlat.Cartwheel.Patterns

/-! Degree eleven, the 31 hub words already resolved by a single wheel.
Every entry specifies an embedding in *that* cyclic order. Reversing the
configuration's rows chooses its orientation, never a reflection of the
hub word. -/

namespace DFlat.Structure
open Plane Plane.Rotation Charge Rules Rules.Wheel Cartwheel

namespace SimpleWheel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

private def r2821 : Star.Rows := [[2,3,15,14,13,17,16,19,18,20,1],[7,17,12,14,6],[6,13,12,15,5],[4,5,14,12,3],[9,19,12,17,8],[8,16,12,13,7],[11,20,12,19,10],[10,18,12,16,9],[1,12,18,11,0]]
private def r8193 : Star.Rows := [[1,2,15,14,18,0],[6,7,17,21,20,19,18,13,15,16,5],[3,16,14,13,2],[4,5,14,15,3],[8,9,21,14,7],[0,13,14,19,12],[12,18,14,20,11],[11,19,14,21,10],[10,20,14,17,9]]
private def r8195 : Star.Rows := [[7,14,19,20,21,15,16,17,22,18,6],[8,9,19,13,7],[0,16,13,21,12],[1,17,13,15,0],[2,22,13,16,1],[5,6,13,22,4],[10,20,13,14,9],[11,21,13,19,10],[12,15,13,20,11],[3,4,18,13,17,2]]
private def r8197 : Star.Rows := [[2,24,23,15,22,18,19,20,21,16,17],[7,22,14,23,6],[0,17,14,21,13],[1,2,14,16,0],[10,19,14,22,9],[11,20,14,18,10],[12,21,14,19,11],[13,16,14,20,12],[8,9,18,14,15,7],[5,6,15,14,24,4],[3,4,23,14,2]]
private def r8194 : Star.Rows := [[1,2,15,14,18,0],[7,8,21,20,19,18,13,15,16,17,6],[3,16,14,13,2],[4,17,14,15,3],[5,6,14,16,4],[0,13,14,19,12],[12,18,14,20,11],[11,19,14,21,10],[9,10,20,14,8]]

private def block0 : List (List Nat × Stamp) := [
  ([5,5,5,5,5,5,5,5,5,5,5],⟨2821,r2821.map List.reverse,[0,8,9,10,6,7,4,5,3]⟩),
  ([5,5,5,5,5,5,5,5,5,5,6],⟨2821,r2821.map List.reverse,[0,8,9,10,6,7,4,5,3]⟩),
  ([5,5,5,5,5,5,5,5,5,5,7],⟨2821,r2821.map List.reverse,[0,8,9,10,6,7,4,5,3]⟩),
  ([5,5,5,5,5,5,5,5,5,5,8],⟨2821,r2821.map List.reverse,[0,8,9,10,6,7,4,5,3]⟩)]

private def block1 : List (List Nat × Stamp) := [
  ([5,5,5,5,5,5,5,5,5,6,6],⟨2821,r2821.map List.reverse,[0,6,7,8,4,5,2,3,1]⟩),
  ([5,5,5,5,5,5,5,5,5,6,7],⟨2821,r2821.map List.reverse,[0,6,7,8,4,5,2,3,1]⟩),
  ([5,5,5,5,5,5,5,5,5,7,6],⟨2821,r2821.map List.reverse,[0,6,7,8,4,5,2,3,1]⟩),
  ([5,5,5,5,5,5,5,5,5,7,7],⟨2821,r2821.map List.reverse,[0,6,7,8,4,5,2,3,1]⟩)]

private def block2 : List (List Nat × Stamp) := [
  ([5,5,5,5,5,5,5,5,6,5,6],⟨2821,r2821.map List.reverse,[0,6,7,8,4,5,2,3,1]⟩),
  ([5,5,5,5,5,5,5,5,6,5,7],⟨2821,r2821.map List.reverse,[0,6,7,8,4,5,2,3,1]⟩),
  ([5,5,5,5,5,5,5,5,6,6,6],⟨2821,r2821.map List.reverse,[0,6,7,8,4,5,2,3,1]⟩),
  ([5,5,5,5,5,5,5,5,7,5,6],⟨2821,r2821.map List.reverse,[0,6,7,8,4,5,2,3,1]⟩)]

private def block3 : List (List Nat × Stamp) := [
  ([5,5,5,5,5,5,5,5,7,5,7],⟨2821,r2821.map List.reverse,[0,6,7,8,4,5,2,3,1]⟩),
  ([5,5,5,5,5,5,5,6,5,5,6],⟨8193,r8193,[8,0,9,10,3,7,6,5,4]⟩),
  ([5,5,5,5,5,5,5,6,5,5,7],⟨8193,r8193,[8,0,9,10,3,7,6,5,4]⟩),
  ([5,5,5,5,5,5,5,6,5,6,6],⟨8195,r8195,[0,1,5,6,7,9,2,3,4,8]⟩)]

private def block4 : List (List Nat × Stamp) := [
  ([5,5,5,5,5,5,5,6,6,5,6],⟨8195,r8195.map List.reverse,[0,7,3,2,1,10,6,5,4,11]⟩),
  ([5,5,5,5,5,5,5,7,5,5,6],⟨8193,r8193.map List.reverse,[11,0,10,9,5,1,2,3,4]⟩),
  ([5,5,5,5,5,5,6,5,5,5,6],⟨8193,r8193.map List.reverse,[11,0,10,9,5,1,2,3,4]⟩),
  ([5,5,5,5,5,5,6,5,5,5,7],⟨8193,r8193,[7,0,8,9,2,6,5,4,3]⟩)]

private def block5 : List (List Nat × Stamp) := [
  ([5,5,5,5,5,5,6,5,6,5,6],⟨8197,r8197,[0,10,5,6,1,2,3,4,11,9,8]⟩),
  ([5,5,5,5,5,5,6,5,6,5,7],⟨8197,r8197.map List.reverse,[0,8,2,1,6,5,4,3,7,9,10]⟩),
  ([5,5,5,5,5,5,7,5,5,5,6],⟨8193,r8193.map List.reverse,[11,0,10,9,5,1,2,3,4]⟩),
  ([5,5,5,5,5,5,7,5,6,5,6],⟨8197,r8197,[0,10,5,6,1,2,3,4,11,9,8]⟩)]

private def block6 : List (List Nat × Stamp) := [
  ([5,5,5,5,5,6,5,5,5,5,6],⟨8193,r8193.map List.reverse,[11,0,10,9,5,1,2,3,4]⟩),
  ([5,5,5,5,5,6,5,5,5,5,7],⟨8193,r8193,[6,0,7,8,1,5,4,3,2]⟩),
  ([5,5,5,5,5,6,5,5,6,5,6],⟨8193,r8193,[6,0,7,8,1,5,4,3,2]⟩),
  ([5,5,5,5,5,6,5,6,5,5,6],⟨8193,r8193.map List.reverse,[11,0,10,9,5,1,2,3,4]⟩)]

private def block7 : List (List Nat × Stamp) := [
  ([5,5,5,5,5,7,5,5,5,5,6],⟨8193,r8193.map List.reverse,[11,0,10,9,5,1,2,3,4]⟩),
  ([5,5,5,5,6,5,5,5,6,5,6],⟨8194,r8194,[5,0,6,7,8,4,3,2,1]⟩),
  ([5,5,5,5,6,5,6,5,5,5,6],⟨8194,r8194.map List.reverse,[11,0,10,9,8,1,2,3,4]⟩)]

private def witnesses := block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7

private noncomputable def works (l : List Nat) (s : Stamp) :=
  Wheel.check (catalogue s.id) (start s.id) (rest s.id) s (11::l) (fan 0 (rim 11))

private theorem checked0 : (block0.all fun p => works p.1 p.2) = true := by decide +kernel
private theorem checked1 : (block1.all fun p => works p.1 p.2) = true := by decide +kernel
private theorem checked2 : (block2.all fun p => works p.1 p.2) = true := by decide +kernel
private theorem checked3 : (block3.all fun p => works p.1 p.2) = true := by decide +kernel
private theorem checked4 : (block4.all fun p => works p.1 p.2) = true := by decide +kernel
private theorem checked5 : (block5.all fun p => works p.1 p.2) = true := by decide +kernel
private theorem checked6 : (block6.all fun p => works p.1 p.2) = true := by decide +kernel
private theorem checked7 : (block7.all fun p => works p.1 p.2) = true := by decide +kernel

private theorem verified : (witnesses.all fun p => works p.1 p.2) = true := by
  simp only [witnesses,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,Bool.and_self]

private theorem simpleCoverage : (simple11.all fun l => (witnesses.map Prod.fst).contains l &&
    (l.all fun x => x ≤ 8)) = true := by decide +kernel

variable {n e f : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}
    {v : Nat → Fin (n+1)} {x : Fin (n+1)} {m : Stamp} {d : Nat} {l : List Nat}

/-- A verified wheel stamp forces either an occurrence or a short
separating cycle in its image. The hub can exceed degree eight. -/
theorem wheel_found (deg : t.graph.degree x = d) (root : v 0 = x)
    (perm : ((rim d).map v).Perm (t.graph.nb x))
    (spin : ∀ p ∈ turns (rim d), Rules.Rotation.Turn G x (v p.1) (v p.2))
    (word : (rim d).map (stamp t ∘ v) = l)
    (cap : ∀ a ∈ l, a ≤ 8)
    (pr : Wheel.check (catalogue m.id) (start m.id) (rest m.id) m (d::l) (fan 0 (rim d)) = true) :
    found G (t.graph.Ball x 2) := by
  obtain ⟨model,near⟩ := basicWheel t deg root perm spin word cap
  obtain ⟨w,al,within⟩ := Wheel.realizeOn model pr (P:=t.graph.Ball x 2) near
  have check := (Bool.and_eq_true_iff.mp pr).1
  have sub (y) (h : interior (catalogue m.id) w y) : t.graph.Ball x 2 y := by
    obtain ⟨i,lo,hi,rfl⟩ := h
    exact within i ⟨lo,hi⟩
  by_cases h : ShortIn (catalogue m.id) G w
  · obtain ⟨ds,obs,short,incl⟩ := h
    refine ⟨.inl ds,.inl ⟨obs,short⟩,?_,fun u hm => sub u (incl u hm)⟩
    have sz := obs.1.length
    cases ds with
    | nil => simp at sz
    | cons a ds => exact ⟨G.tail a,by simp [support]⟩
  have imm := al.immersion check
  have app : Appears G m.id w := ⟨imm.embed t h (catalogue_properties m.id).diameter,
    imm.toStars,fun _ => al.neighbor check,al.direction check (catalogue_belt m.id)⟩
  have first := (catalogue_belt m.id).linked _
    (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  exact ⟨.inr (m.id,w),.inr app,⟨_,(start m.id).1,first.1.1,first.1.2,rfl⟩,sub⟩

end SimpleWheel

open SimpleWheel

theorem eleven_simple {n e f : Nat} {G : Plane.Rotation n e f} (t : G.Triangulated)
    {x : Fin (n+1)} {v : Nat → Fin (n+1)}
    (deg : t.graph.degree x = 11) (root : v 0 = x)
    (perm : ((rim 11).map v).Perm (t.graph.nb x))
    (spin : ∀ p ∈ turns (rim 11), Rules.Rotation.Turn G x (v p.1) (v p.2))
    (word : (rim 11).map (stamp t ∘ v) ∈ simple11) : found G (t.graph.Ball x 2) := by
  obtain ⟨mem,cap⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp simpleCoverage _ word)
  obtain ⟨⟨l,m⟩,hm,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp mem)
  exact wheel_found (m:=m) deg root perm spin rfl
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp cap a ha))
    (by rw [← eq]; exact List.all_eq_true.mp SimpleWheel.verified _ hm)

#print axioms eleven_simple
end DFlat.Structure
