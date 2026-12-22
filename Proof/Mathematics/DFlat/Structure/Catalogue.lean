import DFlat.Structure.AllFans
import DFlat.Structure.AllBounds
import DFlat.Structure.Outer

/-! The numerical and path properties, together with the face-reinsertion
theorem. This is an indexed catalogue. No assertion of isomorphism or
distinctness of its elements is needed here. -/
namespace DFlat.Structure
open Trace AllD Plane.Small

theorem paths (i : Fin 8200) : PathCriterion (entry i) :=
  (verified i).criterion (diameter i)

structure Properties (i : Nat) (g : Patch) : Prop where
  diameter : BoundedDiameter g 4
  paths : PathCriterion g
  ordinary : i ≠ 5059 → Ordinary g
  exceptional : i = 5059 → Exceptional g
  degreeBound : ∀ v, Internal g v → 3 ≤ degree g v ∧ degree g v ≤ 12
  size : Size g
  face : FaceReducible g 25

theorem entry_properties (i : Fin 8200) : Properties i.val (entry i) :=
  ⟨diameter i, paths i, ordinary i, (bounds i).exceptional,
   fun v hv => ⟨Nat.le_trans (by decide : 3 ≤ 5) ((bounds i).limits v hv).1,
     ((bounds i).limits v hv).2⟩, size i, checked i⟩

noncomputable def catalogue (i : Fin 8202) : Patch :=
  if h : i.val < 8200 then entry ⟨i.val,h⟩ else if i.val = 8200 then triangle else square

theorem singleton {i : Nat} {g : Patch} (hi : i ≠ 5059)
    (h : g.inner = 1) (hr : g.ring ≤ 18)
    (lo : 3 ≤ degree g g.ring) (up : degree g g.ring ≤ 12) (f : FaceReducible g 25) :
    Properties i g := by
  have r : Internal g g.ring := by unfold Internal; omega
  have eq : ∀ u, Internal g u → u = g.ring := by unfold Internal; intros; omega
  have close : ∀ k u v, Internal g u → Internal g v → Within g k u v := by
    intro k u v hu hv
    rw [eq u hu,eq v hv]
    exact .stay r
  refine ⟨close 4,?_,?_,fun e => False.elim (hi e),?_,⟨by omega,hr⟩,f⟩
  · intro u v w bad
    exact False.elim (bad (close 3 u v w.first w.symm.first))
  · exact fun _ => ⟨g.ring,⟨r,fun v hv => close 2 _ v r hv⟩,fun v hv _ => eq v hv⟩
  · intro v hv
    rw [eq v hv]
    exact ⟨lo,up⟩

theorem catalogue_properties (i : Fin 8202) : Properties i.val (catalogue i) := by
  unfold catalogue
  split
  · exact entry_properties ⟨i.val,by assumption⟩
  split
  · exact singleton (by omega) rfl (by decide) (by decide) (by decide)
      (degree_three.weaken (by decide))
  · exact singleton (by omega) rfl (by decide) (by decide) (by decide)
      (degree_four.weaken (by decide))

/-- Lemma 3.1(ii) for the catalogue on a triangular completion. -/
theorem boundary_path {n e f : Nat} {G : Plane.Rotation n e f}
    (i : Fin 8202) (C : Outer.Completion (catalogue i) G) {u v : Nat}
    (dist : Within (catalogue i) 4 u v) (far : ¬ Within (catalogue i) 3 u v) :
    let g := catalogue i
    ∃ a b c, Internal g a ∧ Internal g b ∧ Internal g c ∧
      adjacent g u a ∧ adjacent g a b ∧ adjacent g b c ∧ adjacent g c v ∧
      [u,a,b,c,v].Nodup ∧
      (Outer.Boundary g G u a b c v → Good g a ∨ Good g b ∨ Good g c) :=
  Outer.path_condition C (catalogue_properties i).paths dist far

#print axioms boundary_path
#print axioms paths
#print axioms entry_properties
#print axioms catalogue_properties
end DFlat.Structure
