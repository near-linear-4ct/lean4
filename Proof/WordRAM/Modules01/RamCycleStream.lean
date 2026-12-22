import RamPatchStream
import RamCycleTest
import RamWalkProbe

/-! A successful cycle contributes its length followed by the dart
indices, in the traversal order used by Rows.search. -/
namespace DFlat.Ram.Local
open DFlat.Ram.Probe Physical Plane
noncomputable section

def encodeCycle {m} (ds : List (Plane.Dart m)) := ds.length :: ds.map idx

def cycleStream (i : Site) (x : V i) :=
  (((row i).candidates x).filter (row i).check).flatMap encodeCycle

theorem Vertex.cycles {P : Site → Prop} {x : Node} (seed : Vertex P x) :
    Block model P (fun i => cycleStream i (x i)) := by
  apply Plan.bind seed.candidates
  intro ws
  let Q := fun i : Site => P i ∧ (row i).candidates (x i) = pathDarts i ws ∧ Paths i ws
  let read := fun (i : Site) (ds : List ArcExpr) => ds.map (fun a => a.1 i)
  have arc (ds) (m : ds ∈ ws) (a) (h : a ∈ ds) : DartAt Q a.1 :=
    .leaf a.2 (fun i hi => (hi.2.2 ds m a h).1)
  have test (ds) (m : ds ∈ ws) : Kn Q (fun i => (row i).check (read i ds)) := by
    have ok := cycle_test (P:=Q) (ds.map Prod.fst) (by
      intro a ha
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
      exact arc _ m _ hp) (by
      intro i hi a ha
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
      exact (hi.2.2 _ m _ hp).2)
    exact ok.congr (fun i _ => by simp [read,Function.comp_def])
  apply sameBlock (filtered (P:=Q) ws (fun i ds => (row i).check (read i ds))
    (fun i ds => encodeCycle (read i ds)) test ?_)
  · intro i hi
    simp only [cycleStream,hi.2.1,pathDarts,List.filter_map,List.flatMap_map,
      Function.comp_def,read]
  · intro ds m
    simp only [encodeCycle,read,List.length_map,List.map_map,Function.comp_def]
    apply Block.cons
    · apply Word.const
      intro i hi
      have pass := hi.2
      simp only [Rotation.Rows.check,Bool.and_eq_true,decide_eq_true_eq,List.length_map] at pass
      exact Nat.lt_trans (Nat.lt_succ_of_le pass.1.1.1.1.1) (Nat.lt_trans (by decide : 6 < 13) i.big)
    · apply symbolic
      intro a h
      exact (arc ds m a h).mono fun _ q => q.1

#print axioms Vertex.cycles
end
end DFlat.Ram.Local
