import FlatPair
import DFlat.Flat.FinalRun

/-! The last two rounds of the interval screen, using proved pair
obstructions for the signatures which are not disjoint. -/
namespace DFlat.Flat
open Plane Structure Rules.Wheel
set_option maxRecDepth 100000
set_option maxHeartbeats 0

variable {n e f : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}
    {x y : Fin (n+1)} {s : State} {F : Nat → Fin (n+1)}

private theorem shift {a b} (no : ¬found G (t.graph.Near x 4))
    (ma : t.graph.Near x 2 a) (mb : t.graph.Near x 2 b)
    (f : found G (fun z => t.graph.Ball a 2 z ∨ t.graph.Ball b 2 z)) : False := by
  obtain ⟨o,po,non,sub⟩ := f
  refine no ⟨o,po,non,?_⟩
  intro z mem
  rcases sub z mem with h|h
  · exact ma.join h.1.near
  · exact mb.join h.1.near

private theorem narrow {A : List State} {choices : List Nat} {k : Nat}
    (sound : ∀ s ∈ A, Edge.soundWord s.word = true)
    (size : A.length = choices.length) (tested : removed A (A.zip choices))
    (no : ¬ found G (t.graph.Near x 4))
    (given : ∀ y, t.graph.Near x (k+1) y → 7 ≤ t.graph.degree y →
      ∃ s ∈ A, ∃ F, s.Realizes t y F)
    (radius : k ≤ 1) (dist : t.graph.Near x k y) (high : 7 ≤ t.graph.degree y) :
    ∃ s ∈ keep A choices, ∃ F, s.Realizes t y F := by
  obtain ⟨s,ms,F,h⟩ := given y (dist.mono (by omega)) high
  rcases reduced size tested ms with m|⟨i,ex⟩
  · exact ⟨s,m,F,h⟩
  obtain ⟨mi,large,prune⟩ := picked ex
  obtain ⟨_,_,step⟩ := Edge.rim_turn h (sound _ ms) mi
  have ne := (t.adjacency _ _).mpr step.edge
  have d := dist.step ne
  have hi := (State.high_iff h mi).mp large
  obtain ⟨r,mr,H,g⟩ := given _ d hi
  obtain ⟨j,mj,back⟩ := Edge.hits g (sound _ mr)
    ((t.adjacency _ _).mp (t.graph.sym ne))
  have hj : 7 ≤ t.graph.degree (H j) := back.symm ▸ high
  have overlap := allowed h g (sound _ ms) (sound _ mr) mi mj hi hj rfl back
  have my := dist.mono (show k ≤ 2 by omega)
  have mm := d.mono (show k+1 ≤ 2 by omega)
  apply False.elim
  rcases prune r mr j mj ((State.high_iff g mj).mpr hj) overlap with p|p
  · exact shift no my mm (all_pairs _ p t h g rfl back)
  · exact shift no mm my (all_pairs _ p t g h back rfl)

theorem final_of_checks
    (size3 : pool3.length = eliminate3.length) (size4 : pool4.length = eliminate4.length)
    (tested3 : removed pool3 (pool3.zip eliminate3))
    (tested4 : removed pool4 (pool4.zip eliminate4))
    (gone : keep pool4 eliminate4 = [])
    (sound : ∀ s ∈ pool3, Edge.soundWord s.word = true)
    (t : G.Triangulated) (no : ¬found G (t.graph.Near x 4))
    (given : ∀ y, t.graph.Near x 2 y → 7 ≤ t.graph.degree y →
      ∃ s ∈ pool3, ∃ F, s.Realizes t y F)
    (high : 7 ≤ t.graph.degree x) : False := by
  have fourth : ∀ y, t.graph.Near x 1 y → 7 ≤ t.graph.degree y →
      ∃ s ∈ pool4, ∃ F, s.Realizes t y F :=
    fun _ close hi => narrow (k:=1) sound size3 tested3 no given (by decide) close hi
  have sound4 : ∀ s ∈ pool4, Edge.soundWord s.word = true :=
    fun s m => sound s (keep_subset (A:=pool3) (choices:=eliminate3) m)
  obtain ⟨s,m,_⟩ := narrow (k:=0) sound4 size4 tested4 no fourth (by decide) (.self 0) high
  exact List.not_mem_nil (gone ▸ m : s ∈ ([] : List State))

theorem final_rounds (sound : ∀ s ∈ pool3, Edge.soundWord s.word = true)
    (t : G.Triangulated) (no : ¬found G (t.graph.Near x 4))
    (given : ∀ y, t.graph.Near x 2 y → 7 ≤ t.graph.degree y →
      ∃ s ∈ pool3, ∃ F, s.Realizes t y F)
    (high : 7 ≤ t.graph.degree x) : False :=
  final_of_checks len3 len4 step3 (List.all_eq_true.mp step4) empty5 sound t no given high

#print axioms final_rounds
end DFlat.Flat
