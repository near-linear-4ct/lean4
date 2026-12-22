import DFlat.Plane.Decompose
import RestoreChoice
import RestoreConnected

/-! The actual list selected by Discovery.choose controls either the
packed child or the entire rooted decomposition of the original graph.
The bound in the cycle case permits any modified component sizes below
the local ceiling. It does not construct a RAM execution of the recursion. -/
namespace DFlat.Structure
open Outside Plane Plane.Rotation Laminar Recurrence Recurrence.Tree Restore
variable {n e f : Nat} {G : Rotation n e f}

abbrev factor := familyBound * 247

def CyclePlan (G : Rotation n e f) (l : List (Object n e)) :=
  ∃ L : List (List (Dart e)), l = L.map Sum.inl ∧ n+1 ≤ factor*L.length ∧
    (∀ ds ∈ L, G.Obstructing ds ∧ G.Chordless ds) ∧ Apart G L ∧
    ∃ x D cs, Decomposition G L x D cs ∧
      ∀ size : Part n L → Nat, (∀ c ∈ cs, size c ≤ ceiling D.rim c) →
        let big := recursive (n+1) L.length size cs
        Branch factor (n+1) big ∧
        2*factor * big.sum + (n+1) ≤ 2*factor * (n+1) ∧
        2*big.sum + L.length ≤ 2*(n+1) ∧
        (cs.map size).sum ≤ n+1+7*L.length

theorem cycle_plan (t : G.Triangulated) {l}
    (p : Discovery.Output G t (chordless G) l) : CyclePlan G l := by
  obtain ⟨_,ok,pair,many⟩ := p
  let read : Object n e → List (Dart e) := Sum.elim id (fun _ => [])
  have eq (a) (m : a ∈ l) : Sum.inl (β:=PlacementData n) (read a) = a := by
    cases a with
    | inl => rfl
    | inr => exact False.elim (ok _ m).1
  let L := l.map read
  have same : l = L.map Sum.inl := by
    unfold L
    rw [List.map_map]
    exact ((List.map_congr_left eq).trans (List.map_id l)).symm
  have valid (ds) (m : ds ∈ L) : G.Obstructing ds ∧ G.Chordless ds := by
    have entry : Sum.inl ds ∈ l := by rw [same];exact List.mem_map_of_mem m
    exact (ok _ entry).1
  have apart : Apart G L := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ pair
    intro a b ma mb h
    rw [← eq _ ma,← eq _ mb] at h
    exact t.apart_iff.mp h
  have lower : n+1 ≤ factor*L.length := by rw [show L.length = l.length from List.length_map _];exact many
  obtain ⟨x,D,cs,tree⟩ := decompose t (fun a m => (valid a m).1)
    (fun a m => (valid a m).2) apart
  exact ⟨L,same,lower,valid,apart,x,D,cs,tree,tree.shrink lower⟩

def ConfigurationPlan (t : G.Triangulated) (l : List (Object n e)) :=
  ∃ xs : List (PlacementData n), l = xs.map Sum.inr ∧
    (∀ a ∈ xs, patchOK t a) ∧ Separated G xs ∧ n+1 ≤ factor * xs.length ∧
    Branch factor (n+1) [(remaining xs).length] ∧
    factor * (remaining xs).length + (n+1) ≤ factor * (n+1) ∧
    Connected (residual G xs) (fun _ => True) ∧ Restores G xs

theorem selection_plan (t : G.Triangulated) (r : G.Rows) :
    CyclePlan G (Discovery.choose r t) ∨ ConfigurationPlan t (Discovery.choose r t) := by
  rcases Restore.selected t r with cy | ⟨xs,eq,ok,sep,bound,branch,shrink,rest⟩
  · exact .inl (cycle_plan t cy)
  · exact .inr ⟨xs,eq,ok,sep,bound,branch,shrink,residual_connected ok sep,rest⟩

#print axioms selection_plan
end DFlat.Structure
