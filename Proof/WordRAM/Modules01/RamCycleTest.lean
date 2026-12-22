import RamSite
import RamBoolProbe
import RamRowTest

/-! A fixed candidate is tested with a finite RAM plan. Its darts are
word probes and any additional neighbors come from bounded rows. -/

namespace DFlat.Ram.Local
open DFlat.Ram.Probe Plane Plane.Rotation

variable {P : Site → Prop} {ds : List Arc} {a : Arc} {x y : Node}

private theorem contains_map {α β : Type} [BEq β] [LawfulBEq β]
    (ds : List α) (f : α → β) (x : β) :
    ds.any (fun a => f a == x) = (ds.map f).contains x := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,beq_iff_eq,List.contains_iff_mem,List.mem_map]

private theorem contains_dart (darts : ∀ b ∈ ds, DartAt P b) (probe : DartAt P a) :
    Kn P (fun i => (ds.map (fun b => b i)).contains (a i)) := by
  refine (Known.any ds (fun b h => (darts b h).test probe)).congr ?_
  intro i _
  exact contains_map ds (fun b => b i) (a i)

private theorem contains_tail (darts : ∀ b ∈ ds, DartAt P b) (probe : Vertex P x) :
    Kn P (fun i => ((ds.map (fun b => b i)).map i.G.tail).contains (x i)) := by
  refine (Known.any ds (fun b h => (darts b h).tail.test probe)).congr ?_
  intro i _
  rw [List.map_map]
  exact contains_map ds (fun b => i.G.tail (b i)) (x i)

private theorem segment_test (darts : ∀ a ∈ ds, DartAt P a)
    (start : Vertex P x) (finish : Vertex P y) :
    Kn P (fun i => Rows.segment (G := i.G) (x i) (ds.map (fun a => a i)) (y i)) := by
  induction ds generalizing x with
  | nil => exact start.test finish
  | cons a ds ih =>
    have first := darts a List.mem_cons_self
    have rest : ∀ b ∈ ds, DartAt P b := fun b h => darts b (List.mem_cons_of_mem _ h)
    exact (first.tail.test start).and (ih rest first.head)

private theorem distinct_tails (darts : ∀ a ∈ ds, DartAt P a) :
    Kn P (fun i => decide (((ds.map (fun a => a i)).map i.G.tail).Nodup)) := by
  induction ds with
  | nil => exact Known.fixed model P true
  | cons a ds ih =>
    have first := darts a List.mem_cons_self
    have rest : ∀ b ∈ ds, DartAt P b := fun b h => darts b (List.mem_cons_of_mem _ h)
    refine ((contains_tail rest first.tail).not.and (ih rest)).congr ?_
    intro i _
    apply Bool.eq_iff_iff.mpr
    simp [Bool.eq_false_iff]

private theorem simple_test (darts : ∀ a ∈ ds, DartAt P a) :
    Kn P (fun i => Rows.simple i.G (ds.map (fun a => a i))) := by
  have closed : Kn P (fun i => match ds.map (fun a => a i) with
      | [] => false
      | a :: _ => Rows.segment (G := i.G) (i.G.tail a) (ds.map (fun a => a i)) (i.G.tail a)) := by
    cases ds with
    | nil => exact Known.fixed model P false
    | cons a ds =>
      have first := (darts a List.mem_cons_self).tail
      exact segment_test darts first first
  refine (((Known.fixed model P (decide (3 ≤ ds.length))).and
    (distinct_tails darts)).and closed).congr ?_
  intro i _
  cases ds <;> simp [Rows.simple]

private theorem no_chord_test (darts : ∀ a ∈ ds, DartAt P a)
    (low : ∀ i, P i → ∀ a ∈ ds, ((row i).incident (i.G.tail (a i))).length ≤ 12) :
    Kn P (fun i => (row i).noChord (ds.map (fun a => a i))) := by
  refine (Known.all ds (f := fun i a => ((row i).incident (i.G.tail (a i))).all fun b =>
    !((ds.map (fun a => a i)).map i.G.tail).contains (i.G.head b) ||
      (ds.map (fun a => a i)).contains b || (ds.map (fun a => a i)).contains (rev b))
    ?_).congr ?_
  · intro a ha
    apply (darts a ha).tail.all (fun i hi => low i hi a ha)
    intro Q b sub probe
    have observed : ∀ a ∈ ds, DartAt Q a := fun a h => (darts a h).mono sub
    exact ((contains_tail observed probe.head).not.or (contains_dart observed probe)).or
      (contains_dart observed probe.reverse)
  · intro i _
    simp only [Rows.noChord,List.all_map]
    rfl

private theorem inspect_test (darts : ∀ a ∈ ds, DartAt P a) (q : Bool) :
    Kn P (fun i => Rows.inspect i.G (ds.map (fun a => a i)) q) := by
  let side : List Arc := if q then ds else ds.map (fun a i => rev (a i))
  have available : ∀ a ∈ side, DartAt P a := by
    cases q
    · simp only [side,Bool.false_eq_true,ite_false,List.mem_map]
      rintro a ⟨b,hb,rfl⟩
      exact (darts b hb).reverse
    · exact darts
  have side_eq (i : Site) : side.map (fun a => a i) =
      if q then ds.map (fun a => a i) else (ds.map (fun a => a i)).map rev := by
    cases q <;> simp [side,List.map_map,Function.comp_def]
  have off : Kn P (fun i => side.all fun a =>
      !((ds.map (fun a => a i)).map i.G.tail).contains (i.G.opposite (a i))) :=
    Known.all side (fun a ha => (contains_tail darts (available a ha).opposite).not)
  have different : Kn P (fun i => side.any fun a => side.any fun b =>
      i.G.opposite (a i) != i.G.opposite (b i)) := by
    apply Known.any side
    intro a ha
    apply Known.any side
    intro b hb
    exact ((available a ha).opposite.test (available b hb).opposite).not
  refine (off.and ((Known.fixed model P (ds.length != 5)).or different)).congr ?_
  intro i _
  simp only [Rows.inspect, ← side_eq i,List.all_map,List.any_map,List.length_map]
  rfl

/-- The candidate and its expression list are fixed before the instance.
The only input-dependent scans in the check use the bounded incident rows. -/
theorem cycle_test (ds : List Arc) (darts : ∀ a ∈ ds, DartAt P a)
    (low : ∀ i, P i → ∀ a ∈ ds, ((row i).incident (i.G.tail (a i))).length ≤ 12) :
    Kn P (fun i => (row i).check (ds.map (fun a => a i))) := by
  have bounded : Kn P (fun i => (row i).low (ds.map (fun a => a i))) := by
    apply (Known.fixed model P true).congr
    intro i hi
    symm
    simpa only [Rows.low,List.all_map,Function.comp_apply,List.all_eq_true,decide_eq_true_eq]
      using low i hi
  refine (((((Known.fixed model P (decide (ds.length ≤ 5))).and bounded).and
    (simple_test darts)).and (no_chord_test darts low)).and (inspect_test darts false)).and
      (inspect_test darts true) |>.congr ?_
  intro i _
  simp only [Rows.check,List.length_map]

#print axioms cycle_test

end DFlat.Ram.Local
