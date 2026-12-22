import RamRowTest

/-! The finite route enumeration keeps a word expression for each assigned
vertex. Every plan leaf contains the ordered list of assignments produced
by the route search. -/

namespace DFlat.Ram.Local
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam
open DFlat.Ram.Probe

abbrev Assignment := (ℕ → Node) × (ℕ → Expr)

def Assigned (i : Site) (a : Assignment) : Prop :=
  ∀ j, Has model i (a.2 j) (a.1 j i).val

variable {P : Site → Prop} {a : Assignment}

theorem Assigned.vertex (ok : ∀ i, P i → Assigned i a) (j : ℕ) :
    Vertex P (a.1 j) :=
  .leaf (a.2 j) fun i hi => ok i hi j

private def Assignment.write (a : Assignment) (j : ℕ) (u : Node) (e : Expr) : Assignment :=
  (fun k i => Find.write (fun l => a.1 l i) j (u i) k, fun k => if k = j then e else a.2 k)

private theorem Assigned.write {i : Site} (ok : Assigned i a) {j : ℕ} {u : Node} {e : Expr}
    (value : Has model i e (u i).val) : Assigned i (a.write j u e) := by
  intro k
  by_cases same : k = j
  · simpa only [Assignment.write, Find.write, ite_eq_left same] using value
  · simpa only [Assignment.write, Find.write, ite_eq_right same] using ok k

private theorem flatMapPlan (js : List ℕ) (result : ∀ i : Site, ℕ → List (Find.MapV i.n))
    (plans : ∀ j ∈ js, Plan model (fun i (vs : List Assignment) =>
      result i j = vs.map (fun b k => b.1 k i) ∧ ∀ b ∈ vs, Assigned i b) P) :
    Plan model (fun i (vs : List Assignment) =>
      js.flatMap (result i) = vs.map (fun b k => b.1 k i) ∧ ∀ b ∈ vs, Assigned i b) P := by
  induction js with
  | nil => exact .leaf [] (fun _ _ => by simp)
  | cons j js ih =>
    refine Plan.bind (plans j List.mem_cons_self) fun first => ?_
    have rest := ih (fun k hk => plans k (List.mem_cons_of_mem _ hk))
    refine Plan.bind (rest.restrict (fun _ h => h.1)) fun last => .leaf (first ++ last) ?_
    intro i h
    refine ⟨?_, ?_⟩
    · rw [List.flatMap_cons, h.1.2.1, h.2.1, List.map_append]
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact h.1.2.2 _ hb
      · exact h.2.2 _ hb

/-- Follow the route list, branching over the bounded outgoing row when
an instruction assigns a vertex for the first time. -/
theorem enumeratePlan (ps : List Find.Instruction) (seen : List ℕ) (a : Assignment)
    (ok : ∀ i, P i → Assigned i a) :
    Plan model (fun i (vs : List Assignment) =>
      Find.enumerate (row i) seen (fun j => a.1 j i) ps = vs.map (fun b j => b.1 j i) ∧
        ∀ b ∈ vs, Assigned i b) P := by
  induction ps generalizing P seen a with
  | nil => exact .leaf [a] (fun i hi => by simpa [Find.enumerate] using ok i hi)
  | cons p ps ih =>
    by_cases visit : p.1 ∈ seen ∧ p.2 ∉ seen
    · let Q : Site → Prop := fun i =>
        P i ∧ decide (((row i).incident (a.1 p.1 i)).length ≤ 12) = true
      have source := Assigned.vertex ok p.1
      have low (i) (hi : Q i) : ((row i).incident (a.1 p.1 i)).length ≤ 12 :=
        of_decide_eq_true hi.2
      refine Known.branch source.low ?_ ?_
      · refine Plan.bind ((source.mono (Q := Q) fun _ hi => hi.1).lengthPlan low) fun n => ?_
        let S : Site → Prop := fun i => Q i ∧ ((row i).incident (a.1 p.1 i)).length = n
        let result (i : Site) (j : ℕ) :=
          Find.enumerate (row i) (p.2 :: seen)
            (Find.write (fun k => a.1 k i) p.2 (i.G.head (atD i (a.1 p.1 i) j))) ps
        have plans (j) (_ : j ∈ List.range n) : Plan model (fun i (vs : List Assignment) =>
            result i j = vs.map (fun b k => b.1 k i) ∧ ∀ b ∈ vs, Assigned i b) S := by
          let u : Node := fun i => i.G.head (atD i (a.1 p.1 i) j)
          have head : Vertex S u := ((source.dart j).head).mono fun _ hi => hi.1.1
          refine Plan.bind head fun e => ih (p.2 :: seen) (a.write p.2 u e) ?_
          intro i hi
          exact (ok i hi.1.1.1).write hi.2
        refine Plan.map (flatMapPlan (List.range n) result plans) id ?_
        intro i vs hi spec
        have bound := low i hi.1
        have take : ((row i).incident (a.1 p.1 i)).length ≤ 13 := by omega
        rw [Find.enumerate, ite_eq_left visit, Plane.Rotation.Rows.boundedRow,
          List.take_of_length_le take, ite_eq_left bound, row_eq i _ n hi.2, List.flatMap_map]
        exact spec
      · refine .leaf [] ?_
        intro i hi
        have high := of_decide_eq_false hi.2
        have above : ¬ min 13 ((row i).incident (a.1 p.1 i)).length ≤ 12 := by omega
        simp [Find.enumerate, visit, Plane.Rotation.Rows.boundedRow, List.length_take, above]
    · refine Plan.map (ih seen a ok) id ?_
      intro i vs hi spec
      simpa [Find.enumerate, visit] using spec

/-- Start the route search with every vertex initialized to the seed. -/
theorem enumerateConstPlan (ps : List Find.Instruction) (seen : List ℕ)
    (u : Node) (h : Vertex P u) :
    Plan model (fun i (vs : List Assignment) =>
      Find.enumerate (row i) seen (fun _ => u i) ps = vs.map (fun b j => b.1 j i) ∧
        ∀ b ∈ vs, Assigned i b) P := by
  refine Plan.bind h fun e => enumeratePlan ps seen (fun _ => u, fun _ => e) ?_
  exact fun _ hi _ => hi.2

end DFlat.Ram.Local
