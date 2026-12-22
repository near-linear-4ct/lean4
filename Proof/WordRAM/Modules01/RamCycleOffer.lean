import RamOffer

/-! Present the checked cycle candidates at one seed to greedy selection,
preserving the order of the bounded-walk enumeration. -/

namespace DFlat.Ram.Local
open DFlat.Ram.Probe Physical Plane Plane.Rotation
noncomputable section

variable {n m f : ℕ} {G : Rotation n m f} {P : Site → Prop}

def cycleEntry (r : G.Rows) (ds : List (Plane.Dart m)) : Entry (n+1) :=
  item r (ds.map G.tail) (encodeCycle ds)

def cycleGroup (r : G.Rows) (x : Fin (n+1)) : List (Entry (n+1)) :=
  (((r.candidates x).filter r.check).map (cycleEntry r))

def shortGroup (r : G.Rows) (x : Fin (n+1)) : List (Entry (n+1)) :=
  (((r.candidates x).filter (fun ds => r.check ds && decide (ds.length ≤ 4))).map (cycleEntry r))

private theorem walks_seed (r : G.Rows) (x : Fin (n+1)) {ds : List (Plane.Dart m)}
    {k : ℕ} (mem : ds ∈ r.walks x (k+1)) : x ∈ ds.map G.tail := by
  rw [Rows.walks,List.mem_flatMap] at mem
  obtain ⟨d,member,ds⟩ := mem
  obtain ⟨rest,_,rfl⟩ := List.mem_map.mp ds
  have atX : d ∈ r.incident x := by
    simp only [Rows.boundedRow] at member
    split at member
    · exact List.mem_of_mem_take member
    · simp at member
  exact List.mem_map.mpr ⟨d,List.mem_cons_self,(r.mem x d).mp atX⟩

theorem cycle_candidate_seed (r : G.Rows) (x : Fin (n+1)) {ds : List (Plane.Dart m)}
    (mem : ds ∈ (r.candidates x).filter r.check) : x ∈ ds.map G.tail := by
  have found := (List.mem_filter.mp mem).1
  simp only [Rows.candidates,List.mem_append] at found
  rcases found with (h | h) | h
  · exact walks_seed (k := 2) r x h
  · exact walks_seed (k := 3) r x h
  · exact walks_seed (k := 4) r x h

theorem cycleGroup_seed (r : G.Rows) (x : Fin (n+1)) {e : Entry (n+1)}
    (mem : e ∈ cycleGroup r x) : x ∈ e.use := by
  obtain ⟨ds,h,rfl⟩ := List.mem_map.mp mem
  exact cycle_candidate_seed r x h

private theorem live_path (ds : List ArcExpr)
    (path : ∀ i, P i → ∀ a ∈ ds, PathArc i a)
    (ready : ∀ i, P i → Ready i) :
    Live P (fun i =>
      let d := ds.map (fun a => a.1 i)
      if (row i).check d then [cycleEntry (row i) d] else []) := by
  let read (i : Site) := ds.map (fun a => a.1 i)
  let pass (i : Site) := (row i).check (read i)
  have dart (a : ArcExpr) (ma : a ∈ ds) : DartAt P a.1 :=
    .leaf a.2 (fun i hi => (path i hi a ma).1)
  have test : Kn P pass := by
    have observed := cycle_test (P := P) (ds.map Prod.fst) (by
      intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact dart b hb) (by
      intro i hi a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact (path i hi b hb).2)
    exact observed.congr (fun i _ => by simp [pass,read,Function.comp_def])
  apply Live.branch test
  · let Q (i : Site) := P i ∧ pass i = true
    have data : Block model Q (fun i => encodeCycle (read i)) := by
      simp only [encodeCycle,read,List.length_map,List.map_map,Function.comp_def]
      apply Block.cons
      · apply Word.const
        intro i hi
        have passTrue := hi.2
        simp only [pass,Rows.check,Bool.and_eq_true,decide_eq_true_eq,read,List.length_map] at passTrue
        have lengthBound := passTrue.1.1.1.1.1
        change ds.length < 2^i.w
        have room := i.big
        omega
      · exact symbolic ds (fun a ma => (dart a ma).mono (fun _ hi => hi.1))
    let nodes : List Node := ds.map (fun a i => i.G.tail (a.1 i))
    refine (Live.single nodes ?_ ?_ (fun i hi => ready i hi.1) data).congr ?_
    · intro x hx
      obtain ⟨a,ma,rfl⟩ := List.mem_map.mp hx
      exact (dart a ma).tail.mono (fun _ hi => hi.1)
    · intro i hi x hx
      obtain ⟨a,ma,rfl⟩ := List.mem_map.mp hx
      exact (path i hi.1 a ma).2
    · intro i hi
      change item (row i) (nodes.map (fun x => x i)) (encodeCycle (read i)) :: [] =
        if pass i then [cycleEntry (row i) (read i)] else []
      simp only [hi.2,ite_true,cycleEntry,nodes,read,List.map_map,Function.comp_def]
  · apply (Live.nil _).congr
    intro i hi
    change [] = if pass i then [cycleEntry (row i) (read i)] else []
    simp [hi.2]

private theorem live_paths (ws : List (List ArcExpr))
    (paths : ∀ i, P i → Paths i ws) (ready : ∀ i, P i → Ready i) :
    Live P (fun i =>
      ((ws.filter (fun ds => (row i).check (ds.map (fun a => a.1 i)))).map
        (fun ds => cycleEntry (row i) (ds.map (fun a => a.1 i))))) := by
  induction ws with
  | nil => exact Live.nil P
  | cons ds ws ih =>
    have first := live_path ds (fun i hi => paths i hi ds List.mem_cons_self) ready
    have rest := ih (fun i hi p hp => paths i hi p (List.mem_cons_of_mem _ hp))
    apply (first.append rest).congr
    intro i _
    cases e : (row i).check (ds.map (fun a => a.1 i)) <;> simp [e]

/-- The fixed plan tests each bounded candidate and offers the successful
cycles to the first-unblocked selection in enumeration order. -/
theorem cycle_live {x : Node} (h : Vertex P x) (ready : ∀ i, P i → Ready i) :
    Live P (fun i => cycleGroup (row i) (x i)) := by
  apply Live.bind h.candidates
  intro ws
  refine (live_paths ws (fun i hi => hi.2.2) (fun i hi => ready i hi.1)).congr ?_
  intro i hi
  simp only [cycleGroup,hi.2.1,pathDarts,List.filter_map,List.map_map,Function.comp_def]

/-- The lengths are fixed at each candidate-list leaf, before the cycle tests. -/
theorem short_live {x : Node} (h : Vertex P x) (ready : ∀ i, P i → Ready i) :
    Live P (fun i => shortGroup (row i) (x i)) := by
  apply Live.bind h.candidates
  intro ws
  let short := ws.filter (fun ds => decide (ds.length ≤ 4))
  refine (live_paths short (fun i hi ds mem => hi.2.2 ds (List.mem_filter.mp mem).1)
    (fun i hi => ready i hi.1)).congr ?_
  intro i hi
  simp only [short, shortGroup, hi.2.1, pathDarts, List.filter_map, List.filter_filter,
    List.map_map, Function.comp_def, List.length_map]

theorem short_lists (r : G.Rows) :
    (List.finRange (n+1)).flatMap
        (fun x => (r.candidates x).filter (fun ds => r.check ds && decide (ds.length ≤ 4))) =
      r.search.filter (fun ds => decide (ds.length ≤ 4)) := by
  simp only [Rows.search, List.filter_filter, List.filter_flatMap, Bool.and_comm]

theorem short_flatten (r : G.Rows) :
    (List.finRange (n+1)).flatMap (shortGroup r) =
      (r.search.filter (fun ds => decide (ds.length ≤ 4))).map (cycleEntry r) := by
  rw [← short_lists r, List.map_flatMap]
  rfl

#print axioms cycle_candidate_seed
#print axioms cycleGroup_seed
#print axioms cycle_live

end
end DFlat.Ram.Local
