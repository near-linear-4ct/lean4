import RamDiskReplay
import DFlat.Cycles.FourCost

/-! Use one or two component searches to obtain the second palette for
a quadrilateral. The same replay evaluator is used for pentagons. -/
namespace DFlat.Ram.Disk
open GraphMinor.Compute Physical Outside DFlat.Cycles DFlat.Cycles.Five DFlat.Ram.Probe Classical

def squareArcs (c : Context) :=
  [(c.ring 0,c.ring 1),(c.ring 1,c.ring 2),(c.ring 2,c.ring 3),(c.ring 3,c.ring 0)]

def squareScript (p : Fin 3) : Replay (Fin 5) :=
  .probe 0 (.at 0 0) (.swapped 0 p 0) 0 (.test 2
    (.probe 0 (.at 0 1) (.swapped 0 p 1) 1 (.save 1 (.returned [1,0])))
    (.save 1 (.returned [1,0])))

private theorem square_slots (p : Fin 3) : (squareScript p).wellPlaced := by
  change 0 < 7 ∧ 0 < 7 ∧ 0 < 7 ∧
    ((0 < 7 ∧ 0 < 7 ∧ 0 < 7 ∧ 1 < 7 ∧ _ ∧ 2 ≤ 7) ∧ (1 < 7 ∧ _ ∧ 2 ≤ 7))
  decide

def squareBefore (i : Instance) := i.values.bank 0 ∘ i.c.ring

def squarePart (c : Paint) := Four.partition (c 0) (c 1) (c 2) (c 3)

def squareDiag (base alt : Paint) : Four.Diagonal :=
  if (alt 0 = alt 2 ↔ base 0 = base 2) then .first else .second

def squareMode (base : Paint) : Four.Diagonal → Four.Mode
  | .first => Four.mode (base 0) (base 2)
  | .second => Four.mode (base 1) (base 3)

structure SquareOutput (i : Instance) (t : State) : Prop where
  stored : ∃ a : Values i.c, Stored i.c t a ∧ a.bank 0 = i.values.bank 0 ∧
    Four.covers (i.c.ring 0) (i.c.ring 1) (i.c.ring 2) (i.c.ring 3) (a.bank 0) (a.bank 1)
      (squareDiag (a.bank 0 ∘ i.c.ring) (a.bank 1 ∘ i.c.ring))
      (squareMode (a.bank 0 ∘ i.c.ring) (squareDiag (a.bank 0 ∘ i.c.ring) (a.bank 1 ∘ i.c.ring)))
  count : t.regs 695 = 2
  layout : LayoutRegs i.s t
  frame : ∀ a, a ∉ replayScratch → t.arrs a = i.s.arrs a

private theorem square_eval (p : Fin 3) (i : Instance) :
    replayValue (squareScript p) i =
      let hit := decide (Four.comp i.c.graph (i.values.bank 0) p (i.c.ring 0) (i.c.ring 2))
      [Four.exchange i.c.graph (i.values.bank 0) p (if hit then i.c.ring 1 else i.c.ring 0),
        i.values.bank 0] := by
  let H := i.c.graph
  let c := i.values.bank 0
  have query (x : Fin (i.c.n+1)) :
      recolor c (c x) (Four.pair p (c x)) (exactOracle H c (c x) (Four.pair p (c x)) x) =
        Four.exchange H c p x :=
    ((exact_correct H).flip c (c x) (Four.pair p (c x)) x).trans (Four.exchange_five H c p x).symm
  simp only [replayValue,squareScript,Replay.map,Replay.mapColor,Replay.eval,Replay.QueryColor.eval,
    List.map_cons,List.map_nil,Replay.put_self,Replay.put_other _ (by decide : (0 : Nat) ≠ 1)]
  change (if _ then recolor c _ _ _ :: _ else recolor c _ _ _ :: _) = _
  rw [query,query]
  have test : exactOracle H c (c (i.c.ring 0)) (Four.pair p (c (i.c.ring 0)))
      (i.c.ring 0) (i.c.ring 2) =
      decide (Four.comp H c p (i.c.ring 0) (i.c.ring 2)) := rfl
  rw [test]
  split <;> rfl

def squareInput (i : Instance) : Prop :=
  valid i ∧ Edges i.c.graph (squareArcs i.c) ∧ DiskOrder i.c.graph (squareArcs i.c)

theorem ram_square_schedule :
    RealizesLinear probeModel squareInput (fun i => i.c.n) SquareOutput := by
  have part : Fixed probeModel squareInput (fun i => squarePart (squareBefore i)) :=
    ((Fixed.vector (fun j => color_fixed 0 j (by decide))).map squarePart).mono (fun _ h => h.1)
  apply part.compileLinear
  intro p
  obtain ⟨cmd,C,run⟩ := ram_replay (squareScript p) (square_slots p)
  refine ⟨cmd,C,?_⟩
  rintro i ⟨⟨valid,edges,disk⟩,partEq⟩
  obtain ⟨t,k,go,tm,a,stored,short,result,layout,frame⟩ := run i valid
  let c := i.values.bank 0
  have pc := valid.proper 0 (by decide)
  have boundary : Four.Proper (c (i.c.ring 0)) (c (i.c.ring 1)) (c (i.c.ring 2)) (c (i.c.ring 3)) :=
    ⟨pc _ _ (edges (i.c.ring 0,i.c.ring 1) (by simp [squareArcs])),
      pc _ _ (edges (i.c.ring 1,i.c.ring 2) (by simp [squareArcs])),
      pc _ _ (edges (i.c.ring 2,i.c.ring 3) (by simp [squareArcs])),
      pc _ _ (edges (i.c.ring 3,i.c.ring 0) (by simp [squareArcs]))⟩
  have partGood := Four.partition_ok _ _ _ _ boundary
  change squarePart (squareBefore i) = p at partEq
  unfold squarePart squareBefore at partEq
  simp only [Function.comp_apply] at partEq
  rw [partEq] at partGood
  have done := Four.determined edges disk pc partGood.1 partGood.2.1 partGood.2.2
  rw [square_eval] at result
  have count : t.regs 695 = 2 := by
    have length := congrArg List.length result
    simpa only [List.length_map,List.length_reverse,List.length_range,List.length_cons,List.length_nil] using length
  rw [count] at result
  let hit := decide (Four.comp i.c.graph c p (i.c.ring 0) (i.c.ring 2))
  let after := Four.exchange i.c.graph c p (if hit then i.c.ring 1 else i.c.ring 0)
  change [a.bank 1,a.bank 0] = [after,c] at result
  obtain ⟨second,first⟩ := List.cons.inj result
  have p0 := List.cons.inj first |>.1
  have eq : squareDiag (c ∘ i.c.ring) (after ∘ i.c.ring) =
      (if hit then Four.Diagonal.first else Four.Diagonal.second) := by
    unfold squareDiag
    simp only [Function.comp_apply]
    by_cases h : hit = true
    · rw [ite_eq_left (done.2.2.mpr h),ite_eq_left h]
    · rw [ite_eq_right (fun e => h (done.2.2.mp e)),ite_eq_right h]
  refine ⟨t,k,go,tm,⟨a,stored,p0,?_⟩,count,layout,frame⟩
  rw [p0,second,eq]
  have certified := done.2.1
  change Four.covers (i.c.ring 0) (i.c.ring 1) (i.c.ring 2) (i.c.ring 3) c after
    (if hit then Four.Diagonal.first else Four.Diagonal.second)
    (if hit then Four.mode (c (i.c.ring 0)) (c (i.c.ring 2))
      else Four.mode (c (i.c.ring 1)) (c (i.c.ring 3))) at certified
  cases h : hit <;> simp only [h,Bool.false_eq_true,↓reduceIte,squareMode,Function.comp_apply] at certified ⊢ <;>
    exact certified

end DFlat.Ram.Disk
