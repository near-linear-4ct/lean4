import RamDiskReplay

/-! Choose the starting position from the five observed boundary colors,
then run the fixed replay for that position. -/
namespace DFlat.Ram.Disk
open GraphMinor.Compute Plane Physical DFlat.Cycles DFlat.Cycles.Five Outside DFlat.Ram.Probe

def indices : Five.Ring (Fin 5) := ⟨0,1,2,3,4⟩

def rotateTo (i : Fin 5) : Five.Ring (Fin 5) :=
  [indices,indices.rot,indices.rot.rot,indices.rot.rot.rot,indices.rot.rot.rot.rot].get i

def ringMap {V W : Type} (f : V → W) (r : Five.Ring V) : Five.Ring W := ⟨f r.a,f r.b,f r.c,f r.d,f r.e⟩

theorem ringMap_at {V W : Type} (f : V → W) (r : Five.Ring V) (j : Fin 5) :
    (ringMap f r).atPos j = f (r.atPos j) := by
  fin_cases j <;> rfl

theorem ringMap_rot {V W : Type} (f : V → W) (r : Five.Ring V) :
    ringMap f r.rot = (ringMap f r).rot := rfl

def normalOffset (paint : Fin 5 → Color) : Fin 5 :=
  if Five.code (paint ∘ (rotateTo 0).atPos) = Five.start then 0
  else if Five.code (paint ∘ (rotateTo 1).atPos) = Five.start then 1
  else if Five.code (paint ∘ (rotateTo 2).atPos) = Five.start then 2
  else if Five.code (paint ∘ (rotateTo 3).atPos) = Five.start then 3
  else 4

theorem normalAt {V : Type} (label : Fin 5 → V) (paint : V → Color) :
    Five.normalize (ringMap label indices) paint = ringMap label (rotateTo (normalOffset (paint ∘ label))) := by
  have eq (k : Fin 5) : paint ∘ (ringMap label (rotateTo k)).atPos =
      (paint ∘ label) ∘ (rotateTo k).atPos := by
    funext j
    simp only [Function.comp_apply,ringMap_at]
  unfold Five.normalize normalOffset
  change (if Five.code (paint ∘ (ringMap label (rotateTo 0)).atPos) = Five.start then _
    else if Five.code (paint ∘ (ringMap label (rotateTo 1)).atPos) = Five.start then _
    else if Five.code (paint ∘ (ringMap label (rotateTo 2)).atPos) = Five.start then _
    else if Five.code (paint ∘ (ringMap label (rotateTo 3)).atPos) = Five.start then _
    else _) = _
  rw [eq 0,eq 1,eq 2,eq 3]
  by_cases h0 : Five.code ((paint ∘ label) ∘ (rotateTo 0).atPos) = Five.start
  · rw [ite_eq_left h0,ite_eq_left h0]; rfl
  · rw [ite_eq_right h0,ite_eq_right h0]
    by_cases h1 : Five.code ((paint ∘ label) ∘ (rotateTo 1).atPos) = Five.start
    · rw [ite_eq_left h1,ite_eq_left h1]; rfl
    · rw [ite_eq_right h1,ite_eq_right h1]
      by_cases h2 : Five.code ((paint ∘ label) ∘ (rotateTo 2).atPos) = Five.start
      · rw [ite_eq_left h2,ite_eq_left h2]; rfl
      · rw [ite_eq_right h2,ite_eq_right h2]
        by_cases h3 : Five.code ((paint ∘ label) ∘ (rotateTo 3).atPos) = Five.start
        · rw [ite_eq_left h3,ite_eq_left h3]; rfl
        · rw [ite_eq_right h3,ite_eq_right h3]; rfl

def FiveOutput (i : Instance) (t : State) : Prop :=
  ∃ a : Values i.c, Stored i.c t a ∧ t.regs 695 ≤ 7 ∧
    (List.range (t.regs 695)).reverse.map a.bank =
      Plan.eval (exactOracle i.c.graph) (schedule (ringMap i.c.ring indices) (i.values.bank 0)) ∧
    LayoutRegs i.s t ∧
    ∀ j, j ∉ replayScratch → t.arrs j = i.s.arrs j

theorem ram_five_schedule :
    RealizesLinear probeModel valid (fun i => i.c.n) FiveOutput := by
  have offsets : Fixed probeModel valid (fun i => normalOffset (i.values.bank 0 ∘ i.c.ring)) :=
    (Fixed.vector (fun j => color_fixed 0 j (by decide))).map normalOffset
  apply offsets.compileLinear
  intro offset
  let r := Replay.play 4 (rotateTo offset) 0 [0]
  have placed : r.wellPlaced := Replay.placed_play _ 4 0 (by decide)
  obtain ⟨cmd,C,run⟩ := ram_replay r placed
  refine ⟨cmd,C,?_⟩
  rintro i ⟨h,eq⟩
  obtain ⟨t,k,exec,tm,a,out,count,value,layout,frame⟩ := run i h
  refine ⟨t,k,exec,tm,a,out,count,?_,layout,frame⟩
  rw [value,replayValue,Replay.map_play]
  have start := normalAt i.c.ring (i.values.bank 0)
  change normalOffset (i.values.bank 0 ∘ i.c.ring) = offset at eq
  rw [eq] at start
  have eq' := Replay.schedule_eq (exactOracle i.c.graph) (ringMap i.c.ring indices)
    i.values.bank i.values.mask i.values.alt
  unfold Replay.decideSchedule at eq'
  rw [start] at eq'
  exact eq'

end DFlat.Ram.Disk
