import RamFourReplay
import RamFiveChoice

/-! Read the two saved square palettes and emit the agreed diagonal
request, using the original names in the boundary table. -/
namespace DFlat.Ram.Disk
open GraphMinor.Compute Outside DFlat.Cycles DFlat.Cycles.Five DFlat.Ram.Probe

def squareChoice (i : Instance) : Four.Diagonal × Four.Mode :=
  let base := i.values.bank 0 ∘ i.c.ring
  let alt := i.values.bank 1 ∘ i.c.ring
  let j := squareDiag base alt
  (j,squareMode base j)

def squareStart : Four.Diagonal → Fin 5
  | .first => 0
  | .second => 1

def squareDrop : Four.Diagonal → Four.Mode → Option (Fin 5)
  | .first,.equal => some 2
  | .second,.equal => some 3
  | _,.different => none

theorem ram_square_choice :
    Realizes probeModel (fun i => valid i ∧ ∃ name : Fin 5 → Nat, Names i name) (fun i t =>
      t.arrs = i.s.arrs ∧ (∀ r ≠ 696, r ≠ 697 → r ≠ 698 → t.regs r = i.s.regs r) ∧
      ∀ name, Names i name → t.regs 696 = 1 ∧ t.regs 697 = name (squareStart (squareChoice i).1) ∧
        t.regs 698 = (squareDrop (squareChoice i).1 (squareChoice i).2).elim 0 (fun x => name x+1)) := by
  have first : Fixed probeModel valid (fun i => i.values.bank 0 ∘ i.c.ring) :=
    Fixed.vector fun j => color_fixed 0 j (by decide)
  have second : Fixed probeModel valid (fun i => i.values.bank 1 ∘ i.c.ring) :=
    Fixed.vector fun j => color_fixed 1 j (by decide)
  have choose : Fixed probeModel valid squareChoice :=
    first.op second (fun s t => let j := squareDiag s t; (j,squareMode s j))
  apply (choose.mono (fun _ h => h.1)).compile
  rintro ⟨diag,mode⟩
  refine ⟨emitShape 1 (squareStart diag) (squareDrop diag mode),10,?_⟩
  rintro i ⟨⟨valid,⟨name,obs⟩⟩,eq⟩
  have fit : 1 < 2^i.c.w := by have := i.c.fit; omega
  obtain ⟨t,k,run,tm,kind,base,drop,arr,regs⟩ :=
    emit_shape_exec i 1 (squareStart diag) (squareDrop diag mode) name obs fit
  refine ⟨t,k,run,tm,arr,regs,?_⟩
  intro other words
  have same : name = other := by
    funext x
    exact Option.some.inj ((obs.read x).symm.trans (words.read x))
  subst other
  rw [eq]
  exact ⟨kind,base,drop⟩

end DFlat.Ram.Disk
