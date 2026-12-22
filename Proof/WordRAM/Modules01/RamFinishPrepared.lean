import RamBankAdvance
import RamRingCellSafe

namespace DFlat.Ram.Peel
open GraphMinor.Compute Plane Plane.Rotation Plane.Rotation.Laminar
  Plane.Rotation.Laminar.CellModes Physical DFlat.Outside

def finishPrepared : Cmd := finishRing fixedPalette

theorem finish_prepared_safe : ringLayout.safe finishPrepared := finish_ring_safe _ fixed_palette_ring_safe

variable {n e f w : ℕ} {G : Rotation n e f} {ds : List (List (Plane.Dart e))}
    {s base : State} {o : Ordered G ds s} {bank : Bank n ds}

noncomputable def returnContext (done : CompletedCells o w bank o.cellPostorder.length base)
    (source : PieceReadFrame s base) (rings : base.regs 600 = ds.length)
    (root : base.regs 610 = o.tree.root.val) (capacity : CellBankCapacity base (n+1) ds.length) :
    ReturnContext o w bank base :=
  ⟨source,rings,root,capacity,fun j => (done j j.isLt).some⟩

theorem ram_finish_prepared (ctx : ReturnContext o w bank base) (tri : G.Triangulated)
    (obs : ∀ l ∈ ds, G.Obstructing l) (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds)
    (cuts : ∀ i : Label ds, Cut G o.root i.val)
    (fit : 12*paletteStride (n+1) ds.length+2*e+100 < 2^w) :
    ∃ (t : State) (time : ℕ) (paint : Palette n),
      Exec w finishPrepared base t time ∧ Coloring G.H paint ∧
      t.arrs 1 = List.ofFn (fun x => (paint x).val) ∧ time ≤ (fixedPaletteCost+400)*(n+1+ds.length+1) :=
  ram_finish_ring_with ctx tri obs free apart cuts fixedPalette ram_fixed_palette fit

end DFlat.Ram.Peel
