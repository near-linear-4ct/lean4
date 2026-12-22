import RamRingStorage
import RamReverseFinish
import RamPaletteFixed
import RamOuterDisk
import RamSaveReply

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam
set_option maxRecDepth 5000

theorem prepare_cell_safe : ringLayout.safe prepareCell := by decide
theorem snapshot_rim_safe : ringLayout.safe snapshotOuterRim := by decide
theorem save_reply_safe : ringLayout.safe saveReply := by decide
theorem seed_menu_boundary_safe : ringLayout.safe seedMenuBoundary := by decide

theorem fixed_palette_ring_safe : ringLayout.safe fixedPalette := by
  apply fixed_palette_safe ringLayout (by decide) (by decide)
  intro j lo hi
  change (680 : ℕ) ≤ j at lo
  change (j : ℕ) ≤ 684 at hi
  interval_cases j <;> decide

theorem finish_ring_safe (choose : Cmd) (yes : ringLayout.safe choose) : ringLayout.safe (finishRing choose) := by
  have paste : ringLayout.safe (.seq seedPasteCell (pasteCellColors returnOutput)) := by decide
  have root : ringLayout.safe (finishRootCell returnOutput) := by decide
  have nonroot : ringLayout.safe (finishNonrootCell returnOutput choose) :=
    ⟨by decide,yes,paste⟩
  have reverse : ringLayout.safe (reverseCell returnOutput choose) :=
    ⟨by decide,by decide,nonroot,root⟩
  change ringLayout.safe (reverseSweep returnOutput (reverseCell returnOutput choose)) ∧ _
  refine ⟨?_,by decide⟩
  change ringLayout.safe (.alloc returnOutput (.reg 691)) ∧
    ringLayout.safe (.seq (.assign 792 (.const 0)) (forUp 792 (.op .add (.reg 692) (.const 1)) (reverseCell returnOutput choose)))
  refine ⟨by decide,by decide,?_⟩
  exact ⟨by decide,reverse,by decide⟩

end DFlat.Ram.Peel
