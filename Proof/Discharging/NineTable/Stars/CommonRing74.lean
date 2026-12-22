import ReverseStar
import AdjProbeRows74
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders4736_5649 : Rules.Star.Rows := [[6, 7, 14, 18, 17, 16, 15], [7, 8, 9, 18, 13], [4, 5, 6, 13, 16], [3, 4, 15, 13, 17, 19, 21], [13, 18, 20, 19, 16], [9, 10, 22, 20, 17, 13, 14], [0, 1, 21, 16, 17, 20, 12], [12, 19, 17, 18, 22], [1, 2, 3, 16, 19], [10, 11, 12, 20, 18]]
theorem checkedRing4736_5649 : ReverseStar.ringCheck adjRow4736 orders4736_5649 = true := by decide +kernel
noncomputable def orders4737_5650 : Rules.Star.Rows := [[12, 13, 16, 17, 18, 19, 15], [11, 12, 14, 19, 21], [0, 1, 17, 14, 13], [1, 2, 22, 20, 18, 14, 16], [5, 6, 7, 19, 14, 17, 20], [7, 8, 23, 21, 15, 14, 18], [4, 5, 18, 17, 22], [10, 11, 15, 19, 23], [2, 3, 4, 20, 17], [8, 9, 10, 21, 19]]
theorem checkedRing4737_5650 : ReverseStar.ringCheck adjRow4737 orders4737_5650 = true := by decide +kernel
noncomputable def orders4738_5651 : Rules.Star.Rows := [[7, 17, 16, 15, 20, 19, 18], [1, 20, 14, 16, 21], [3, 21, 15, 14, 17, 5, 4], [5, 16, 14, 7, 6], [7, 14, 19, 9, 8], [9, 18, 14, 20, 22, 23, 10], [0, 13, 22, 19, 14, 15, 1], [1, 15, 16, 3, 2], [12, 23, 19, 20, 13], [10, 19, 22, 12, 11]]
theorem checkedRing4738_5651 : ReverseStar.ringCheck adjRow4738 orders4738_5651 = true := by decide +kernel
noncomputable def orders4739_5652 : Rules.Star.Rows := [[6, 7, 19, 15, 16, 17, 18], [12, 16, 14, 19, 21], [12, 13, 22, 20, 17, 14, 15], [2, 3, 4, 18, 14, 16, 20], [4, 5, 6, 14, 17], [7, 8, 9, 23, 21, 15, 14], [1, 2, 17, 16, 22], [11, 12, 15, 19, 23], [0, 1, 20, 16, 13], [9, 10, 11, 21, 19]]
theorem checkedRing4739_5652 : ReverseStar.ringCheck adjRow4739 orders4739_5652 = true := by decide +kernel
noncomputable def orders4740_5653 : Rules.Star.Rows := [[2, 3, 16, 17, 18, 19, 15], [1, 2, 14, 19, 22], [3, 4, 20, 17, 14], [6, 7, 8, 18, 14, 16, 20], [8, 9, 23, 21, 19, 14, 17], [12, 13, 22, 15, 14, 18, 21], [4, 5, 6, 17, 16], [11, 12, 19, 18, 23], [0, 1, 15, 19, 13], [9, 10, 11, 21, 18]]
theorem checkedRing4740_5653 : ReverseStar.ringCheck adjRow4740 orders4740_5653 = true := by decide +kernel
noncomputable def orders4741_5654 : Rules.Star.Rows := [[9, 16, 15, 20, 19, 18, 17], [11, 23, 20, 14, 16], [9, 10, 11, 15, 14], [8, 9, 14, 18, 21], [5, 6, 21, 17, 14, 19, 22], [1, 2, 3, 22, 18, 14, 20], [0, 1, 19, 14, 15, 23, 13], [6, 7, 8, 17, 18], [3, 4, 5, 18, 19], [11, 12, 13, 20, 15]]
theorem checkedRing4741_5654 : ReverseStar.ringCheck adjRow4741 orders4741_5654 = true := by decide +kernel
noncomputable def orders4743_5655 : Rules.Star.Rows := [[7, 17, 16, 15, 20, 19, 18], [1, 20, 14, 16, 2], [2, 15, 14, 17, 21, 4, 3], [6, 21, 16, 14, 7], [7, 14, 19, 9, 8], [9, 18, 14, 20, 22, 23, 10], [0, 13, 22, 19, 14, 15, 1], [4, 16, 17, 6, 5], [12, 23, 19, 20, 13], [10, 19, 22, 12, 11]]
theorem checkedRing4743_5655 : ReverseStar.ringCheck adjRow4743 orders4743_5655 = true := by decide +kernel
noncomputable def orders4744_5656 : Rules.Star.Rows := [[6, 7, 18, 17, 16, 15, 14], [6, 13, 15, 19, 22], [2, 3, 19, 14, 13, 16, 20], [13, 17, 21, 20, 15], [9, 10, 23, 21, 16, 13, 18], [7, 8, 9, 17, 13], [3, 4, 22, 14, 15], [1, 2, 15, 16, 21], [0, 1, 20, 16, 17, 23, 12], [4, 5, 6, 14, 19], [10, 11, 12, 21, 17]]
theorem checkedRing4744_5656 : ReverseStar.ringCheck adjRow4744 orders4744_5656 = true := by decide +kernel
noncomputable def orders4745_5657 : Rules.Star.Rows := [[4, 19, 16, 17, 15, 14, 20], [0, 1, 2, 20, 13, 15, 21], [10, 22, 21, 14, 13, 17, 23], [6, 7, 8, 18, 17, 13, 19], [13, 16, 18, 23, 15], [8, 9, 23, 17, 16], [4, 5, 6, 16, 13], [2, 3, 4, 13, 14], [0, 14, 15, 22, 12], [10, 11, 12, 21, 15], [9, 10, 15, 17, 18]]
theorem checkedRing4745_5657 : ReverseStar.ringCheck adjRow4745 orders4745_5657 = true := by decide +kernel
noncomputable def orders4746_5658 : Rules.Star.Rows := [[3, 4, 18, 17, 16, 15, 14], [3, 13, 15, 19, 22], [10, 23, 19, 14, 13, 16, 20], [13, 17, 21, 20, 15], [6, 7, 8, 21, 16, 13, 18], [4, 5, 6, 17, 13], [0, 1, 22, 14, 15, 23, 12], [9, 10, 15, 16, 21], [8, 9, 20, 16, 17], [1, 2, 3, 14, 19], [10, 11, 12, 19, 15]]
theorem checkedRing4746_5658 : ReverseStar.ringCheck adjRow4746 orders4746_5658 = true := by decide +kernel
noncomputable def orders4747_5659 : Rules.Star.Rows := [[10, 20, 19, 14, 17, 15, 22], [3, 18, 17, 13, 19, 5, 4], [0, 23, 22, 13, 17, 16, 1], [1, 15, 17, 18, 2], [13, 14, 18, 16, 15], [2, 16, 17, 14, 3], [5, 14, 13, 20, 21, 7, 6], [9, 21, 19, 13, 10], [7, 19, 20, 9, 8], [10, 13, 15, 23, 11], [0, 12, 11, 22, 15]]
theorem checkedRing4747_5659 : ReverseStar.ringCheck adjRow4747 orders4747_5659 = true := by decide +kernel
noncomputable def orders4748_5660 : Rules.Star.Rows := [[6, 7, 14, 18, 17, 16, 15], [7, 8, 9, 18, 13], [5, 6, 13, 16, 19], [2, 22, 19, 15, 13, 17, 20], [13, 18, 21, 20, 16], [9, 10, 23, 21, 17, 13, 14], [4, 5, 15, 16, 22], [1, 2, 16, 17, 21], [0, 1, 20, 17, 18, 23, 12], [2, 3, 4, 19, 16], [10, 11, 12, 21, 18]]
theorem checkedRing4748_5660 : ReverseStar.ringCheck adjRow4748 orders4748_5660 = true := by decide +kernel
noncomputable def orders4749_5661 : Rules.Star.Rows := [[7, 8, 18, 19, 15, 16, 17], [1, 20, 16, 14, 19], [3, 4, 21, 17, 14, 15, 20], [7, 14, 16, 21, 22], [8, 9, 10, 24, 23, 19, 14], [0, 1, 15, 14, 18, 23, 13], [1, 2, 3, 16, 15], [4, 5, 22, 17, 16], [5, 6, 7, 17, 21], [12, 13, 19, 18, 24], [10, 11, 12, 23, 18]]
theorem checkedRing4749_5661 : ReverseStar.ringCheck adjRow4749 orders4749_5661 = true := by decide +kernel
noncomputable def orders4750_5662 : Rules.Star.Rows := [[0, 13, 22, 21, 15, 23, 24], [3, 23, 14, 21, 16, 18, 4], [10, 20, 17, 18, 15, 21, 11], [6, 19, 18, 16, 20, 8, 7], [4, 15, 16, 17, 19], [4, 18, 17, 6, 5], [8, 17, 16, 10, 9], [11, 16, 15, 14, 22], [11, 21, 14, 13, 12], [2, 24, 14, 15, 3], [0, 14, 23, 2, 1]]
theorem checkedRing4750_5662 : ReverseStar.ringCheck adjRow4750 orders4750_5662 = true := by decide +kernel
noncomputable def orders4751_5663 : Rules.Star.Rows := [[4, 16, 15, 20, 19, 18, 17], [1, 20, 14, 16, 21], [3, 21, 15, 14, 4], [4, 14, 18, 22, 5], [7, 22, 17, 14, 19, 9, 8], [9, 18, 14, 20, 23, 24, 10], [0, 13, 23, 19, 14, 15, 1], [1, 15, 16, 3, 2], [5, 17, 18, 7, 6], [12, 24, 19, 20, 13], [10, 19, 23, 12, 11]]
theorem checkedRing4751_5663 : ReverseStar.ringCheck adjRow4751 orders4751_5663 = true := by decide +kernel
noncomputable def orders4752_5664 : Rules.Star.Rows := [[2, 16, 20, 19, 8, 18, 17], [1, 23, 20, 15, 2], [2, 15, 18, 21, 24, 4, 3], [7, 21, 17, 15, 8], [8, 15, 20, 22, 25, 10, 9], [13, 22, 19, 15, 16, 23, 14], [6, 24, 17, 18, 7], [12, 25, 19, 20, 13], [0, 14, 20, 16, 1], [4, 17, 21, 6, 5], [10, 19, 22, 12, 11]]
theorem checkedRing4752_5664 : ReverseStar.ringCheck adjRow4752 orders4752_5664 = true := by decide +kernel
noncomputable def orders4754_5665 : Rules.Star.Rows := [[10, 21, 20, 15, 18, 16, 23], [3, 19, 18, 14, 20, 5, 4], [0, 24, 23, 14, 18, 17, 1], [1, 16, 18, 19, 2], [14, 15, 19, 17, 16], [2, 17, 18, 15, 3], [5, 15, 14, 21, 22, 7, 6], [9, 22, 20, 14, 10], [7, 20, 21, 9, 8], [10, 14, 16, 24, 12, 11], [0, 13, 12, 23, 16]]
theorem checkedRing4754_5665 : ReverseStar.ringCheck adjRow4754 orders4754_5665 = true := by decide +kernel
noncomputable def orders4755_5666 : Rules.Star.Rows := [[7, 18, 17, 15, 20, 23, 22], [0, 1, 20, 14, 17, 16, 21], [10, 11, 12, 21, 15, 17, 19], [14, 18, 19, 16, 15], [7, 8, 19, 17, 14], [8, 9, 10, 16, 17, 18], [1, 24, 23, 14, 15], [0, 15, 16, 12, 13], [5, 6, 7, 14, 23], [3, 4, 5, 22, 14, 20, 24], [1, 2, 3, 23, 20]]
theorem checkedRing4755_5666 : ReverseStar.ringCheck adjRow4755 orders4755_5666 = true := by decide +kernel
noncomputable def orders4756_5667 : Rules.Star.Rows := [[8, 18, 17, 16, 15, 20, 19], [1, 20, 14, 16, 21], [14, 17, 22, 21, 15], [4, 22, 16, 14, 18, 6, 5], [6, 17, 14, 8, 7], [8, 14, 20, 23, 24, 10, 9], [0, 13, 23, 19, 14, 15, 1], [1, 15, 16, 22, 2], [2, 21, 16, 17, 4, 3], [12, 24, 19, 20, 13], [10, 19, 23, 12, 11]]
theorem checkedRing4756_5667 : ReverseStar.ringCheck adjRow4756 orders4756_5667 = true := by decide +kernel
noncomputable def orders4757_5668 : Rules.Star.Rows := [[7, 19, 18, 17, 16, 15, 20], [14, 16, 21, 23, 20], [0, 13, 21, 15, 14, 17, 1], [1, 16, 14, 18, 22], [3, 22, 17, 14, 19, 5, 4], [5, 18, 14, 7, 6], [7, 14, 15, 23, 24, 9, 8], [12, 23, 15, 16, 13], [1, 17, 18, 3, 2], [11, 24, 20, 15, 21, 12], [9, 20, 23, 11, 10]]
theorem checkedRing4757_5668 : ReverseStar.ringCheck adjRow4757 orders4757_5668 = true := by decide +kernel
noncomputable def orders4758_5669 : Rules.Star.Rows := [[7, 21, 20, 17, 16, 15, 23], [2, 3, 4, 24, 23, 14, 16], [0, 1, 2, 15, 14, 17, 18], [14, 20, 19, 18, 16], [0, 16, 17, 19, 13], [11, 12, 13, 18, 17, 20], [10, 11, 19, 17, 14, 21, 22], [7, 8, 22, 20, 14], [8, 9, 10, 20, 21], [6, 7, 14, 15, 24], [4, 5, 6, 23, 15]]
theorem checkedRing4758_5669 : ReverseStar.ringCheck adjRow4758 orders4758_5669 = true := by decide +kernel
noncomputable def orders4759_5670 : Rules.Star.Rows := [[7, 8, 18, 19, 15, 16, 17], [14, 19, 22, 20, 16], [2, 21, 17, 14, 15, 20], [5, 6, 7, 14, 16, 21, 23], [8, 9, 10, 19, 14], [10, 11, 24, 22, 15, 14, 18], [1, 2, 16, 15, 22], [2, 3, 23, 17, 16], [0, 1, 20, 15, 19, 24, 13], [3, 4, 5, 17, 21], [11, 12, 13, 22, 19]]
theorem checkedRing4759_5670 : ReverseStar.ringCheck adjRow4759 orders4759_5670 = true := by decide +kernel
noncomputable def orders4760_5671 : Rules.Star.Rows := [[7, 21, 17, 18, 16, 15, 22], [3, 4, 5, 22, 14, 16, 23], [0, 24, 23, 15, 14, 18, 19], [9, 10, 11, 20, 18, 14, 21], [14, 17, 20, 19, 16], [0, 16, 18, 20, 13], [11, 12, 13, 19, 18, 17], [7, 8, 9, 17, 14], [5, 6, 7, 14, 15], [2, 3, 15, 16, 24], [0, 1, 2, 23, 16]]
theorem checkedRing4760_5671 : ReverseStar.ringCheck adjRow4760 orders4760_5671 = true := by decide +kernel
noncomputable def orders4761_5672 : Rules.Star.Rows := [[9, 15, 20, 19, 18, 17, 16], [9, 10, 24, 20, 14], [7, 8, 9, 14, 17, 21], [14, 18, 22, 21, 16], [3, 4, 5, 22, 17, 14, 19], [1, 2, 3, 18, 14, 20, 23], [12, 13, 23, 19, 14, 15, 24], [6, 7, 16, 17, 22], [5, 6, 21, 17, 18], [0, 1, 19, 20, 13], [10, 11, 12, 20, 15]]
theorem checkedRing4761_5672 : ReverseStar.ringCheck adjRow4761 orders4761_5672 = true := by decide +kernel
noncomputable def orders4762_5673 : Rules.Star.Rows := [[9, 10, 11, 19, 15, 17, 22], [0, 20, 16, 17, 14, 19, 13], [5, 6, 18, 17, 15, 20, 23], [14, 15, 16, 18, 22], [6, 7, 22, 17, 16], [11, 12, 13, 15, 14], [0, 1, 21, 24, 23, 16, 15], [1, 2, 3, 24, 20], [7, 8, 9, 14, 17, 18], [4, 5, 16, 20, 24], [3, 4, 23, 20, 21]]
theorem checkedRing4762_5673 : ReverseStar.ringCheck adjRow4762 orders4762_5673 = true := by decide +kernel
noncomputable def orders4763_5674 : Rules.Star.Rows := [[4, 20, 17, 18, 16, 15, 21], [0, 1, 2, 21, 14, 16, 22], [11, 23, 22, 15, 14, 18, 24], [6, 7, 8, 19, 18, 14, 20], [14, 17, 19, 24, 16], [8, 9, 24, 18, 17], [4, 5, 6, 17, 14], [2, 3, 4, 14, 15], [0, 15, 16, 23, 13], [11, 12, 13, 22, 16], [9, 10, 11, 16, 18, 19]]
theorem checkedRing4763_5674 : ReverseStar.ringCheck adjRow4763 orders4763_5674 = true := by decide +kernel
noncomputable def orders4764_5675 : Rules.Star.Rows := [[8, 9, 19, 20, 16, 17, 18], [1, 2, 17, 15, 20], [2, 23, 24, 21, 18, 15, 16], [7, 8, 15, 17, 21], [9, 10, 11, 25, 22, 20, 15], [0, 1, 16, 15, 19, 22, 14], [5, 6, 7, 18, 17, 24], [13, 14, 20, 19, 25], [2, 3, 4, 24, 17], [4, 5, 21, 17, 23], [11, 12, 13, 22, 19]]
theorem checkedRing4764_5675 : ReverseStar.ringCheck adjRow4764 orders4764_5675 = true := by decide +kernel
noncomputable def orders4765_5676 : Rules.Star.Rows := [[8, 18, 17, 16, 21, 20, 19], [3, 24, 21, 15, 17], [3, 16, 15, 18, 22, 5, 4], [7, 22, 17, 15, 8], [8, 15, 20, 23, 25, 10, 9], [13, 23, 19, 15, 21, 14], [0, 14, 20, 15, 16, 24, 1], [5, 17, 18, 7, 6], [12, 25, 19, 20, 13], [1, 21, 16, 3, 2], [10, 19, 23, 12, 11]]
theorem checkedRing4765_5676 : ReverseStar.ringCheck adjRow4765 orders4765_5676 = true := by decide +kernel
noncomputable def orders4766_5677 : Rules.Star.Rows := [[9, 18, 17, 16, 21, 20, 19], [3, 21, 15, 17, 4], [4, 16, 15, 18, 22, 6, 5], [8, 22, 17, 15, 9], [9, 15, 20, 23, 25, 11, 10], [14, 23, 19, 15, 21, 24], [1, 24, 20, 15, 16, 3, 2], [6, 17, 18, 8, 7], [13, 25, 19, 20, 14], [0, 14, 20, 21, 1], [11, 19, 23, 13, 12]]
theorem checkedRing4766_5677 : ReverseStar.ringCheck adjRow4766 orders4766_5677 = true := by decide +kernel
noncomputable def orders4767_5678 : Rules.Star.Rows := [[8, 9, 18, 19, 20, 16, 17], [3, 21, 17, 15, 20], [6, 7, 8, 15, 16, 21, 24], [9, 10, 11, 25, 22, 19, 15], [14, 23, 20, 15, 18, 22], [1, 2, 3, 16, 15, 19, 23], [3, 4, 24, 17, 16], [13, 14, 19, 18, 25], [0, 1, 20, 19, 14], [4, 5, 6, 17, 21], [11, 12, 13, 22, 18]]
theorem checkedRing4767_5678 : ReverseStar.ringCheck adjRow4767 orders4767_5678 = true := by decide +kernel
noncomputable def orders4768_5679 : Rules.Star.Rows := [[2, 16, 21, 20, 19, 18, 17], [2, 3, 24, 21, 15], [1, 2, 15, 18, 22], [13, 14, 22, 17, 15, 19, 23], [9, 10, 25, 23, 18, 15, 20], [7, 8, 9, 19, 15, 21], [5, 6, 7, 20, 15, 16, 24], [0, 1, 17, 18, 14], [12, 13, 18, 19, 25], [3, 4, 5, 21, 16], [10, 11, 12, 23, 19]]
theorem checkedRing4768_5679 : ReverseStar.ringCheck adjRow4768 orders4768_5679 = true := by decide +kernel
noncomputable def orders4769_5680 : Rules.Star.Rows := [[4, 16, 21, 20, 19, 18, 17], [3, 24, 21, 15, 4], [4, 15, 18, 22, 5], [7, 22, 17, 15, 19, 9, 8], [9, 18, 15, 20, 23, 25, 10], [13, 23, 19, 15, 21, 14], [0, 14, 20, 15, 16, 24, 1], [5, 17, 18, 7, 6], [12, 25, 19, 20, 13], [1, 21, 16, 3, 2], [10, 19, 23, 12, 11]]
theorem checkedRing4769_5680 : ReverseStar.ringCheck adjRow4769 orders4769_5680 = true := by decide +kernel
noncomputable def orders4770_5681 : Rules.Star.Rows := [[2, 3, 17, 18, 19, 20, 16], [1, 2, 15, 20, 23], [3, 4, 5, 24, 21, 18, 15], [8, 9, 19, 15, 17, 21], [9, 10, 25, 22, 20, 15, 18], [13, 14, 23, 16, 15, 19, 22], [7, 8, 18, 17, 24], [12, 13, 20, 19, 25], [0, 1, 16, 20, 14], [5, 6, 7, 21, 17], [10, 11, 12, 22, 19]]
theorem checkedRing4770_5681 : ReverseStar.ringCheck adjRow4770 orders4770_5681 = true := by decide +kernel
noncomputable def orders4771_5682 : Rules.Star.Rows := [[8, 9, 20, 19, 18, 17, 16], [7, 8, 15, 17, 21], [3, 4, 5, 21, 16, 15, 18], [3, 17, 15, 19, 22], [14, 24, 22, 18, 15, 20, 23], [9, 10, 11, 25, 23, 19, 15], [5, 6, 7, 16, 17], [1, 2, 3, 18, 19, 24], [13, 14, 19, 20, 25], [0, 1, 22, 19, 14], [11, 12, 13, 23, 20]]
theorem checkedRing4771_5682 : ReverseStar.ringCheck adjRow4771 orders4771_5682 = true := by decide +kernel
noncomputable def orders4772_5683 : Rules.Star.Rows := [[14, 16, 21, 20, 19, 18, 17], [13, 23, 21, 15, 14], [0, 14, 15, 18, 1], [1, 17, 15, 19, 22, 3, 2], [6, 24, 22, 18, 15, 20, 7], [7, 19, 15, 21, 9, 8], [9, 20, 15, 16, 23, 25, 10], [3, 18, 19, 24, 4], [12, 25, 21, 16, 13], [4, 22, 19, 6, 5], [10, 21, 23, 12, 11]]
theorem checkedRing4772_5683 : ReverseStar.ringCheck adjRow4772 orders4772_5683 = true := by decide +kernel
noncomputable def orders4773_5684 : Rules.Star.Rows := [[3, 4, 17, 18, 19, 20, 16], [1, 2, 3, 15, 20], [4, 5, 21, 18, 15], [10, 19, 15, 17, 21, 23, 24], [10, 11, 25, 22, 20, 15, 18], [0, 1, 16, 15, 19, 22, 14], [5, 6, 7, 23, 18, 17], [13, 14, 20, 19, 25], [7, 8, 24, 18, 21], [8, 9, 10, 18, 23], [11, 12, 13, 22, 19]]
theorem checkedRing4773_5684 : ReverseStar.ringCheck adjRow4773 orders4773_5684 = true := by decide +kernel
noncomputable def orders4774_5685 : Rules.Star.Rows := [[8, 9, 10, 19, 18, 17, 16], [6, 7, 8, 15, 17, 20, 22], [1, 2, 23, 20, 16, 15, 18], [1, 17, 15, 19, 21], [10, 11, 25, 24, 21, 18, 15], [4, 22, 16, 17, 23], [0, 1, 18, 19, 24, 14], [4, 5, 6, 16, 20], [2, 3, 4, 20, 17], [13, 14, 21, 19, 25], [11, 12, 13, 24, 19]]
theorem checkedRing4774_5685 : ReverseStar.ringCheck adjRow4774 orders4774_5685 = true := by decide +kernel
noncomputable def orders4775_5686 : Rules.Star.Rows := [[9, 19, 18, 17, 16, 21, 20], [1, 21, 15, 17, 2], [2, 16, 15, 18, 4, 3], [4, 17, 15, 19, 22, 24, 5], [8, 22, 18, 15, 9], [9, 15, 21, 23, 25, 11, 10], [0, 14, 23, 20, 15, 16, 1], [7, 24, 18, 19, 8], [13, 25, 20, 21, 14], [5, 18, 22, 7, 6], [11, 20, 23, 13, 12]]
theorem checkedRing4775_5686 : ReverseStar.ringCheck adjRow4775 orders4775_5686 = true := by decide +kernel
noncomputable def orders4776_5687 : Rules.Star.Rows := [[2, 3, 17, 18, 19, 20, 16], [1, 2, 15, 20, 23], [3, 4, 21, 18, 15], [6, 7, 8, 19, 15, 17, 21], [8, 9, 24, 22, 20, 15, 18], [12, 25, 23, 16, 15, 19, 22], [4, 5, 6, 18, 17], [11, 12, 20, 19, 24], [0, 1, 16, 20, 25, 14], [9, 10, 11, 22, 19], [12, 13, 14, 23, 20]]
theorem checkedRing4776_5687 : ReverseStar.ringCheck adjRow4776 orders4776_5687 = true := by decide +kernel
noncomputable def orders4777_5688 : Rules.Star.Rows := [[8, 21, 16, 19, 17, 18, 22], [10, 11, 24, 20, 19, 15, 21], [0, 1, 2, 23, 18, 15, 19], [4, 5, 25, 22, 15, 17, 23], [0, 17, 15, 16, 20, 14], [13, 14, 19, 16, 24], [8, 9, 10, 16, 15], [7, 8, 15, 18, 25], [2, 3, 4, 18, 17], [11, 12, 13, 20, 16], [5, 6, 7, 22, 18]]
theorem checkedRing4777_5688 : ReverseStar.ringCheck adjRow4777 orders4777_5688 = true := by decide +kernel
noncomputable def orders4778_5689 : Rules.Star.Rows := [[7, 8, 20, 19, 18, 17, 16], [6, 7, 15, 17, 21], [1, 2, 24, 21, 16, 15, 18], [1, 17, 15, 19, 22], [13, 14, 22, 18, 15, 20, 23], [8, 9, 10, 25, 23, 19, 15], [4, 5, 6, 16, 17, 24], [0, 1, 18, 19, 14], [12, 13, 19, 20, 25], [2, 3, 4, 21, 17], [10, 11, 12, 23, 20]]
theorem checkedRing4778_5689 : ReverseStar.ringCheck adjRow4778 orders4778_5689 = true := by decide +kernel
noncomputable def orders4779_5690 : Rules.Star.Rows := [[7, 8, 19, 20, 16, 17, 18], [1, 17, 15, 20, 24], [1, 2, 3, 21, 18, 15, 16], [7, 15, 17, 21, 22], [8, 9, 10, 25, 23, 20, 15], [13, 14, 24, 16, 15, 19, 23], [3, 4, 5, 22, 18, 17], [5, 6, 7, 18, 21], [12, 13, 20, 19, 25], [0, 1, 16, 20, 14], [10, 11, 12, 23, 19]]
theorem checkedRing4779_5690 : ReverseStar.ringCheck adjRow4779 orders4779_5690 = true := by decide +kernel
noncomputable def orders4785_5691 : Rules.Star.Rows := [[9, 15, 16, 17, 18, 19, 20], [8, 21, 16, 14, 9], [14, 15, 21, 22, 17], [2, 18, 14, 16, 22, 24, 3], [1, 19, 14, 17, 2], [0, 13, 23, 20, 14, 18, 1], [9, 14, 19, 23, 25, 10], [7, 22, 16, 15, 8], [5, 24, 17, 16, 21, 7, 6], [12, 25, 20, 19, 13], [3, 17, 22, 5, 4], [10, 20, 23, 12, 11]]
theorem checkedRing4785_5691 : ReverseStar.ringCheck adjRow4785 orders4785_5691 = true := by decide +kernel
noncomputable def orders4786_5692 : Rules.Star.Rows := [[9, 18, 17, 16, 15, 20, 19], [1, 20, 14, 16, 21], [14, 17, 22, 21, 15], [6, 24, 22, 16, 14, 18, 7], [7, 17, 14, 9, 8], [9, 14, 20, 23, 25, 10], [0, 13, 23, 19, 14, 15, 1], [1, 15, 16, 22, 2], [2, 21, 16, 17, 24, 4, 3], [12, 25, 19, 20, 13], [4, 22, 17, 6, 5], [10, 19, 23, 12, 11]]
theorem checkedRing4786_5692 : ReverseStar.ringCheck adjRow4786 orders4786_5692 = true := by decide +kernel
noncomputable def orders4789_5693 : Rules.Star.Rows := [[8, 9, 18, 17, 15, 21, 24], [1, 22, 21, 14, 17, 16, 19], [11, 12, 25, 19, 15, 17, 20], [14, 18, 20, 16, 15], [9, 10, 20, 17, 14], [0, 1, 15, 16, 25], [10, 11, 16, 17, 18], [5, 6, 24, 14, 15, 22, 23], [1, 2, 3, 23, 21, 15], [3, 4, 5, 21, 22], [6, 7, 8, 14, 21], [0, 19, 16, 12, 13]]
theorem checkedRing4789_5693 : ReverseStar.ringCheck adjRow4789 orders4789_5693 = true := by decide +kernel
noncomputable def orders4790_5694 : Rules.Star.Rows := [[5, 6, 21, 17, 18, 15, 16], [12, 24, 23, 16, 14, 18, 19], [3, 4, 5, 14, 15, 23, 25], [9, 10, 20, 18, 14, 21, 22], [14, 17, 20, 19, 15], [11, 12, 15, 18, 20], [10, 11, 19, 18, 17], [6, 7, 22, 17, 14], [7, 8, 9, 17, 21], [0, 1, 25, 16, 15, 24], [0, 23, 15, 12, 13], [1, 2, 3, 16, 23]]
theorem checkedRing4790_5694 : ReverseStar.ringCheck adjRow4790 orders4790_5694 = true := by decide +kernel
noncomputable def orders4795_5695 : Rules.Star.Rows := [[5, 15, 16, 17, 18, 19, 20], [4, 21, 16, 14, 5], [14, 15, 21, 22, 17], [12, 18, 14, 16, 22, 24, 13], [11, 19, 14, 17, 12], [10, 23, 20, 14, 18, 11], [5, 14, 19, 23, 25, 7, 6], [3, 22, 16, 15, 4], [1, 24, 17, 16, 21, 3, 2], [9, 25, 20, 19, 10], [0, 13, 17, 22, 1], [7, 20, 23, 9, 8]]
theorem checkedRing4795_5695 : ReverseStar.ringCheck adjRow4795 orders4795_5695 = true := by decide +kernel
noncomputable def orders4798_5696 : Rules.Star.Rows := [[11, 21, 20, 15, 18, 16, 24], [3, 19, 18, 14, 20, 5, 4], [0, 25, 24, 14, 18, 17, 1], [1, 16, 18, 19, 2], [14, 15, 19, 17, 16], [2, 17, 18, 15, 3], [5, 15, 14, 21, 22, 23, 6], [10, 22, 20, 14, 11], [8, 23, 20, 21, 10, 9], [6, 20, 22, 8, 7], [11, 14, 16, 25, 12], [0, 13, 12, 24, 16]]
theorem checkedRing4798_5696 : ReverseStar.ringCheck adjRow4798 orders4798_5696 = true := by decide +kernel
end DFlat.Cartwheel.Cover
