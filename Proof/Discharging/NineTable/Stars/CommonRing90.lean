import ReverseStar
import AdjProbeRows90
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders5763_6648 : Rules.Star.Rows := [[7, 8, 9, 17, 14, 15, 19], [0, 22, 21, 16, 15, 13, 17, 18], [13, 14, 16, 20, 19], [3, 20, 15, 14, 21], [9, 10, 11, 18, 14, 13], [0, 14, 17, 11, 12], [5, 6, 7, 13, 15, 20], [3, 4, 5, 19, 15, 16], [2, 3, 16, 14, 22], [0, 1, 2, 21, 14]]
theorem checkedRing5763_6648 : ReverseStar.ringCheck adjRow5763 orders5763_6648 = true := by decide +kernel
noncomputable def orders5775_6649 : Rules.Star.Rows := [[5, 6, 14, 15, 16, 17, 18, 19], [6, 7, 8, 15, 13], [8, 9, 16, 13, 14], [9, 20, 17, 13, 15], [13, 16, 20, 22, 21, 18], [1, 2, 3, 19, 13, 17, 21], [3, 4, 5, 13, 18], [9, 10, 11, 22, 17, 16], [0, 1, 18, 17, 22, 12], [11, 12, 21, 17, 20]]
theorem checkedRing5775_6649 : ReverseStar.ringCheck adjRow5775 orders5775_6649 = true := by decide +kernel
noncomputable def orders5782_6650 : Rules.Star.Rows := [[4, 5, 6, 15, 14, 18, 17, 16], [13, 15, 19, 21, 18], [6, 7, 19, 14, 13], [2, 3, 4, 13, 17], [1, 2, 16, 13, 18, 20], [10, 22, 20, 17, 13, 14, 21], [7, 8, 21, 14, 15], [0, 1, 17, 18, 22, 12], [8, 9, 10, 18, 14, 19], [10, 11, 12, 20, 18]]
theorem checkedRing5782_6650 : ReverseStar.ringCheck adjRow5782 orders5782_6650 = true := by decide +kernel
noncomputable def orders5797_6651 : Rules.Star.Rows := [[0, 12, 11, 16, 15, 14, 18, 19], [13, 15, 20, 17, 22, 21, 18], [9, 20, 14, 13, 16], [9, 15, 13, 11, 10], [6, 22, 14, 20, 7], [2, 19, 13, 14, 21, 3], [0, 13, 18, 2, 1], [7, 17, 14, 15, 9, 8], [3, 18, 14, 22, 5, 4], [5, 21, 14, 17, 6]]
theorem checkedRing5797_6651 : ReverseStar.ringCheck adjRow5797 orders5797_6651 = true := by decide +kernel
noncomputable def orders5802_6652 : Rules.Star.Rows := [[6, 7, 20, 19, 18, 17, 16, 15], [4, 5, 6, 14, 16], [3, 4, 15, 14, 17], [3, 16, 14, 18, 21], [11, 23, 22, 21, 17, 14, 19], [9, 10, 11, 18, 14, 20], [7, 8, 9, 19, 14], [1, 2, 3, 17, 18, 22], [0, 1, 21, 18, 23, 13], [11, 12, 13, 22, 18]]
theorem checkedRing5802_6652 : ReverseStar.ringCheck adjRow5802 orders5802_6652 = true := by decide +kernel
noncomputable def orders5806_6653 : Rules.Star.Rows := [[5, 6, 21, 22, 20, 15, 16], [12, 23, 18, 19, 17, 16, 14, 20], [3, 4, 5, 14, 15, 17], [2, 3, 16, 15, 19], [0, 1, 19, 15, 23], [1, 2, 17, 15, 18], [10, 11, 12, 15, 14, 22], [6, 7, 8, 22, 14], [8, 9, 10, 20, 14, 21], [0, 18, 15, 12, 13]]
theorem checkedRing5806_6653 : ReverseStar.ringCheck adjRow5806 orders5806_6653 = true := by decide +kernel
noncomputable def orders5809_6654 : Rules.Star.Rows := [[5, 6, 7, 22, 20, 15, 16], [12, 23, 18, 19, 17, 16, 14, 20], [3, 4, 5, 14, 15, 17], [2, 3, 16, 15, 19], [0, 1, 19, 15, 23], [1, 2, 17, 15, 18], [11, 12, 15, 14, 22, 21], [9, 10, 11, 20, 22], [7, 8, 9, 21, 20, 14], [0, 18, 15, 12, 13]]
theorem checkedRing5809_6654 : ReverseStar.ringCheck adjRow5809 orders5809_6654 = true := by decide +kernel
noncomputable def orders5811_6655 : Rules.Star.Rows := [[8, 9, 10, 19, 18, 17, 16, 15], [6, 7, 8, 14, 16], [5, 6, 15, 14, 17], [4, 5, 16, 14, 18], [3, 4, 17, 14, 19, 20], [10, 21, 23, 22, 20, 18, 14], [1, 2, 3, 18, 19, 22], [10, 11, 12, 23, 19], [0, 1, 20, 19, 23, 13], [12, 13, 22, 19, 21]]
theorem checkedRing5811_6655 : ReverseStar.ringCheck adjRow5811 orders5811_6655 = true := by decide +kernel
noncomputable def orders5815_6656 : Rules.Star.Rows := [[12, 18, 17, 15, 16, 19, 20, 21], [7, 16, 14, 17, 9, 8], [6, 19, 14, 15, 7], [9, 15, 14, 18, 10], [10, 17, 14, 12, 11], [4, 22, 20, 14, 16, 6, 5], [0, 21, 14, 19, 22, 23], [0, 13, 12, 14, 20], [2, 23, 20, 19, 4, 3], [0, 20, 22, 2, 1]]
theorem checkedRing5815_6656 : ReverseStar.ringCheck adjRow5815 orders5815_6656 = true := by decide +kernel
noncomputable def orders5819_6657 : Rules.Star.Rows := [[4, 15, 16, 17, 18, 19, 20, 21], [4, 5, 6, 16, 14], [6, 7, 17, 14, 15], [7, 8, 18, 14, 16], [8, 9, 10, 19, 14, 17], [10, 11, 23, 22, 20, 14, 18], [1, 2, 21, 14, 19, 22], [2, 3, 4, 14, 20], [0, 1, 20, 19, 23, 13], [11, 12, 13, 22, 19]]
theorem checkedRing5819_6657 : ReverseStar.ringCheck adjRow5819 orders5819_6657 = true := by decide +kernel
noncomputable def orders5760_6658 : Rules.Star.Rows := [[10, 11, 15, 14, 18, 16, 20], [3, 4, 19, 18, 13, 15, 21, 22], [0, 21, 14, 13, 11, 12], [7, 8, 20, 13, 18, 17], [5, 6, 7, 16, 18, 19], [13, 14, 19, 17, 16], [4, 5, 17, 18, 14], [8, 9, 10, 13, 16], [0, 1, 22, 14, 15], [1, 2, 3, 14, 21]]
theorem checkedRing5760_6658 : ReverseStar.ringCheck adjRow5760 orders5760_6658 = true := by decide +kernel
noncomputable def orders5761_6659 : Rules.Star.Rows := [[0, 1, 2, 21, 15, 14, 17], [7, 8, 19, 18, 17, 13, 15, 16], [13, 21, 22, 16, 14], [6, 7, 14, 15, 22], [0, 13, 14, 18, 20, 12], [10, 20, 17, 14, 19], [8, 9, 10, 18, 14], [10, 11, 12, 17, 18], [2, 3, 4, 22, 15, 13], [4, 5, 6, 16, 15, 21]]
theorem checkedRing5761_6659 : ReverseStar.ringCheck adjRow5761 orders5761_6659 = true := by decide +kernel
noncomputable def orders5762_6660 : Rules.Star.Rows := [[1, 2, 3, 16, 17, 18, 14, 15], [13, 18, 21, 19, 15], [0, 1, 13, 14, 19, 12], [3, 4, 20, 17, 13], [6, 7, 18, 13, 16, 20], [7, 8, 22, 21, 14, 13, 17], [11, 12, 15, 14, 21], [4, 5, 6, 17, 16], [10, 11, 19, 14, 18, 22], [8, 9, 10, 21, 18]]
theorem checkedRing5762_6660 : ReverseStar.ringCheck adjRow5762 orders5762_6660 = true := by decide +kernel
noncomputable def orders5764_6661 : Rules.Star.Rows := [[3, 4, 5, 18, 17, 14, 16, 15], [13, 17, 20, 21, 16], [1, 2, 3, 13, 16], [0, 1, 15, 13, 14, 21], [11, 20, 14, 13, 18, 22, 19], [5, 6, 7, 22, 17, 13], [9, 10, 11, 17, 22], [11, 12, 21, 14, 17], [0, 16, 14, 20, 12], [7, 8, 9, 19, 17, 18]]
theorem checkedRing5764_6661 : ReverseStar.ringCheck adjRow5764 orders5764_6661 = true := by decide +kernel
noncomputable def orders5765_6662 : Rules.Star.Rows := [[7, 8, 9, 17, 14, 15, 19], [0, 22, 21, 16, 15, 13, 17, 18], [13, 14, 16, 20, 19], [4, 20, 15, 14, 21], [9, 10, 11, 18, 14, 13], [0, 14, 17, 11, 12], [5, 6, 7, 13, 15, 20], [4, 5, 19, 15, 16], [2, 3, 4, 16, 14, 22], [0, 1, 2, 21, 14]]
theorem checkedRing5765_6662 : ReverseStar.ringCheck adjRow5765 orders5765_6662 = true := by decide +kernel
noncomputable def orders5766_6663 : Rules.Star.Rows := [[1, 2, 3, 14, 15, 16, 17, 18], [3, 4, 5, 19, 15, 13], [7, 20, 16, 13, 14, 19], [13, 15, 20, 21, 17], [9, 10, 22, 18, 13, 16, 21], [0, 1, 13, 17, 22, 12], [5, 6, 7, 15, 14], [7, 8, 21, 16, 15], [8, 9, 17, 16, 20], [10, 11, 12, 18, 17]]
theorem checkedRing5766_6663 : ReverseStar.ringCheck adjRow5766 orders5766_6663 = true := by decide +kernel
noncomputable def orders5767_6664 : Rules.Star.Rows := [[4, 5, 18, 16, 14, 15, 17], [9, 10, 11, 20, 19, 15, 13, 16], [2, 17, 13, 14, 19, 22], [7, 8, 9, 14, 13, 18], [2, 3, 4, 13, 15], [5, 6, 7, 16, 13], [14, 20, 21, 22, 15], [11, 12, 21, 19, 14], [0, 22, 19, 20, 12], [0, 1, 2, 15, 19, 21]]
theorem checkedRing5767_6664 : ReverseStar.ringCheck adjRow5767 orders5767_6664 = true := by decide +kernel
noncomputable def orders5768_6665 : Rules.Star.Rows := [[1, 2, 14, 15, 16, 17, 18, 19], [2, 3, 20, 15, 13], [13, 14, 20, 21, 16], [6, 7, 8, 17, 13, 15, 21], [8, 9, 22, 18, 13, 16], [11, 12, 19, 13, 17, 22], [0, 1, 13, 18, 12], [3, 4, 21, 15, 14], [4, 5, 6, 16, 15, 20], [9, 10, 11, 18, 17]]
theorem checkedRing5768_6665 : ReverseStar.ringCheck adjRow5768 orders5768_6665 = true := by decide +kernel
noncomputable def orders5769_6666 : Rules.Star.Rows := [[11, 12, 14, 15, 16, 17, 18, 19], [0, 1, 15, 13, 12], [1, 2, 20, 16, 13, 14], [13, 15, 20, 21, 17], [5, 6, 18, 13, 16, 21], [6, 7, 8, 22, 19, 13, 17], [10, 11, 13, 18, 22], [2, 3, 4, 21, 16, 15], [4, 5, 17, 16, 20], [8, 9, 10, 19, 18]]
theorem checkedRing5769_6666 : ReverseStar.ringCheck adjRow5769 orders5769_6666 = true := by decide +kernel
noncomputable def orders5770_6667 : Rules.Star.Rows := [[0, 12, 20, 19, 14, 15, 17, 18], [7, 16, 15, 13, 19, 9, 8], [5, 21, 17, 13, 14, 16], [5, 15, 14, 7, 6], [13, 15, 21, 22, 18], [0, 13, 17, 22, 1], [9, 14, 13, 20, 10], [10, 19, 13, 12, 11], [3, 22, 17, 15, 5, 4], [1, 18, 17, 21, 3, 2]]
theorem checkedRing5770_6667 : ReverseStar.ringCheck adjRow5770 orders5770_6667 = true := by decide +kernel
noncomputable def orders5771_6668 : Rules.Star.Rows := [[3, 4, 14, 15, 16, 17, 18, 19], [4, 5, 6, 15, 13], [6, 7, 16, 13, 14], [7, 8, 20, 17, 13, 15], [13, 16, 20, 22, 21, 18], [0, 1, 19, 13, 17, 21, 12], [1, 2, 3, 13, 18], [8, 9, 10, 22, 17, 16], [11, 12, 18, 17, 22], [10, 11, 21, 17, 20]]
theorem checkedRing5771_6668 : ReverseStar.ringCheck adjRow5771 orders5771_6668 = true := by decide +kernel
noncomputable def orders5772_6669 : Rules.Star.Rows := [[0, 1, 2, 15, 14, 20, 22], [13, 15, 16, 17, 18, 19, 21, 20], [2, 3, 4, 16, 14, 13], [4, 5, 17, 14, 15], [5, 6, 7, 18, 14, 16], [7, 8, 19, 14, 17], [8, 9, 21, 14, 18], [10, 11, 22, 13, 14, 21], [9, 10, 20, 14, 19], [0, 13, 20, 11, 12]]
theorem checkedRing5772_6669 : ReverseStar.ringCheck adjRow5772 orders5772_6669 = true := by decide +kernel
noncomputable def orders5773_6670 : Rules.Star.Rows := [[0, 12, 11, 16, 15, 14, 18, 19], [13, 15, 20, 17, 22, 21, 18], [9, 20, 14, 13, 16], [9, 15, 13, 11, 10], [7, 22, 14, 20, 8], [2, 19, 13, 14, 21, 3], [0, 13, 18, 2, 1], [8, 17, 14, 15, 9], [3, 18, 14, 22, 5, 4], [5, 21, 14, 17, 7, 6]]
theorem checkedRing5773_6670 : ReverseStar.ringCheck adjRow5773 orders5773_6670 = true := by decide +kernel
noncomputable def orders5774_6671 : Rules.Star.Rows := [[0, 1, 2, 20, 19, 18, 15, 14], [0, 13, 15, 16, 17, 11, 12], [8, 16, 14, 13, 18], [8, 9, 17, 14, 15], [9, 10, 11, 14, 16], [8, 15, 13, 19, 22], [13, 20, 21, 22, 18], [2, 3, 4, 21, 19, 13], [4, 5, 6, 22, 19, 20], [6, 7, 8, 18, 19, 21]]
theorem checkedRing5774_6671 : ReverseStar.ringCheck adjRow5774 orders5774_6671 = true := by decide +kernel
noncomputable def orders5776_6672 : Rules.Star.Rows := [[3, 4, 5, 18, 14, 15, 16, 17], [13, 18, 21, 19, 15], [10, 11, 16, 13, 14, 19], [11, 12, 20, 17, 13, 15], [1, 2, 3, 13, 16, 20], [5, 6, 7, 22, 21, 14, 13], [9, 10, 15, 14, 21], [0, 1, 17, 16, 12], [9, 19, 14, 18, 22], [7, 8, 9, 21, 18]]
theorem checkedRing5776_6672 : ReverseStar.ringCheck adjRow5776 orders5776_6672 = true := by decide +kernel
noncomputable def orders5778_6673 : Rules.Star.Rows := [[3, 4, 19, 14, 17, 16, 15, 20], [6, 7, 8, 18, 17, 13, 19], [0, 1, 20, 13, 16, 21], [11, 21, 15, 13, 17, 22], [13, 14, 18, 22, 16], [8, 9, 22, 17, 14], [4, 5, 6, 14, 13], [1, 2, 3, 13, 15], [0, 15, 16, 11, 12], [9, 10, 11, 16, 17, 18]]
theorem checkedRing5778_6673 : ReverseStar.ringCheck adjRow5778 orders5778_6673 = true := by decide +kernel
noncomputable def orders5779_6674 : Rules.Star.Rows := [[6, 7, 19, 18, 17, 16, 15, 14], [4, 5, 6, 13, 15], [3, 4, 14, 13, 16, 20], [0, 1, 20, 15, 13, 17, 12], [12, 16, 13, 18, 21], [13, 19, 22, 21, 17], [7, 8, 9, 22, 18, 13], [1, 2, 3, 15, 16], [11, 12, 17, 18, 22], [9, 10, 11, 21, 18, 19]]
theorem checkedRing5779_6674 : ReverseStar.ringCheck adjRow5779 orders5779_6674 = true := by decide +kernel
noncomputable def orders5780_6675 : Rules.Star.Rows := [[1, 2, 3, 18, 17, 16, 15, 14], [0, 1, 13, 15, 12], [11, 12, 14, 13, 16, 19], [13, 17, 20, 21, 19, 15], [5, 6, 22, 20, 16, 13, 18], [3, 4, 5, 17, 13], [10, 11, 15, 16, 21], [8, 9, 21, 16, 17, 22], [9, 10, 19, 16, 20], [6, 7, 8, 20, 17]]
theorem checkedRing5780_6675 : ReverseStar.ringCheck adjRow5780 orders5780_6675 = true := by decide +kernel
noncomputable def orders5781_6676 : Rules.Star.Rows := [[9, 10, 11, 18, 14, 15, 19], [4, 5, 16, 15, 13, 18, 20, 21], [13, 14, 16, 17, 19], [5, 6, 17, 15, 14], [6, 7, 19, 15, 16], [11, 12, 20, 14, 13], [7, 8, 9, 13, 15, 17], [0, 22, 21, 14, 18, 12], [2, 3, 4, 14, 20, 22], [0, 1, 2, 21, 20]]
theorem checkedRing5781_6676 : ReverseStar.ringCheck adjRow5781 orders5781_6676 = true := by decide +kernel
noncomputable def orders5783_6677 : Rules.Star.Rows := [[6, 7, 18, 17, 16, 15, 14, 22], [2, 3, 4, 22, 13, 15, 21], [0, 21, 14, 13, 16, 12], [11, 12, 15, 13, 17, 19], [13, 18, 20, 19, 16], [7, 8, 9, 20, 17, 13], [10, 11, 16, 17, 20], [9, 10, 19, 17, 18], [0, 1, 2, 14, 15], [4, 5, 6, 13, 14]]
theorem checkedRing5783_6677 : ReverseStar.ringCheck adjRow5783 orders5783_6677 = true := by decide +kernel
noncomputable def orders5784_6678 : Rules.Star.Rows := [[5, 6, 7, 18, 17, 16, 15, 14], [3, 4, 5, 13, 15], [2, 3, 14, 13, 16], [1, 2, 15, 13, 17, 19], [13, 18, 20, 21, 19, 16], [7, 8, 9, 22, 20, 17, 13], [0, 1, 16, 17, 21, 12], [11, 21, 17, 18, 22], [11, 12, 19, 17, 20], [9, 10, 11, 20, 18]]
theorem checkedRing5784_6678 : ReverseStar.ringCheck adjRow5784 orders5784_6678 = true := by decide +kernel
noncomputable def orders5785_6679 : Rules.Star.Rows := [[1, 2, 16, 17, 18, 19, 14, 15], [13, 19, 22, 20, 15], [0, 1, 13, 14, 20, 12], [2, 3, 4, 21, 17, 13], [6, 7, 18, 13, 16, 21], [7, 8, 19, 13, 17], [8, 9, 10, 22, 14, 13, 18], [11, 12, 15, 14, 22], [4, 5, 6, 17, 16], [10, 11, 20, 14, 19]]
theorem checkedRing5785_6679 : ReverseStar.ringCheck adjRow5785 orders5785_6679 = true := by decide +kernel
noncomputable def orders5786_6680 : Rules.Star.Rows := [[4, 14, 15, 16, 17, 18, 19, 20], [2, 15, 13, 4, 3], [1, 16, 13, 14, 2], [0, 12, 17, 13, 15, 1], [11, 21, 18, 13, 16, 12], [13, 17, 21, 22, 19], [6, 20, 13, 18, 22, 8, 7], [4, 13, 19, 6, 5], [10, 22, 18, 17, 11], [8, 19, 18, 21, 10, 9]]
theorem checkedRing5786_6680 : ReverseStar.ringCheck adjRow5786 orders5786_6680 = true := by decide +kernel
noncomputable def orders5787_6681 : Rules.Star.Rows := [[0, 1, 2, 22, 15, 14, 21], [13, 15, 16, 17, 18, 19, 20, 21], [4, 5, 16, 14, 13, 22], [5, 6, 17, 14, 15], [6, 7, 18, 14, 16], [7, 8, 9, 19, 14, 17], [9, 10, 20, 14, 18], [10, 11, 21, 14, 19], [0, 13, 14, 20, 11, 12], [2, 3, 4, 15, 13]]
theorem checkedRing5787_6681 : ReverseStar.ringCheck adjRow5787 orders5787_6681 = true := by decide +kernel
noncomputable def orders5788_6682 : Rules.Star.Rows := [[0, 1, 2, 22, 15, 14, 21], [13, 15, 16, 17, 18, 19, 20, 21], [4, 5, 16, 14, 13, 22], [5, 6, 7, 17, 14, 15], [7, 8, 18, 14, 16], [8, 9, 10, 19, 14, 17], [10, 11, 20, 14, 18], [11, 12, 21, 14, 19], [0, 13, 14, 20, 12], [2, 3, 4, 15, 13]]
theorem checkedRing5788_6682 : ReverseStar.ringCheck adjRow5788 orders5788_6682 = true := by decide +kernel
noncomputable def orders5789_6683 : Rules.Star.Rows := [[4, 5, 6, 18, 17, 16, 15, 14], [2, 3, 4, 13, 15], [1, 2, 14, 13, 16, 19], [13, 17, 20, 19, 15], [11, 20, 16, 13, 18, 21], [6, 7, 8, 22, 21, 17, 13], [0, 1, 15, 16, 20, 12], [11, 12, 19, 16, 17], [10, 11, 17, 18, 22], [8, 9, 10, 21, 18]]
theorem checkedRing5789_6683 : ReverseStar.ringCheck adjRow5789 orders5789_6683 = true := by decide +kernel
noncomputable def orders5790_6684 : Rules.Star.Rows := [[2, 3, 4, 15, 14, 17, 22], [13, 15, 16, 18, 19, 20, 21, 17], [4, 5, 6, 16, 14, 13], [6, 7, 8, 18, 14, 15], [0, 22, 13, 14, 21, 12], [8, 9, 19, 14, 16], [9, 10, 20, 14, 18], [10, 11, 21, 14, 19], [11, 12, 17, 14, 20], [0, 1, 2, 13, 17]]
theorem checkedRing5790_6684 : ReverseStar.ringCheck adjRow5790 orders5790_6684 = true := by decide +kernel
noncomputable def orders5791_6685 : Rules.Star.Rows := [[0, 12, 11, 16, 15, 14, 18, 19], [13, 15, 20, 17, 22, 21, 18], [9, 20, 14, 13, 16], [9, 15, 13, 11, 10], [6, 22, 14, 20, 7], [2, 19, 13, 14, 21, 3], [0, 13, 18, 2, 1], [7, 17, 14, 15, 9, 8], [3, 18, 14, 22, 4], [4, 21, 14, 17, 6, 5]]
theorem checkedRing5791_6685 : ReverseStar.ringCheck adjRow5791 orders5791_6685 = true := by decide +kernel
noncomputable def orders5792_6686 : Rules.Star.Rows := [[4, 5, 6, 20, 17, 14, 15, 16], [10, 11, 21, 15, 13, 17, 18], [2, 16, 13, 14, 21, 22], [2, 3, 4, 13, 15], [13, 20, 19, 18, 14], [9, 10, 14, 17, 19], [8, 9, 18, 17, 20], [6, 7, 8, 19, 17, 13], [0, 22, 15, 14, 11, 12], [0, 1, 2, 15, 21]]
theorem checkedRing5792_6686 : ReverseStar.ringCheck adjRow5792 orders5792_6686 = true := by decide +kernel
noncomputable def orders5793_6687 : Rules.Star.Rows := [[1, 2, 3, 16, 15, 14, 18, 17], [8, 18, 13, 15, 19], [13, 16, 20, 19, 14], [3, 4, 5, 20, 15, 13], [0, 1, 13, 18, 21, 12], [8, 9, 22, 21, 17, 13, 14], [7, 8, 14, 15, 20], [5, 6, 7, 19, 15, 16], [11, 12, 17, 18, 22], [9, 10, 11, 21, 18]]
theorem checkedRing5793_6687 : ReverseStar.ringCheck adjRow5793 orders5793_6687 = true := by decide +kernel
noncomputable def orders5794_6688 : Rules.Star.Rows := [[0, 12, 11, 17, 14, 15, 22], [13, 17, 18, 21, 20, 19, 16, 15], [2, 22, 13, 14, 16, 3], [3, 15, 14, 19, 5, 4], [10, 18, 14, 13, 11], [8, 21, 14, 17, 10, 9], [5, 16, 14, 20, 6], [6, 19, 14, 21, 7], [7, 20, 14, 18, 8], [0, 13, 15, 2, 1]]
theorem checkedRing5794_6688 : ReverseStar.ringCheck adjRow5794 orders5794_6688 = true := by decide +kernel
noncomputable def orders5795_6689 : Rules.Star.Rows := [[0, 1, 2, 15, 14, 20, 22], [13, 15, 16, 17, 18, 19, 21, 20], [2, 3, 16, 14, 13], [3, 4, 17, 14, 15], [4, 5, 6, 18, 14, 16], [6, 7, 19, 14, 17], [7, 8, 21, 14, 18], [10, 11, 22, 13, 14, 21], [8, 9, 10, 20, 14, 19], [0, 13, 20, 11, 12]]
theorem checkedRing5795_6689 : ReverseStar.ringCheck adjRow5795 orders5795_6689 = true := by decide +kernel
noncomputable def orders5796_6690 : Rules.Star.Rows := [[0, 1, 2, 14, 15, 16, 17, 18], [2, 3, 4, 19, 15, 13], [13, 14, 19, 20, 16], [6, 7, 8, 17, 13, 15, 20], [8, 9, 21, 18, 13, 16], [0, 13, 17, 21, 22, 12], [4, 5, 20, 15, 14], [5, 6, 16, 15, 19], [9, 10, 22, 18, 17], [10, 11, 12, 18, 21]]
theorem checkedRing5796_6690 : ReverseStar.ringCheck adjRow5796 orders5796_6690 = true := by decide +kernel
noncomputable def orders5798_6691 : Rules.Star.Rows := [[4, 5, 6, 15, 14, 18, 17, 16], [13, 15, 19, 21, 18], [6, 7, 8, 19, 14, 13], [2, 3, 4, 13, 17], [1, 2, 16, 13, 18, 20], [10, 22, 20, 17, 13, 14, 21], [8, 9, 21, 14, 15], [0, 1, 17, 18, 22, 12], [9, 10, 18, 14, 19], [10, 11, 12, 20, 18]]
theorem checkedRing5798_6691 : ReverseStar.ringCheck adjRow5798 orders5798_6691 = true := by decide +kernel
noncomputable def orders5799_6692 : Rules.Star.Rows := [[10, 11, 21, 19, 14, 15, 17, 18], [3, 4, 16, 15, 13, 19, 22], [6, 17, 13, 14, 16], [4, 5, 6, 15, 14], [6, 7, 8, 18, 13, 15], [8, 9, 10, 13, 17], [13, 21, 20, 22, 14], [0, 1, 22, 19, 21], [0, 20, 19, 13, 11, 12], [1, 2, 3, 14, 19, 20]]
theorem checkedRing5799_6692 : ReverseStar.ringCheck adjRow5799 orders5799_6692 = true := by decide +kernel
noncomputable def orders5800_6693 : Rules.Star.Rows := [[2, 3, 4, 15, 14, 18, 19, 20], [8, 9, 10, 18, 13, 15, 16], [4, 17, 16, 14, 13], [6, 7, 8, 14, 15, 17], [4, 5, 6, 16, 15], [10, 11, 22, 19, 13, 14], [13, 18, 22, 21, 20], [1, 2, 13, 19, 21], [0, 1, 20, 19, 22], [0, 21, 19, 18, 11, 12]]
theorem checkedRing5800_6693 : ReverseStar.ringCheck adjRow5800 orders5800_6693 = true := by decide +kernel
noncomputable def orders5801_6694 : Rules.Star.Rows := [[6, 7, 8, 16, 15, 14, 19], [0, 22, 21, 20, 19, 13, 15, 17], [13, 16, 18, 17, 14], [8, 9, 10, 18, 15, 13], [0, 14, 15, 18, 12], [10, 11, 12, 17, 15, 16], [5, 6, 13, 14, 20], [4, 5, 19, 14, 21], [2, 3, 4, 20, 14, 22], [0, 1, 2, 21, 14]]
theorem checkedRing5801_6694 : ReverseStar.ringCheck adjRow5801 orders5801_6694 = true := by decide +kernel
noncomputable def orders5803_6695 : Rules.Star.Rows := [[7, 17, 16, 15, 18, 19, 21], [3, 23, 22, 20, 18, 14, 16, 4], [4, 15, 14, 17, 5], [5, 16, 14, 7, 6], [11, 19, 14, 15, 20, 12], [9, 21, 14, 18, 11, 10], [0, 13, 12, 18, 15, 22], [7, 14, 19, 9, 8], [0, 20, 15, 23, 1], [1, 22, 15, 3, 2]]
theorem checkedRing5803_6695 : ReverseStar.ringCheck adjRow5803 orders5803_6695 = true := by decide +kernel
noncomputable def orders5804_6696 : Rules.Star.Rows := [[3, 17, 16, 15, 8, 20, 19, 18], [6, 7, 8, 14, 16], [5, 6, 15, 14, 17], [3, 4, 5, 16, 14], [1, 2, 3, 14, 19, 21], [14, 20, 22, 21, 18], [8, 9, 10, 23, 22, 19, 14], [0, 1, 18, 19, 22, 13], [12, 13, 21, 19, 20, 23], [10, 11, 12, 22, 20]]
theorem checkedRing5804_6696 : ReverseStar.ringCheck adjRow5804 orders5804_6696 = true := by decide +kernel
noncomputable def orders5805_6697 : Rules.Star.Rows := [[1, 2, 3, 18, 19, 15, 16, 17], [9, 16, 14, 19, 22], [9, 10, 23, 20, 17, 14, 15], [0, 1, 14, 16, 20, 13], [3, 4, 5, 21, 19, 14], [7, 22, 15, 14, 18, 21], [12, 13, 17, 16, 23], [5, 6, 7, 19, 18], [7, 8, 9, 15, 19], [10, 11, 12, 20, 16]]
theorem checkedRing5805_6697 : ReverseStar.ringCheck adjRow5805 orders5805_6697 = true := by decide +kernel
noncomputable def orders5808_6698 : Rules.Star.Rows := [[1, 2, 3, 15, 16, 17, 18, 19], [3, 4, 5, 16, 14], [5, 20, 17, 14, 15], [7, 8, 9, 18, 14, 16, 20], [9, 10, 21, 19, 14, 17], [1, 14, 18, 21, 23, 22], [5, 6, 7, 17, 16], [10, 11, 23, 19, 18], [0, 1, 19, 23, 13], [11, 12, 13, 22, 19, 21]]
theorem checkedRing5808_6698 : ReverseStar.ringCheck adjRow5808 orders5808_6698 = true := by decide +kernel
noncomputable def orders5810_6699 : Rules.Star.Rows := [[6, 7, 8, 19, 18, 17, 16, 15], [4, 5, 6, 14, 16], [3, 4, 15, 14, 17, 20], [1, 20, 16, 14, 18], [1, 17, 14, 19, 21, 23, 22], [8, 9, 10, 21, 18, 14], [1, 2, 3, 16, 17], [10, 11, 12, 23, 18, 19], [0, 1, 18, 23, 13], [12, 13, 22, 18, 21]]
theorem checkedRing5810_6699 : ReverseStar.ringCheck adjRow5810 orders5810_6699 = true := by decide +kernel
noncomputable def orders5812_6700 : Rules.Star.Rows := [[11, 12, 21, 20, 18, 17, 16, 15], [10, 11, 14, 16, 19, 22, 23], [5, 6, 19, 15, 14, 17], [3, 4, 5, 16, 14, 18], [1, 2, 3, 17, 14, 20], [6, 7, 22, 15, 16], [0, 1, 18, 14, 21], [0, 20, 14, 12, 13], [7, 8, 23, 15, 19], [8, 9, 10, 15, 22]]
theorem checkedRing5812_6700 : ReverseStar.ringCheck adjRow5812 orders5812_6700 = true := by decide +kernel
noncomputable def orders5813_6701 : Rules.Star.Rows := [[5, 6, 7, 18, 19, 15, 16, 17], [12, 13, 16, 14, 19], [0, 1, 20, 17, 14, 15, 13], [5, 14, 16, 20, 21], [7, 8, 23, 22, 19, 14], [11, 12, 15, 14, 18, 22], [1, 2, 3, 21, 17, 16], [3, 4, 5, 17, 20], [10, 11, 19, 18, 23], [8, 9, 10, 22, 18]]
theorem checkedRing5813_6701 : ReverseStar.ringCheck adjRow5813 orders5813_6701 = true := by decide +kernel
noncomputable def orders5814_6702 : Rules.Star.Rows := [[3, 4, 18, 17, 16, 15, 20, 19], [9, 10, 20, 14, 16], [8, 9, 15, 14, 17], [8, 16, 14, 18, 21], [4, 5, 6, 21, 17, 14], [1, 2, 3, 14, 20, 22], [10, 11, 23, 22, 19, 14, 15], [6, 7, 8, 17, 18], [0, 1, 19, 20, 23, 13], [11, 12, 13, 22, 20]]
theorem checkedRing5814_6702 : ReverseStar.ringCheck adjRow5814 orders5814_6702 = true := by decide +kernel
noncomputable def orders5817_6703 : Rules.Star.Rows := [[9, 10, 20, 19, 18, 17, 16, 15], [7, 8, 9, 14, 16], [6, 7, 15, 14, 17], [5, 6, 16, 14, 18], [3, 4, 5, 17, 14, 19], [3, 18, 14, 20, 21], [10, 11, 23, 22, 21, 19, 14], [1, 2, 3, 19, 20, 22], [0, 1, 21, 20, 23, 13], [11, 12, 13, 22, 20]]
theorem checkedRing5817_6703 : ReverseStar.ringCheck adjRow5817 orders5817_6703 = true := by decide +kernel
noncomputable def orders5818_6704 : Rules.Star.Rows := [[1, 2, 3, 15, 16, 17, 18, 19], [3, 4, 5, 16, 14], [5, 6, 20, 17, 14, 15], [8, 18, 14, 16, 20], [8, 9, 10, 21, 19, 14, 17], [1, 14, 18, 21, 23, 22], [6, 7, 8, 17, 16], [10, 11, 23, 19, 18], [0, 1, 19, 23, 13], [11, 12, 13, 22, 19, 21]]
theorem checkedRing5818_6704 : ReverseStar.ringCheck adjRow5818 orders5818_6704 = true := by decide +kernel
noncomputable def orders5820_6705 : Rules.Star.Rows := [[0, 21, 15, 16, 17, 18, 22, 23], [10, 19, 16, 14, 21, 12, 11], [8, 20, 17, 14, 15, 19], [5, 18, 14, 16, 20, 6], [3, 22, 14, 17, 5, 4], [8, 16, 15, 10, 9], [6, 17, 16, 8, 7], [0, 13, 12, 15, 14], [2, 23, 14, 18, 3], [0, 14, 22, 2, 1]]
theorem checkedRing5820_6705 : ReverseStar.ringCheck adjRow5820 orders5820_6705 = true := by decide +kernel
noncomputable def orders5821_6706 : Rules.Star.Rows := [[2, 3, 4, 19, 18, 17, 16, 15], [1, 2, 14, 16, 20], [11, 23, 20, 15, 14, 17, 21], [8, 9, 21, 16, 14, 18], [8, 17, 14, 19, 22], [4, 5, 6, 22, 18, 14], [0, 1, 15, 16, 23, 13], [9, 10, 11, 16, 17], [6, 7, 8, 18, 19], [11, 12, 13, 20, 16]]
theorem checkedRing5821_6706 : ReverseStar.ringCheck adjRow5821 orders5821_6706 = true := by decide +kernel
noncomputable def orders5822_6707 : Rules.Star.Rows := [[3, 4, 16, 15, 20, 19, 18, 17], [6, 7, 20, 14, 16], [4, 5, 6, 15, 14], [1, 2, 3, 14, 18], [1, 17, 14, 19, 21, 23, 22], [9, 21, 18, 14, 20], [7, 8, 9, 19, 14, 15], [9, 10, 11, 23, 18, 19], [0, 1, 18, 23, 13], [11, 12, 13, 22, 18, 21]]
theorem checkedRing5822_6707 : ReverseStar.ringCheck adjRow5822 orders5822_6707 = true := by decide +kernel
noncomputable def orders5823_6708 : Rules.Star.Rows := [[1, 2, 18, 17, 16, 15, 20, 19], [8, 9, 20, 14, 16], [7, 8, 15, 14, 17], [6, 7, 16, 14, 18, 21], [2, 3, 4, 21, 17, 14], [1, 14, 20, 23, 22], [9, 10, 11, 23, 19, 14, 15], [4, 5, 6, 17, 18], [0, 1, 19, 23, 13], [11, 12, 13, 22, 19, 20]]
theorem checkedRing5823_6708 : ReverseStar.ringCheck adjRow5823 orders5823_6708 = true := by decide +kernel
end DFlat.Cartwheel.Cover
