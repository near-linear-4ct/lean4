import ReverseStar
import AdjProbeRows91
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders5827_6709 : Rules.Star.Rows := [[10, 11, 23, 22, 15, 19], [1, 2, 20, 19, 14, 22], [4, 5, 6, 17, 18, 19, 20, 21], [6, 7, 8, 18, 16], [8, 9, 19, 16, 17], [9, 10, 14, 15, 20, 16, 18], [2, 21, 16, 19, 15], [2, 3, 4, 16, 20], [0, 1, 15, 14, 23, 13], [11, 12, 13, 22, 14]]
theorem checkedRing5827_6709 : ReverseStar.ringCheck adjRow5827 orders5827_6709 = true := by decide +kernel
noncomputable def orders5836_6710 : Rules.Star.Rows := [[3, 4, 20, 19, 18, 16, 15, 21], [11, 12, 22, 21, 14, 16, 17], [8, 9, 17, 15, 14, 18], [9, 10, 11, 15, 16], [7, 8, 16, 14, 19], [6, 7, 18, 14, 20], [4, 5, 6, 19, 14], [2, 3, 14, 15, 22, 23], [0, 23, 21, 15, 12, 13], [0, 1, 2, 21, 22]]
theorem checkedRing5836_6710 : ReverseStar.ringCheck adjRow5836 orders5836_6710 = true := by decide +kernel
noncomputable def orders5837_6711 : Rules.Star.Rows := [[6, 7, 8, 19, 18, 17, 16, 15], [4, 5, 6, 14, 16], [3, 4, 15, 14, 17], [2, 3, 16, 14, 18], [1, 2, 17, 14, 19, 20], [8, 21, 23, 22, 20, 18, 14], [0, 1, 18, 19, 22, 13], [8, 9, 10, 23, 19], [12, 13, 20, 19, 23], [10, 11, 12, 22, 19, 21]]
theorem checkedRing5837_6711 : ReverseStar.ringCheck adjRow5837 orders5837_6711 = true := by decide +kernel
noncomputable def orders5859_6712 : Rules.Star.Rows := [[3, 18, 17, 16, 8, 21, 20, 19], [6, 7, 8, 15, 17], [5, 6, 16, 15, 18], [3, 4, 5, 17, 15], [1, 2, 3, 15, 20, 22], [12, 24, 22, 19, 15, 21, 23], [8, 9, 10, 23, 20, 15], [0, 1, 19, 20, 24, 14], [10, 11, 12, 20, 21], [12, 13, 14, 22, 20]]
theorem checkedRing5859_6712 : ReverseStar.ringCheck adjRow5859 orders5859_6712 = true := by decide +kernel
noncomputable def orders5866_6713 : Rules.Star.Rows := [[0, 1, 2, 23, 22, 21, 15, 14], [0, 13, 15, 16, 17, 20, 12], [6, 7, 16, 14, 13, 21], [7, 8, 19, 17, 14, 15], [14, 16, 19, 18, 20], [9, 10, 20, 17, 19], [8, 9, 18, 17, 16], [10, 11, 12, 14, 17, 18], [5, 6, 15, 13, 22], [4, 5, 21, 13, 23], [2, 3, 4, 22, 13]]
theorem checkedRing5866_6713 : ReverseStar.ringCheck adjRow5866 orders5866_6713 = true := by decide +kernel
noncomputable def orders5825_6714 : Rules.Star.Rows := [[2, 3, 4, 18, 17, 16, 15, 19], [9, 21, 19, 14, 16], [8, 9, 15, 14, 17], [8, 16, 14, 18, 20], [4, 5, 6, 20, 17, 14], [1, 2, 14, 15, 21, 23, 22], [6, 7, 8, 17, 18], [9, 10, 11, 23, 19, 15], [0, 1, 19, 23, 13], [11, 12, 13, 22, 19, 21]]
theorem checkedRing5825_6714 : ReverseStar.ringCheck adjRow5825 orders5825_6714 = true := by decide +kernel
noncomputable def orders5826_6715 : Rules.Star.Rows := [[9, 10, 19, 20, 15, 16, 17, 18], [3, 4, 16, 14, 20], [4, 5, 17, 14, 15], [5, 6, 21, 18, 14, 16], [8, 9, 14, 17, 21], [10, 11, 23, 22, 20, 14], [1, 2, 3, 15, 14, 19, 22], [6, 7, 8, 18, 17], [0, 1, 20, 19, 23, 13], [11, 12, 13, 22, 19]]
theorem checkedRing5826_6715 : ReverseStar.ringCheck adjRow5826 orders5826_6715 = true := by decide +kernel
noncomputable def orders5828_6716 : Rules.Star.Rows := [[7, 8, 9, 19, 18, 17, 16, 15], [5, 6, 7, 14, 16], [4, 5, 15, 14, 17], [2, 3, 4, 16, 14, 18], [1, 2, 17, 14, 19, 20], [9, 21, 23, 22, 20, 18, 14], [0, 1, 18, 19, 22, 13], [9, 10, 11, 23, 19], [12, 13, 20, 19, 23], [11, 12, 22, 19, 21]]
theorem checkedRing5828_6716 : ReverseStar.ringCheck adjRow5828 orders5828_6716 = true := by decide +kernel
noncomputable def orders5829_6717 : Rules.Star.Rows := [[10, 15, 16, 17, 18, 19, 20, 21], [8, 16, 14, 10, 9], [7, 17, 14, 15, 8], [6, 18, 14, 16, 7], [4, 19, 14, 17, 6, 5], [3, 20, 14, 18, 4], [1, 22, 21, 14, 19, 3, 2], [10, 14, 20, 22, 23, 11], [0, 13, 23, 21, 20, 1], [11, 21, 22, 13, 12]]
theorem checkedRing5829_6717 : ReverseStar.ringCheck adjRow5829 orders5829_6717 = true := by decide +kernel
noncomputable def orders5830_6718 : Rules.Star.Rows := [[4, 5, 16, 15, 20, 19, 18, 17], [7, 8, 20, 14, 16], [5, 6, 7, 15, 14], [3, 4, 14, 18, 21], [11, 23, 22, 21, 17, 14, 19], [10, 11, 18, 14, 20], [8, 9, 10, 19, 14, 15], [1, 2, 3, 17, 18, 22], [0, 1, 21, 18, 23, 13], [11, 12, 13, 22, 18]]
theorem checkedRing5830_6718 : ReverseStar.ringCheck adjRow5830 orders5830_6718 = true := by decide +kernel
noncomputable def orders5832_6719 : Rules.Star.Rows := [[11, 12, 16, 15, 17, 18, 19], [0, 23, 22, 21, 20, 17, 14, 16], [0, 15, 14, 12, 13], [7, 8, 18, 14, 15, 20], [8, 9, 19, 14, 17], [9, 10, 11, 14, 18], [5, 6, 7, 17, 15, 21], [4, 5, 20, 15, 22], [2, 3, 4, 21, 15, 23], [0, 1, 2, 22, 15]]
theorem checkedRing5832_6719 : ReverseStar.ringCheck adjRow5832 orders5832_6719 = true := by decide +kernel
noncomputable def orders5833_6720 : Rules.Star.Rows := [[5, 6, 7, 18, 19, 15, 16, 17], [1, 16, 14, 19, 22], [1, 20, 17, 14, 15], [3, 4, 5, 14, 16, 20], [7, 8, 9, 21, 19, 14], [11, 23, 22, 15, 14, 18, 21], [1, 2, 3, 17, 16], [9, 10, 11, 19, 18], [0, 1, 15, 19, 23, 13], [11, 12, 13, 22, 19]]
theorem checkedRing5833_6720 : ReverseStar.ringCheck adjRow5833 orders5833_6720 = true := by decide +kernel
noncomputable def orders5834_6721 : Rules.Star.Rows := [[8, 9, 10, 19, 18, 17, 16, 15], [6, 7, 8, 14, 16], [5, 6, 15, 14, 17], [5, 16, 14, 18, 20], [1, 22, 20, 17, 14, 19, 21], [10, 11, 23, 21, 18, 14], [3, 4, 5, 17, 18, 22], [0, 1, 18, 19, 23, 13], [1, 2, 3, 20, 18], [11, 12, 13, 21, 19]]
theorem checkedRing5834_6721 : ReverseStar.ringCheck adjRow5834 orders5834_6721 = true := by decide +kernel
noncomputable def orders5835_6722 : Rules.Star.Rows := [[0, 1, 2, 20, 18, 15, 16], [10, 17, 16, 14, 18, 19, 21, 22], [0, 14, 15, 17, 12, 13], [10, 11, 12, 16, 15], [4, 19, 15, 14, 20], [4, 5, 21, 15, 18], [2, 3, 4, 18, 14], [5, 6, 23, 22, 15, 19], [8, 9, 10, 15, 21, 23], [6, 7, 8, 22, 21]]
theorem checkedRing5835_6722 : ReverseStar.ringCheck adjRow5835 orders5835_6722 = true := by decide +kernel
noncomputable def orders5838_6723 : Rules.Star.Rows := [[6, 7, 16, 15, 20, 19, 18, 17], [9, 10, 20, 14, 16], [7, 8, 9, 15, 14], [4, 5, 6, 14, 18], [2, 3, 4, 17, 14, 19], [1, 2, 18, 14, 20, 21], [10, 23, 22, 21, 19, 14, 15], [0, 1, 19, 20, 22, 13], [12, 13, 21, 20, 23], [10, 11, 12, 22, 20]]
theorem checkedRing5838_6723 : ReverseStar.ringCheck adjRow5838 orders5838_6723 = true := by decide +kernel
noncomputable def orders5839_6724 : Rules.Star.Rows := [[4, 5, 6, 19, 18, 17, 16, 15], [2, 3, 4, 14, 16], [1, 2, 15, 14, 17], [1, 16, 14, 18, 20, 23, 22], [10, 20, 17, 14, 19, 21], [6, 7, 8, 21, 18, 14], [10, 11, 12, 23, 17, 18], [8, 9, 10, 18, 19], [0, 1, 17, 23, 13], [12, 13, 22, 17, 20]]
theorem checkedRing5839_6724 : ReverseStar.ringCheck adjRow5839 orders5839_6724 = true := by decide +kernel
noncomputable def orders5840_6725 : Rules.Star.Rows := [[9, 10, 21, 20, 15, 16, 17], [2, 3, 18, 16, 14, 20, 22, 23], [5, 19, 17, 14, 15, 18], [7, 8, 9, 14, 16, 19], [3, 4, 5, 16, 15], [5, 6, 7, 17, 16], [12, 13, 22, 15, 14, 21], [10, 11, 12, 20, 14], [0, 23, 15, 20, 13], [0, 1, 2, 15, 22]]
theorem checkedRing5840_6725 : ReverseStar.ringCheck adjRow5840 orders5840_6725 = true := by decide +kernel
noncomputable def orders5841_6726 : Rules.Star.Rows := [[4, 5, 6, 19, 18, 17, 16, 15], [2, 3, 4, 14, 16], [1, 2, 15, 14, 17], [0, 1, 16, 14, 18, 13], [12, 13, 17, 14, 19, 20], [6, 21, 23, 22, 20, 18, 14], [11, 12, 18, 19, 22], [6, 7, 8, 23, 19], [10, 11, 20, 19, 23], [8, 9, 10, 22, 19, 21]]
theorem checkedRing5841_6726 : ReverseStar.ringCheck adjRow5841 orders5841_6726 = true := by decide +kernel
noncomputable def orders5842_6727 : Rules.Star.Rows := [[6, 7, 8, 18, 19, 15, 16, 17], [1, 16, 14, 19, 22], [1, 2, 20, 17, 14, 15], [4, 5, 6, 14, 16, 20], [8, 9, 10, 23, 21, 19, 14], [13, 22, 15, 14, 18, 21], [2, 3, 4, 17, 16], [12, 13, 19, 18, 23], [0, 1, 15, 19, 13], [10, 11, 12, 21, 18]]
theorem checkedRing5842_6727 : ReverseStar.ringCheck adjRow5842 orders5842_6727 = true := by decide +kernel
noncomputable def orders5843_6728 : Rules.Star.Rows := [[7, 8, 9, 19, 18, 17, 16, 15], [5, 6, 7, 14, 16], [4, 5, 15, 14, 17, 20], [2, 20, 16, 14, 18], [1, 2, 17, 14, 19, 21, 22], [9, 10, 23, 21, 18, 14], [2, 3, 4, 16, 17], [12, 13, 22, 18, 19, 23], [0, 1, 18, 21, 13], [10, 11, 12, 21, 19]]
theorem checkedRing5843_6728 : ReverseStar.ringCheck adjRow5843 orders5843_6728 = true := by decide +kernel
noncomputable def orders5844_6729 : Rules.Star.Rows := [[7, 8, 18, 17, 15, 16, 19], [3, 16, 14, 17, 20, 21, 22, 23], [3, 4, 5, 19, 14, 15], [10, 11, 20, 15, 14, 18], [8, 9, 10, 17, 14], [5, 6, 7, 14, 16], [11, 12, 21, 15, 17], [0, 22, 15, 20, 12, 13], [0, 1, 23, 15, 21], [1, 2, 3, 15, 22]]
theorem checkedRing5844_6729 : ReverseStar.ringCheck adjRow5844 orders5844_6729 = true := by decide +kernel
noncomputable def orders5845_6730 : Rules.Star.Rows := [[9, 10, 20, 19, 18, 17, 16, 15], [7, 8, 9, 14, 16], [6, 7, 15, 14, 17], [4, 5, 6, 16, 14, 18, 21], [2, 21, 17, 14, 19], [1, 2, 18, 14, 20, 22], [10, 11, 23, 22, 19, 14], [2, 3, 4, 17, 18], [0, 1, 19, 20, 23, 13], [11, 12, 13, 22, 20]]
theorem checkedRing5845_6730 : ReverseStar.ringCheck adjRow5845 orders5845_6730 = true := by decide +kernel
noncomputable def orders5846_6731 : Rules.Star.Rows := [[6, 7, 20, 19, 18, 17, 16, 15], [4, 5, 6, 14, 16], [3, 4, 15, 14, 17, 21], [1, 21, 16, 14, 18], [0, 1, 17, 14, 19, 13], [12, 13, 18, 14, 20, 22], [7, 8, 9, 23, 22, 19, 14], [1, 2, 3, 16, 17], [11, 12, 19, 20, 23], [9, 10, 11, 22, 20]]
theorem checkedRing5846_6731 : ReverseStar.ringCheck adjRow5846 orders5846_6731 = true := by decide +kernel
noncomputable def orders5847_6732 : Rules.Star.Rows := [[3, 4, 5, 19, 16, 15, 18], [12, 23, 22, 18, 14, 16, 17, 21], [7, 20, 17, 15, 14, 19], [9, 10, 21, 15, 16, 20], [1, 2, 3, 14, 15, 22], [5, 6, 7, 16, 14], [7, 8, 9, 17, 16], [10, 11, 12, 15, 17], [0, 1, 18, 15, 23], [0, 22, 15, 12, 13]]
theorem checkedRing5847_6732 : ReverseStar.ringCheck adjRow5847 orders5847_6732 = true := by decide +kernel
noncomputable def orders5848_6733 : Rules.Star.Rows := [[5, 6, 17, 18, 19, 20, 15, 16], [2, 3, 16, 14, 20], [3, 4, 5, 14, 15], [6, 7, 8, 21, 18, 14], [10, 19, 14, 17, 21], [10, 11, 23, 22, 20, 14, 18], [1, 2, 15, 14, 19, 22], [8, 9, 10, 18, 17], [0, 1, 20, 19, 23, 13], [11, 12, 13, 22, 19]]
theorem checkedRing5848_6733 : ReverseStar.ringCheck adjRow5848 orders5848_6733 = true := by decide +kernel
noncomputable def orders5849_6734 : Rules.Star.Rows := [[11, 12, 13, 15, 16, 17, 18, 19], [0, 23, 22, 21, 16, 14, 13], [4, 5, 17, 14, 15, 21], [5, 6, 20, 18, 14, 16], [8, 9, 19, 14, 17, 20], [9, 10, 11, 14, 18], [6, 7, 8, 18, 17], [3, 4, 16, 15, 22], [2, 3, 21, 15, 23], [0, 1, 2, 22, 15]]
theorem checkedRing5849_6734 : ReverseStar.ringCheck adjRow5849 orders5849_6734 = true := by decide +kernel
noncomputable def orders5850_6735 : Rules.Star.Rows := [[3, 4, 20, 15, 16, 17, 18, 19], [10, 11, 16, 14, 20, 23, 21], [11, 12, 17, 14, 15], [12, 13, 18, 14, 16], [0, 22, 19, 14, 17, 13], [2, 3, 14, 18, 22], [4, 5, 6, 23, 15, 14], [8, 9, 10, 15, 23], [0, 1, 2, 19, 18], [6, 7, 8, 21, 15, 20]]
theorem checkedRing5850_6735 : ReverseStar.ringCheck adjRow5850 orders5850_6735 = true := by decide +kernel
noncomputable def orders5851_6736 : Rules.Star.Rows := [[6, 7, 8, 19, 18, 17, 16, 15], [4, 5, 6, 14, 16], [3, 4, 15, 14, 17], [1, 2, 3, 16, 14, 18], [1, 17, 14, 19, 20], [8, 21, 23, 22, 20, 18, 14], [0, 1, 18, 19, 22, 13], [8, 9, 10, 23, 19], [12, 13, 20, 19, 23], [10, 11, 12, 22, 19, 21]]
theorem checkedRing5851_6736 : ReverseStar.ringCheck adjRow5851 orders5851_6736 = true := by decide +kernel
noncomputable def orders5852_6737 : Rules.Star.Rows := [[2, 17, 16, 15, 21, 22, 23], [9, 10, 21, 14, 16, 18, 19, 20], [4, 18, 15, 14, 17], [2, 3, 4, 16, 14], [4, 5, 6, 19, 15, 16], [6, 7, 20, 15, 18], [7, 8, 9, 15, 19], [10, 11, 12, 22, 14, 15], [0, 23, 14, 21, 12, 13], [0, 1, 2, 14, 22]]
theorem checkedRing5852_6737 : ReverseStar.ringCheck adjRow5852 orders5852_6737 = true := by decide +kernel
noncomputable def orders5853_6738 : Rules.Star.Rows := [[8, 9, 20, 19, 18, 17, 16, 15], [6, 7, 8, 14, 16], [4, 5, 6, 15, 14, 17], [3, 4, 16, 14, 18], [2, 3, 17, 14, 19], [1, 2, 18, 14, 20, 21, 22], [9, 10, 23, 21, 19, 14], [12, 13, 22, 19, 20, 23], [0, 1, 19, 21, 13], [10, 11, 12, 21, 20]]
theorem checkedRing5853_6738 : ReverseStar.ringCheck adjRow5853 orders5853_6738 = true := by decide +kernel
noncomputable def orders5854_6739 : Rules.Star.Rows := [[7, 8, 19, 18, 17, 16, 15, 20], [3, 22, 20, 14, 16], [2, 3, 15, 14, 17], [1, 2, 16, 14, 18, 21], [10, 11, 23, 21, 17, 14, 19], [8, 9, 10, 18, 14], [5, 6, 7, 14, 15, 22], [0, 1, 17, 18, 23, 13], [3, 4, 5, 20, 15], [11, 12, 13, 21, 18]]
theorem checkedRing5854_6739 : ReverseStar.ringCheck adjRow5854 orders5854_6739 = true := by decide +kernel
noncomputable def orders5855_6740 : Rules.Star.Rows := [[0, 13, 16, 15, 17, 20, 21, 22], [10, 19, 18, 17, 14, 16, 11], [11, 15, 14, 13, 12], [7, 23, 20, 14, 15, 18], [7, 17, 15, 19, 8], [8, 18, 15, 10, 9], [4, 21, 14, 17, 23, 5], [2, 22, 14, 20, 4, 3], [0, 14, 21, 2, 1], [5, 20, 17, 7, 6]]
theorem checkedRing5855_6740 : ReverseStar.ringCheck adjRow5855 orders5855_6740 = true := by decide +kernel
noncomputable def orders5856_6741 : Rules.Star.Rows := [[2, 3, 4, 18, 17, 16, 15, 19], [10, 21, 19, 14, 16], [8, 9, 10, 15, 14, 17], [8, 16, 14, 18, 20], [4, 5, 6, 20, 17, 14], [1, 2, 14, 15, 21, 23, 22], [6, 7, 8, 17, 18], [10, 11, 12, 23, 19, 15], [0, 1, 19, 23, 13], [12, 13, 22, 19, 21]]
theorem checkedRing5856_6741 : ReverseStar.ringCheck adjRow5856 orders5856_6741 = true := by decide +kernel
noncomputable def orders5857_6742 : Rules.Star.Rows := [[3, 4, 5, 17, 16, 15, 19, 18], [10, 23, 19, 14, 16], [9, 10, 15, 14, 17, 20], [5, 6, 7, 20, 16, 14], [3, 14, 19, 22, 21], [12, 13, 22, 18, 14, 15, 23], [7, 8, 9, 16, 17], [1, 2, 3, 18, 22], [0, 1, 21, 18, 19, 13], [10, 11, 12, 19, 15]]
theorem checkedRing5857_6742 : ReverseStar.ringCheck adjRow5857 orders5857_6742 = true := by decide +kernel
noncomputable def orders5858_6743 : Rules.Star.Rows := [[5, 18, 17, 16, 10, 21, 20, 19], [8, 9, 10, 15, 17], [7, 8, 16, 15, 18], [5, 6, 7, 17, 15], [3, 4, 5, 15, 20, 22], [12, 24, 23, 22, 19, 15, 21], [10, 11, 12, 20, 15], [1, 2, 3, 19, 20, 23], [0, 1, 22, 20, 24, 14], [12, 13, 14, 23, 20]]
theorem checkedRing5858_6743 : ReverseStar.ringCheck adjRow5858 orders5858_6743 = true := by decide +kernel
noncomputable def orders5860_6744 : Rules.Star.Rows := [[0, 17, 22, 23, 7, 18, 21, 19], [9, 23, 22, 11, 10], [0, 14, 24, 22, 15], [5, 21, 15, 7, 6], [0, 15, 21, 20, 2, 1], [2, 19, 21, 4, 3], [4, 20, 19, 15, 18, 5], [11, 16, 23, 15, 17, 24, 12], [7, 15, 22, 16, 9, 8], [12, 22, 17, 14, 13]]
theorem checkedRing5860_6744 : ReverseStar.ringCheck adjRow5860 orders5860_6744 = true := by decide +kernel
noncomputable def orders5861_6745 : Rules.Star.Rows := [[10, 11, 15, 14, 16, 19, 23], [0, 22, 21, 20, 17, 16, 13, 15], [0, 14, 13, 11, 12], [13, 14, 17, 18, 19], [6, 18, 16, 14, 20], [6, 7, 19, 16, 17], [7, 8, 23, 13, 16, 18], [4, 5, 6, 17, 14, 21], [2, 3, 4, 20, 14, 22], [0, 1, 2, 21, 14], [8, 9, 10, 13, 19]]
theorem checkedRing5861_6745 : ReverseStar.ringCheck adjRow5861 orders5861_6745 = true := by decide +kernel
noncomputable def orders5862_6746 : Rules.Star.Rows := [[6, 19, 17, 16, 14, 21, 22, 23], [0, 21, 13, 16, 15, 20, 12], [9, 10, 20, 14, 16, 18], [13, 17, 18, 15, 14], [8, 18, 16, 13, 19], [8, 9, 15, 16, 17], [6, 7, 8, 17, 13], [10, 11, 12, 14, 15], [0, 1, 2, 22, 13, 14], [2, 3, 4, 23, 13, 21], [4, 5, 6, 13, 22]]
theorem checkedRing5862_6746 : ReverseStar.ringCheck adjRow5862 orders5862_6746 = true := by decide +kernel
noncomputable def orders5863_6747 : Rules.Star.Rows := [[6, 7, 19, 18, 17, 14, 15, 16], [0, 23, 22, 15, 13, 17, 12], [4, 16, 13, 14, 22], [4, 5, 6, 13, 15], [11, 12, 14, 13, 18, 21], [13, 19, 20, 21, 17], [7, 8, 9, 20, 18, 13], [9, 10, 21, 18, 19], [10, 11, 17, 18, 20], [2, 3, 4, 15, 14, 23], [0, 1, 2, 22, 14]]
theorem checkedRing5863_6747 : ReverseStar.ringCheck adjRow5863 orders5863_6747 = true := by decide +kernel
noncomputable def orders5864_6748 : Rules.Star.Rows := [[5, 6, 16, 15, 14, 18, 19], [0, 22, 21, 18, 13, 15, 11, 12], [10, 11, 14, 13, 16, 17], [6, 7, 8, 17, 15, 13], [8, 9, 10, 15, 16], [13, 14, 21, 20, 19], [4, 5, 13, 18, 20], [3, 4, 19, 18, 21], [3, 20, 18, 14, 22, 23], [0, 1, 23, 21, 14], [1, 2, 3, 21, 22]]
theorem checkedRing5864_6748 : ReverseStar.ringCheck adjRow5864 orders5864_6748 = true := by decide +kernel
noncomputable def orders5865_6749 : Rules.Star.Rows := [[2, 3, 4, 17, 16, 15, 14, 18], [9, 21, 18, 13, 15], [8, 9, 14, 13, 16, 19], [13, 17, 20, 19, 15], [4, 5, 6, 20, 16, 13], [1, 2, 13, 14, 21, 23, 22], [7, 8, 15, 16, 20], [6, 7, 19, 16, 17], [9, 10, 23, 18, 14], [0, 1, 18, 23, 12], [10, 11, 12, 22, 18, 21]]
theorem checkedRing5865_6749 : ReverseStar.ringCheck adjRow5865 orders5865_6749 = true := by decide +kernel
noncomputable def orders5867_6750 : Rules.Star.Rows := [[2, 3, 19, 14, 16, 15, 21, 22], [6, 7, 17, 16, 13, 19, 20], [9, 10, 21, 13, 16, 18], [13, 14, 17, 18, 15], [7, 8, 18, 16, 14], [8, 9, 15, 16, 17], [3, 4, 20, 14, 13], [4, 5, 6, 14, 19], [10, 11, 23, 22, 13, 15], [0, 1, 2, 13, 21, 23], [0, 22, 21, 11, 12]]
theorem checkedRing5867_6750 : ReverseStar.ringCheck adjRow5867 orders5867_6750 = true := by decide +kernel
noncomputable def orders5868_6751 : Rules.Star.Rows := [[9, 17, 16, 15, 14, 20, 22, 23], [3, 20, 13, 15, 4], [4, 14, 13, 16, 18, 5], [13, 17, 19, 18, 15], [7, 19, 16, 13, 9, 8], [5, 15, 16, 19, 6], [6, 18, 16, 17, 7], [2, 21, 22, 13, 14, 3], [0, 22, 20, 2, 1], [0, 12, 11, 23, 13, 20, 21], [9, 13, 22, 11, 10]]
theorem checkedRing5868_6751 : ReverseStar.ringCheck adjRow5868 orders5868_6751 = true := by decide +kernel
noncomputable def orders5869_6752 : Rules.Star.Rows := [[0, 1, 16, 17, 18, 14, 15, 12], [13, 18, 21, 19, 15], [11, 12, 13, 14, 19], [1, 2, 22, 20, 17, 13], [6, 18, 13, 16, 20], [6, 7, 23, 21, 14, 13, 17], [10, 11, 15, 14, 21], [4, 5, 6, 17, 16, 22], [9, 10, 19, 14, 18, 23], [2, 3, 4, 20, 16], [7, 8, 9, 21, 18]]
theorem checkedRing5869_6752 : ReverseStar.ringCheck adjRow5869 orders5869_6752 = true := by decide +kernel
noncomputable def orders5870_6753 : Rules.Star.Rows := [[2, 3, 14, 15, 16, 17, 18, 19], [3, 4, 5, 15, 13], [5, 6, 20, 16, 13, 14], [13, 15, 20, 21, 17], [8, 9, 18, 13, 16, 21], [9, 10, 23, 22, 19, 13, 17], [1, 2, 13, 18, 22], [6, 7, 21, 16, 15], [7, 8, 17, 16, 20], [0, 1, 19, 18, 23, 12], [10, 11, 12, 22, 18]]
theorem checkedRing5870_6753 : ReverseStar.ringCheck adjRow5870 orders5870_6753 = true := by decide +kernel
noncomputable def orders5871_6754 : Rules.Star.Rows := [[0, 18, 14, 15, 16, 17, 20, 21], [9, 19, 15, 13, 18, 11, 10], [6, 16, 13, 14, 19, 7], [5, 17, 13, 15, 6], [4, 23, 20, 13, 16, 5], [0, 12, 11, 14, 13], [7, 15, 14, 9, 8], [13, 17, 23, 22, 21], [0, 13, 20, 22, 1], [1, 21, 20, 23, 2], [2, 22, 20, 17, 4, 3]]
theorem checkedRing5871_6754 : ReverseStar.ringCheck adjRow5871 orders5871_6754 = true := by decide +kernel
noncomputable def orders5872_6755 : Rules.Star.Rows := [[5, 6, 18, 19, 14, 15, 16, 17], [13, 19, 23, 20, 15], [12, 21, 16, 13, 14, 20], [1, 22, 17, 13, 15, 21], [3, 4, 5, 13, 16, 22], [6, 7, 8, 19, 13], [8, 9, 10, 23, 14, 13, 18], [11, 12, 15, 14, 23], [0, 1, 16, 15, 12], [1, 2, 3, 17, 16], [10, 11, 20, 14, 19]]
theorem checkedRing5872_6755 : ReverseStar.ringCheck adjRow5872 orders5872_6755 = true := by decide +kernel
noncomputable def orders5874_6756 : Rules.Star.Rows := [[2, 3, 17, 16, 15, 14, 19, 18], [8, 9, 19, 13, 15], [7, 8, 14, 13, 16, 20], [13, 17, 21, 20, 15], [3, 4, 5, 21, 16, 13], [1, 2, 13, 19, 22], [9, 10, 23, 22, 18, 13, 14], [6, 7, 15, 16, 21], [5, 6, 20, 16, 17], [0, 1, 18, 19, 23, 12], [10, 11, 12, 22, 19]]
theorem checkedRing5874_6756 : ReverseStar.ringCheck adjRow5874 orders5874_6756 = true := by decide +kernel
noncomputable def orders5875_6757 : Rules.Star.Rows := [[7, 8, 21, 20, 19, 15, 14, 23], [2, 17, 22, 23, 13, 15, 16], [13, 19, 18, 16, 14], [1, 2, 14, 15, 18], [2, 3, 4, 22, 14], [0, 1, 16, 15, 19], [0, 18, 15, 13, 20, 12], [10, 11, 12, 19, 13, 21], [8, 9, 10, 20, 13], [4, 5, 6, 23, 14, 17], [6, 7, 13, 14, 22]]
theorem checkedRing5875_6757 : ReverseStar.ringCheck adjRow5875 orders5875_6757 = true := by decide +kernel
noncomputable def orders5876_6758 : Rules.Star.Rows := [[2, 16, 15, 14, 20, 23, 22, 21], [7, 8, 20, 13, 15, 18, 19], [13, 16, 17, 18, 14], [2, 3, 17, 15, 13], [3, 4, 18, 15, 16], [4, 5, 19, 14, 15, 17], [5, 6, 7, 14, 18], [8, 9, 23, 13, 14], [0, 1, 2, 13, 22], [0, 21, 13, 23, 11, 12], [9, 10, 11, 22, 13, 20]]
theorem checkedRing5876_6758 : ReverseStar.ringCheck adjRow5876 orders5876_6758 = true := by decide +kernel
noncomputable def orders5877_6759 : Rules.Star.Rows := [[0, 1, 19, 18, 14, 21, 22, 23], [6, 16, 21, 13, 18, 15, 17], [3, 4, 17, 14, 18, 20], [6, 7, 8, 21, 14], [4, 5, 6, 14, 15], [13, 19, 20, 15, 14], [1, 2, 20, 18, 13], [2, 3, 15, 18, 19], [8, 9, 22, 13, 14, 16], [9, 10, 11, 23, 13, 21], [0, 13, 22, 11, 12]]
theorem checkedRing5877_6759 : ReverseStar.ringCheck adjRow5877 orders5877_6759 = true := by decide +kernel
noncomputable def orders5878_6760 : Rules.Star.Rows := [[7, 8, 9, 18, 17, 16, 15, 14], [5, 6, 7, 13, 15], [4, 5, 14, 13, 16, 19], [2, 19, 15, 13, 17, 20], [13, 18, 21, 20, 16], [9, 10, 23, 22, 21, 17, 13], [2, 3, 4, 15, 16], [1, 2, 16, 17, 21], [1, 20, 17, 18, 22], [0, 1, 21, 18, 23, 12], [10, 11, 12, 22, 18]]
theorem checkedRing5878_6760 : ReverseStar.ringCheck adjRow5878 orders5878_6760 = true := by decide +kernel
noncomputable def orders5880_6761 : Rules.Star.Rows := [[7, 8, 9, 18, 17, 16, 15, 14], [6, 7, 13, 15, 19], [13, 16, 20, 19, 14], [2, 3, 20, 15, 13, 17], [2, 16, 13, 18, 21], [9, 10, 23, 22, 21, 17, 13], [5, 6, 14, 15, 20], [3, 4, 5, 19, 15, 16], [1, 2, 17, 18, 22], [0, 1, 21, 18, 23, 12], [10, 11, 12, 22, 18]]
theorem checkedRing5880_6761 : ReverseStar.ringCheck adjRow5880 orders5880_6761 = true := by decide +kernel
noncomputable def orders5881_6762 : Rules.Star.Rows := [[6, 7, 14, 15, 16, 17, 18, 19], [7, 8, 9, 15, 13], [9, 10, 23, 20, 16, 13, 14], [1, 17, 13, 15, 20], [1, 2, 21, 18, 13, 16], [13, 17, 21, 22, 19], [4, 5, 6, 13, 18, 22], [0, 1, 16, 15, 23, 12], [2, 3, 22, 18, 17], [3, 4, 19, 18, 21], [10, 11, 12, 20, 15]]
theorem checkedRing5881_6762 : ReverseStar.ringCheck adjRow5881 orders5881_6762 = true := by decide +kernel
noncomputable def orders5882_6763 : Rules.Star.Rows := [[6, 7, 19, 18, 17, 16, 15, 14], [5, 6, 13, 15, 20], [13, 16, 21, 20, 14], [1, 2, 21, 15, 13, 17], [1, 16, 13, 18, 22], [9, 10, 23, 22, 17, 13, 19], [7, 8, 9, 18, 13], [4, 5, 14, 15, 21], [2, 3, 4, 20, 15, 16], [0, 1, 17, 18, 23, 12], [10, 11, 12, 22, 18]]
theorem checkedRing5882_6763 : ReverseStar.ringCheck adjRow5882 orders5882_6763 = true := by decide +kernel
noncomputable def orders5883_6764 : Rules.Star.Rows := [[7, 8, 20, 18, 19, 15, 14, 21], [2, 3, 23, 21, 13, 15, 17], [13, 19, 16, 17, 14], [0, 1, 17, 15, 19], [1, 2, 14, 15, 16], [10, 11, 12, 19, 13, 20], [0, 16, 15, 13, 18, 12], [8, 9, 10, 18, 13], [7, 13, 14, 23, 22], [5, 6, 7, 21, 23], [3, 4, 5, 22, 21, 14]]
theorem checkedRing5883_6764 : ReverseStar.ringCheck adjRow5883 orders5883_6764 = true := by decide +kernel
noncomputable def orders5885_6765 : Rules.Star.Rows := [[7, 8, 9, 18, 14, 15, 16, 17], [1, 15, 13, 18, 21], [1, 19, 16, 13, 14], [13, 15, 19, 20, 17], [5, 6, 7, 13, 16, 20, 22], [9, 10, 23, 21, 14, 13], [1, 2, 20, 16, 15], [2, 3, 22, 17, 16, 19], [0, 1, 14, 18, 23, 12], [3, 4, 5, 17, 20], [10, 11, 12, 21, 18]]
theorem checkedRing5885_6765 : ReverseStar.ringCheck adjRow5885 orders5885_6765 = true := by decide +kernel
noncomputable def orders5886_6766 : Rules.Star.Rows := [[5, 6, 7, 18, 15, 14, 19], [11, 22, 21, 20, 19, 13, 15, 16], [13, 18, 17, 16, 14], [10, 11, 14, 15, 17], [9, 10, 16, 15, 18], [7, 8, 9, 17, 15, 13], [3, 4, 5, 13, 14, 20], [2, 3, 19, 14, 21], [2, 20, 14, 22, 23], [0, 23, 21, 14, 11, 12], [0, 1, 2, 21, 22]]
theorem checkedRing5886_6766 : ReverseStar.ringCheck adjRow5886 orders5886_6766 = true := by decide +kernel
end DFlat.Cartwheel.Cover
