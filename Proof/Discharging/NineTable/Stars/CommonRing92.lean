import ReverseStar
import AdjProbeRows92
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders5895_6767 : Rules.Star.Rows := [[3, 16, 15, 17, 21, 22, 23, 24], [10, 17, 14, 16, 18, 19, 20], [3, 4, 5, 18, 15, 14], [10, 11, 12, 21, 14, 15], [5, 6, 19, 15, 16], [6, 7, 8, 20, 15, 18], [8, 9, 10, 15, 19], [12, 13, 22, 14, 17], [0, 23, 14, 21, 13], [0, 1, 24, 14, 22], [1, 2, 3, 14, 23]]
theorem checkedRing5895_6767 : ReverseStar.ringCheck adjRow5895 orders5895_6767 = true := by decide +kernel
noncomputable def orders5924_6768 : Rules.Star.Rows := [[13, 16, 15, 17, 19, 20, 21, 22], [4, 5, 6, 17, 14, 16, 18], [0, 23, 18, 15, 14, 13], [6, 7, 8, 19, 14, 15], [4, 15, 16, 23, 24], [8, 9, 20, 14, 17], [9, 10, 21, 14, 19], [10, 11, 22, 14, 20], [11, 12, 13, 14, 21], [0, 1, 2, 24, 18, 16], [2, 3, 4, 18, 23]]
theorem checkedRing5924_6768 : ReverseStar.ringCheck adjRow5924 orders5924_6768 = true := by decide +kernel
noncomputable def orders5929_6769 : Rules.Star.Rows := [[7, 17, 15, 16, 21, 22, 24], [3, 20, 19, 16, 14, 17, 18, 4], [0, 21, 14, 15, 19], [6, 18, 15, 14, 7], [4, 15, 17, 6, 5], [0, 16, 15, 20, 1], [1, 19, 15, 3, 2], [0, 13, 12, 22, 14, 16], [11, 23, 24, 14, 21, 12], [9, 24, 22, 11, 10], [7, 14, 22, 23, 9, 8]]
theorem checkedRing5929_6769 : ReverseStar.ringCheck adjRow5929 orders5929_6769 = true := by decide +kernel
noncomputable def orders5934_6770 : Rules.Star.Rows := [[6, 7, 8, 17, 16, 15, 20], [3, 4, 20, 14, 16, 21, 22, 23], [13, 21, 15, 14, 17, 18], [8, 19, 24, 18, 16, 14], [12, 13, 16, 17, 24], [8, 9, 10, 24, 17], [4, 5, 6, 14, 15], [0, 22, 15, 16, 13], [0, 1, 23, 15, 21], [1, 2, 3, 15, 22], [10, 11, 12, 18, 17, 19]]
theorem checkedRing5934_6770 : ReverseStar.ringCheck adjRow5934 orders5934_6770 = true := by decide +kernel
noncomputable def orders5939_6771 : Rules.Star.Rows := [[0, 13, 12, 16, 15, 19, 21], [7, 20, 19, 14, 16, 17, 18, 8], [11, 17, 15, 14, 12], [10, 18, 15, 16, 11], [8, 15, 17, 10, 9], [5, 24, 21, 14, 15, 20], [5, 19, 15, 7, 6], [0, 14, 19, 24, 22, 23], [2, 23, 21, 24, 3], [0, 21, 22, 2, 1], [3, 22, 21, 19, 5, 4]]
theorem checkedRing5939_6771 : ReverseStar.ringCheck adjRow5939 orders5939_6771 = true := by decide +kernel
noncomputable def orders5888_6772 : Rules.Star.Rows := [[8, 9, 19, 18, 17, 16, 15, 14], [6, 7, 8, 13, 15], [6, 14, 13, 16, 20], [13, 17, 21, 20, 15], [1, 2, 3, 21, 16, 13, 18], [1, 17, 13, 19, 22], [9, 10, 23, 22, 18, 13], [5, 6, 15, 16, 21], [3, 4, 5, 20, 16, 17], [0, 1, 18, 19, 23, 12], [10, 11, 12, 22, 19]]
theorem checkedRing5888_6772 : ReverseStar.ringCheck adjRow5888 orders5888_6772 = true := by decide +kernel
noncomputable def orders5889_6773 : Rules.Star.Rows := [[10, 15, 14, 16, 17, 20, 21, 19], [6, 22, 16, 13, 15, 8, 7], [8, 14, 13, 10, 9], [13, 14, 22, 18, 17], [3, 20, 13, 16, 18], [3, 17, 16, 22, 4], [10, 13, 21, 23, 11], [1, 21, 13, 17, 3, 2], [0, 23, 19, 13, 20, 1], [4, 18, 16, 14, 6, 5], [0, 12, 11, 19, 21]]
theorem checkedRing5889_6773 : ReverseStar.ringCheck adjRow5889 orders5889_6773 = true := by decide +kernel
noncomputable def orders5890_6774 : Rules.Star.Rows := [[0, 1, 2, 20, 14, 15, 22], [7, 17, 16, 15, 13, 20, 21, 23], [11, 22, 13, 14, 16, 19], [14, 17, 18, 19, 15], [7, 8, 18, 16, 14], [8, 9, 19, 16, 17], [9, 10, 11, 15, 16, 18], [2, 3, 4, 21, 14, 13], [4, 5, 23, 14, 20], [0, 13, 15, 11, 12], [5, 6, 7, 14, 21]]
theorem checkedRing5890_6774 : ReverseStar.ringCheck adjRow5890 orders5890_6774 = true := by decide +kernel
noncomputable def orders5892_6775 : Rules.Star.Rows := [[2, 15, 14, 17, 18, 19, 20, 23], [5, 6, 7, 17, 13, 15, 16], [2, 3, 16, 14, 13], [3, 4, 5, 14, 15], [7, 8, 9, 18, 13, 14], [9, 10, 19, 13, 17], [10, 11, 21, 20, 13, 18], [13, 19, 21, 22, 23], [11, 12, 22, 20, 19], [0, 23, 20, 21, 12], [0, 1, 2, 13, 20, 22]]
theorem checkedRing5892_6775 : ReverseStar.ringCheck adjRow5892 orders5892_6775 = true := by decide +kernel
noncomputable def orders5893_6776 : Rules.Star.Rows := [[2, 3, 18, 17, 16, 15, 20, 19], [8, 9, 20, 14, 16], [7, 8, 15, 14, 17], [6, 7, 16, 14, 18, 21], [3, 4, 21, 17, 14], [1, 2, 14, 20, 22, 24, 23], [9, 10, 22, 19, 14, 15], [4, 5, 6, 17, 18], [10, 11, 12, 24, 19, 20], [0, 1, 19, 24, 13], [12, 13, 23, 19, 22]]
theorem checkedRing5893_6776 : ReverseStar.ringCheck adjRow5893 orders5893_6776 = true := by decide +kernel
noncomputable def orders5896_6777 : Rules.Star.Rows := [[2, 3, 15, 16, 17, 18, 19, 20], [3, 4, 5, 16, 14], [5, 6, 17, 14, 15], [6, 21, 18, 14, 16], [10, 11, 19, 14, 17, 21, 23], [11, 24, 22, 20, 14, 18], [1, 2, 14, 19, 22], [6, 7, 8, 23, 18, 17], [0, 1, 20, 19, 24, 13], [8, 9, 10, 18, 21], [11, 12, 13, 22, 19]]
theorem checkedRing5896_6777 : ReverseStar.ringCheck adjRow5896 orders5896_6777 = true := by decide +kernel
noncomputable def orders5897_6778 : Rules.Star.Rows := [[2, 21, 16, 18, 17, 15, 23, 24], [11, 12, 23, 14, 17, 19], [5, 6, 20, 18, 14, 21, 22], [9, 19, 15, 14, 18], [8, 9, 17, 14, 16, 20], [9, 10, 11, 15, 17], [6, 7, 8, 18, 16], [2, 3, 22, 16, 14], [3, 4, 5, 16, 21], [0, 24, 14, 15, 12, 13], [0, 1, 2, 14, 23]]
theorem checkedRing5897_6778 : ReverseStar.ringCheck adjRow5897 orders5897_6778 = true := by decide +kernel
noncomputable def orders5898_6779 : Rules.Star.Rows := [[0, 1, 17, 16, 15, 20, 21], [7, 24, 23, 22, 20, 14, 16, 19], [5, 19, 15, 14, 17, 18], [1, 2, 3, 18, 16, 14], [3, 4, 5, 16, 17], [5, 6, 7, 15, 16], [12, 21, 14, 15, 22], [0, 14, 20, 12, 13], [11, 12, 20, 15, 23], [9, 10, 11, 22, 15, 24], [7, 8, 9, 23, 15]]
theorem checkedRing5898_6779 : ReverseStar.ringCheck adjRow5898 orders5898_6779 = true := by decide +kernel
noncomputable def orders5899_6780 : Rules.Star.Rows := [[2, 3, 18, 17, 16, 15, 20, 19], [8, 9, 20, 14, 16], [7, 8, 15, 14, 17], [7, 16, 14, 18, 21], [3, 4, 5, 21, 17, 14], [1, 2, 14, 20, 22, 24, 23], [9, 10, 22, 19, 14, 15], [5, 6, 7, 17, 18], [10, 11, 24, 19, 20], [0, 1, 19, 24, 13], [11, 12, 13, 23, 19, 22]]
theorem checkedRing5899_6780 : ReverseStar.ringCheck adjRow5899 orders5899_6780 = true := by decide +kernel
noncomputable def orders5900_6781 : Rules.Star.Rows := [[4, 5, 6, 17, 16, 15, 19, 18], [10, 11, 19, 14, 16], [9, 10, 15, 14, 17, 20], [6, 21, 20, 16, 14], [2, 3, 4, 14, 19, 22], [11, 24, 23, 22, 18, 14, 15], [8, 9, 16, 17, 21], [6, 7, 8, 20, 17], [1, 2, 18, 19, 23], [0, 1, 22, 19, 24, 13], [11, 12, 13, 23, 19]]
theorem checkedRing5900_6781 : ReverseStar.ringCheck adjRow5900 orders5900_6781 = true := by decide +kernel
noncomputable def orders5901_6782 : Rules.Star.Rows := [[2, 3, 4, 17, 16, 15, 19, 18], [8, 22, 19, 14, 16], [7, 8, 15, 14, 17, 20], [4, 5, 20, 16, 14], [1, 2, 14, 19, 21, 24, 23], [10, 21, 18, 14, 15, 22], [5, 6, 7, 16, 17], [10, 11, 12, 24, 18, 19], [8, 9, 10, 19, 15], [0, 1, 18, 24, 13], [12, 13, 23, 18, 21]]
theorem checkedRing5901_6782 : ReverseStar.ringCheck adjRow5901 orders5901_6782 = true := by decide +kernel
noncomputable def orders5902_6783 : Rules.Star.Rows := [[1, 16, 15, 19, 9, 22, 20, 21], [4, 5, 18, 19, 14, 16, 17], [1, 2, 17, 15, 14], [2, 3, 4, 15, 16], [5, 6, 7, 19, 15], [7, 8, 9, 14, 15, 18], [14, 22, 23, 24, 21], [0, 1, 14, 20, 24], [9, 10, 11, 23, 20, 14], [11, 12, 13, 24, 20, 22], [0, 21, 20, 23, 13]]
theorem checkedRing5902_6783 : ReverseStar.ringCheck adjRow5902 orders5902_6783 = true := by decide +kernel
noncomputable def orders5903_6784 : Rules.Star.Rows := [[1, 19, 18, 20, 9, 24, 15, 23], [5, 16, 23, 14, 24, 17, 6], [3, 23, 15, 5, 4], [6, 15, 24, 8, 7], [14, 19, 22, 21, 20], [0, 22, 18, 14, 1], [9, 14, 18, 21, 11, 10], [11, 20, 18, 22, 13, 12], [0, 13, 21, 18, 19], [1, 14, 15, 16, 3, 2], [8, 17, 15, 14, 9]]
theorem checkedRing5903_6784 : ReverseStar.ringCheck adjRow5903 orders5903_6784 = true := by decide +kernel
noncomputable def orders5904_6785 : Rules.Star.Rows := [[6, 7, 8, 16, 15, 19, 18, 17], [10, 21, 19, 14, 16], [8, 9, 10, 15, 14], [5, 6, 14, 18, 20, 22], [1, 20, 17, 14, 19], [1, 18, 14, 15, 21, 24, 23], [1, 2, 3, 22, 17, 18], [10, 11, 12, 24, 19, 15], [3, 4, 5, 17, 20], [0, 1, 19, 24, 13], [12, 13, 23, 19, 21]]
theorem checkedRing5904_6785 : ReverseStar.ringCheck adjRow5904 orders5904_6785 = true := by decide +kernel
noncomputable def orders5905_6786 : Rules.Star.Rows := [[6, 7, 8, 15, 19, 18, 17, 16], [8, 9, 10, 19, 14], [6, 14, 17, 21, 20], [2, 3, 21, 16, 14, 18], [1, 2, 17, 14, 19, 22], [10, 24, 23, 22, 18, 14, 15], [4, 5, 6, 16, 21], [3, 4, 20, 16, 17], [0, 1, 18, 19, 23, 13], [12, 13, 22, 19, 24], [10, 11, 12, 23, 19]]
theorem checkedRing5905_6786 : ReverseStar.ringCheck adjRow5905 orders5905_6786 = true := by decide +kernel
noncomputable def orders5906_6787 : Rules.Star.Rows := [[3, 17, 16, 15, 10, 20, 19, 18], [9, 10, 14, 16, 21], [14, 17, 22, 21, 15], [3, 4, 5, 24, 22, 16, 14], [1, 2, 3, 14, 19, 23], [12, 13, 23, 18, 14, 20], [10, 11, 12, 19, 14], [8, 9, 15, 16, 22], [7, 8, 21, 16, 17, 24], [0, 1, 18, 19, 13], [5, 6, 7, 22, 17]]
theorem checkedRing5906_6787 : ReverseStar.ringCheck adjRow5906 orders5906_6787 = true := by decide +kernel
noncomputable def orders5907_6788 : Rules.Star.Rows := [[7, 19, 18, 17, 16, 15, 20, 21], [2, 22, 20, 14, 16, 23, 24], [12, 13, 23, 15, 14, 17], [10, 11, 12, 16, 14, 18], [9, 10, 17, 14, 19], [7, 8, 9, 18, 14], [4, 5, 21, 14, 15, 22], [5, 6, 7, 14, 20], [2, 3, 4, 20, 15], [0, 24, 15, 16, 13], [0, 1, 2, 15, 23]]
theorem checkedRing5907_6788 : ReverseStar.ringCheck adjRow5907 orders5907_6788 = true := by decide +kernel
noncomputable def orders5909_6789 : Rules.Star.Rows := [[5, 6, 7, 18, 17, 16, 15, 19], [1, 22, 19, 14, 16], [1, 15, 14, 17, 20, 24, 23], [10, 20, 16, 14, 18, 21], [7, 8, 21, 17, 14], [3, 4, 5, 14, 15, 22], [10, 11, 12, 24, 16, 17], [8, 9, 10, 17, 18], [1, 2, 3, 19, 15], [0, 1, 16, 24, 13], [12, 13, 23, 16, 20]]
theorem checkedRing5909_6789 : ReverseStar.ringCheck adjRow5909 orders5909_6789 = true := by decide +kernel
noncomputable def orders5910_6790 : Rules.Star.Rows := [[2, 3, 23, 22, 20, 15, 16, 17], [9, 10, 19, 18, 16, 14, 20], [0, 17, 14, 15, 18], [0, 1, 2, 14, 16], [0, 16, 15, 19, 12, 13], [10, 11, 12, 18, 15], [9, 15, 14, 22, 21], [7, 8, 9, 20, 22], [7, 21, 20, 14, 23, 24], [3, 4, 5, 24, 22, 14], [5, 6, 7, 22, 23]]
theorem checkedRing5910_6790 : ReverseStar.ringCheck adjRow5910 orders5910_6790 = true := by decide +kernel
noncomputable def orders5911_6791 : Rules.Star.Rows := [[4, 18, 17, 16, 15, 10, 20, 19], [10, 14, 16, 12, 11], [12, 15, 14, 17, 21, 13], [14, 18, 22, 21, 16], [2, 22, 17, 14, 4, 3], [4, 14, 20, 23, 24, 6, 5], [9, 23, 19, 14, 10], [0, 13, 16, 17, 22, 1], [1, 21, 17, 18, 2], [8, 24, 19, 20, 9], [6, 19, 23, 8, 7]]
theorem checkedRing5911_6791 : ReverseStar.ringCheck adjRow5911 orders5911_6791 = true := by decide +kernel
noncomputable def orders5912_6792 : Rules.Star.Rows := [[10, 17, 16, 15, 19, 20, 21], [1, 19, 14, 16, 18, 22, 3, 2], [8, 18, 15, 14, 17], [8, 16, 14, 10, 9], [8, 23, 22, 15, 16], [0, 20, 14, 15, 1], [0, 13, 12, 21, 14, 19], [10, 14, 20, 12, 11], [3, 15, 18, 23, 24, 4], [6, 24, 22, 18, 8, 7], [4, 22, 23, 6, 5]]
theorem checkedRing5912_6792 : ReverseStar.ringCheck adjRow5912 orders5912_6792 = true := by decide +kernel
noncomputable def orders5913_6793 : Rules.Star.Rows := [[5, 6, 7, 17, 19, 16, 15, 21], [2, 22, 21, 14, 16, 18, 23], [11, 24, 18, 15, 14, 19], [7, 8, 9, 20, 19, 14], [0, 23, 15, 16, 24, 13], [11, 16, 14, 17, 20], [9, 10, 11, 19, 17], [4, 5, 14, 15, 22], [2, 3, 4, 21, 15], [0, 1, 2, 15, 18], [11, 12, 13, 18, 16]]
theorem checkedRing5913_6793 : ReverseStar.ringCheck adjRow5913 orders5913_6793 = true := by decide +kernel
noncomputable def orders5914_6794 : Rules.Star.Rows := [[6, 7, 8, 16, 15, 19, 18, 17], [10, 21, 19, 14, 16], [8, 9, 10, 15, 14], [5, 6, 14, 18, 20], [1, 22, 20, 17, 14, 19], [1, 18, 14, 15, 21, 24, 23], [3, 4, 5, 17, 18, 22], [10, 11, 12, 24, 19, 15], [1, 2, 3, 20, 18], [0, 1, 19, 24, 13], [12, 13, 23, 19, 21]]
theorem checkedRing5914_6794 : ReverseStar.ringCheck adjRow5914 orders5914_6794 = true := by decide +kernel
noncomputable def orders5915_6795 : Rules.Star.Rows := [[4, 5, 16, 15, 20, 19, 18, 17], [7, 8, 20, 14, 16], [5, 6, 7, 15, 14], [3, 4, 14, 18, 21], [1, 21, 17, 14, 19, 22], [10, 24, 23, 22, 18, 14, 20], [8, 9, 10, 19, 14, 15], [1, 2, 3, 17, 18], [0, 1, 18, 19, 23, 13], [12, 13, 22, 19, 24], [10, 11, 12, 23, 19]]
theorem checkedRing5915_6795 : ReverseStar.ringCheck adjRow5915 orders5915_6795 = true := by decide +kernel
noncomputable def orders5916_6796 : Rules.Star.Rows := [[7, 17, 16, 15, 20, 12, 22, 18], [2, 21, 20, 14, 16, 23, 3], [14, 17, 24, 23, 15], [6, 24, 16, 14, 7], [7, 14, 22, 19, 8], [8, 18, 22, 10, 9], [0, 13, 12, 14, 15, 21], [0, 20, 15, 2, 1], [10, 19, 18, 14, 12, 11], [3, 15, 16, 24, 5, 4], [5, 23, 16, 17, 6]]
theorem checkedRing5916_6796 : ReverseStar.ringCheck adjRow5916 orders5916_6796 = true := by decide +kernel
noncomputable def orders5917_6797 : Rules.Star.Rows := [[2, 18, 16, 15, 20, 21, 24, 22], [8, 9, 10, 20, 14, 16, 17], [4, 19, 17, 15, 14, 18], [6, 7, 8, 15, 16, 19], [2, 3, 4, 16, 14], [4, 5, 6, 17, 16], [10, 23, 21, 14, 15], [12, 24, 14, 20, 23], [0, 1, 2, 14, 24], [10, 11, 12, 21, 20], [0, 22, 14, 21, 12, 13]]
theorem checkedRing5917_6797 : ReverseStar.ringCheck adjRow5917 orders5917_6797 = true := by decide +kernel
noncomputable def orders5918_6798 : Rules.Star.Rows := [[7, 15, 16, 17, 18, 19, 20], [5, 16, 14, 7, 6], [4, 17, 14, 15, 5], [2, 18, 14, 16, 4, 3], [2, 21, 19, 14, 17], [11, 22, 20, 14, 18, 21, 23, 24], [7, 14, 19, 22, 9, 8], [1, 23, 19, 18, 2], [9, 20, 19, 11, 10], [0, 13, 24, 19, 21, 1], [11, 19, 23, 13, 12]]
theorem checkedRing5918_6798 : ReverseStar.ringCheck adjRow5918 orders5918_6798 = true := by decide +kernel
noncomputable def orders5919_6799 : Rules.Star.Rows := [[0, 13, 20, 19, 18, 16, 15, 22], [5, 24, 22, 14, 16, 17, 6], [8, 17, 15, 14, 18], [6, 15, 16, 8, 7], [8, 16, 14, 19, 9], [9, 18, 14, 20, 21], [11, 21, 19, 14, 13, 12], [9, 19, 20, 11, 10], [0, 14, 15, 24, 23, 1], [1, 22, 24, 3, 2], [3, 23, 22, 15, 5, 4]]
theorem checkedRing5919_6799 : ReverseStar.ringCheck adjRow5919 orders5919_6799 = true := by decide +kernel
noncomputable def orders5920_6800 : Rules.Star.Rows := [[9, 10, 18, 16, 15, 17, 19], [5, 17, 14, 16, 20, 21, 22, 23], [12, 13, 20, 15, 14, 18], [5, 6, 7, 19, 14, 15], [10, 11, 12, 16, 14], [7, 8, 9, 14, 17], [0, 21, 15, 16, 13], [0, 24, 22, 15, 20], [2, 3, 23, 15, 21, 24], [3, 4, 5, 15, 22], [0, 1, 2, 22, 21]]
theorem checkedRing5920_6800 : ReverseStar.ringCheck adjRow5920 orders5920_6800 = true := by decide +kernel
noncomputable def orders5921_6801 : Rules.Star.Rows := [[6, 7, 15, 16, 21, 22, 23], [7, 8, 9, 20, 18, 17, 16, 14], [2, 21, 14, 15, 17, 24], [0, 24, 16, 15, 18, 13], [13, 17, 15, 20, 19], [11, 12, 13, 18, 20], [9, 10, 11, 19, 18, 15], [2, 3, 22, 14, 16], [3, 4, 23, 14, 21], [4, 5, 6, 14, 22], [0, 1, 2, 16, 17]]
theorem checkedRing5921_6801 : ReverseStar.ringCheck adjRow5921 orders5921_6801 = true := by decide +kernel
noncomputable def orders5922_6802 : Rules.Star.Rows := [[5, 6, 16, 15, 20, 21, 22, 23], [11, 12, 20, 14, 16, 17, 18], [6, 19, 17, 15, 14], [8, 9, 18, 15, 16, 19], [9, 10, 11, 15, 17], [6, 7, 8, 17, 16], [0, 21, 14, 15, 12, 13], [0, 24, 22, 14, 20], [2, 3, 23, 14, 21, 24], [3, 4, 5, 14, 22], [0, 1, 2, 22, 21]]
theorem checkedRing5922_6802 : ReverseStar.ringCheck adjRow5922 orders5922_6802 = true := by decide +kernel
noncomputable def orders5923_6803 : Rules.Star.Rows := [[5, 20, 19, 18, 17, 16, 15, 21], [1, 2, 22, 21, 14, 16, 23], [12, 24, 23, 15, 14, 17], [10, 11, 12, 16, 14, 18], [9, 10, 17, 14, 19], [7, 8, 9, 18, 14, 20], [5, 6, 7, 19, 14], [4, 5, 14, 15, 22], [2, 3, 4, 21, 15], [0, 1, 15, 16, 24], [0, 23, 16, 12, 13]]
theorem checkedRing5923_6803 : ReverseStar.ringCheck adjRow5923 orders5923_6803 = true := by decide +kernel
noncomputable def orders5926_6804 : Rules.Star.Rows := [[3, 18, 17, 16, 15, 9, 20, 19], [9, 14, 16, 11, 10], [11, 15, 14, 17, 21, 12], [14, 18, 22, 21, 16], [1, 22, 17, 14, 3, 2], [3, 14, 20, 23, 24, 5, 4], [8, 23, 19, 14, 9], [12, 16, 17, 22, 13], [0, 13, 21, 17, 18, 1], [7, 24, 19, 20, 8], [5, 19, 23, 7, 6]]
theorem checkedRing5926_6804 : ReverseStar.ringCheck adjRow5926 orders5926_6804 = true := by decide +kernel
noncomputable def orders5928_6805 : Rules.Star.Rows := [[7, 17, 16, 15, 20, 12, 18, 22], [2, 21, 20, 14, 16, 23, 3], [14, 17, 24, 23, 15], [6, 24, 16, 14, 7], [11, 19, 22, 14, 12], [9, 22, 18, 11, 10], [0, 13, 12, 14, 15, 21], [0, 20, 15, 2, 1], [7, 14, 18, 19, 9, 8], [3, 15, 16, 24, 5, 4], [5, 23, 16, 17, 6]]
theorem checkedRing5928_6805 : ReverseStar.ringCheck adjRow5928 orders5928_6805 = true := by decide +kernel
noncomputable def orders5930_6806 : Rules.Star.Rows := [[3, 4, 5, 19, 18, 17, 16, 15], [1, 2, 3, 14, 16], [1, 15, 14, 17, 20, 24, 23], [9, 20, 16, 14, 18], [8, 9, 17, 14, 19, 21], [5, 22, 21, 18, 14], [9, 10, 11, 24, 16, 17], [7, 8, 18, 19, 22], [5, 6, 7, 21, 19], [0, 1, 16, 24, 13], [11, 12, 13, 23, 16, 20]]
theorem checkedRing5930_6806 : ReverseStar.ringCheck adjRow5930 orders5930_6806 = true := by decide +kernel
noncomputable def orders5931_6807 : Rules.Star.Rows := [[11, 12, 16, 15, 19, 21, 22], [5, 20, 19, 14, 16, 17, 18, 23], [0, 17, 15, 14, 12, 13], [0, 1, 24, 18, 15, 16], [3, 23, 15, 17, 24], [7, 8, 21, 14, 15, 20], [5, 6, 7, 19, 15], [8, 9, 22, 14, 19], [9, 10, 11, 14, 21], [3, 4, 5, 15, 18], [1, 2, 3, 18, 17]]
theorem checkedRing5931_6807 : ReverseStar.ringCheck adjRow5931 orders5931_6807 = true := by decide +kernel
noncomputable def orders5932_6808 : Rules.Star.Rows := [[2, 3, 20, 19, 16, 15, 22], [11, 12, 23, 22, 14, 16, 17, 18], [7, 17, 15, 14, 19], [7, 21, 18, 15, 16], [9, 10, 11, 15, 17, 21], [5, 6, 7, 16, 14, 20], [3, 4, 5, 19, 14], [7, 8, 9, 18, 17], [2, 14, 15, 23, 24], [0, 24, 22, 15, 12, 13], [0, 1, 2, 22, 23]]
theorem checkedRing5932_6808 : ReverseStar.ringCheck adjRow5932 orders5932_6808 = true := by decide +kernel
noncomputable def orders5935_6809 : Rules.Star.Rows := [[3, 18, 17, 16, 15, 12, 20, 19], [10, 11, 12, 14, 16], [9, 10, 15, 14, 17, 21], [14, 18, 22, 21, 16], [3, 4, 5, 24, 22, 17, 14], [1, 2, 3, 14, 20, 23], [12, 13, 23, 19, 14], [8, 9, 16, 17, 22], [7, 8, 21, 17, 18, 24], [0, 1, 19, 20, 13], [5, 6, 7, 22, 18]]
theorem checkedRing5935_6809 : ReverseStar.ringCheck adjRow5935 orders5935_6809 = true := by decide +kernel
noncomputable def orders5938_6810 : Rules.Star.Rows := [[0, 13, 16, 15, 17, 21, 22, 23], [8, 18, 17, 14, 16, 19, 20], [11, 19, 15, 14, 13, 12], [6, 24, 21, 14, 15, 18], [6, 17, 15, 8, 7], [10, 20, 15, 16, 11], [8, 15, 19, 10, 9], [3, 22, 14, 17, 24, 4], [2, 23, 14, 21, 3], [0, 14, 22, 2, 1], [4, 21, 17, 6, 5]]
theorem checkedRing5938_6810 : ReverseStar.ringCheck adjRow5938 orders5938_6810 = true := by decide +kernel
noncomputable def orders5941_6811 : Rules.Star.Rows := [[5, 15, 16, 17, 18, 19, 20, 21], [3, 16, 14, 5, 4], [2, 17, 14, 15, 3], [1, 22, 18, 14, 16, 2], [10, 19, 14, 17, 22, 24, 11], [8, 20, 14, 18, 10, 9], [8, 23, 21, 14, 19], [5, 14, 20, 23, 6], [0, 13, 24, 18, 17, 1], [6, 21, 20, 8, 7], [11, 18, 22, 13, 12]]
theorem checkedRing5941_6811 : ReverseStar.ringCheck adjRow5941 orders5941_6811 = true := by decide +kernel
noncomputable def orders5942_6812 : Rules.Star.Rows := [[4, 15, 16, 17, 18, 10, 19, 20], [2, 16, 14, 4, 3], [1, 21, 17, 14, 15, 2], [14, 16, 21, 22, 18], [10, 14, 17, 22, 12, 11], [9, 23, 20, 14, 10], [4, 14, 19, 23, 24, 6, 5], [0, 13, 22, 17, 16, 1], [12, 18, 17, 21, 13], [8, 24, 20, 19, 9], [6, 20, 23, 8, 7]]
theorem checkedRing5942_6812 : ReverseStar.ringCheck adjRow5942 orders5942_6812 = true := by decide +kernel
noncomputable def orders5944_6813 : Rules.Star.Rows := [[7, 8, 19, 20, 15, 16, 17, 18], [1, 16, 14, 20, 23], [1, 21, 17, 14, 15], [3, 22, 18, 14, 16, 21], [5, 6, 7, 14, 17, 22], [8, 9, 10, 20, 14], [10, 11, 24, 23, 15, 14, 19], [1, 2, 3, 17, 16], [3, 4, 5, 18, 17], [0, 1, 15, 20, 24, 13], [11, 12, 13, 23, 20]]
theorem checkedRing5944_6813 : ReverseStar.ringCheck adjRow5944 orders5944_6813 = true := by decide +kernel
noncomputable def orders5945_6814 : Rules.Star.Rows := [[2, 3, 18, 17, 16, 15, 20, 19], [10, 20, 14, 16, 21], [8, 21, 15, 14, 17], [7, 8, 16, 14, 18, 22], [3, 4, 5, 22, 17, 14], [1, 2, 14, 20, 23], [10, 11, 24, 23, 19, 14, 15], [8, 9, 10, 15, 16], [5, 6, 7, 17, 18], [0, 1, 19, 20, 24, 13], [11, 12, 13, 23, 20]]
theorem checkedRing5945_6814 : ReverseStar.ringCheck adjRow5945 orders5945_6814 = true := by decide +kernel
noncomputable def orders5946_6815 : Rules.Star.Rows := [[2, 15, 16, 17, 18, 19, 20, 21], [2, 3, 4, 16, 14], [4, 5, 17, 14, 15], [5, 6, 22, 18, 14, 16], [8, 19, 14, 17, 22], [8, 9, 10, 20, 14, 18], [10, 11, 24, 23, 21, 14, 19], [1, 2, 14, 20, 23], [6, 7, 8, 18, 17], [0, 1, 21, 20, 24, 13], [11, 12, 13, 23, 20]]
theorem checkedRing5946_6815 : ReverseStar.ringCheck adjRow5946 orders5946_6815 = true := by decide +kernel
noncomputable def orders5947_6816 : Rules.Star.Rows := [[1, 2, 15, 16, 17, 18, 19, 20], [2, 3, 4, 16, 14], [4, 5, 17, 14, 15], [5, 21, 18, 14, 16], [9, 10, 19, 14, 17, 21, 23], [10, 24, 22, 20, 14, 18], [0, 1, 14, 19, 22, 13], [5, 6, 7, 23, 18, 17], [12, 13, 20, 19, 24], [7, 8, 9, 18, 21], [10, 11, 12, 22, 19]]
theorem checkedRing5947_6816 : ReverseStar.ringCheck adjRow5947 orders5947_6816 = true := by decide +kernel
noncomputable def orders5948_6817 : Rules.Star.Rows := [[3, 16, 19, 15, 9, 21, 18, 22], [9, 14, 19, 11, 10], [1, 17, 19, 14, 3, 2], [0, 20, 19, 16, 1], [14, 21, 24, 23, 22], [11, 15, 14, 16, 17, 20, 12], [0, 13, 12, 19, 17], [8, 24, 18, 14, 9], [3, 14, 18, 23, 5, 4], [5, 22, 18, 24, 7, 6], [7, 23, 18, 21, 8]]
theorem checkedRing5948_6817 : ReverseStar.ringCheck adjRow5948 orders5948_6817 = true := by decide +kernel
noncomputable def orders5951_6818 : Rules.Star.Rows := [[6, 18, 17, 16, 21, 12, 20, 19], [1, 24, 21, 15, 17], [1, 16, 15, 18, 22, 2], [4, 22, 17, 15, 6, 5], [6, 15, 20, 23, 25, 8, 7], [11, 23, 19, 15, 12], [12, 15, 16, 24, 14, 13], [2, 17, 18, 4, 3], [10, 25, 19, 20, 11], [0, 14, 21, 16, 1], [8, 19, 23, 10, 9]]
theorem checkedRing5951_6818 : ReverseStar.ringCheck adjRow5951 orders5951_6818 = true := by decide +kernel
end DFlat.Cartwheel.Cover
