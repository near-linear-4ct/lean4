import ReverseStar
import AdjProbeRows79
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders5057_5862 : Rules.Star.Rows := [[19, 20, 22, 23, 24, 21, 25], [18, 25, 28, 30, 29, 31, 20], [3, 33, 32, 22, 18, 19, 31], [13, 27, 26, 25, 18, 24, 14], [0, 17, 16, 23, 18, 20, 32], [15, 24, 18, 22, 16], [14, 21, 18, 23, 15], [9, 28, 19, 18, 21, 26], [9, 25, 21, 27, 11, 10], [11, 26, 21, 13, 12], [8, 30, 19, 25, 9], [5, 31, 19, 30, 6], [6, 29, 19, 28, 8, 7], [3, 20, 19, 29, 5, 4], [0, 22, 20, 33, 1], [1, 32, 20, 3, 2]]
theorem checkedRing5057_5862 : ReverseStar.ringCheck adjRow5057 orders5057_5862 = true := by decide +kernel
noncomputable def orders5060_5863 : Rules.Star.Rows := [[12, 13, 14, 27, 16, 17, 18], [3, 19, 17, 15, 27, 28, 29], [15, 16, 19, 24, 20, 21, 18], [10, 11, 12, 15, 17, 21, 22], [3, 4, 5, 26, 24, 17, 16], [7, 8, 23, 21, 17, 24, 25], [17, 20, 23, 22, 18], [9, 10, 18, 21, 23], [8, 9, 22, 21, 20], [17, 19, 26, 25, 20], [6, 7, 20, 24, 26], [5, 6, 25, 24, 19], [0, 28, 16, 15, 14], [0, 1, 29, 16, 27], [1, 2, 3, 16, 28]]
theorem checkedRing5060_5863 : ReverseStar.ringCheck adjRow5060 orders5060_5863 = true := by decide +kernel
noncomputable def orders5062_5864 : Rules.Star.Rows := [[19, 20, 24, 22, 23, 21, 28], [12, 13, 20, 18, 28, 29, 30], [13, 14, 26, 25, 24, 18, 19], [4, 5, 6, 27, 28, 18, 23], [2, 3, 23, 18, 24, 31, 32], [3, 4, 21, 18, 22], [18, 20, 25, 31, 22], [16, 31, 24, 20, 26], [14, 15, 16, 25, 20], [6, 7, 8, 28, 21], [8, 29, 19, 18, 21, 27], [8, 9, 10, 30, 19, 28], [10, 11, 12, 19, 29], [0, 32, 22, 24, 25, 16, 17], [0, 1, 2, 22, 31]]
theorem checkedRing5062_5864 : ReverseStar.ringCheck adjRow5062 orders5062_5864 = true := by decide +kernel
noncomputable def orders5066_5865 : Rules.Star.Rows := [[4, 12, 13, 14, 9, 17, 16, 15], [4, 5, 6, 13, 11], [6, 7, 14, 11, 12], [7, 8, 9, 11, 13], [2, 3, 4, 11, 16], [2, 15, 11, 17, 18], [0, 18, 16, 11, 9, 10], [0, 1, 2, 16, 17]]
theorem checkedRing5066_5865 : ReverseStar.ringCheck adjRow5066 orders5066_5865 = true := by decide +kernel
noncomputable def orders5067_5866 : Rules.Star.Rows := [[8, 12, 13, 14, 15, 16, 17, 18], [6, 13, 11, 8, 7], [5, 14, 11, 12, 6], [3, 15, 11, 13, 5, 4], [2, 16, 11, 14, 3], [1, 17, 11, 15, 2], [0, 10, 18, 11, 16, 1], [8, 11, 17, 10, 9]]
theorem checkedRing5067_5866 : ReverseStar.ringCheck adjRow5067 orders5067_5866 = true := by decide +kernel
noncomputable def orders5068_5867 : Rules.Star.Rows := [[1, 2, 3, 15, 14, 13, 12, 16], [8, 18, 16, 11, 13], [7, 8, 12, 11, 14], [7, 13, 11, 15, 17], [3, 4, 5, 17, 14, 11], [0, 1, 11, 12, 18, 10], [5, 6, 7, 14, 15], [8, 9, 10, 16, 12]]
theorem checkedRing5068_5867 : ReverseStar.ringCheck adjRow5068 orders5068_5867 = true := by decide +kernel
noncomputable def orders5069_5868 : Rules.Star.Rows := [[0, 1, 12, 13, 14, 15, 16, 17], [1, 2, 3, 13, 11], [3, 4, 14, 11, 12], [4, 5, 6, 15, 11, 13], [6, 7, 8, 16, 11, 14], [8, 18, 17, 11, 15], [0, 11, 16, 18, 10], [8, 9, 10, 17, 16]]
theorem checkedRing5069_5868 : ReverseStar.ringCheck adjRow5069 orders5069_5868 = true := by decide +kernel
noncomputable def orders5070_5869 : Rules.Star.Rows := [[1, 2, 16, 17, 12, 13, 14, 15], [6, 7, 13, 11, 17], [7, 18, 14, 11, 12], [9, 10, 15, 11, 13, 18], [0, 1, 11, 14, 10], [2, 3, 4, 17, 11], [4, 5, 6, 12, 11, 16], [7, 8, 9, 14, 13]]
theorem checkedRing5070_5869 : ReverseStar.ringCheck adjRow5070 orders5070_5869 = true := by decide +kernel
noncomputable def orders5071_5870 : Rules.Star.Rows := [[3, 13, 14, 15, 8, 16, 17, 18], [3, 4, 5, 14, 12], [5, 6, 15, 12, 13], [6, 7, 8, 12, 14], [8, 9, 20, 19, 17, 12], [1, 18, 12, 16, 19], [1, 2, 3, 12, 17], [0, 1, 17, 16, 20, 11], [9, 10, 11, 19, 16]]
theorem checkedRing5071_5870 : ReverseStar.ringCheck adjRow5071 orders5071_5870 = true := by decide +kernel
noncomputable def orders5072_5871 : Rules.Star.Rows := [[4, 13, 18, 19, 10, 14, 20, 15], [4, 5, 16, 18, 12], [0, 20, 12, 10, 11], [2, 3, 4, 12, 20, 17], [5, 6, 7, 18, 13], [0, 1, 2, 15, 20], [7, 8, 19, 12, 13, 16], [8, 9, 10, 12, 18], [0, 17, 15, 12, 14]]
theorem checkedRing5072_5871 : ReverseStar.ringCheck adjRow5072 orders5072_5871 = true := by decide +kernel
noncomputable def orders5073_5872 : Rules.Star.Rows := [[4, 13, 18, 19, 10, 14, 20, 15], [4, 5, 6, 18, 12], [0, 20, 12, 10, 11], [2, 3, 4, 12, 20, 17], [7, 8, 9, 19, 18], [0, 1, 2, 15, 20], [6, 7, 16, 19, 12, 13], [9, 10, 12, 18, 16], [0, 17, 15, 12, 14]]
theorem checkedRing5073_5872 : ReverseStar.ringCheck adjRow5073 orders5073_5872 = true := by decide +kernel
noncomputable def orders5074_5873 : Rules.Star.Rows := [[4, 16, 15, 14, 13, 9, 18, 17], [9, 12, 14, 11, 10], [11, 13, 12, 15, 19], [1, 19, 14, 12, 16, 2], [2, 15, 12, 4, 3], [4, 12, 18, 20, 5], [7, 20, 17, 12, 9, 8], [0, 11, 14, 15, 1], [5, 17, 18, 7, 6]]
theorem checkedRing5074_5873 : ReverseStar.ringCheck adjRow5074 orders5074_5873 = true := by decide +kernel
noncomputable def orders5075_5874 : Rules.Star.Rows := [[4, 15, 19, 14, 10, 20, 13, 18], [6, 18, 12, 20, 16], [0, 11, 10, 12, 19], [2, 17, 19, 12, 4, 3], [6, 13, 20, 8, 7], [0, 19, 15, 2, 1], [4, 12, 13, 6, 5], [0, 14, 12, 15, 17], [8, 16, 13, 12, 10, 9]]
theorem checkedRing5075_5874 : ReverseStar.ringCheck adjRow5075 orders5075_5874 = true := by decide +kernel
noncomputable def orders5076_5875 : Rules.Star.Rows := [[2, 13, 14, 15, 7, 16, 17, 18], [2, 3, 4, 14, 12], [4, 5, 15, 12, 13], [5, 6, 7, 12, 14], [7, 8, 9, 17, 12], [9, 20, 19, 18, 12, 16], [1, 2, 12, 17, 19], [0, 1, 18, 17, 20, 11], [9, 10, 11, 19, 17]]
theorem checkedRing5076_5875 : ReverseStar.ringCheck adjRow5076 orders5076_5875 = true := by decide +kernel
noncomputable def orders5077_5876 : Rules.Star.Rows := [[0, 1, 13, 18, 19], [1, 14, 20, 15, 7, 16, 18, 12], [1, 2, 17, 20, 13], [5, 6, 7, 13, 20], [7, 8, 9, 18, 13], [2, 3, 4, 20, 14], [9, 10, 19, 12, 13, 16], [0, 12, 18, 10, 11], [4, 5, 15, 13, 14, 17]]
theorem checkedRing5077_5876 : ReverseStar.ringCheck adjRow5077 orders5077_5876 = true := by decide +kernel
noncomputable def orders5078_5877 : Rules.Star.Rows := [[4, 15, 14, 13, 9, 18, 17, 16], [7, 8, 9, 12, 14], [6, 7, 13, 12, 15], [4, 5, 6, 14, 12], [2, 3, 4, 12, 17], [1, 2, 16, 12, 18, 19], [9, 20, 19, 17, 12], [0, 1, 17, 18, 20, 11], [9, 10, 11, 19, 18]]
theorem checkedRing5078_5877 : ReverseStar.ringCheck adjRow5078 orders5078_5877 = true := by decide +kernel
noncomputable def orders5079_5878 : Rules.Star.Rows := [[4, 15, 19, 14, 10, 18, 13, 20], [8, 16, 20, 12, 18], [0, 11, 10, 12, 19], [2, 17, 19, 12, 4, 3], [6, 20, 13, 8, 7], [0, 19, 15, 2, 1], [8, 13, 12, 10, 9], [0, 14, 12, 15, 17], [4, 12, 13, 16, 6, 5]]
theorem checkedRing5079_5878 : ReverseStar.ringCheck adjRow5079 orders5079_5878 = true := by decide +kernel
noncomputable def orders5080_5879 : Rules.Star.Rows := [[2, 14, 13, 10, 18, 17, 16, 15], [10, 12, 14, 19, 11], [1, 19, 13, 12, 2], [2, 12, 16, 20, 4, 3], [6, 20, 15, 12, 17], [6, 16, 12, 18, 21, 7], [9, 21, 17, 12, 10], [0, 11, 13, 14, 1], [4, 15, 16, 6, 5], [7, 17, 18, 9, 8]]
theorem checkedRing5080_5879 : ReverseStar.ringCheck adjRow5080 orders5080_5879 = true := by decide +kernel
noncomputable def orders5081_5880 : Rules.Star.Rows := [[6, 16, 15, 14, 13, 10, 18, 17], [10, 12, 14, 19, 11], [1, 19, 13, 12, 15], [1, 14, 12, 16, 20, 2], [4, 20, 15, 12, 6, 5], [6, 12, 18, 21, 7], [9, 21, 17, 12, 10], [0, 11, 13, 14, 1], [2, 15, 16, 4, 3], [7, 17, 18, 9, 8]]
theorem checkedRing5081_5880 : ReverseStar.ringCheck adjRow5081 orders5081_5880 = true := by decide +kernel
noncomputable def orders5082_5881 : Rules.Star.Rows := [[2, 15, 14, 13, 18, 10, 17, 16], [6, 21, 18, 12, 14], [6, 13, 12, 15, 19], [2, 3, 4, 19, 14, 12], [1, 2, 12, 17, 20], [10, 11, 20, 16, 12], [8, 9, 10, 12, 13, 21], [4, 5, 6, 14, 15], [0, 1, 16, 17, 11], [6, 7, 8, 18, 13]]
theorem checkedRing5082_5881 : ReverseStar.ringCheck adjRow5082 orders5082_5881 = true := by decide +kernel
noncomputable def orders5083_5882 : Rules.Star.Rows := [[2, 16, 15, 14, 13, 6, 18, 17], [6, 12, 14, 8, 7], [8, 13, 12, 15, 9], [9, 14, 12, 16, 19, 21], [1, 19, 15, 12, 2], [2, 12, 18, 20, 3], [5, 20, 17, 12, 6], [0, 11, 21, 15, 16, 1], [3, 17, 18, 5, 4], [9, 15, 19, 11, 10]]
theorem checkedRing5083_5882 : ReverseStar.ringCheck adjRow5083 orders5083_5882 = true := by decide +kernel
noncomputable def orders5084_5883 : Rules.Star.Rows := [[3, 16, 15, 14, 13, 7, 18, 17], [7, 12, 14, 9, 8], [9, 13, 12, 15, 10], [10, 14, 12, 16, 19, 11], [3, 20, 19, 15, 12], [3, 12, 18, 21, 4], [6, 21, 17, 12, 7], [0, 11, 15, 16, 20, 1], [1, 19, 16, 3, 2], [4, 17, 18, 6, 5]]
theorem checkedRing5084_5883 : ReverseStar.ringCheck adjRow5084 orders5084_5883 = true := by decide +kernel
noncomputable def orders5085_5884 : Rules.Star.Rows := [[2, 16, 14, 13, 15, 6, 17, 18], [9, 21, 15, 12, 14, 10], [10, 13, 12, 16, 20, 11], [6, 12, 13, 21, 7], [2, 22, 20, 14, 12], [5, 19, 18, 12, 6], [2, 12, 17, 19, 3], [3, 18, 17, 5, 4], [0, 11, 14, 16, 22], [7, 15, 13, 9, 8], [0, 20, 16, 2, 1]]
theorem checkedRing5085_5884 : ReverseStar.ringCheck adjRow5085 orders5085_5884 = true := by decide +kernel
noncomputable def orders5086_5885 : Rules.Star.Rows := [[4, 5, 6, 16, 15, 14, 13, 12], [2, 3, 4, 11, 13], [1, 2, 12, 11, 14], [1, 13, 11, 15, 17], [11, 16, 18, 17, 14], [6, 7, 8, 18, 15, 11], [0, 1, 14, 15, 18, 10], [8, 9, 10, 17, 15, 16]]
theorem checkedRing5086_5885 : ReverseStar.ringCheck adjRow5086 orders5086_5885 = true := by decide +kernel
noncomputable def orders5087_5886 : Rules.Star.Rows := [[0, 10, 9, 14, 15, 16, 13, 12], [0, 11, 13, 2, 1], [2, 12, 11, 16, 17], [7, 15, 11, 9, 8], [6, 18, 16, 11, 14, 7], [11, 15, 18, 17, 13], [2, 13, 16, 18, 4, 3], [4, 17, 16, 15, 6, 5]]
theorem checkedRing5087_5886 : ReverseStar.ringCheck adjRow5087 orders5087_5886 = true := by decide +kernel
noncomputable def orders5088_5887 : Rules.Star.Rows := [[9, 13, 14, 15, 16, 17, 18, 19], [7, 14, 12, 9, 8], [5, 15, 12, 13, 7, 6], [4, 16, 12, 14, 5], [2, 17, 12, 15, 4, 3], [1, 18, 12, 16, 2], [0, 11, 19, 12, 17, 1], [9, 12, 18, 11, 10]]
theorem checkedRing5088_5887 : ReverseStar.ringCheck adjRow5088 orders5088_5887 = true := by decide +kernel
noncomputable def orders5089_5888 : Rules.Star.Rows := [[9, 13, 14, 15, 16, 17, 18, 19], [7, 14, 12, 9, 8], [6, 15, 12, 13, 7], [4, 16, 12, 14, 6, 5], [2, 17, 12, 15, 4, 3], [1, 18, 12, 16, 2], [0, 11, 19, 12, 17, 1], [9, 12, 18, 11, 10]]
theorem checkedRing5089_5888 : ReverseStar.ringCheck adjRow5089 orders5089_5888 = true := by decide +kernel
noncomputable def orders5090_5889 : Rules.Star.Rows := [[0, 1, 13, 14, 15, 16, 17, 18], [1, 2, 3, 14, 12], [3, 4, 15, 12, 13], [4, 5, 6, 16, 12, 14], [6, 7, 19, 17, 12, 15], [9, 10, 18, 12, 16, 19], [0, 12, 17, 10, 11], [7, 8, 9, 17, 16]]
theorem checkedRing5090_5889 : ReverseStar.ringCheck adjRow5090 orders5090_5889 = true := by decide +kernel
noncomputable def orders5091_5890 : Rules.Star.Rows := [[0, 13, 14, 15, 16, 17, 18, 19], [0, 1, 2, 14, 12], [2, 3, 15, 12, 13], [3, 4, 5, 16, 12, 14], [5, 6, 17, 12, 15], [6, 7, 8, 18, 12, 16], [8, 9, 10, 19, 12, 17], [0, 12, 18, 10, 11]]
theorem checkedRing5091_5890 : ReverseStar.ringCheck adjRow5091 orders5091_5890 = true := by decide +kernel
noncomputable def orders5092_5891 : Rules.Star.Rows := [[1, 2, 13, 14, 15, 16, 17, 18], [2, 3, 4, 14, 12], [4, 5, 15, 12, 13], [5, 6, 7, 16, 12, 14], [7, 8, 9, 17, 12, 15], [9, 19, 18, 12, 16], [0, 1, 12, 17, 19, 11], [9, 10, 11, 18, 17]]
theorem checkedRing5092_5891 : ReverseStar.ringCheck adjRow5092 orders5092_5891 = true := by decide +kernel
noncomputable def orders5093_5892 : Rules.Star.Rows := [[4, 5, 6, 17, 16, 15, 14, 13], [2, 3, 4, 12, 14], [1, 2, 13, 12, 15], [0, 1, 14, 12, 16, 11], [10, 11, 15, 12, 17, 18], [6, 7, 19, 18, 16, 12], [9, 10, 16, 17, 19], [7, 8, 9, 18, 17]]
theorem checkedRing5093_5892 : ReverseStar.ringCheck adjRow5093 orders5093_5892 = true := by decide +kernel
noncomputable def orders5094_5893 : Rules.Star.Rows := [[3, 15, 14, 13, 8, 18, 17, 16], [6, 7, 8, 12, 14], [5, 6, 13, 12, 15], [3, 4, 5, 14, 12], [1, 2, 3, 12, 17, 19], [12, 18, 20, 19, 16], [8, 9, 10, 20, 17, 12], [0, 1, 16, 17, 20, 11], [10, 11, 19, 17, 18]]
theorem checkedRing5094_5893 : ReverseStar.ringCheck adjRow5094 orders5094_5893 = true := by decide +kernel
noncomputable def orders5095_5894 : Rules.Star.Rows := [[0, 1, 2, 13, 14, 15, 17, 16], [2, 3, 4, 14, 12], [4, 5, 18, 15, 12, 13], [7, 17, 12, 14, 18], [0, 12, 17, 19, 20], [7, 8, 19, 16, 12, 15], [5, 6, 7, 15, 14], [8, 9, 10, 20, 16, 17], [0, 16, 19, 10, 11]]
theorem checkedRing5095_5894 : ReverseStar.ringCheck adjRow5095 orders5095_5894 = true := by decide +kernel
noncomputable def orders5096_5895 : Rules.Star.Rows := [[6, 7, 8, 16, 15, 13, 14, 17], [0, 1, 14, 12, 15], [1, 19, 17, 12, 13], [0, 13, 12, 16, 18], [8, 9, 10, 18, 15, 12], [5, 6, 12, 14, 19, 20], [0, 15, 16, 10, 11], [1, 2, 3, 20, 17, 14], [3, 4, 5, 17, 19]]
theorem checkedRing5096_5895 : ReverseStar.ringCheck adjRow5096 orders5096_5895 = true := by decide +kernel
noncomputable def orders5097_5896 : Rules.Star.Rows := [[3, 4, 5, 13, 14, 15, 16, 17], [5, 20, 18, 14, 12], [8, 9, 15, 12, 13, 18], [9, 10, 16, 12, 14], [10, 11, 19, 17, 12, 15], [1, 2, 3, 12, 16, 19], [7, 8, 14, 13, 20], [0, 1, 17, 16, 11], [5, 6, 7, 18, 13]]
theorem checkedRing5097_5896 : ReverseStar.ringCheck adjRow5097 orders5097_5896 = true := by decide +kernel
noncomputable def orders5098_5897 : Rules.Star.Rows := [[7, 8, 18, 17, 16, 15, 14, 13], [5, 6, 7, 12, 14], [4, 5, 13, 12, 15], [2, 3, 4, 14, 12, 16], [1, 2, 15, 12, 17], [1, 16, 12, 18, 19], [8, 9, 20, 19, 17, 12], [0, 1, 17, 18, 20, 11], [9, 10, 11, 19, 18]]
theorem checkedRing5098_5897 : ReverseStar.ringCheck adjRow5098 orders5098_5897 = true := by decide +kernel
noncomputable def orders5099_5898 : Rules.Star.Rows := [[0, 13, 14, 19, 5, 17, 15, 16], [0, 1, 2, 14, 12], [2, 3, 19, 12, 13], [12, 17, 20, 18, 16], [0, 12, 15, 18, 11], [5, 6, 7, 20, 15, 12], [9, 10, 11, 16, 15, 20], [3, 4, 5, 12, 14], [7, 8, 9, 18, 15, 17]]
theorem checkedRing5099_5898 : ReverseStar.ringCheck adjRow5099 orders5099_5898 = true := by decide +kernel
noncomputable def orders5100_5899 : Rules.Star.Rows := [[2, 3, 4, 14, 15, 16, 17, 13], [0, 1, 2, 12, 17], [4, 5, 19, 15, 12], [7, 8, 16, 12, 14, 19], [8, 9, 18, 17, 12, 15], [0, 13, 12, 16, 18, 20], [9, 10, 20, 17, 16], [5, 6, 7, 15, 14], [0, 17, 18, 10, 11]]
theorem checkedRing5100_5899 : ReverseStar.ringCheck adjRow5100 orders5100_5899 = true := by decide +kernel
noncomputable def orders5101_5900 : Rules.Star.Rows := [[6, 7, 16, 15, 14, 13, 18, 17], [1, 2, 18, 12, 14], [1, 13, 12, 15, 19], [9, 20, 19, 14, 12, 16], [7, 8, 9, 15, 12], [4, 5, 6, 12, 18], [2, 3, 4, 17, 12, 13], [0, 1, 14, 15, 20, 11], [9, 10, 11, 19, 15]]
theorem checkedRing5101_5900 : ReverseStar.ringCheck adjRow5101 orders5101_5900 = true := by decide +kernel
noncomputable def orders5102_5901 : Rules.Star.Rows := [[1, 2, 3, 16, 15, 14, 13, 17], [9, 20, 17, 12, 14], [8, 9, 13, 12, 15], [7, 8, 14, 12, 16, 18], [3, 19, 18, 15, 12], [0, 1, 12, 13, 20, 11], [5, 6, 7, 15, 16, 19], [3, 4, 5, 18, 16], [9, 10, 11, 17, 13]]
theorem checkedRing5102_5901 : ReverseStar.ringCheck adjRow5102 orders5102_5901 = true := by decide +kernel
noncomputable def orders5103_5902 : Rules.Star.Rows := [[4, 5, 6, 17, 16, 15, 14, 13], [2, 3, 4, 12, 14], [1, 2, 13, 12, 15, 18], [10, 11, 18, 14, 12, 16], [9, 10, 15, 12, 17, 19], [6, 20, 19, 16, 12], [0, 1, 14, 15, 11], [8, 9, 16, 17, 20], [6, 7, 8, 19, 17]]
theorem checkedRing5103_5902 : ReverseStar.ringCheck adjRow5103 orders5103_5902 = true := by decide +kernel
noncomputable def orders5104_5903 : Rules.Star.Rows := [[2, 3, 4, 14, 18, 19, 17, 13], [0, 1, 2, 12, 17, 16], [4, 5, 15, 18, 12], [5, 6, 7, 18, 14], [0, 13, 17, 10, 11], [10, 16, 13, 12, 19, 20], [7, 8, 19, 12, 14, 15], [8, 20, 17, 12, 18], [8, 9, 10, 17, 19]]
theorem checkedRing5104_5903 : ReverseStar.ringCheck adjRow5104 orders5104_5903 = true := by decide +kernel
noncomputable def orders5105_5904 : Rules.Star.Rows := [[2, 3, 4, 17, 13, 14, 15, 16], [8, 14, 12, 17, 19], [8, 9, 15, 12, 13], [9, 20, 18, 16, 12, 14], [1, 2, 12, 15, 18], [4, 5, 6, 19, 13, 12], [0, 1, 16, 15, 20, 11], [6, 7, 8, 13, 17], [9, 10, 11, 18, 15]]
theorem checkedRing5105_5904 : ReverseStar.ringCheck adjRow5105 orders5105_5904 = true := by decide +kernel
noncomputable def orders5106_5905 : Rules.Star.Rows := [[3, 4, 5, 17, 16, 15, 14, 13], [1, 2, 3, 12, 14], [1, 13, 12, 15, 18], [9, 20, 18, 14, 12, 16], [8, 9, 15, 12, 17, 19], [5, 6, 19, 16, 12], [0, 1, 14, 15, 20, 11], [6, 7, 8, 16, 17], [9, 10, 11, 18, 15]]
theorem checkedRing5106_5905 : ReverseStar.ringCheck adjRow5106 orders5106_5905 = true := by decide +kernel
noncomputable def orders5107_5906 : Rules.Star.Rows := [[5, 6, 7, 16, 15, 14, 13, 17], [1, 19, 17, 12, 14], [1, 13, 12, 15, 18], [9, 20, 18, 14, 12, 16], [7, 8, 9, 15, 12], [3, 4, 5, 12, 13, 19], [0, 1, 14, 15, 20, 11], [1, 2, 3, 17, 13], [9, 10, 11, 18, 15]]
theorem checkedRing5107_5906 : ReverseStar.ringCheck adjRow5107 orders5107_5906 = true := by decide +kernel
noncomputable def orders5108_5907 : Rules.Star.Rows := [[3, 4, 17, 18, 13, 14, 15, 16], [9, 10, 14, 12, 18], [10, 11, 15, 12, 13], [0, 1, 16, 12, 14, 11], [1, 2, 3, 12, 15], [4, 5, 20, 19, 18, 12], [8, 9, 13, 12, 17, 19], [7, 8, 18, 17, 20], [5, 6, 7, 19, 17]]
theorem checkedRing5108_5907 : ReverseStar.ringCheck adjRow5108 orders5108_5907 = true := by decide +kernel
noncomputable def orders5109_5908 : Rules.Star.Rows := [[1, 2, 19, 14, 17, 13, 15, 16], [8, 9, 15, 12, 17], [5, 6, 17, 12, 19, 20], [9, 10, 18, 16, 12, 13], [0, 1, 12, 15, 18], [6, 7, 8, 13, 12, 14], [0, 16, 15, 10, 11], [2, 3, 20, 14, 12], [3, 4, 5, 14, 19]]
theorem checkedRing5109_5908 : ReverseStar.ringCheck adjRow5109 orders5109_5908 = true := by decide +kernel
noncomputable def orders5110_5909 : Rules.Star.Rows := [[8, 9, 15, 14, 13, 16, 17, 18], [1, 2, 16, 12, 14], [0, 1, 13, 12, 15, 20], [9, 10, 20, 14, 12], [2, 3, 4, 17, 12, 13], [4, 19, 18, 12, 16], [6, 7, 8, 12, 17, 19], [4, 5, 6, 18, 17], [0, 14, 15, 10, 11]]
theorem checkedRing5110_5909 : ReverseStar.ringCheck adjRow5110 orders5110_5909 = true := by decide +kernel
noncomputable def orders5111_5910 : Rules.Star.Rows := [[4, 5, 6, 15, 16, 14, 17, 13], [3, 4, 12, 17, 19], [0, 17, 12, 16, 11], [6, 7, 20, 16, 12], [11, 14, 12, 15, 20, 18], [0, 1, 19, 13, 12, 14], [9, 10, 11, 16, 20], [1, 2, 3, 13, 17], [7, 8, 9, 18, 16, 15]]
theorem checkedRing5111_5910 : ReverseStar.ringCheck adjRow5111 orders5111_5910 = true := by decide +kernel
noncomputable def orders5112_5911 : Rules.Star.Rows := [[5, 14, 21, 16, 11, 18, 17, 15], [5, 6, 7, 21, 13], [3, 4, 5, 13, 17], [9, 10, 11, 13, 21, 19], [2, 3, 15, 13, 18, 20], [0, 20, 17, 13, 11, 12], [7, 8, 9, 16, 21], [0, 1, 2, 17, 18], [7, 19, 16, 13, 14]]
theorem checkedRing5112_5911 : ReverseStar.ringCheck adjRow5112 orders5112_5911 = true := by decide +kernel
noncomputable def orders5113_5912 : Rules.Star.Rows := [[5, 14, 20, 21, 11, 17, 16, 15], [5, 6, 7, 20, 13], [3, 4, 5, 13, 16], [2, 3, 15, 13, 17, 19], [0, 19, 16, 13, 11, 12], [8, 9, 10, 21, 20], [0, 1, 2, 16, 17], [7, 8, 18, 21, 13, 14], [10, 11, 13, 20, 18]]
theorem checkedRing5113_5912 : ReverseStar.ringCheck adjRow5113 orders5113_5912 = true := by decide +kernel
noncomputable def orders5114_5913 : Rules.Star.Rows := [[3, 14, 15, 16, 8, 17, 18, 19], [3, 4, 5, 15, 13], [5, 6, 16, 13, 14], [6, 7, 8, 13, 15], [8, 9, 10, 18, 13], [10, 21, 20, 19, 13, 17], [1, 2, 3, 13, 18, 20], [0, 1, 19, 18, 21, 12], [10, 11, 12, 20, 18]]
theorem checkedRing5114_5913 : ReverseStar.ringCheck adjRow5114 orders5114_5913 = true := by decide +kernel
noncomputable def orders5115_5914 : Rules.Star.Rows := [[5, 14, 15, 16, 10, 17, 18, 19], [5, 6, 7, 15, 13], [7, 8, 16, 13, 14], [8, 9, 10, 13, 15], [10, 11, 12, 20, 18, 13], [1, 21, 19, 13, 17, 20], [3, 4, 5, 13, 18, 21], [0, 1, 18, 17, 12], [1, 2, 3, 19, 18]]
theorem checkedRing5115_5914 : ReverseStar.ringCheck adjRow5115 orders5115_5914 = true := by decide +kernel
noncomputable def orders5116_5915 : Rules.Star.Rows := [[5, 14, 20, 21, 11, 15, 16, 17], [5, 6, 7, 20, 13], [0, 16, 13, 11, 12], [0, 1, 19, 17, 13, 15], [3, 4, 5, 13, 16, 19], [8, 9, 10, 21, 20], [1, 2, 3, 17, 16], [7, 8, 18, 21, 13, 14], [10, 11, 13, 20, 18]]
theorem checkedRing5116_5915 : ReverseStar.ringCheck adjRow5116 orders5116_5915 = true := by decide +kernel
noncomputable def orders5117_5916 : Rules.Star.Rows := [[3, 14, 21, 20, 8, 15, 16, 17], [3, 4, 5, 21, 13], [8, 9, 10, 16, 13], [10, 11, 18, 17, 13, 15], [2, 3, 13, 16, 18, 19], [0, 19, 17, 16, 11, 12], [0, 1, 2, 17, 18], [6, 7, 8, 13, 21], [5, 6, 20, 13, 14]]
theorem checkedRing5117_5916 : ReverseStar.ringCheck adjRow5117 orders5117_5916 = true := by decide +kernel
noncomputable def orders5118_5917 : Rules.Star.Rows := [[5, 14, 21, 16, 11, 15, 17, 18], [5, 6, 7, 21, 13], [0, 17, 13, 11, 12], [9, 10, 11, 13, 21, 19], [0, 1, 20, 18, 13, 15], [3, 4, 5, 13, 17, 20], [7, 8, 9, 16, 21], [1, 2, 3, 18, 17], [7, 19, 16, 13, 14]]
theorem checkedRing5118_5917 : ReverseStar.ringCheck adjRow5118 orders5118_5917 = true := by decide +kernel
noncomputable def orders5119_5918 : Rules.Star.Rows := [[4, 16, 15, 14, 13, 9, 18, 17], [9, 12, 14, 19, 10], [12, 15, 20, 19, 13], [1, 20, 14, 12, 16, 2], [2, 15, 12, 4, 3], [4, 12, 18, 21, 5], [7, 21, 17, 12, 9, 8], [10, 13, 14, 20, 11], [0, 11, 19, 14, 15, 1], [5, 17, 18, 7, 6]]
theorem checkedRing5119_5918 : ReverseStar.ringCheck adjRow5119 orders5119_5918 = true := by decide +kernel
end DFlat.Cartwheel.Cover
