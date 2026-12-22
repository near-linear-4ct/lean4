import ReverseStar
import AdjProbeRows94
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders6017_6862 : Rules.Star.Rows := [[3, 4, 5, 17, 16, 15, 19, 18], [8, 21, 19, 14, 16], [7, 8, 15, 14, 17], [5, 6, 7, 16, 14], [1, 2, 3, 14, 19, 20], [14, 15, 21, 23, 22, 20, 18], [0, 1, 18, 19, 22, 13], [8, 9, 10, 23, 19, 15], [12, 13, 20, 19, 23], [10, 11, 12, 22, 19, 21]]
theorem checkedRing6017_6862 : ReverseStar.ringCheck adjRow6017 orders6017_6862 = true := by decide +kernel
noncomputable def orders6022_6863 : Rules.Star.Rows := [[15, 16, 19, 20, 21, 22, 23], [4, 5, 6, 18, 17, 16, 14, 23], [9, 10, 19, 14, 15, 17], [8, 9, 16, 15, 18], [6, 7, 8, 17, 15], [10, 11, 20, 14, 16], [11, 12, 21, 14, 19], [0, 22, 14, 20, 12, 13], [0, 1, 2, 23, 14, 21], [2, 3, 4, 15, 14, 22]]
theorem checkedRing6022_6863 : ReverseStar.ringCheck adjRow6022 orders6022_6863 = true := by decide +kernel
noncomputable def orders6026_6864 : Rules.Star.Rows := [[0, 1, 23, 22, 21, 15, 16, 20], [5, 6, 7, 17, 16, 14, 21], [14, 15, 17, 18, 19, 20], [7, 8, 9, 18, 16, 15], [9, 10, 11, 19, 16, 17], [11, 12, 13, 20, 16, 18], [0, 14, 16, 19, 13], [4, 5, 15, 14, 22], [3, 4, 21, 14, 23], [1, 2, 3, 22, 14]]
theorem checkedRing6026_6864 : ReverseStar.ringCheck adjRow6026 orders6026_6864 = true := by decide +kernel
noncomputable def orders6027_6865 : Rules.Star.Rows := [[2, 3, 4, 23, 22, 16, 15, 21], [14, 16, 17, 18, 19, 20, 21], [7, 8, 17, 15, 14, 22], [8, 9, 10, 18, 15, 16], [10, 11, 12, 19, 15, 17], [12, 13, 20, 15, 18], [0, 21, 15, 19, 13], [0, 1, 2, 14, 15, 20], [6, 7, 16, 14, 23], [4, 5, 6, 22, 14]]
theorem checkedRing6027_6865 : ReverseStar.ringCheck adjRow6027 orders6027_6865 = true := by decide +kernel
noncomputable def orders6071_6866 : Rules.Star.Rows := [[4, 5, 6, 22, 21, 16, 15], [2, 3, 4, 14, 16, 18, 19, 20], [12, 18, 15, 14, 21, 24], [7, 8, 23, 21, 22], [12, 13, 19, 15, 16], [0, 20, 15, 18, 13], [0, 1, 2, 15, 19], [14, 22, 17, 23, 24, 16], [6, 7, 17, 21, 14], [8, 9, 10, 24, 21, 17], [10, 11, 12, 16, 21, 23]]
theorem checkedRing6071_6866 : ReverseStar.ringCheck adjRow6071 orders6071_6866 = true := by decide +kernel
noncomputable def orders6016_6867 : Rules.Star.Rows := [[7, 8, 9, 19, 18, 17, 16, 15], [5, 6, 7, 14, 16], [4, 5, 15, 14, 17], [3, 4, 16, 14, 18, 20], [14, 19, 21, 22, 20, 17], [9, 10, 11, 23, 21, 18, 14], [1, 2, 3, 17, 18, 22], [13, 22, 18, 19, 23], [0, 1, 20, 18, 21, 13], [11, 12, 13, 21, 19]]
theorem checkedRing6016_6867 : ReverseStar.ringCheck adjRow6016 orders6016_6867 = true := by decide +kernel
noncomputable def orders6018_6868 : Rules.Star.Rows := [[10, 11, 17, 21, 15, 18, 20], [2, 3, 4, 22, 18, 14, 21, 16], [0, 1, 2, 15, 21], [11, 12, 13, 21, 14], [14, 15, 22, 19, 23, 20], [6, 7, 23, 18, 22], [8, 9, 10, 14, 18, 23], [0, 16, 15, 14, 17, 13], [4, 5, 6, 19, 18, 15], [7, 8, 20, 18, 19]]
theorem checkedRing6018_6868 : ReverseStar.ringCheck adjRow6018 orders6018_6868 = true := by decide +kernel
noncomputable def orders6019_6869 : Rules.Star.Rows := [[2, 3, 4, 19, 15, 16, 17], [8, 9, 20, 18, 16, 14, 19, 21], [14, 15, 18, 23, 22, 17], [0, 1, 2, 14, 16, 22], [11, 12, 23, 16, 15, 20], [4, 5, 6, 21, 15, 14], [9, 10, 11, 18, 15], [6, 7, 8, 15, 19], [0, 17, 16, 23, 13], [12, 13, 22, 16, 18]]
theorem checkedRing6019_6869 : ReverseStar.ringCheck adjRow6019 orders6019_6869 = true := by decide +kernel
noncomputable def orders6020_6870 : Rules.Star.Rows := [[4, 5, 6, 20, 17, 16, 15, 19], [0, 23, 19, 14, 16, 21, 13], [14, 17, 18, 22, 21, 15], [8, 9, 18, 16, 14, 20], [9, 10, 11, 22, 16, 17], [2, 3, 4, 14, 15, 23], [6, 7, 8, 17, 14], [12, 13, 15, 16, 22], [11, 12, 21, 16, 18], [0, 1, 2, 19, 15]]
theorem checkedRing6020_6870 : ReverseStar.ringCheck adjRow6020 orders6020_6870 = true := by decide +kernel
noncomputable def orders6023_6871 : Rules.Star.Rows := [[8, 9, 10, 18, 15, 16, 20], [0, 23, 22, 17, 16, 14, 18, 19], [14, 15, 17, 21, 20], [4, 21, 16, 15, 22], [10, 11, 12, 19, 15, 14], [0, 15, 18, 12, 13], [6, 7, 8, 14, 16, 21], [4, 5, 6, 20, 16, 17], [2, 3, 4, 17, 15, 23], [0, 1, 2, 22, 15]]
theorem checkedRing6023_6871 : ReverseStar.ringCheck adjRow6023 orders6023_6871 = true := by decide +kernel
noncomputable def orders6024_6872 : Rules.Star.Rows := [[10, 11, 20, 19, 18, 15, 16, 17], [5, 6, 7, 16, 14, 18, 22], [7, 8, 17, 14, 15], [8, 9, 10, 14, 16], [14, 19, 21, 23, 22, 15], [0, 21, 18, 14, 20, 13], [11, 12, 13, 19, 14], [0, 1, 2, 23, 18, 19], [3, 4, 5, 15, 18, 23], [2, 3, 22, 18, 21]]
theorem checkedRing6024_6872 : ReverseStar.ringCheck adjRow6024 orders6024_6872 = true := by decide +kernel
noncomputable def orders6025_6873 : Rules.Star.Rows := [[6, 7, 8, 22, 17, 16, 15, 19], [0, 23, 20, 19, 14, 16, 18], [14, 17, 21, 18, 15], [10, 11, 21, 16, 14, 22], [0, 15, 16, 21, 12, 13], [4, 5, 6, 14, 15, 20], [2, 3, 4, 19, 15, 23], [11, 12, 18, 16, 17], [8, 9, 10, 17, 14], [0, 1, 2, 20, 15]]
theorem checkedRing6025_6873 : ReverseStar.ringCheck adjRow6025 orders6025_6873 = true := by decide +kernel
noncomputable def orders6028_6874 : Rules.Star.Rows := [[5, 6, 7, 16, 15, 22, 23], [0, 1, 2, 22, 14, 16, 17, 21], [7, 8, 18, 17, 15, 14], [15, 16, 18, 20, 19, 21], [8, 9, 10, 20, 17, 16], [11, 12, 13, 21, 17, 20], [10, 11, 19, 17, 18], [0, 15, 17, 19, 13], [2, 3, 23, 14, 15], [3, 4, 5, 14, 22]]
theorem checkedRing6028_6874 : ReverseStar.ringCheck adjRow6028 orders6028_6874 = true := by decide +kernel
noncomputable def orders6029_6875 : Rules.Star.Rows := [[0, 1, 2, 23, 16, 15, 22], [14, 16, 17, 18, 19, 20, 21, 22], [4, 5, 17, 15, 14, 23], [5, 6, 7, 18, 15, 16], [7, 8, 19, 15, 17], [8, 9, 10, 20, 15, 18], [10, 11, 21, 15, 19], [11, 12, 22, 15, 20], [0, 14, 15, 21, 12, 13], [2, 3, 4, 16, 14]]
theorem checkedRing6029_6875 : ReverseStar.ringCheck adjRow6029 orders6029_6875 = true := by decide +kernel
noncomputable def orders6030_6876 : Rules.Star.Rows := [[5, 6, 7, 17, 16, 15, 21], [0, 1, 23, 22, 21, 14, 16, 18], [14, 17, 20, 19, 18, 15], [7, 8, 9, 20, 16, 14], [0, 15, 16, 19, 12, 13], [10, 11, 12, 18, 16, 20], [9, 10, 19, 16, 17], [4, 5, 14, 15, 22], [3, 4, 21, 15, 23], [1, 2, 3, 22, 15]]
theorem checkedRing6030_6876 : ReverseStar.ringCheck adjRow6030 orders6030_6876 = true := by decide +kernel
noncomputable def orders6031_6877 : Rules.Star.Rows := [[2, 3, 4, 21, 20, 15, 16, 17], [9, 10, 18, 16, 14, 20], [14, 15, 18, 23, 22, 17], [0, 1, 2, 14, 16, 22], [10, 11, 23, 16, 15], [5, 6, 7, 20, 21], [7, 8, 9, 15, 14, 21, 19], [4, 5, 19, 20, 14], [0, 17, 16, 23, 13], [11, 12, 13, 22, 16, 18]]
theorem checkedRing6031_6877 : ReverseStar.ringCheck adjRow6031 orders6031_6877 = true := by decide +kernel
noncomputable def orders6032_6878 : Rules.Star.Rows := [[0, 1, 2, 16, 15, 21, 23], [14, 16, 17, 18, 19, 20, 22, 21], [2, 3, 4, 17, 15, 14], [4, 5, 18, 15, 16], [5, 6, 7, 19, 15, 17], [7, 8, 20, 15, 18], [8, 9, 22, 15, 19], [11, 12, 23, 14, 15, 22], [9, 10, 11, 21, 15, 20], [0, 14, 21, 12, 13]]
theorem checkedRing6032_6878 : ReverseStar.ringCheck adjRow6032 orders6032_6878 = true := by decide +kernel
noncomputable def orders6034_6879 : Rules.Star.Rows := [[10, 17, 19, 18, 16, 15, 22, 23], [3, 4, 5, 20, 22, 14, 16], [2, 3, 15, 14, 18], [10, 11, 12, 19, 14], [0, 1, 2, 16, 14, 19], [0, 18, 14, 17, 12, 13], [5, 6, 7, 21, 22, 15], [7, 8, 9, 23, 22, 20], [14, 15, 20, 21, 23], [9, 10, 14, 22, 21]]
theorem checkedRing6034_6879 : ReverseStar.ringCheck adjRow6034 orders6034_6879 = true := by decide +kernel
noncomputable def orders6035_6880 : Rules.Star.Rows := [[11, 12, 13, 19, 21, 15, 16], [6, 7, 17, 16, 14, 21, 22, 18], [9, 10, 11, 14, 15, 17], [7, 8, 9, 16, 15], [4, 5, 6, 15, 22], [0, 20, 21, 14, 13], [0, 1, 23, 21, 19], [14, 19, 20, 23, 22, 15], [3, 4, 18, 15, 21, 23], [1, 2, 3, 22, 21, 20]]
theorem checkedRing6035_6880 : ReverseStar.ringCheck adjRow6035 orders6035_6880 = true := by decide +kernel
noncomputable def orders6036_6881 : Rules.Star.Rows := [[15, 16, 23, 21, 22, 20, 17], [5, 18, 16, 14, 17, 19, 7, 6], [2, 23, 14, 15, 18, 3], [9, 19, 15, 14, 20, 10], [3, 16, 15, 5, 4], [7, 15, 17, 9, 8], [10, 17, 14, 22, 11], [0, 13, 22, 14, 23], [11, 20, 14, 21, 13, 12], [0, 21, 14, 16, 2, 1]]
theorem checkedRing6036_6881 : ReverseStar.ringCheck adjRow6036 orders6036_6881 = true := by decide +kernel
noncomputable def orders6037_6882 : Rules.Star.Rows := [[8, 9, 10, 19, 18, 17, 16, 15], [6, 7, 8, 14, 16], [5, 6, 15, 14, 17, 20], [14, 18, 21, 20, 16], [1, 2, 21, 17, 14, 19, 22], [10, 11, 23, 22, 18, 14], [4, 5, 16, 17, 21], [2, 3, 4, 20, 17, 18], [0, 1, 18, 19, 23, 13], [11, 12, 13, 22, 19]]
theorem checkedRing6037_6882 : ReverseStar.ringCheck adjRow6037 orders6037_6882 = true := by decide +kernel
noncomputable def orders6038_6883 : Rules.Star.Rows := [[7, 8, 9, 20, 19, 18, 17, 16], [5, 6, 7, 15, 17, 21], [3, 21, 16, 15, 18], [1, 2, 3, 17, 15, 19], [1, 18, 15, 20, 22, 24, 23], [9, 10, 22, 19, 15], [3, 4, 5, 16, 17], [10, 11, 12, 24, 19, 20], [0, 1, 19, 24, 14], [12, 13, 14, 23, 19, 22]]
theorem checkedRing6038_6883 : ReverseStar.ringCheck adjRow6038 orders6038_6883 = true := by decide +kernel
noncomputable def orders6039_6884 : Rules.Star.Rows := [[4, 5, 6, 16, 15, 14, 17, 20], [13, 15, 21, 22, 23, 18, 17], [8, 9, 21, 14, 13, 16], [6, 7, 8, 15, 13], [13, 14, 18, 19, 20], [1, 19, 17, 14, 23], [1, 2, 20, 17, 18], [2, 3, 4, 13, 17, 19], [9, 10, 11, 22, 14, 15], [0, 23, 14, 21, 11, 12], [0, 1, 18, 14, 22]]
theorem checkedRing6039_6884 : ReverseStar.ringCheck adjRow6039 orders6039_6884 = true := by decide +kernel
noncomputable def orders6040_6885 : Rules.Star.Rows := [[2, 3, 16, 15, 14, 20, 21], [9, 10, 11, 22, 20, 13, 15, 17], [13, 16, 18, 19, 17, 14], [3, 4, 5, 18, 15, 13], [7, 8, 9, 14, 15, 19], [5, 6, 19, 15, 16], [6, 7, 17, 15, 18], [13, 14, 22, 23, 21], [1, 2, 13, 20, 23], [0, 23, 20, 14, 11, 12], [0, 1, 21, 20, 22]]
theorem checkedRing6040_6885 : ReverseStar.ringCheck adjRow6040 orders6040_6885 = true := by decide +kernel
noncomputable def orders6041_6886 : Rules.Star.Rows := [[14, 15, 18, 19, 20, 21, 22, 23], [2, 3, 4, 16, 15, 13, 23], [13, 14, 16, 17, 18], [4, 5, 17, 15, 14], [5, 6, 18, 15, 16], [6, 7, 19, 13, 15, 17], [7, 8, 20, 13, 18], [8, 9, 10, 21, 13, 19], [10, 11, 22, 13, 20], [0, 23, 13, 21, 11, 12], [0, 1, 2, 14, 13, 22]]
theorem checkedRing6041_6886 : ReverseStar.ringCheck adjRow6041 orders6041_6886 = true := by decide +kernel
noncomputable def orders6042_6887 : Rules.Star.Rows := [[5, 18, 14, 16, 15, 19, 20], [2, 23, 16, 13, 18, 3], [0, 12, 11, 22, 19, 13, 16, 17], [13, 14, 23, 17, 15], [0, 15, 16, 23, 1], [3, 14, 13, 5, 4], [13, 15, 22, 21, 20], [5, 13, 19, 21, 7, 6], [7, 20, 19, 22, 9, 8], [9, 21, 19, 15, 11, 10], [1, 17, 16, 14, 2]]
theorem checkedRing6042_6887 : ReverseStar.ringCheck adjRow6042 orders6042_6887 = true := by decide +kernel
noncomputable def orders6043_6888 : Rules.Star.Rows := [[7, 8, 18, 16, 15, 14, 20, 21], [1, 2, 3, 23, 20, 13, 15], [0, 1, 14, 13, 16, 17], [13, 18, 19, 17, 15], [0, 15, 16, 19, 12], [8, 9, 10, 19, 16, 13], [10, 11, 12, 17, 16, 18], [13, 14, 23, 22, 21], [6, 7, 13, 20, 22], [5, 6, 21, 20, 23], [3, 4, 5, 22, 20, 14]]
theorem checkedRing6043_6888 : ReverseStar.ringCheck adjRow6043 orders6043_6888 = true := by decide +kernel
noncomputable def orders6044_6889 : Rules.Star.Rows := [[6, 7, 18, 16, 15, 14, 19], [2, 3, 4, 19, 13, 15, 20, 23], [13, 16, 17, 20, 14], [9, 17, 15, 13, 18], [9, 21, 20, 15, 16], [7, 8, 9, 16, 13], [4, 5, 6, 13, 14], [14, 15, 17, 21, 22, 23], [9, 10, 11, 22, 20, 17], [0, 23, 20, 21, 11, 12], [0, 1, 2, 14, 20, 22]]
theorem checkedRing6044_6889 : ReverseStar.ringCheck adjRow6044 orders6044_6889 = true := by decide +kernel
noncomputable def orders6045_6890 : Rules.Star.Rows := [[0, 12, 18, 17, 21, 14, 15, 19], [4, 20, 15, 13, 21, 6, 5], [13, 14, 20, 16, 19], [1, 19, 15, 20, 2], [13, 18, 23, 22, 21], [11, 23, 17, 13, 12], [0, 13, 15, 16, 1], [2, 16, 15, 14, 4, 3], [6, 14, 13, 17, 22, 7], [7, 21, 17, 23, 9, 8], [9, 22, 17, 18, 11, 10]]
theorem checkedRing6045_6890 : ReverseStar.ringCheck adjRow6045 orders6045_6890 = true := by decide +kernel
noncomputable def orders6046_6891 : Rules.Star.Rows := [[0, 12, 11, 23, 15, 16, 14, 20], [2, 20, 13, 16, 17, 3], [13, 23, 22, 21, 19, 18, 16], [13, 15, 18, 17, 14], [3, 14, 16, 18, 4], [4, 17, 16, 15, 19], [4, 18, 15, 21, 5], [0, 13, 14, 2, 1], [5, 19, 15, 22, 7, 6], [7, 21, 15, 23, 9, 8], [9, 22, 15, 13, 11, 10]]
theorem checkedRing6046_6891 : ReverseStar.ringCheck adjRow6046 orders6046_6891 = true := by decide +kernel
noncomputable def orders6047_6892 : Rules.Star.Rows := [[14, 15, 18, 19, 20, 21, 22, 23], [2, 3, 4, 16, 15, 13, 23], [13, 14, 16, 17, 18], [4, 5, 17, 15, 14], [5, 6, 18, 15, 16], [6, 7, 19, 13, 15, 17], [7, 8, 20, 13, 18], [8, 9, 21, 13, 19], [9, 10, 11, 22, 13, 20], [0, 23, 13, 21, 11, 12], [0, 1, 2, 14, 13, 22]]
theorem checkedRing6047_6892 : ReverseStar.ringCheck adjRow6047 orders6047_6892 = true := by decide +kernel
noncomputable def orders6048_6893 : Rules.Star.Rows := [[2, 3, 4, 16, 15, 14, 18, 17], [13, 15, 19, 22, 18], [13, 16, 20, 19, 14], [4, 5, 6, 20, 15, 13], [1, 2, 13, 18, 21], [10, 23, 21, 17, 13, 14, 22], [8, 22, 14, 15, 20], [6, 7, 8, 19, 15, 16], [0, 1, 17, 18, 23, 12], [8, 9, 10, 18, 14, 19], [10, 11, 12, 21, 18]]
theorem checkedRing6048_6893 : ReverseStar.ringCheck adjRow6048 orders6048_6893 = true := by decide +kernel
noncomputable def orders6049_6894 : Rules.Star.Rows := [[5, 6, 18, 19, 14, 15, 16, 17], [13, 19, 23, 20, 15], [13, 14, 20, 21, 16], [1, 22, 17, 13, 15, 21], [3, 4, 5, 13, 16, 22], [6, 7, 8, 19, 13], [8, 9, 10, 23, 14, 13, 18], [12, 21, 15, 14, 23], [0, 1, 16, 15, 20, 12], [1, 2, 3, 17, 16], [10, 11, 12, 20, 14, 19]]
theorem checkedRing6049_6894 : ReverseStar.ringCheck adjRow6049 orders6049_6894 = true := by decide +kernel
noncomputable def orders6050_6895 : Rules.Star.Rows := [[7, 8, 18, 16, 15, 21, 22], [0, 1, 24, 23, 21, 14, 16, 17], [14, 18, 19, 20, 17, 15], [0, 15, 16, 20, 12, 13], [8, 9, 19, 16, 14], [9, 10, 11, 20, 16, 18], [11, 12, 17, 16, 19], [5, 22, 14, 15, 23], [5, 6, 7, 14, 21], [3, 4, 5, 21, 15, 24], [1, 2, 3, 23, 15]]
theorem checkedRing6050_6895 : ReverseStar.ringCheck adjRow6050 orders6050_6895 = true := by decide +kernel
noncomputable def orders6051_6896 : Rules.Star.Rows := [[11, 12, 22, 15, 16, 18, 20], [4, 21, 19, 16, 14, 22, 23, 24], [14, 15, 19, 17, 18], [7, 8, 18, 16, 19], [8, 9, 20, 14, 16, 17], [6, 7, 17, 16, 15, 21], [9, 10, 11, 14, 18], [4, 5, 6, 19, 15], [0, 23, 15, 14, 12, 13], [0, 1, 2, 24, 15, 22], [2, 3, 4, 15, 23]]
theorem checkedRing6051_6896 : ReverseStar.ringCheck adjRow6051 orders6051_6896 = true := by decide +kernel
noncomputable def orders6052_6897 : Rules.Star.Rows := [[7, 8, 9, 19, 18, 17, 16, 15], [6, 7, 14, 16, 20], [14, 17, 21, 20, 15], [2, 3, 21, 16, 14, 18], [1, 2, 17, 14, 19, 22], [9, 10, 24, 23, 22, 18, 14], [5, 6, 15, 16, 21], [3, 4, 5, 20, 16, 17], [0, 1, 18, 19, 23, 13], [12, 13, 22, 19, 24], [10, 11, 12, 23, 19]]
theorem checkedRing6052_6897 : ReverseStar.ringCheck adjRow6052 orders6052_6897 = true := by decide +kernel
noncomputable def orders6053_6898 : Rules.Star.Rows := [[0, 1, 22, 21, 19, 17, 15, 16], [11, 12, 16, 14, 17, 18, 20], [0, 14, 15, 12, 13], [7, 8, 18, 15, 14, 19], [8, 9, 20, 15, 17], [6, 7, 17, 14, 21, 23], [9, 10, 11, 15, 18], [14, 22, 24, 23, 19], [1, 2, 3, 24, 21, 14], [5, 6, 19, 21, 24], [3, 4, 5, 23, 21, 22]]
theorem checkedRing6053_6898 : ReverseStar.ringCheck adjRow6053 orders6053_6898 = true := by decide +kernel
noncomputable def orders6054_6899 : Rules.Star.Rows := [[4, 5, 6, 18, 17, 15, 16, 19], [14, 17, 24, 21, 23, 22, 16], [1, 2, 19, 14, 15, 22], [10, 24, 15, 14, 18, 20], [6, 7, 8, 20, 17, 14], [2, 3, 4, 14, 16], [8, 9, 10, 17, 18], [12, 13, 23, 15, 24], [0, 1, 16, 15, 23], [0, 22, 15, 21, 13], [10, 11, 12, 21, 15, 17]]
theorem checkedRing6054_6899 : ReverseStar.ringCheck adjRow6054 orders6054_6899 = true := by decide +kernel
noncomputable def orders6055_6900 : Rules.Star.Rows := [[8, 19, 16, 15, 17, 18, 20], [0, 17, 14, 16, 21, 24, 2, 1], [6, 22, 21, 15, 14, 19], [0, 13, 12, 18, 14, 15], [10, 20, 14, 17, 12, 11], [6, 16, 14, 8, 7], [8, 14, 18, 10, 9], [15, 16, 22, 23, 24], [5, 23, 21, 16, 6], [4, 24, 21, 22, 5], [2, 15, 21, 23, 4, 3]]
theorem checkedRing6055_6900 : ReverseStar.ringCheck adjRow6055 orders6055_6900 = true := by decide +kernel
noncomputable def orders6056_6901 : Rules.Star.Rows := [[3, 4, 20, 15, 17, 16, 23, 24], [6, 7, 18, 17, 14, 20], [0, 23, 14, 17, 21, 22, 13], [14, 15, 18, 19, 21, 16], [7, 8, 9, 19, 17, 15], [9, 10, 11, 21, 17, 18], [4, 5, 6, 15, 14], [11, 22, 16, 17, 19], [11, 12, 13, 16, 21], [0, 1, 24, 14, 16], [1, 2, 3, 14, 23]]
theorem checkedRing6056_6901 : ReverseStar.ringCheck adjRow6056 orders6056_6901 = true := by decide +kernel
noncomputable def orders6058_6902 : Rules.Star.Rows := [[6, 7, 8, 16, 15, 19, 18, 17], [14, 16, 20, 22, 19], [8, 9, 10, 20, 15, 14], [4, 5, 6, 14, 18, 21], [1, 2, 21, 17, 14, 19], [1, 18, 14, 15, 22, 24, 23], [10, 11, 22, 15, 16], [2, 3, 4, 17, 18], [11, 24, 19, 15, 20], [0, 1, 19, 24, 13], [11, 12, 13, 23, 19, 22]]
theorem checkedRing6058_6902 : ReverseStar.ringCheck adjRow6058 orders6058_6902 = true := by decide +kernel
noncomputable def orders6059_6903 : Rules.Star.Rows := [[8, 9, 18, 19, 20, 15, 16, 17], [3, 21, 16, 14, 20], [14, 15, 21, 22, 17], [6, 7, 8, 14, 16, 22], [9, 10, 11, 19, 14], [11, 24, 23, 20, 14, 18], [1, 2, 3, 15, 14, 19, 23], [3, 4, 22, 16, 15], [4, 5, 6, 17, 16, 21], [0, 1, 20, 19, 24, 13], [11, 12, 13, 23, 19]]
theorem checkedRing6059_6903 : ReverseStar.ringCheck adjRow6059 orders6059_6903 = true := by decide +kernel
noncomputable def orders6061_6904 : Rules.Star.Rows := [[3, 22, 21, 15, 17, 16, 23, 24], [6, 7, 18, 17, 14, 21], [0, 23, 14, 17, 20, 12, 13], [14, 15, 18, 19, 20, 16], [7, 8, 9, 19, 17, 15], [9, 10, 11, 20, 17, 18], [11, 12, 16, 17, 19], [5, 6, 15, 14, 22], [3, 4, 5, 21, 14], [0, 1, 24, 14, 16], [1, 2, 3, 14, 23]]
theorem checkedRing6061_6904 : ReverseStar.ringCheck adjRow6061 orders6061_6904 = true := by decide +kernel
noncomputable def orders6064_6905 : Rules.Star.Rows := [[3, 4, 22, 15, 17, 18, 16, 23], [6, 7, 21, 17, 14, 22], [0, 24, 23, 14, 18, 12, 13], [14, 15, 21, 19, 20, 18], [12, 16, 14, 17, 20], [9, 10, 20, 17, 21], [10, 11, 12, 18, 17, 19], [7, 8, 9, 19, 17, 15], [4, 5, 6, 15, 14], [2, 3, 14, 16, 24], [0, 1, 2, 23, 16]]
theorem checkedRing6064_6905 : ReverseStar.ringCheck adjRow6064 orders6064_6905 = true := by decide +kernel
noncomputable def orders6065_6906 : Rules.Star.Rows := [[15, 16, 17, 18, 19, 22, 21, 20], [7, 16, 14, 20, 23, 9, 8], [6, 17, 14, 15, 7], [4, 18, 14, 16, 6, 5], [3, 19, 14, 17, 4], [3, 24, 22, 14, 18], [11, 23, 15, 14, 21, 12], [0, 13, 12, 20, 14, 22], [0, 21, 14, 19, 24, 1], [9, 15, 20, 11, 10], [1, 22, 19, 3, 2]]
theorem checkedRing6065_6906 : ReverseStar.ringCheck adjRow6065 orders6065_6906 = true := by decide +kernel
noncomputable def orders6066_6907 : Rules.Star.Rows := [[4, 5, 20, 15, 16, 23, 24], [14, 20, 21, 22, 18, 19, 17, 16], [0, 23, 14, 15, 17, 13], [12, 13, 16, 15, 19], [9, 10, 19, 15, 22], [10, 11, 12, 17, 15, 18], [5, 6, 21, 15, 14], [6, 7, 22, 15, 20], [7, 8, 9, 18, 15, 21], [0, 1, 2, 24, 14, 16], [2, 3, 4, 14, 23]]
theorem checkedRing6066_6907 : ReverseStar.ringCheck adjRow6066 orders6066_6907 = true := by decide +kernel
noncomputable def orders6067_6908 : Rules.Star.Rows := [[3, 4, 5, 17, 16, 15, 20, 21], [9, 10, 22, 20, 14, 16, 19], [14, 17, 18, 19, 15], [5, 6, 18, 16, 14], [6, 7, 19, 16, 17], [7, 8, 9, 15, 16, 18], [12, 23, 21, 14, 15, 22], [2, 3, 14, 20, 23, 24], [10, 11, 12, 20, 15], [0, 24, 21, 20, 12, 13], [0, 1, 2, 21, 23]]
theorem checkedRing6067_6908 : ReverseStar.ringCheck adjRow6067 orders6067_6908 = true := by decide +kernel
noncomputable def orders6068_6909 : Rules.Star.Rows := [[7, 8, 9, 21, 20, 17, 16, 15], [5, 6, 7, 14, 16, 18, 19], [2, 18, 15, 14, 17, 24], [14, 20, 22, 23, 24, 16], [2, 3, 19, 15, 16], [3, 4, 5, 15, 18], [11, 22, 17, 14, 21], [9, 10, 11, 20, 14], [11, 12, 23, 17, 20], [0, 24, 17, 22, 12, 13], [0, 1, 2, 16, 17, 23]]
theorem checkedRing6068_6909 : ReverseStar.ringCheck adjRow6068 orders6068_6909 = true := by decide +kernel
noncomputable def orders6069_6910 : Rules.Star.Rows := [[0, 13, 20, 19, 16, 15, 21], [6, 22, 21, 14, 16, 18, 8, 7], [14, 19, 17, 18, 15], [9, 18, 16, 19, 10], [8, 15, 16, 17, 9], [10, 17, 16, 14, 20, 11], [11, 19, 14, 13, 12], [0, 14, 15, 22, 23, 24], [4, 23, 21, 15, 6, 5], [2, 24, 21, 22, 4, 3], [0, 21, 23, 2, 1]]
theorem checkedRing6069_6910 : ReverseStar.ringCheck adjRow6069 orders6069_6910 = true := by decide +kernel
noncomputable def orders6070_6911 : Rules.Star.Rows := [[0, 1, 2, 20, 19, 18, 23, 15], [0, 14, 23, 16, 24, 17, 13], [9, 10, 24, 15, 23], [11, 12, 13, 15, 24], [8, 23, 14, 19, 22], [14, 20, 21, 22, 18], [2, 3, 4, 21, 19, 14], [4, 5, 6, 22, 19, 20], [6, 7, 8, 18, 19, 21], [8, 9, 16, 15, 14, 18], [10, 11, 17, 15, 16]]
theorem checkedRing6070_6911 : ReverseStar.ringCheck adjRow6070 orders6070_6911 = true := by decide +kernel
noncomputable def orders6072_6912 : Rules.Star.Rows := [[3, 4, 20, 15, 16, 23, 24], [14, 20, 21, 22, 18, 19, 17, 16], [0, 23, 14, 15, 17, 13], [12, 13, 16, 15, 19], [9, 10, 19, 15, 22], [10, 11, 12, 17, 15, 18], [4, 5, 21, 15, 14], [5, 6, 7, 22, 15, 20], [7, 8, 9, 18, 15, 21], [0, 1, 24, 14, 16], [1, 2, 3, 14, 23]]
theorem checkedRing6072_6912 : ReverseStar.ringCheck adjRow6072 orders6072_6912 = true := by decide +kernel
noncomputable def orders6073_6913 : Rules.Star.Rows := [[6, 19, 17, 16, 15, 24, 23], [0, 1, 2, 24, 14, 16, 18, 20], [14, 17, 21, 22, 18, 15], [8, 9, 21, 16, 14, 19], [11, 12, 20, 15, 16, 22], [6, 7, 8, 17, 14], [0, 15, 18, 12, 13], [9, 10, 22, 16, 17], [10, 11, 18, 16, 21], [4, 5, 6, 14, 24], [2, 3, 4, 23, 14, 15]]
theorem checkedRing6073_6913 : ReverseStar.ringCheck adjRow6073 orders6073_6913 = true := by decide +kernel
noncomputable def orders6074_6914 : Rules.Star.Rows := [[9, 10, 21, 20, 19, 17, 15, 16], [5, 6, 7, 16, 14, 17, 18], [7, 8, 9, 14, 15], [3, 18, 15, 14, 19], [3, 4, 5, 15, 17], [2, 3, 17, 14, 20, 24], [14, 21, 22, 23, 24, 19], [10, 11, 12, 22, 20, 14], [12, 13, 23, 20, 21], [0, 24, 20, 22, 13], [0, 1, 2, 19, 20, 23]]
theorem checkedRing6074_6914 : ReverseStar.ringCheck adjRow6074 orders6074_6914 = true := by decide +kernel
noncomputable def orders6075_6915 : Rules.Star.Rows := [[15, 16, 18, 19, 20, 21, 22, 23], [10, 17, 16, 14, 23, 12, 11], [7, 18, 14, 15, 17, 8], [8, 16, 15, 10, 9], [6, 19, 14, 16, 7], [4, 20, 14, 18, 6, 5], [3, 21, 14, 19, 4], [2, 24, 22, 14, 20, 3], [0, 13, 23, 14, 21, 24], [12, 15, 14, 22, 13], [0, 22, 21, 2, 1]]
theorem checkedRing6075_6915 : ReverseStar.ringCheck adjRow6075 orders6075_6915 = true := by decide +kernel
noncomputable def orders6077_6916 : Rules.Star.Rows := [[0, 13, 24, 23, 22, 21, 15, 16], [14, 21, 20, 19, 18, 17, 16], [0, 14, 15, 17, 1], [1, 16, 15, 18, 3, 2], [3, 17, 15, 19, 4], [4, 18, 15, 20, 5], [5, 19, 15, 21, 7, 6], [7, 20, 15, 14, 22, 8], [8, 21, 14, 23, 9], [9, 22, 14, 24, 11, 10], [11, 23, 14, 13, 12]]
theorem checkedRing6077_6916 : ReverseStar.ringCheck adjRow6077 orders6077_6916 = true := by decide +kernel
noncomputable def orders6078_6917 : Rules.Star.Rows := [[15, 16, 23, 19, 18, 24, 17], [4, 5, 6, 16, 14, 17, 20, 21], [6, 7, 8, 23, 14, 15], [0, 20, 15, 14, 24, 13], [11, 12, 24, 14, 19], [10, 11, 18, 14, 23], [0, 22, 21, 15, 17], [2, 3, 4, 15, 20, 22], [0, 1, 2, 21, 20], [8, 9, 10, 19, 14, 16], [12, 13, 17, 14, 18]]
theorem checkedRing6078_6917 : ReverseStar.ringCheck adjRow6078 orders6078_6917 = true := by decide +kernel
noncomputable def orders6079_6918 : Rules.Star.Rows := [[7, 8, 18, 16, 15, 21, 22], [0, 1, 24, 23, 21, 14, 16, 17], [14, 18, 19, 20, 17, 15], [0, 15, 16, 20, 12, 13], [8, 9, 10, 19, 16, 14], [10, 11, 20, 16, 18], [11, 12, 17, 16, 19], [5, 22, 14, 15, 23], [5, 6, 7, 14, 21], [3, 4, 5, 21, 15, 24], [1, 2, 3, 23, 15]]
theorem checkedRing6079_6918 : ReverseStar.ringCheck adjRow6079 orders6079_6918 = true := by decide +kernel
end DFlat.Cartwheel.Cover
