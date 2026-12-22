import ReverseStar
import AdjProbeRows63
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders4032_5042 : Rules.Star.Rows := [[2, 15, 16, 17, 18, 19, 20], [2, 3, 4, 16, 14], [4, 5, 21, 17, 14, 15], [7, 8, 9, 18, 14, 16, 21], [9, 10, 19, 14, 17], [10, 11, 23, 22, 20, 14, 18], [1, 2, 14, 19, 22], [5, 6, 7, 17, 16], [0, 1, 20, 19, 23, 13], [11, 12, 13, 22, 19]]
theorem checkedRing4032_5042 : ReverseStar.ringCheck adjRow4032 orders4032_5042 = true := by decide +kernel
noncomputable def orders4033_5043 : Rules.Star.Rows := [[6, 7, 8, 18, 17, 16, 15], [4, 5, 6, 14, 16, 19, 22], [1, 19, 15, 14, 17, 20], [13, 20, 16, 14, 18, 21], [8, 9, 10, 23, 21, 17, 14], [1, 2, 22, 15, 16], [0, 1, 16, 17, 13], [12, 13, 17, 18, 23], [2, 3, 4, 15, 19], [10, 11, 12, 21, 18]]
theorem checkedRing4033_5043 : ReverseStar.ringCheck adjRow4033 orders4033_5043 = true := by decide +kernel
noncomputable def orders4034_5044 : Rules.Star.Rows := [[9, 15, 16, 17, 18, 19, 20], [7, 16, 14, 9, 8], [5, 21, 17, 14, 15, 7, 6], [2, 18, 14, 16, 21, 3], [1, 19, 14, 17, 2], [0, 13, 22, 20, 14, 18, 1], [9, 14, 19, 22, 23, 10], [3, 17, 16, 5, 4], [12, 23, 20, 19, 13], [10, 20, 22, 12, 11]]
theorem checkedRing4034_5044 : ReverseStar.ringCheck adjRow4034 orders4034_5044 = true := by decide +kernel
noncomputable def orders4035_5045 : Rules.Star.Rows := [[2, 3, 19, 18, 17, 16, 15], [1, 2, 14, 16, 20], [11, 23, 20, 15, 14, 17, 21], [9, 21, 16, 14, 18, 22], [5, 6, 7, 22, 17, 14, 19], [3, 4, 5, 18, 14], [0, 1, 15, 16, 23, 13], [9, 10, 11, 16, 17], [7, 8, 9, 17, 18], [11, 12, 13, 20, 16]]
theorem checkedRing4035_5045 : ReverseStar.ringCheck adjRow4035 orders4035_5045 = true := by decide +kernel
noncomputable def orders4036_5046 : Rules.Star.Rows := [[12, 13, 16, 17, 18, 19, 15], [11, 12, 14, 19, 21], [0, 1, 20, 17, 14, 13], [4, 5, 18, 14, 16, 20, 22], [5, 6, 7, 19, 14, 17], [7, 8, 23, 21, 15, 14, 18], [1, 2, 22, 17, 16], [10, 11, 15, 19, 23], [2, 3, 4, 17, 20], [8, 9, 10, 21, 19]]
theorem checkedRing4036_5046 : ReverseStar.ringCheck adjRow4036 orders4036_5046 = true := by decide +kernel
noncomputable def orders4037_5047 : Rules.Star.Rows := [[3, 4, 22, 16, 15, 17, 20], [10, 11, 17, 14, 16], [9, 10, 15, 14, 22, 18, 19], [11, 12, 23, 21, 20, 14, 15], [6, 7, 19, 16, 22], [7, 8, 9, 16, 18], [1, 2, 3, 14, 17, 21], [0, 1, 20, 17, 23], [4, 5, 6, 18, 16, 14], [0, 21, 17, 12, 13]]
theorem checkedRing4037_5047 : ReverseStar.ringCheck adjRow4037 orders4037_5047 = true := by decide +kernel
noncomputable def orders4038_5048 : Rules.Star.Rows := [[2, 3, 18, 17, 16, 15, 19], [10, 21, 19, 14, 16], [8, 9, 10, 15, 14, 17], [6, 7, 8, 16, 14, 18, 20], [3, 4, 20, 17, 14], [1, 2, 14, 15, 21, 23, 22], [4, 5, 6, 17, 18], [10, 11, 23, 19, 15], [0, 1, 19, 23, 13], [11, 12, 13, 22, 19, 21]]
theorem checkedRing4038_5048 : ReverseStar.ringCheck adjRow4038 orders4038_5048 = true := by decide +kernel
noncomputable def orders4039_5049 : Rules.Star.Rows := [[5, 16, 15, 20, 19, 18, 17], [1, 20, 14, 16, 21], [3, 21, 15, 14, 5, 4], [5, 14, 18, 7, 6], [7, 17, 14, 19, 22, 9, 8], [11, 22, 18, 14, 20, 23], [0, 13, 23, 19, 14, 15, 1], [1, 15, 16, 3, 2], [9, 18, 19, 11, 10], [11, 19, 20, 13, 12]]
theorem checkedRing4039_5049 : ReverseStar.ringCheck adjRow4039 orders4039_5049 = true := by decide +kernel
noncomputable def orders4040_5050 : Rules.Star.Rows := [[7, 8, 15, 16, 17, 18, 19], [8, 9, 20, 16, 14], [11, 23, 21, 17, 14, 15, 20], [1, 2, 18, 14, 16, 21], [2, 3, 4, 22, 19, 14, 17], [6, 7, 14, 18, 22], [9, 10, 11, 16, 15], [0, 1, 17, 16, 23, 13], [4, 5, 6, 19, 18], [11, 12, 13, 21, 16]]
theorem checkedRing4040_5050 : ReverseStar.ringCheck adjRow4040 orders4040_5050 = true := by decide +kernel
noncomputable def orders4041_5051 : Rules.Star.Rows := [[3, 4, 5, 20, 19, 17, 15], [2, 3, 14, 17, 18, 16, 23], [0, 23, 15, 18, 21, 22, 13], [8, 9, 18, 15, 14, 19], [9, 10, 21, 16, 15, 17], [7, 8, 17, 14, 20], [5, 6, 7, 19, 14], [10, 11, 22, 16, 18], [11, 12, 13, 16, 21], [0, 1, 2, 15, 16]]
theorem checkedRing4041_5051 : ReverseStar.ringCheck adjRow4041 orders4041_5051 = true := by decide +kernel
noncomputable def orders4042_5052 : Rules.Star.Rows := [[5, 6, 23, 20, 15, 18, 19], [2, 18, 14, 20, 21, 16, 17], [0, 17, 15, 21, 22, 12, 13], [0, 1, 2, 15, 16], [2, 3, 19, 14, 15], [3, 4, 5, 14, 18], [8, 9, 21, 15, 14, 23], [9, 10, 22, 16, 15, 20], [10, 11, 12, 16, 21], [6, 7, 8, 20, 14]]
theorem checkedRing4042_5052 : ReverseStar.ringCheck adjRow4042 orders4042_5052 = true := by decide +kernel
noncomputable def orders4043_5053 : Rules.Star.Rows := [[9, 15, 16, 17, 18, 19, 20], [9, 10, 11, 16, 14], [11, 23, 21, 17, 14, 15], [1, 2, 3, 18, 14, 16, 21], [3, 22, 19, 14, 17], [5, 6, 7, 20, 14, 18, 22], [7, 8, 9, 14, 19], [0, 1, 17, 16, 23, 13], [3, 4, 5, 19, 18], [11, 12, 13, 21, 16]]
theorem checkedRing4043_5053 : ReverseStar.ringCheck adjRow4043 orders4043_5053 = true := by decide +kernel
noncomputable def orders4044_5054 : Rules.Star.Rows := [[13, 15, 16, 17, 18, 19, 20], [0, 1, 16, 14, 13], [1, 2, 21, 17, 14, 15], [4, 22, 18, 14, 16, 21], [6, 7, 8, 19, 14, 17, 22], [8, 9, 10, 23, 20, 14, 18], [12, 13, 14, 19, 23], [2, 3, 4, 17, 16], [4, 5, 6, 18, 17], [10, 11, 12, 20, 19]]
theorem checkedRing4044_5054 : ReverseStar.ringCheck adjRow4044 orders4044_5054 = true := by decide +kernel
noncomputable def orders4045_5055 : Rules.Star.Rows := [[5, 6, 20, 15, 18, 19, 22], [1, 18, 14, 20, 21, 16, 17], [10, 11, 12, 23, 17, 15, 21], [0, 1, 15, 16, 23], [1, 2, 19, 14, 15], [2, 3, 22, 14, 18], [6, 7, 8, 21, 15, 14], [8, 9, 10, 16, 15, 20], [3, 4, 5, 14, 19], [0, 17, 16, 12, 13]]
theorem checkedRing4045_5055 : ReverseStar.ringCheck adjRow4045 orders4045_5055 = true := by decide +kernel
noncomputable def orders4046_5056 : Rules.Star.Rows := [[0, 17, 16, 19, 15, 20, 18], [6, 7, 23, 22, 20, 14, 19], [3, 4, 5, 19, 14, 17, 21], [0, 1, 21, 16, 14], [0, 14, 20, 12, 13], [5, 6, 15, 14, 16], [11, 12, 18, 14, 15, 22], [1, 2, 3, 16, 17], [9, 10, 11, 20, 15, 23], [7, 8, 9, 22, 15]]
theorem checkedRing4046_5056 : ReverseStar.ringCheck adjRow4046 orders4046_5056 = true := by decide +kernel
noncomputable def orders4047_5057 : Rules.Star.Rows := [[4, 5, 15, 19, 18, 17, 16], [5, 6, 21, 19, 14], [2, 3, 4, 14, 17], [1, 2, 16, 14, 18, 20, 22], [10, 23, 20, 17, 14, 19], [8, 9, 10, 18, 14, 15, 21], [12, 13, 22, 17, 18, 23], [6, 7, 8, 19, 15], [0, 1, 17, 20, 13], [10, 11, 12, 20, 18]]
theorem checkedRing4047_5057 : ReverseStar.ringCheck adjRow4047 orders4047_5057 = true := by decide +kernel
noncomputable def orders4048_5058 : Rules.Star.Rows := [[2, 3, 16, 17, 18, 19, 15], [1, 2, 14, 19, 22], [3, 4, 5, 17, 14], [5, 6, 20, 18, 14, 16], [8, 9, 21, 19, 14, 17, 20], [11, 23, 22, 15, 14, 18, 21], [6, 7, 8, 18, 17], [9, 10, 11, 19, 18], [0, 1, 15, 19, 23, 13], [11, 12, 13, 22, 19]]
theorem checkedRing4048_5058 : ReverseStar.ringCheck adjRow4048 orders4048_5058 = true := by decide +kernel
noncomputable def orders4049_5059 : Rules.Star.Rows := [[1, 2, 17, 16, 15, 19, 18], [8, 9, 19, 14, 16], [7, 8, 15, 14, 17, 20], [2, 3, 4, 22, 20, 16, 14], [0, 1, 14, 19, 21, 13], [9, 10, 23, 21, 18, 14, 15], [6, 7, 16, 17, 22], [12, 13, 18, 19, 23], [4, 5, 6, 20, 17], [10, 11, 12, 21, 19]]
theorem checkedRing4049_5059 : ReverseStar.ringCheck adjRow4049 orders4049_5059 = true := by decide +kernel
noncomputable def orders4050_5060 : Rules.Star.Rows := [[5, 6, 21, 15, 17, 16, 19], [8, 9, 20, 22, 17, 14, 21], [2, 3, 19, 14, 17, 23, 18], [12, 23, 16, 14, 15, 22], [0, 1, 2, 16, 23], [3, 4, 5, 14, 16], [9, 10, 11, 22, 15], [6, 7, 8, 15, 14], [11, 12, 17, 15, 20], [0, 18, 16, 17, 12, 13]]
theorem checkedRing4050_5060 : ReverseStar.ringCheck adjRow4050 orders4050_5060 = true := by decide +kernel
noncomputable def orders4051_5061 : Rules.Star.Rows := [[6, 7, 8, 18, 17, 16, 15], [4, 5, 6, 14, 16, 19], [1, 22, 19, 15, 14, 17, 20], [13, 20, 16, 14, 18, 21], [8, 9, 10, 23, 21, 17, 14], [3, 4, 15, 16, 22], [0, 1, 16, 17, 13], [12, 13, 17, 18, 23], [1, 2, 3, 19, 16], [10, 11, 12, 21, 18]]
theorem checkedRing4051_5061 : ReverseStar.ringCheck adjRow4051 orders4051_5061 = true := by decide +kernel
noncomputable def orders4052_5062 : Rules.Star.Rows := [[6, 7, 8, 15, 18, 17, 16], [8, 9, 21, 18, 14], [4, 5, 6, 14, 17, 19, 22], [1, 19, 16, 14, 18, 20], [11, 23, 20, 17, 14, 15, 21], [1, 2, 22, 16, 17], [0, 1, 17, 18, 23, 13], [9, 10, 11, 18, 15], [2, 3, 4, 16, 19], [11, 12, 13, 20, 18]]
theorem checkedRing4052_5062 : ReverseStar.ringCheck adjRow4052 orders4052_5062 = true := by decide +kernel
noncomputable def orders4053_5063 : Rules.Star.Rows := [[2, 3, 17, 16, 15, 19, 18], [9, 19, 14, 16, 20], [5, 6, 7, 20, 15, 14, 17], [3, 4, 5, 16, 14], [1, 2, 14, 19, 21, 22], [9, 10, 23, 21, 18, 14, 15], [7, 8, 9, 15, 16], [12, 13, 22, 18, 19, 23], [0, 1, 18, 21, 13], [10, 11, 12, 21, 19]]
theorem checkedRing4053_5063 : ReverseStar.ringCheck adjRow4053 orders4053_5063 = true := by decide +kernel
noncomputable def orders4054_5064 : Rules.Star.Rows := [[6, 16, 15, 14, 13, 17, 18], [0, 11, 10, 21, 17, 12, 14], [0, 13, 12, 15, 22, 2, 1], [12, 16, 19, 22, 14], [5, 19, 15, 12, 6], [12, 13, 21, 20, 18], [6, 12, 17, 20, 7], [4, 22, 15, 16, 5], [7, 18, 17, 21, 8], [8, 20, 17, 13, 10, 9], [2, 14, 15, 19, 4, 3]]
theorem checkedRing4054_5064 : ReverseStar.ringCheck adjRow4054 orders4054_5064 = true := by decide +kernel
noncomputable def orders4055_5065 : Rules.Star.Rows := [[8, 15, 14, 19, 18, 17, 16], [13, 15, 20, 22, 19], [6, 20, 14, 13, 8, 7], [8, 13, 17, 21, 23, 9], [0, 12, 21, 16, 13, 18, 1], [1, 17, 13, 19, 2], [2, 18, 13, 14, 22, 4, 3], [5, 22, 14, 15, 6], [11, 23, 16, 17, 12], [4, 19, 14, 20, 5], [9, 16, 21, 11, 10]]
theorem checkedRing4055_5065 : ReverseStar.ringCheck adjRow4055 orders4055_5065 = true := by decide +kernel
noncomputable def orders4056_5066 : Rules.Star.Rows := [[2, 17, 16, 15, 14, 19, 18], [13, 15, 20, 22, 19], [8, 20, 14, 13, 16, 9], [9, 15, 13, 17, 21, 23, 10], [1, 21, 16, 13, 2], [2, 13, 19, 4, 3], [4, 18, 13, 14, 22, 6, 5], [7, 22, 14, 15, 8], [0, 12, 23, 16, 17, 1], [6, 19, 14, 20, 7], [10, 16, 21, 12, 11]]
theorem checkedRing4056_5066 : ReverseStar.ringCheck adjRow4056 orders4056_5066 = true := by decide +kernel
noncomputable def orders4057_5067 : Rules.Star.Rows := [[4, 19, 16, 17, 15, 14, 20], [0, 1, 2, 20, 13, 15, 21], [9, 22, 21, 14, 13, 17, 23], [6, 7, 18, 17, 13, 19], [13, 16, 18, 23, 15], [7, 8, 23, 17, 16], [4, 5, 6, 16, 13], [2, 3, 4, 13, 14], [0, 14, 15, 22, 11, 12], [9, 10, 11, 21, 15], [8, 9, 15, 17, 18]]
theorem checkedRing4057_5067 : ReverseStar.ringCheck adjRow4057 orders4057_5067 = true := by decide +kernel
noncomputable def orders4058_5068 : Rules.Star.Rows := [[9, 15, 14, 19, 18, 17, 16], [1, 19, 13, 15, 20], [9, 10, 23, 20, 14, 13], [7, 8, 9, 13, 17], [5, 6, 7, 16, 13, 18, 21], [13, 19, 22, 21, 17], [1, 2, 3, 22, 18, 13, 14], [0, 1, 14, 15, 23, 12], [4, 5, 17, 18, 22], [3, 4, 21, 18, 19], [10, 11, 12, 20, 15]]
theorem checkedRing4058_5068 : ReverseStar.ringCheck adjRow4058 orders4058_5068 = true := by decide +kernel
noncomputable def orders4059_5069 : Rules.Star.Rows := [[8, 14, 15, 16, 17, 18, 19], [7, 20, 15, 13, 8], [13, 14, 20, 21, 16], [2, 17, 13, 15, 21, 4, 3], [1, 18, 13, 16, 2], [0, 12, 22, 19, 13, 17, 1], [8, 13, 18, 22, 23, 9], [6, 21, 15, 14, 7], [4, 16, 15, 20, 6, 5], [11, 23, 19, 18, 12], [9, 19, 22, 11, 10]]
theorem checkedRing4059_5069 : ReverseStar.ringCheck adjRow4059 orders4059_5069 = true := by decide +kernel
noncomputable def orders4062_5070 : Rules.Star.Rows := [[2, 15, 14, 19, 18, 17, 16], [13, 15, 20, 22, 19], [2, 3, 4, 20, 14, 13], [1, 2, 13, 17, 21], [9, 10, 23, 21, 16, 13, 18], [8, 9, 17, 13, 19], [6, 7, 8, 18, 13, 14, 22], [4, 5, 22, 14, 15], [0, 1, 16, 17, 23, 12], [5, 6, 19, 14, 20], [10, 11, 12, 21, 17]]
theorem checkedRing4062_5070 : ReverseStar.ringCheck adjRow4062 orders4062_5070 = true := by decide +kernel
noncomputable def orders4063_5071 : Rules.Star.Rows := [[8, 9, 17, 18, 14, 15, 16], [13, 18, 22, 19, 15], [4, 5, 6, 16, 13, 14, 19], [6, 7, 8, 13, 15], [9, 20, 23, 21, 18, 13], [1, 2, 22, 14, 13, 17, 21], [3, 4, 15, 14, 22], [9, 10, 11, 23, 17], [0, 1, 18, 17, 23, 12], [2, 3, 19, 14, 18], [11, 12, 21, 17, 20]]
theorem checkedRing4063_5071 : ReverseStar.ringCheck adjRow4063 orders4063_5071 = true := by decide +kernel
noncomputable def orders4064_5072 : Rules.Star.Rows := [[5, 6, 7, 18, 17, 16, 14], [3, 4, 5, 13, 16, 20, 15], [2, 3, 14, 20, 21, 22, 23], [13, 17, 19, 20, 14], [9, 19, 16, 13, 18], [7, 8, 9, 17, 13], [9, 10, 20, 16, 17], [10, 21, 15, 14, 16, 19], [10, 11, 22, 15, 20], [0, 23, 15, 21, 11, 12], [0, 1, 2, 15, 22]]
theorem checkedRing4064_5072 : ReverseStar.ringCheck adjRow4064 orders4064_5072 = true := by decide +kernel
noncomputable def orders4065_5073 : Rules.Star.Rows := [[11, 12, 20, 19, 14, 15, 17], [5, 6, 7, 16, 15, 13, 19], [13, 14, 16, 18, 17], [7, 8, 9, 18, 15, 14], [10, 11, 13, 15, 18], [9, 10, 17, 15, 16], [4, 5, 14, 13, 20, 23], [0, 21, 22, 23, 19, 13, 12], [0, 1, 2, 22, 20], [2, 3, 23, 20, 21], [3, 4, 19, 20, 22]]
theorem checkedRing4065_5073 : ReverseStar.ringCheck adjRow4065 orders4065_5073 = true := by decide +kernel
noncomputable def orders4066_5074 : Rules.Star.Rows := [[10, 18, 16, 15, 14, 20, 21], [2, 23, 20, 13, 15, 4, 3], [4, 14, 13, 16, 19, 6, 5], [13, 18, 17, 19, 15], [8, 19, 16, 18, 9], [9, 17, 16, 13, 10], [6, 15, 16, 17, 8, 7], [0, 22, 21, 13, 14, 23], [10, 13, 20, 22, 11], [0, 12, 11, 21, 20], [0, 20, 14, 2, 1]]
theorem checkedRing4066_5074 : ReverseStar.ringCheck adjRow4066 orders4066_5074 = true := by decide +kernel
noncomputable def orders4068_5075 : Rules.Star.Rows := [[8, 17, 16, 15, 14, 19, 18], [1, 19, 13, 15, 20], [13, 16, 21, 20, 14], [4, 21, 15, 13, 17, 6, 5], [6, 16, 13, 8, 7], [8, 13, 19, 22, 23, 9], [0, 12, 22, 18, 13, 14, 1], [1, 14, 15, 21, 2], [2, 20, 15, 16, 4, 3], [11, 23, 18, 19, 12], [9, 18, 22, 11, 10]]
theorem checkedRing4068_5075 : ReverseStar.ringCheck adjRow4068 orders4068_5075 = true := by decide +kernel
noncomputable def orders4069_5076 : Rules.Star.Rows := [[10, 16, 15, 17, 20, 14, 21], [1, 22, 21, 13, 20, 3, 2], [6, 18, 17, 13, 16, 8, 7], [8, 15, 13, 10, 9], [13, 15, 18, 19, 20], [5, 19, 17, 15, 6], [4, 20, 17, 18, 5], [3, 14, 13, 17, 19, 4], [10, 13, 14, 22, 23, 11], [0, 23, 21, 14, 1], [0, 12, 11, 21, 22]]
theorem checkedRing4069_5076 : ReverseStar.ringCheck adjRow4069 orders4069_5076 = true := by decide +kernel
noncomputable def orders4070_5077 : Rules.Star.Rows := [[2, 17, 16, 15, 14, 19, 18], [13, 15, 20, 22, 19], [9, 20, 14, 13, 16], [9, 15, 13, 17, 21, 23, 10], [1, 21, 16, 13, 2], [2, 13, 19, 4, 3], [4, 18, 13, 14, 22, 6, 5], [8, 22, 14, 15, 9], [0, 12, 23, 16, 17, 1], [6, 19, 14, 20, 8, 7], [10, 16, 21, 12, 11]]
theorem checkedRing4070_5077 : ReverseStar.ringCheck adjRow4070 orders4070_5077 = true := by decide +kernel
noncomputable def orders4071_5078 : Rules.Star.Rows := [[9, 17, 15, 16, 14, 20, 21], [3, 4, 5, 23, 20, 13, 16], [0, 1, 16, 13, 17, 18, 19], [1, 2, 3, 14, 13, 15], [9, 10, 18, 15, 13], [10, 11, 19, 15, 17], [0, 15, 18, 11, 12], [13, 14, 23, 22, 21], [8, 9, 13, 20, 22], [7, 8, 21, 20, 23], [5, 6, 7, 22, 20, 14]]
theorem checkedRing4071_5078 : ReverseStar.ringCheck adjRow4071 orders4071_5078 = true := by decide +kernel
noncomputable def orders4072_5079 : Rules.Star.Rows := [[7, 14, 15, 16, 17, 18, 19], [6, 20, 15, 13, 7], [3, 16, 13, 14, 20, 4], [2, 21, 17, 13, 15, 3], [13, 16, 21, 22, 18], [9, 19, 13, 17, 22, 23, 10], [7, 13, 18, 9, 8], [4, 15, 14, 6, 5], [1, 22, 17, 16, 2], [0, 12, 23, 18, 17, 21, 1], [10, 18, 22, 12, 11]]
theorem checkedRing4072_5079 : ReverseStar.ringCheck adjRow4072 orders4072_5079 = true := by decide +kernel
noncomputable def orders4073_5080 : Rules.Star.Rows := [[8, 20, 19, 14, 16, 15, 21], [2, 18, 16, 13, 19, 4, 3], [0, 23, 22, 21, 13, 16, 17], [13, 14, 18, 17, 15], [0, 15, 16, 18, 1], [1, 17, 16, 14, 2], [4, 14, 13, 20, 6, 5], [6, 19, 13, 8, 7], [8, 13, 15, 22, 10, 9], [10, 21, 15, 23, 11], [0, 12, 11, 22, 15]]
theorem checkedRing4073_5080 : ReverseStar.ringCheck adjRow4073 orders4073_5080 = true := by decide +kernel
noncomputable def orders4074_5081 : Rules.Star.Rows := [[8, 9, 18, 16, 14, 15, 20], [0, 22, 21, 15, 13, 16, 19], [4, 5, 6, 20, 13, 14, 21], [13, 18, 17, 19, 14], [10, 11, 19, 16, 18], [9, 10, 17, 16, 13], [0, 14, 16, 17, 11, 12], [6, 7, 8, 13, 15], [3, 4, 15, 14, 22, 23], [0, 1, 23, 21, 14], [1, 2, 3, 21, 22]]
theorem checkedRing4074_5081 : ReverseStar.ringCheck adjRow4074 orders4074_5081 = true := by decide +kernel
noncomputable def orders4075_5082 : Rules.Star.Rows := [[2, 15, 14, 19, 18, 17, 16], [13, 15, 20, 22, 19], [2, 3, 20, 14, 13], [1, 2, 13, 17, 21], [9, 10, 23, 21, 16, 13, 18], [8, 9, 17, 13, 19], [6, 7, 8, 18, 13, 14, 22], [3, 4, 22, 14, 15], [0, 1, 16, 17, 23, 12], [4, 5, 6, 19, 14, 20], [10, 11, 12, 21, 17]]
theorem checkedRing4075_5082 : ReverseStar.ringCheck adjRow4075 orders4075_5082 = true := by decide +kernel
noncomputable def orders4076_5083 : Rules.Star.Rows := [[6, 7, 20, 16, 14, 15, 21], [0, 15, 13, 16, 17, 18, 12], [0, 1, 2, 22, 21, 13, 14], [13, 20, 19, 17, 14], [9, 10, 18, 14, 16, 19], [10, 11, 12, 14, 17], [8, 9, 17, 16, 20], [7, 8, 19, 16, 13], [5, 6, 13, 15, 22, 23], [2, 3, 23, 21, 15], [3, 4, 5, 21, 22]]
theorem checkedRing4076_5083 : ReverseStar.ringCheck adjRow4076 orders4076_5083 = true := by decide +kernel
noncomputable def orders4077_5084 : Rules.Star.Rows := [[4, 5, 6, 16, 17, 14, 15], [13, 17, 20, 18, 15], [3, 4, 13, 14, 18, 21, 22], [6, 7, 23, 19, 17, 13], [10, 11, 20, 14, 13, 16, 19], [12, 21, 15, 14, 20], [9, 10, 17, 16, 23], [11, 12, 18, 14, 17], [0, 1, 22, 15, 18, 12], [1, 2, 3, 15, 21], [7, 8, 9, 19, 16]]
theorem checkedRing4077_5084 : ReverseStar.ringCheck adjRow4077 orders4077_5084 = true := by decide +kernel
noncomputable def orders4078_5085 : Rules.Star.Rows := [[8, 9, 18, 17, 16, 15, 14], [7, 8, 13, 15, 19], [13, 16, 20, 19, 14], [1, 2, 22, 20, 15, 13, 17], [1, 16, 13, 18, 21], [9, 10, 23, 21, 17, 13], [6, 7, 14, 15, 20], [4, 5, 6, 19, 15, 16, 22], [0, 1, 17, 18, 23, 12], [2, 3, 4, 20, 16], [10, 11, 12, 21, 18]]
theorem checkedRing4078_5085 : ReverseStar.ringCheck adjRow4078 orders4078_5085 = true := by decide +kernel
noncomputable def orders4079_5086 : Rules.Star.Rows := [[3, 4, 15, 16, 17, 18, 14], [1, 2, 3, 13, 18], [4, 19, 20, 16, 13], [7, 8, 21, 17, 13, 15, 20], [13, 16, 21, 23, 22, 18], [0, 1, 14, 13, 17, 22, 12], [4, 5, 6, 20, 15], [6, 7, 16, 15, 19], [8, 9, 10, 23, 17, 16], [11, 12, 18, 17, 23], [10, 11, 22, 17, 21]]
theorem checkedRing4079_5086 : ReverseStar.ringCheck adjRow4079 orders4079_5086 = true := by decide +kernel
noncomputable def orders4080_5087 : Rules.Star.Rows := [[7, 14, 15, 16, 17, 18, 19], [6, 20, 15, 13, 7], [13, 14, 20, 21, 16], [1, 17, 13, 15, 21, 3, 2], [1, 22, 18, 13, 16], [9, 19, 13, 17, 22, 23, 10], [7, 13, 18, 9, 8], [5, 21, 15, 14, 6], [3, 16, 15, 20, 5, 4], [0, 12, 23, 18, 17, 1], [10, 18, 22, 12, 11]]
theorem checkedRing4080_5087 : ReverseStar.ringCheck adjRow4080 orders4080_5087 = true := by decide +kernel
noncomputable def orders4081_5088 : Rules.Star.Rows := [[8, 9, 19, 18, 17, 15, 16], [6, 16, 14, 17, 20, 21, 22], [6, 7, 8, 14, 15], [12, 20, 15, 14, 18], [11, 12, 17, 14, 19], [9, 10, 11, 18, 14], [0, 21, 15, 17, 12, 13], [0, 1, 24, 23, 22, 15, 20], [5, 6, 15, 21, 23], [3, 4, 5, 22, 21, 24], [1, 2, 3, 23, 21]]
theorem checkedRing4081_5088 : ReverseStar.ringCheck adjRow4081 orders4081_5088 = true := by decide +kernel
noncomputable def orders4082_5089 : Rules.Star.Rows := [[9, 18, 17, 16, 15, 20, 19], [3, 22, 20, 14, 16], [1, 2, 3, 15, 14, 17], [1, 16, 14, 18, 21, 24, 23], [9, 10, 21, 17, 14], [7, 8, 9, 14, 20], [5, 6, 7, 19, 14, 15, 22], [10, 11, 12, 24, 17, 18], [3, 4, 5, 20, 15], [0, 1, 17, 24, 13], [12, 13, 23, 17, 21]]
theorem checkedRing4082_5089 : ReverseStar.ringCheck adjRow4082 orders4082_5089 = true := by decide +kernel
noncomputable def orders4083_5090 : Rules.Star.Rows := [[0, 1, 24, 23, 22, 21, 15], [0, 14, 21, 17, 16, 19, 13], [8, 9, 20, 19, 15, 17, 18], [6, 18, 16, 15, 21], [6, 7, 8, 16, 17], [11, 12, 13, 15, 16, 20], [9, 10, 11, 19, 16], [5, 6, 17, 15, 14, 22], [4, 5, 21, 14, 23], [3, 4, 22, 14, 24], [1, 2, 3, 23, 14]]
theorem checkedRing4083_5090 : ReverseStar.ringCheck adjRow4083 orders4083_5090 = true := by decide +kernel
noncomputable def orders4084_5091 : Rules.Star.Rows := [[2, 23, 15, 17, 18, 16, 24], [4, 5, 21, 20, 17, 14, 23], [0, 24, 14, 18, 19, 22, 13], [9, 18, 14, 15, 20], [9, 19, 16, 14, 17], [9, 10, 11, 22, 16, 18], [7, 8, 9, 17, 15, 21], [5, 6, 7, 20, 15], [11, 12, 13, 16, 19], [2, 3, 4, 15, 14], [0, 1, 2, 14, 16]]
theorem checkedRing4084_5091 : ReverseStar.ringCheck adjRow4084 orders4084_5091 = true := by decide +kernel
noncomputable def orders4085_5092 : Rules.Star.Rows := [[9, 10, 19, 18, 17, 16, 15], [7, 8, 9, 14, 16], [7, 15, 14, 17, 20], [2, 3, 22, 20, 16, 14, 18], [2, 17, 14, 19, 21], [10, 11, 24, 23, 21, 18, 14], [5, 6, 7, 16, 17, 22], [1, 2, 18, 19, 23], [3, 4, 5, 20, 17], [0, 1, 21, 19, 24, 13], [11, 12, 13, 23, 19]]
theorem checkedRing4085_5092 : ReverseStar.ringCheck adjRow4085 orders4085_5092 = true := by decide +kernel
noncomputable def orders4087_5093 : Rules.Star.Rows := [[3, 16, 15, 22, 24, 18, 19], [9, 22, 14, 16, 20, 21, 10], [2, 17, 23, 20, 15, 14, 3], [0, 23, 16, 2, 1], [5, 19, 14, 24, 6], [3, 14, 18, 5, 4], [12, 21, 15, 16, 23], [10, 15, 20, 12, 11], [8, 24, 14, 15, 9], [0, 13, 12, 20, 16, 17], [6, 18, 14, 22, 8, 7]]
theorem checkedRing4087_5093 : ReverseStar.ringCheck adjRow4087 orders4087_5093 = true := by decide +kernel
noncomputable def orders4088_5094 : Rules.Star.Rows := [[2, 3, 17, 16, 15, 19, 18], [9, 22, 19, 14, 16], [8, 9, 15, 14, 17, 20], [3, 4, 5, 23, 20, 16, 14], [1, 2, 14, 19, 21], [11, 24, 21, 18, 14, 15, 22], [7, 8, 16, 17, 23], [0, 1, 18, 19, 24, 13], [9, 10, 11, 19, 15], [5, 6, 7, 20, 17], [11, 12, 13, 21, 19]]
theorem checkedRing4088_5094 : ReverseStar.ringCheck adjRow4088 orders4088_5094 = true := by decide +kernel
noncomputable def orders4089_5095 : Rules.Star.Rows := [[2, 3, 18, 17, 16, 15, 19], [10, 22, 19, 14, 16], [10, 15, 14, 17, 20], [7, 8, 20, 16, 14, 18, 21], [3, 4, 5, 21, 17, 14], [1, 2, 14, 15, 22, 24, 23], [8, 9, 10, 16, 17], [5, 6, 7, 17, 18], [10, 11, 12, 24, 19, 15], [0, 1, 19, 24, 13], [12, 13, 23, 19, 22]]
theorem checkedRing4089_5095 : ReverseStar.ringCheck adjRow4089 orders4089_5095 = true := by decide +kernel
noncomputable def orders4090_5096 : Rules.Star.Rows := [[0, 13, 12, 20, 18, 15, 16], [7, 21, 16, 14, 18, 19, 23], [0, 14, 15, 21, 22, 24, 17], [0, 16, 24, 2, 1], [10, 19, 15, 14, 20], [9, 23, 15, 18, 10], [10, 18, 14, 12, 11], [5, 22, 16, 15, 7, 6], [4, 24, 16, 21, 5], [7, 15, 19, 9, 8], [2, 17, 16, 22, 4, 3]]
theorem checkedRing4090_5096 : ReverseStar.ringCheck adjRow4090 orders4090_5096 = true := by decide +kernel
noncomputable def orders4091_5097 : Rules.Star.Rows := [[3, 16, 15, 20, 19, 18, 17], [1, 22, 20, 14, 16], [1, 15, 14, 3, 2], [3, 14, 18, 21, 4], [8, 23, 21, 17, 14, 19, 9], [9, 18, 14, 20, 10], [10, 19, 14, 15, 22, 24, 11], [4, 17, 18, 23, 6, 5], [0, 13, 24, 20, 15, 1], [6, 21, 18, 8, 7], [11, 20, 22, 13, 12]]
theorem checkedRing4091_5097 : ReverseStar.ringCheck adjRow4091 orders4091_5097 = true := by decide +kernel
noncomputable def orders4092_5098 : Rules.Star.Rows := [[6, 7, 21, 20, 19, 18, 15], [6, 14, 18, 17, 16, 22, 23], [0, 1, 2, 24, 22, 15, 17], [0, 16, 15, 18, 13], [12, 13, 17, 15, 14, 19], [11, 12, 18, 14, 20], [9, 10, 11, 19, 14, 21], [7, 8, 9, 20, 14], [4, 23, 15, 16, 24], [4, 5, 6, 15, 22], [2, 3, 4, 22, 16]]
theorem checkedRing4092_5098 : ReverseStar.ringCheck adjRow4092 orders4092_5098 = true := by decide +kernel
noncomputable def orders4093_5099 : Rules.Star.Rows := [[3, 18, 17, 11, 16, 15, 19], [14, 16, 20, 22, 19], [9, 20, 15, 14, 11, 10], [11, 14, 18, 21, 12], [1, 23, 21, 17, 14, 3, 2], [3, 14, 15, 22, 24, 5, 4], [8, 22, 15, 16, 9], [12, 17, 18, 23, 13], [7, 24, 19, 15, 20, 8], [0, 13, 21, 18, 1], [5, 19, 22, 7, 6]]
theorem checkedRing4093_5099 : ReverseStar.ringCheck adjRow4093 orders4093_5099 = true := by decide +kernel
noncomputable def orders4094_5100 : Rules.Star.Rows := [[9, 15, 16, 17, 18, 19, 20], [7, 16, 14, 9, 8], [5, 17, 14, 15, 7, 6], [3, 21, 18, 14, 16, 5, 4], [1, 19, 14, 17, 21], [1, 23, 24, 22, 20, 14, 18], [9, 14, 19, 22, 10], [1, 18, 17, 3, 2], [10, 20, 19, 24, 12, 11], [0, 13, 24, 19, 1], [12, 22, 19, 23, 13]]
theorem checkedRing4094_5100 : ReverseStar.ringCheck adjRow4094 orders4094_5100 = true := by decide +kernel
end DFlat.Cartwheel.Cover
