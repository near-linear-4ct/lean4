import ReverseStar
import AdjProbeRows64
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders4097_5101 : Rules.Star.Rows := [[7, 8, 15, 19, 18, 17, 16], [8, 9, 10, 19, 14], [6, 7, 14, 17, 20, 22], [1, 2, 3, 20, 16, 14, 18], [1, 17, 14, 19, 21], [10, 24, 23, 21, 18, 14, 15], [3, 4, 22, 16, 17], [0, 1, 18, 19, 23, 13], [4, 5, 6, 16, 20], [12, 13, 21, 19, 24], [10, 11, 12, 23, 19]]
theorem checkedRing4097_5101 : ReverseStar.ringCheck adjRow4097 orders4097_5101 = true := by decide +kernel
noncomputable def orders4098_5102 : Rules.Star.Rows := [[9, 10, 19, 18, 17, 16, 15], [7, 8, 9, 14, 16], [7, 15, 14, 17, 20, 22], [2, 3, 4, 20, 16, 14, 18], [2, 17, 14, 19, 21], [10, 11, 24, 23, 21, 18, 14], [4, 5, 22, 16, 17], [1, 2, 18, 19, 23], [5, 6, 7, 16, 20], [0, 1, 21, 19, 24, 13], [11, 12, 13, 23, 19]]
theorem checkedRing4098_5102 : ReverseStar.ringCheck adjRow4098 orders4098_5102 = true := by decide +kernel
noncomputable def orders4099_5103 : Rules.Star.Rows := [[6, 20, 15, 18, 19, 21, 22], [0, 18, 14, 20, 16, 17, 1], [3, 17, 15, 20, 4], [1, 15, 16, 3, 2], [0, 13, 12, 19, 14, 15], [11, 21, 14, 18, 12], [4, 16, 15, 14, 6, 5], [10, 24, 23, 22, 14, 19, 11], [6, 14, 21, 23, 7], [7, 22, 21, 24, 8], [8, 23, 21, 10, 9]]
theorem checkedRing4099_5103 : ReverseStar.ringCheck adjRow4099 orders4099_5103 = true := by decide +kernel
noncomputable def orders4102_5104 : Rules.Star.Rows := [[2, 3, 17, 16, 15, 19, 20], [12, 19, 14, 16, 22, 23, 24], [8, 22, 15, 14, 17, 18, 21], [3, 4, 18, 16, 14], [4, 5, 6, 21, 16, 17], [0, 20, 14, 15, 12, 13], [0, 1, 2, 14, 19], [6, 7, 8, 16, 18], [8, 9, 23, 15, 16], [9, 10, 24, 15, 22], [10, 11, 12, 15, 23]]
theorem checkedRing4102_5104 : ReverseStar.ringCheck adjRow4102 orders4102_5104 = true := by decide +kernel
noncomputable def orders4106_5105 : Rules.Star.Rows := [[3, 16, 15, 22, 24, 18, 19], [9, 22, 14, 16, 20, 21, 10], [2, 17, 23, 20, 15, 14, 3], [0, 23, 16, 2, 1], [5, 19, 14, 24, 6], [3, 14, 18, 5, 4], [12, 21, 15, 16, 23], [10, 15, 20, 12, 11], [7, 24, 14, 15, 9, 8], [0, 13, 12, 20, 16, 17], [6, 18, 14, 22, 7]]
theorem checkedRing4106_5105 : ReverseStar.ringCheck adjRow4106 orders4106_5105 = true := by decide +kernel
noncomputable def orders4107_5106 : Rules.Star.Rows := [[2, 3, 17, 16, 15, 19, 18], [9, 10, 19, 14, 16], [8, 9, 15, 14, 17, 20], [3, 4, 5, 22, 20, 16, 14], [1, 2, 14, 19, 21], [10, 24, 23, 21, 18, 14, 15], [7, 8, 16, 17, 22], [0, 1, 18, 19, 23, 13], [5, 6, 7, 20, 17], [12, 13, 21, 19, 24], [10, 11, 12, 23, 19]]
theorem checkedRing4107_5106 : ReverseStar.ringCheck adjRow4107 orders4107_5106 = true := by decide +kernel
noncomputable def orders4108_5107 : Rules.Star.Rows := [[9, 18, 17, 16, 15, 20, 19], [1, 20, 14, 16, 2], [2, 15, 14, 17, 21], [6, 23, 21, 16, 14, 18, 7], [7, 17, 14, 9, 8], [9, 14, 20, 22, 24, 10], [0, 13, 22, 19, 14, 15, 1], [2, 16, 17, 23, 4, 3], [12, 24, 19, 20, 13], [4, 21, 17, 6, 5], [10, 19, 22, 12, 11]]
theorem checkedRing4108_5107 : ReverseStar.ringCheck adjRow4108 orders4108_5107 = true := by decide +kernel
noncomputable def orders4109_5108 : Rules.Star.Rows := [[7, 8, 22, 24, 23, 16, 15], [7, 14, 16, 17, 19, 20, 21], [0, 18, 17, 15, 14, 23, 13], [2, 19, 15, 16, 18], [0, 1, 2, 17, 16], [2, 3, 4, 20, 15, 17], [4, 5, 21, 15, 19], [5, 6, 7, 15, 20], [8, 9, 10, 24, 14], [12, 13, 16, 14, 24], [10, 11, 12, 23, 14, 22]]
theorem checkedRing4109_5108 : ReverseStar.ringCheck adjRow4109 orders4109_5108 = true := by decide +kernel
noncomputable def orders4110_5109 : Rules.Star.Rows := [[2, 3, 18, 17, 16, 15, 19], [10, 21, 19, 14, 16], [8, 9, 10, 15, 14, 17], [8, 16, 14, 18, 20], [3, 4, 5, 22, 20, 17, 14], [1, 2, 14, 15, 21, 24, 23], [7, 8, 17, 18, 22], [10, 11, 12, 24, 19, 15], [5, 6, 7, 20, 18], [0, 1, 19, 24, 13], [12, 13, 23, 19, 21]]
theorem checkedRing4110_5109 : ReverseStar.ringCheck adjRow4110 orders4110_5109 = true := by decide +kernel
noncomputable def orders4112_5110 : Rules.Star.Rows := [[2, 18, 17, 16, 15, 20, 19], [9, 10, 20, 14, 16], [9, 15, 14, 17, 21], [6, 7, 21, 16, 14, 18, 22], [2, 3, 4, 22, 17, 14], [1, 2, 14, 20, 23], [10, 11, 24, 23, 19, 14, 15], [7, 8, 9, 16, 17], [4, 5, 6, 17, 18], [0, 1, 19, 20, 24, 13], [11, 12, 13, 23, 20]]
theorem checkedRing4112_5110 : ReverseStar.ringCheck adjRow4112 orders4112_5110 = true := by decide +kernel
noncomputable def orders4113_5111 : Rules.Star.Rows := [[0, 1, 17, 15, 18, 22, 23], [8, 9, 18, 14, 17, 16, 19], [3, 4, 24, 19, 15, 17, 21], [1, 21, 16, 15, 14], [9, 10, 22, 14, 15], [8, 15, 16, 24, 20], [6, 7, 8, 19, 24], [1, 2, 3, 16, 17], [10, 11, 12, 23, 14, 18], [0, 14, 22, 12, 13], [4, 5, 6, 20, 19, 16]]
theorem checkedRing4113_5111 : ReverseStar.ringCheck adjRow4113 orders4113_5111 = true := by decide +kernel
noncomputable def orders4114_5112 : Rules.Star.Rows := [[0, 19, 16, 15, 18, 23, 24], [9, 18, 14, 16, 17, 21, 22], [3, 4, 17, 15, 14, 19, 20], [4, 5, 6, 21, 15, 16], [9, 10, 11, 23, 14, 15], [0, 1, 20, 16, 14], [1, 2, 3, 16, 19], [6, 7, 22, 15, 17], [7, 8, 9, 15, 21], [11, 12, 24, 14, 18], [0, 14, 23, 12, 13]]
theorem checkedRing4114_5112 : ReverseStar.ringCheck adjRow4114 orders4114_5112 = true := by decide +kernel
noncomputable def orders4115_5113 : Rules.Star.Rows := [[9, 10, 19, 18, 17, 16, 15], [7, 8, 9, 14, 16], [7, 15, 14, 17, 20], [3, 4, 22, 20, 16, 14, 18], [2, 3, 17, 14, 19, 21], [10, 11, 24, 23, 21, 18, 14], [6, 7, 16, 17, 22], [1, 2, 18, 19, 23], [4, 5, 6, 20, 17], [0, 1, 21, 19, 24, 13], [11, 12, 13, 23, 19]]
theorem checkedRing4115_5113 : ReverseStar.ringCheck adjRow4115 orders4115_5113 = true := by decide +kernel
noncomputable def orders4117_5114 : Rules.Star.Rows := [[11, 12, 22, 15, 17, 16, 19], [2, 3, 4, 17, 14, 22, 23], [6, 21, 20, 19, 14, 17, 18], [4, 18, 16, 14, 15], [4, 5, 6, 16, 17], [10, 11, 14, 16, 20], [8, 9, 10, 19, 16, 21], [6, 7, 8, 20, 16], [12, 24, 23, 15, 14], [0, 1, 2, 15, 22, 24], [0, 23, 22, 12, 13]]
theorem checkedRing4117_5114 : ReverseStar.ringCheck adjRow4117 orders4117_5114 = true := by decide +kernel
noncomputable def orders4118_5115 : Rules.Star.Rows := [[6, 7, 17, 15, 21, 22, 23], [9, 18, 16, 19, 21, 14, 17], [11, 12, 24, 20, 19, 15, 18], [7, 8, 9, 15, 14], [9, 10, 11, 16, 15], [1, 21, 15, 16, 20], [0, 1, 19, 16, 24], [1, 2, 22, 14, 15, 19], [2, 3, 4, 23, 14, 21], [4, 5, 6, 14, 22], [0, 20, 16, 12, 13]]
theorem checkedRing4118_5115 : ReverseStar.ringCheck adjRow4118 orders4118_5115 = true := by decide +kernel
noncomputable def orders4119_5116 : Rules.Star.Rows := [[1, 16, 15, 20, 19, 18, 17], [13, 22, 20, 14, 16], [0, 13, 15, 14, 1], [1, 14, 18, 21, 2], [6, 23, 21, 17, 14, 19, 7], [7, 18, 14, 20, 9, 8], [9, 19, 14, 15, 22, 24, 10], [2, 17, 18, 23, 4, 3], [12, 24, 20, 15, 13], [4, 21, 18, 6, 5], [10, 20, 22, 12, 11]]
theorem checkedRing4119_5116 : ReverseStar.ringCheck adjRow4119 orders4119_5116 = true := by decide +kernel
noncomputable def orders4121_5117 : Rules.Star.Rows := [[3, 16, 15, 20, 19, 18, 17], [1, 22, 20, 14, 16], [1, 15, 14, 3, 2], [3, 14, 18, 5, 4], [5, 17, 14, 19, 21, 6], [9, 23, 21, 18, 14, 20, 10], [10, 19, 14, 15, 22, 24, 11], [6, 18, 19, 23, 7], [0, 13, 24, 20, 15, 1], [7, 21, 19, 9, 8], [11, 20, 22, 13, 12]]
theorem checkedRing4121_5117 : ReverseStar.ringCheck adjRow4121 orders4121_5117 = true := by decide +kernel
noncomputable def orders4123_5118 : Rules.Star.Rows := [[8, 9, 10, 18, 17, 16, 15], [8, 14, 16, 19, 21], [2, 3, 22, 19, 15, 14, 17], [2, 16, 14, 18, 20], [10, 11, 24, 23, 20, 17, 14], [5, 6, 21, 15, 16, 22], [1, 2, 17, 18, 23], [6, 7, 8, 15, 19], [3, 4, 5, 19, 16], [0, 1, 20, 18, 24, 13], [11, 12, 13, 23, 18]]
theorem checkedRing4123_5118 : ReverseStar.ringCheck adjRow4123 orders4123_5118 = true := by decide +kernel
noncomputable def orders4124_5119 : Rules.Star.Rows := [[9, 19, 15, 16, 17, 21, 22], [5, 23, 16, 14, 19, 20, 6], [0, 17, 14, 15, 23, 24, 18], [0, 13, 21, 14, 16], [0, 16, 24, 2, 1], [8, 20, 15, 14, 9], [6, 15, 19, 8, 7], [11, 22, 14, 17, 13, 12], [9, 14, 21, 11, 10], [3, 24, 16, 15, 5, 4], [2, 18, 16, 23, 3]]
theorem checkedRing4124_5119 : ReverseStar.ringCheck adjRow4124 orders4124_5119 = true := by decide +kernel
noncomputable def orders4125_5120 : Rules.Star.Rows := [[6, 19, 18, 17, 16, 15, 20], [11, 23, 20, 14, 16], [11, 15, 14, 17, 12], [12, 16, 14, 18, 21, 13], [1, 21, 17, 14, 19, 22, 2], [4, 22, 18, 14, 6, 5], [6, 14, 15, 23, 24, 8, 7], [0, 13, 17, 18, 1], [2, 18, 19, 4, 3], [10, 24, 20, 15, 11], [8, 20, 23, 10, 9]]
theorem checkedRing4125_5120 : ReverseStar.ringCheck adjRow4125 orders4125_5120 = true := by decide +kernel
noncomputable def orders4126_5121 : Rules.Star.Rows := [[7, 16, 15, 20, 19, 18, 17], [10, 20, 14, 16, 21], [7, 8, 21, 15, 14], [6, 7, 14, 18, 22], [2, 3, 4, 22, 17, 14, 19], [1, 2, 18, 14, 20, 23], [10, 11, 24, 23, 19, 14, 15], [8, 9, 10, 15, 16], [4, 5, 6, 17, 18], [0, 1, 19, 20, 24, 13], [11, 12, 13, 23, 20]]
theorem checkedRing4126_5121 : ReverseStar.ringCheck adjRow4126 orders4126_5121 = true := by decide +kernel
noncomputable def orders4127_5122 : Rules.Star.Rows := [[3, 4, 5, 17, 15, 22, 23], [13, 22, 14, 17, 18, 16, 21], [10, 11, 21, 15, 18, 19, 20], [5, 6, 7, 18, 15, 14], [7, 19, 16, 15, 17], [7, 8, 20, 16, 18], [8, 9, 10, 16, 19], [11, 12, 13, 15, 16], [0, 24, 23, 14, 15, 13], [2, 3, 14, 22, 24], [0, 1, 2, 23, 22]]
theorem checkedRing4127_5122 : ReverseStar.ringCheck adjRow4127 orders4127_5122 = true := by decide +kernel
noncomputable def orders4128_5123 : Rules.Star.Rows := [[7, 8, 9, 18, 17, 16, 15], [6, 7, 14, 16, 19, 22, 21], [1, 19, 15, 14, 17], [1, 16, 14, 18, 20, 24, 23], [9, 10, 20, 17, 14], [1, 2, 22, 15, 16], [10, 11, 12, 24, 17, 18], [4, 5, 6, 15, 22], [2, 3, 4, 21, 15, 19], [0, 1, 17, 24, 13], [12, 13, 23, 17, 20]]
theorem checkedRing4128_5123 : ReverseStar.ringCheck adjRow4128 orders4128_5123 = true := by decide +kernel
noncomputable def orders4130_5124 : Rules.Star.Rows := [[8, 9, 18, 19, 15, 16, 17], [1, 20, 16, 14, 19], [3, 4, 21, 17, 14, 15, 20], [8, 14, 16, 21, 22], [9, 10, 24, 23, 19, 14], [0, 1, 15, 14, 18, 23, 13], [1, 2, 3, 16, 15], [4, 5, 6, 22, 17, 16], [6, 7, 8, 17, 21], [12, 13, 19, 18, 24], [10, 11, 12, 23, 18]]
theorem checkedRing4130_5124 : ReverseStar.ringCheck adjRow4130 orders4130_5124 = true := by decide +kernel
noncomputable def orders4131_5125 : Rules.Star.Rows := [[7, 8, 18, 19, 15, 16, 17], [1, 16, 14, 19, 21], [1, 2, 20, 17, 14, 15], [6, 7, 14, 16, 20, 22, 23], [8, 9, 10, 19, 14], [10, 11, 24, 21, 15, 14, 18], [2, 3, 22, 17, 16], [0, 1, 15, 19, 24, 13], [3, 4, 23, 17, 20], [4, 5, 6, 17, 22], [11, 12, 13, 21, 19]]
theorem checkedRing4131_5125 : ReverseStar.ringCheck adjRow4131 orders4131_5125 = true := by decide +kernel
noncomputable def orders4133_5126 : Rules.Star.Rows := [[2, 3, 24, 23, 22, 21, 15], [1, 2, 14, 21, 18, 16, 17], [10, 11, 20, 19, 17, 15, 18], [0, 1, 15, 16, 19], [9, 10, 16, 15, 21], [0, 17, 16, 20, 13], [11, 12, 13, 19, 16], [8, 9, 18, 15, 14, 22], [7, 8, 21, 14, 23], [5, 6, 7, 22, 14, 24], [3, 4, 5, 23, 14]]
theorem checkedRing4133_5126 : ReverseStar.ringCheck adjRow4133 orders4133_5126 = true := by decide +kernel
noncomputable def orders4136_5127 : Rules.Star.Rows := [[3, 4, 24, 23, 22, 21, 15], [2, 3, 14, 21, 18, 16, 17], [0, 17, 15, 18, 19, 20, 13], [0, 1, 2, 15, 16], [10, 19, 16, 15, 21], [10, 11, 20, 16, 18], [11, 12, 13, 16, 19], [9, 10, 18, 15, 14, 22], [8, 9, 21, 14, 23], [6, 7, 8, 22, 14, 24], [4, 5, 6, 23, 14]]
theorem checkedRing4136_5127 : ReverseStar.ringCheck adjRow4136 orders4136_5127 = true := by decide +kernel
noncomputable def orders4137_5128 : Rules.Star.Rows := [[0, 1, 17, 15, 18, 22, 23], [8, 9, 18, 14, 17, 16, 19], [3, 20, 24, 19, 15, 17, 21], [1, 21, 16, 15, 14], [9, 10, 22, 14, 15], [7, 8, 15, 16, 24], [3, 4, 5, 24, 16], [1, 2, 3, 16, 17], [10, 11, 12, 23, 14, 18], [0, 14, 22, 12, 13], [5, 6, 7, 19, 16, 20]]
theorem checkedRing4137_5128 : ReverseStar.ringCheck adjRow4137 orders4137_5128 = true := by decide +kernel
noncomputable def orders4138_5129 : Rules.Star.Rows := [[4, 5, 6, 18, 15, 16, 17], [11, 16, 14, 18, 21], [11, 12, 19, 17, 14, 15], [4, 14, 16, 19, 22, 23, 20], [6, 7, 8, 24, 21, 15, 14], [12, 13, 22, 17, 16], [2, 3, 4, 17, 23], [10, 11, 15, 18, 24], [0, 1, 23, 17, 19, 13], [1, 2, 20, 17, 22], [8, 9, 10, 21, 18]]
theorem checkedRing4138_5129 : ReverseStar.ringCheck adjRow4138 orders4138_5129 = true := by decide +kernel
noncomputable def orders4139_5130 : Rules.Star.Rows := [[3, 18, 17, 16, 15, 20, 19], [10, 24, 20, 14, 16], [10, 15, 14, 17, 21], [7, 8, 21, 16, 14, 18, 22], [3, 4, 5, 22, 17, 14], [1, 2, 3, 14, 20, 23], [12, 13, 23, 19, 14, 15, 24], [8, 9, 10, 16, 17], [5, 6, 7, 17, 18], [0, 1, 19, 20, 13], [10, 11, 12, 20, 15]]
theorem checkedRing4139_5130 : ReverseStar.ringCheck adjRow4139 orders4139_5130 = true := by decide +kernel
noncomputable def orders4141_5131 : Rules.Star.Rows := [[2, 15, 16, 17, 18, 19, 20], [2, 3, 4, 16, 14], [4, 5, 6, 17, 14, 15], [6, 7, 23, 21, 18, 14, 16], [10, 19, 14, 17, 21], [10, 11, 24, 22, 20, 14, 18], [1, 2, 14, 19, 22], [9, 10, 18, 17, 23], [0, 1, 20, 19, 24, 13], [7, 8, 9, 21, 17], [11, 12, 13, 22, 19]]
theorem checkedRing4141_5131 : ReverseStar.ringCheck adjRow4141 orders4141_5131 = true := by decide +kernel
noncomputable def orders4142_5132 : Rules.Star.Rows := [[7, 8, 9, 18, 16, 15, 17], [5, 17, 14, 16, 20, 21, 22], [12, 13, 20, 15, 14, 18, 19], [5, 6, 7, 14, 15], [9, 10, 19, 16, 14], [10, 11, 12, 16, 18], [0, 23, 21, 15, 16, 13], [2, 24, 22, 15, 20, 23], [4, 5, 15, 21, 24], [0, 1, 2, 21, 20], [2, 3, 4, 22, 21]]
theorem checkedRing4142_5132 : ReverseStar.ringCheck adjRow4142 orders4142_5132 = true := by decide +kernel
noncomputable def orders4143_5133 : Rules.Star.Rows := [[5, 20, 15, 18, 19, 21, 22], [0, 18, 14, 20, 16, 17, 1], [3, 17, 15, 20, 4], [1, 15, 16, 3, 2], [0, 13, 12, 19, 14, 15], [11, 21, 14, 18, 12], [4, 16, 15, 14, 5], [10, 24, 23, 22, 14, 19, 11], [5, 14, 21, 23, 7, 6], [7, 22, 21, 24, 8], [8, 23, 21, 10, 9]]
theorem checkedRing4143_5133 : ReverseStar.ringCheck adjRow4143 orders4143_5133 = true := by decide +kernel
noncomputable def orders4144_5134 : Rules.Star.Rows := [[4, 5, 18, 17, 15, 20, 23], [0, 20, 14, 17, 16, 21, 13], [8, 9, 10, 22, 21, 15, 17], [8, 16, 15, 14, 18, 19], [5, 6, 19, 17, 14], [6, 7, 8, 17, 18], [0, 24, 23, 14, 15], [12, 13, 15, 16, 22], [10, 11, 12, 21, 16], [2, 3, 4, 14, 20, 24], [0, 1, 2, 23, 20]]
theorem checkedRing4144_5134 : ReverseStar.ringCheck adjRow4144 orders4144_5134 = true := by decide +kernel
noncomputable def orders4145_5135 : Rules.Star.Rows := [[6, 18, 17, 16, 15, 20, 19], [12, 20, 14, 16, 13], [0, 13, 15, 14, 17, 1], [1, 16, 14, 18, 21], [4, 23, 21, 17, 14, 6, 5], [6, 14, 20, 22, 24, 8, 7], [11, 22, 19, 14, 15, 12], [1, 17, 18, 23, 2], [10, 24, 19, 20, 11], [2, 21, 18, 4, 3], [8, 19, 22, 10, 9]]
theorem checkedRing4145_5135 : ReverseStar.ringCheck adjRow4145 orders4145_5135 = true := by decide +kernel
noncomputable def orders4146_5136 : Rules.Star.Rows := [[2, 3, 18, 17, 16, 15, 19], [10, 21, 19, 14, 16], [9, 10, 15, 14, 17], [8, 9, 16, 14, 18, 20, 22], [3, 4, 20, 17, 14], [1, 2, 14, 15, 21, 24, 23], [4, 5, 6, 22, 17, 18], [10, 11, 12, 24, 19, 15], [6, 7, 8, 17, 20], [0, 1, 19, 24, 13], [12, 13, 23, 19, 21]]
theorem checkedRing4146_5136 : ReverseStar.ringCheck adjRow4146 orders4146_5136 = true := by decide +kernel
noncomputable def orders4147_5137 : Rules.Star.Rows := [[7, 8, 9, 16, 22, 23, 24], [2, 3, 22, 16, 17, 19, 20], [9, 21, 18, 17, 15, 22, 14], [12, 19, 15, 16, 18], [11, 12, 17, 16, 21], [0, 20, 15, 17, 12, 13], [0, 1, 2, 15, 19], [9, 10, 11, 18, 16], [3, 4, 23, 14, 16, 15], [4, 5, 24, 14, 22], [5, 6, 7, 14, 23]]
theorem checkedRing4147_5137 : ReverseStar.ringCheck adjRow4147 orders4147_5137 = true := by decide +kernel
noncomputable def orders4148_5138 : Rules.Star.Rows := [[7, 8, 15, 19, 18, 17, 16], [8, 9, 22, 19, 14], [6, 7, 14, 17, 20, 23], [1, 2, 3, 20, 16, 14, 18], [1, 17, 14, 19, 21], [11, 24, 21, 18, 14, 15, 22], [3, 4, 23, 16, 17], [0, 1, 18, 19, 24, 13], [9, 10, 11, 19, 15], [4, 5, 6, 16, 20], [11, 12, 13, 21, 19]]
theorem checkedRing4148_5138 : ReverseStar.ringCheck adjRow4148 orders4148_5138 = true := by decide +kernel
noncomputable def orders4149_5139 : Rules.Star.Rows := [[8, 9, 18, 19, 15, 16, 17], [1, 20, 16, 14, 19], [3, 21, 17, 14, 15, 20], [6, 7, 8, 14, 16, 21, 23], [9, 10, 24, 22, 19, 14], [0, 1, 15, 14, 18, 22, 13], [1, 2, 3, 16, 15], [3, 4, 23, 17, 16], [12, 13, 19, 18, 24], [4, 5, 6, 17, 21], [10, 11, 12, 22, 18]]
theorem checkedRing4149_5139 : ReverseStar.ringCheck adjRow4149 orders4149_5139 = true := by decide +kernel
noncomputable def orders4150_5140 : Rules.Star.Rows := [[3, 4, 17, 16, 15, 22, 23], [12, 13, 22, 14, 16, 20, 21], [8, 20, 15, 14, 17, 18, 19], [4, 5, 18, 16, 14], [5, 6, 19, 16, 17], [6, 7, 8, 16, 18], [8, 9, 10, 21, 15, 16], [10, 11, 12, 15, 20], [0, 24, 23, 14, 15, 13], [2, 3, 14, 22, 24], [0, 1, 2, 23, 22]]
theorem checkedRing4150_5140 : ReverseStar.ringCheck adjRow4150 orders4150_5140 = true := by decide +kernel
noncomputable def orders4151_5141 : Rules.Star.Rows := [[3, 4, 22, 17, 15, 23, 24], [0, 23, 14, 17, 18, 16, 13], [12, 13, 15, 18, 19, 20, 21], [6, 18, 15, 14, 22], [6, 7, 19, 16, 15, 17], [7, 8, 20, 16, 18], [8, 9, 10, 21, 16, 19], [10, 11, 12, 16, 20], [4, 5, 6, 17, 14], [0, 1, 24, 14, 15], [1, 2, 3, 14, 23]]
theorem checkedRing4151_5141 : ReverseStar.ringCheck adjRow4151 orders4151_5141 = true := by decide +kernel
noncomputable def orders4152_5142 : Rules.Star.Rows := [[2, 3, 18, 17, 16, 15, 19], [10, 21, 19, 14, 16], [9, 10, 15, 14, 17, 20], [5, 6, 22, 20, 16, 14, 18], [3, 4, 5, 17, 14], [1, 2, 14, 15, 21, 24, 23], [8, 9, 16, 17, 22], [10, 11, 24, 19, 15], [6, 7, 8, 20, 17], [0, 1, 19, 24, 13], [11, 12, 13, 23, 19, 21]]
theorem checkedRing4152_5142 : ReverseStar.ringCheck adjRow4152 orders4152_5142 = true := by decide +kernel
noncomputable def orders4153_5143 : Rules.Star.Rows := [[9, 15, 16, 17, 18, 19, 20], [7, 16, 14, 9, 8], [5, 17, 14, 15, 7, 6], [4, 23, 21, 18, 14, 16, 5], [1, 19, 14, 17, 21], [0, 13, 22, 20, 14, 18, 1], [9, 14, 19, 22, 24, 10], [1, 18, 17, 23, 2], [12, 24, 20, 19, 13], [2, 21, 17, 4, 3], [10, 20, 22, 12, 11]]
theorem checkedRing4153_5143 : ReverseStar.ringCheck adjRow4153 orders4153_5143 = true := by decide +kernel
noncomputable def orders4154_5144 : Rules.Star.Rows := [[3, 4, 22, 23, 24, 16, 15], [2, 3, 14, 16, 17, 19, 20], [9, 21, 18, 17, 15, 14, 24], [12, 19, 15, 16, 18], [11, 12, 17, 16, 21], [0, 20, 15, 17, 12, 13], [0, 1, 2, 15, 19], [9, 10, 11, 18, 16], [4, 5, 6, 23, 14], [6, 7, 24, 14, 22], [7, 8, 9, 16, 14, 23]]
theorem checkedRing4154_5144 : ReverseStar.ringCheck adjRow4154 orders4154_5144 = true := by decide +kernel
noncomputable def orders4155_5145 : Rules.Star.Rows := [[2, 18, 17, 16, 15, 20, 19], [9, 10, 20, 14, 16], [9, 15, 14, 17, 21], [4, 5, 23, 21, 16, 14, 18], [2, 3, 4, 17, 14], [1, 2, 14, 20, 22], [10, 11, 24, 22, 19, 14, 15], [7, 8, 9, 16, 17, 23], [0, 1, 19, 20, 24, 13], [5, 6, 7, 21, 17], [11, 12, 13, 22, 20]]
theorem checkedRing4155_5145 : ReverseStar.ringCheck adjRow4155 orders4155_5145 = true := by decide +kernel
noncomputable def orders4156_5146 : Rules.Star.Rows := [[2, 3, 18, 17, 16, 15, 19], [10, 21, 19, 14, 16], [8, 9, 10, 15, 14, 17], [8, 16, 14, 18, 20], [3, 4, 5, 22, 20, 17, 14], [1, 2, 14, 15, 21, 24, 23], [7, 8, 17, 18, 22], [10, 11, 24, 19, 15], [5, 6, 7, 20, 18], [0, 1, 19, 24, 13], [11, 12, 13, 23, 19, 21]]
theorem checkedRing4156_5146 : ReverseStar.ringCheck adjRow4156 orders4156_5146 = true := by decide +kernel
end DFlat.Cartwheel.Cover
