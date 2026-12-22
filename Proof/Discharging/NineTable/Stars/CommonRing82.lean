import ReverseStar
import AdjProbeRows82
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders5248_6111 : Rules.Star.Rows := [[3, 18, 15, 16, 17, 10, 21, 20], [7, 16, 14, 18, 19], [7, 8, 17, 14, 15], [8, 9, 10, 14, 16], [3, 4, 5, 19, 15, 14], [5, 6, 7, 15, 18], [3, 14, 21, 22, 23, 24], [10, 11, 12, 22, 20, 14], [0, 23, 20, 21, 12, 13], [0, 1, 24, 20, 22], [1, 2, 3, 20, 23]]
theorem checkedRing5248_6111 : ReverseStar.ringCheck adjRow5248 orders5248_6111 = true := by decide +kernel
noncomputable def orders5249_6112 : Rules.Star.Rows := [[5, 18, 16, 15, 17, 12, 22, 20], [0, 17, 14, 16, 1], [1, 15, 14, 18, 19, 2], [0, 13, 12, 14, 15], [4, 19, 16, 14, 5], [2, 16, 18, 4, 3], [5, 14, 22, 21, 7, 6], [7, 20, 22, 23, 8], [12, 24, 23, 21, 20, 14], [8, 21, 22, 24, 10, 9], [10, 23, 22, 12, 11]]
theorem checkedRing5249_6112 : ReverseStar.ringCheck adjRow5249 orders5249_6112 = true := by decide +kernel
noncomputable def orders5250_6113 : Rules.Star.Rows := [[0, 15, 17, 18, 19, 7, 20, 21], [0, 1, 2, 16, 17, 14], [2, 3, 4, 17, 15], [4, 18, 14, 15, 16], [4, 5, 19, 14, 17], [5, 6, 7, 14, 18], [7, 8, 9, 22, 21, 14], [0, 14, 20, 22, 23, 24], [9, 10, 23, 21, 20], [10, 11, 12, 24, 21, 22], [0, 21, 23, 12, 13]]
theorem checkedRing5250_6113 : ReverseStar.ringCheck adjRow5250 orders5250_6113 = true := by decide +kernel
noncomputable def orders5251_6114 : Rules.Star.Rows := [[2, 18, 17, 15, 16, 8, 23, 20], [12, 24, 16, 14, 17, 19], [8, 14, 15, 24, 10, 9], [0, 19, 15, 14, 18], [0, 17, 14, 2, 1], [0, 13, 12, 15, 17], [2, 14, 23, 21, 4, 3], [4, 20, 23, 22, 5], [5, 21, 23, 7, 6], [7, 22, 21, 20, 14, 8], [10, 16, 15, 12, 11]]
theorem checkedRing5251_6114 : ReverseStar.ringCheck adjRow5251 orders5251_6114 = true := by decide +kernel
noncomputable def orders5252_6115 : Rules.Star.Rows := [[0, 15, 17, 18, 19, 7, 20, 21], [0, 1, 2, 16, 17, 14], [2, 3, 4, 17, 15], [4, 18, 14, 15, 16], [4, 5, 19, 14, 17], [5, 6, 7, 14, 18], [7, 24, 23, 22, 21, 14], [0, 14, 20, 22, 12, 13], [11, 12, 21, 20, 23], [9, 10, 11, 22, 20, 24], [7, 8, 9, 23, 20]]
theorem checkedRing5252_6115 : ReverseStar.ringCheck adjRow5252 orders5252_6115 = true := by decide +kernel
noncomputable def orders5253_6116 : Rules.Star.Rows := [[4, 16, 20, 19, 15, 10, 17, 18], [10, 14, 19, 21, 12, 11], [2, 22, 20, 14, 4, 3], [9, 24, 23, 18, 14, 10], [4, 14, 17, 23, 5], [0, 21, 15, 14, 20], [0, 19, 14, 16, 22], [0, 13, 12, 15, 19], [0, 20, 16, 2, 1], [5, 18, 17, 24, 7, 6], [7, 23, 17, 9, 8]]
theorem checkedRing5253_6116 : ReverseStar.ringCheck adjRow5253 orders5253_6116 = true := by decide +kernel
noncomputable def orders5254_6117 : Rules.Star.Rows := [[2, 18, 17, 15, 16, 8, 23, 20], [12, 24, 16, 14, 17, 19], [8, 14, 15, 24, 10, 9], [0, 19, 15, 14, 18], [0, 17, 14, 2, 1], [0, 13, 12, 15, 17], [2, 14, 23, 21, 22, 3], [5, 22, 20, 23, 6], [3, 20, 21, 5, 4], [6, 21, 20, 14, 8, 7], [10, 16, 15, 12, 11]]
theorem checkedRing5254_6117 : ReverseStar.ringCheck adjRow5254 orders5254_6117 = true := by decide +kernel
noncomputable def orders5255_6118 : Rules.Star.Rows := [[2, 14, 15, 10, 22, 21, 18, 19], [0, 16, 15, 13, 2, 1], [10, 13, 14, 16, 17], [0, 12, 17, 15, 14], [10, 15, 16, 12, 11], [13, 21, 23, 24, 19], [2, 13, 18, 24, 3], [6, 21, 22, 8, 7], [6, 23, 18, 13, 22, 20], [8, 20, 21, 13, 10, 9], [4, 24, 18, 21, 6, 5], [3, 19, 18, 23, 4]]
theorem checkedRing5255_6118 : ReverseStar.ringCheck adjRow5255 orders5255_6118 = true := by decide +kernel
noncomputable def orders5256_6119 : Rules.Star.Rows := [[4, 15, 14, 10, 19, 20, 18, 21], [8, 9, 10, 13, 15, 16], [4, 5, 17, 16, 14, 13], [7, 8, 14, 15, 17], [5, 6, 7, 16, 15], [13, 20, 23, 24, 21], [10, 11, 22, 20, 13], [0, 23, 18, 13, 19, 22], [2, 3, 4, 13, 18, 24], [0, 20, 19, 11, 12], [0, 1, 24, 18, 20], [1, 2, 21, 18, 23]]
theorem checkedRing5256_6119 : ReverseStar.ringCheck adjRow5256 orders5256_6119 = true := by decide +kernel
noncomputable def orders5257_6120 : Rules.Star.Rows := [[4, 15, 14, 10, 19, 20, 18, 21], [9, 10, 13, 15, 16, 17], [4, 5, 6, 16, 14, 13], [6, 7, 17, 14, 15], [7, 8, 9, 14, 16], [13, 20, 23, 24, 21], [10, 11, 22, 20, 13], [0, 23, 18, 13, 19, 22], [2, 3, 4, 13, 18, 24], [0, 20, 19, 11, 12], [0, 1, 24, 18, 20], [1, 2, 21, 18, 23]]
theorem checkedRing5257_6120 : ReverseStar.ringCheck adjRow5257 orders5257_6120 = true := by decide +kernel
noncomputable def orders5258_6121 : Rules.Star.Rows := [[3, 15, 17, 9, 20, 22, 21, 19], [3, 4, 5, 16, 17, 14], [5, 6, 7, 18, 17, 15], [9, 14, 15, 16, 18], [7, 8, 9, 17, 16], [2, 3, 14, 21, 23], [9, 10, 25, 22, 14], [0, 23, 19, 14, 22, 24], [12, 24, 21, 14, 20, 25], [0, 1, 2, 19, 21], [0, 21, 22, 12, 13], [10, 11, 12, 22, 20]]
theorem checkedRing5258_6121 : ReverseStar.ringCheck adjRow5258 orders5258_6121 = true := by decide +kernel
noncomputable def orders5259_6122 : Rules.Star.Rows := [[1, 15, 16, 17, 7, 23, 20, 21], [1, 2, 19, 16, 14], [4, 18, 17, 14, 15, 19], [6, 7, 14, 16, 18], [4, 5, 6, 17, 16], [2, 3, 4, 16, 15], [10, 22, 21, 14, 23, 24], [0, 1, 14, 20, 22, 25], [10, 11, 12, 25, 21, 20], [7, 8, 24, 20, 14], [8, 9, 10, 20, 23], [0, 21, 22, 12, 13]]
theorem checkedRing5259_6122 : ReverseStar.ringCheck adjRow5259 orders5259_6122 = true := by decide +kernel
noncomputable def orders5261_6123 : Rules.Star.Rows := [[0, 1, 2, 14, 15, 17], [2, 3, 4, 16, 15, 13], [10, 11, 17, 13, 14, 16, 18, 19], [4, 5, 20, 18, 15, 14], [0, 13, 15, 11, 12], [15, 16, 20, 21, 19], [9, 10, 15, 18, 21], [5, 6, 7, 21, 18, 16], [7, 8, 9, 19, 18, 20]]
theorem checkedRing5261_6123 : ReverseStar.ringCheck adjRow5261 orders5261_6123 = true := by decide +kernel
noncomputable def orders5262_6124 : Rules.Star.Rows := [[14, 15, 16, 17, 18, 20, 21, 19], [6, 15, 13, 19, 7], [5, 16, 13, 14, 6], [3, 17, 13, 15, 5, 4], [1, 18, 13, 16, 3, 2], [0, 20, 13, 17, 1], [7, 14, 13, 21, 9, 8], [0, 12, 11, 21, 13, 18], [9, 19, 13, 20, 11, 10]]
theorem checkedRing5262_6124 : ReverseStar.ringCheck adjRow5262 orders5262_6124 = true := by decide +kernel
noncomputable def orders5263_6125 : Rules.Star.Rows := [[5, 6, 7, 19, 14, 17, 15, 18], [13, 19, 20, 21, 17], [0, 1, 16, 18, 13, 17], [1, 2, 3, 18, 15], [0, 15, 13, 14, 21], [3, 4, 5, 13, 15, 16], [7, 8, 9, 20, 14, 13], [9, 10, 11, 21, 14, 19], [0, 17, 14, 20, 11, 12]]
theorem checkedRing5263_6125 : ReverseStar.ringCheck adjRow5263 orders5263_6125 = true := by decide +kernel
noncomputable def orders5264_6126 : Rules.Star.Rows := [[14, 15, 17, 18, 19, 21, 16, 20], [7, 15, 13, 20, 8], [6, 17, 13, 14, 7], [10, 20, 13, 21, 11], [4, 18, 13, 15, 6, 5], [2, 19, 13, 17, 4, 3], [0, 21, 13, 18, 2, 1], [8, 14, 13, 16, 10, 9], [0, 12, 11, 16, 13, 19]]
theorem checkedRing5264_6126 : ReverseStar.ringCheck adjRow5264 orders5264_6126 = true := by decide +kernel
noncomputable def orders5265_6127 : Rules.Star.Rows := [[3, 4, 5, 14, 15, 16, 17, 18], [5, 6, 7, 15, 13], [7, 8, 16, 13, 14], [8, 9, 19, 17, 13, 15], [13, 16, 19, 21, 20, 18], [1, 2, 3, 13, 17, 20], [9, 10, 11, 21, 17, 16], [0, 1, 18, 17, 21, 12], [11, 12, 20, 17, 19]]
theorem checkedRing5265_6127 : ReverseStar.ringCheck adjRow5265 orders5265_6127 = true := by decide +kernel
noncomputable def orders5266_6128 : Rules.Star.Rows := [[14, 15, 16, 17, 18, 20, 21, 19], [6, 15, 13, 19, 7], [5, 16, 13, 14, 6], [4, 17, 13, 15, 5], [2, 18, 13, 16, 4, 3], [0, 20, 13, 17, 2, 1], [7, 14, 13, 21, 9, 8], [0, 12, 11, 21, 13, 18], [9, 19, 13, 20, 11, 10]]
theorem checkedRing5266_6128 : ReverseStar.ringCheck adjRow5266 orders5266_6128 = true := by decide +kernel
noncomputable def orders5267_6129 : Rules.Star.Rows := [[14, 15, 16, 17, 18, 21, 19, 20], [6, 15, 13, 20, 7], [4, 16, 13, 14, 6, 5], [2, 17, 13, 15, 4, 3], [0, 18, 13, 16, 2, 1], [0, 12, 21, 13, 17], [9, 20, 13, 21, 10], [7, 14, 13, 19, 9, 8], [10, 19, 13, 18, 12, 11]]
theorem checkedRing5267_6129 : ReverseStar.ringCheck adjRow5267 orders5267_6129 = true := by decide +kernel
noncomputable def orders5268_6130 : Rules.Star.Rows := [[2, 3, 4, 16, 14, 19, 18, 15], [8, 19, 13, 16, 17], [0, 1, 2, 13, 18, 20], [4, 5, 6, 17, 14, 13], [6, 7, 8, 14, 16], [13, 19, 21, 20, 15], [8, 9, 21, 18, 13, 14], [0, 15, 18, 21, 11, 12], [9, 10, 11, 20, 18, 19]]
theorem checkedRing5268_6130 : ReverseStar.ringCheck adjRow5268 orders5268_6130 = true := by decide +kernel
noncomputable def orders5269_6131 : Rules.Star.Rows := [[0, 1, 2, 14, 18, 15, 16, 17], [2, 3, 4, 18, 13], [13, 18, 19, 20, 21, 16], [10, 11, 17, 13, 15, 21], [0, 13, 16, 11, 12], [4, 5, 19, 15, 13, 14], [5, 6, 20, 15, 18], [6, 7, 8, 21, 15, 19], [8, 9, 10, 16, 15, 20]]
theorem checkedRing5269_6131 : ReverseStar.ringCheck adjRow5269 orders5269_6131 = true := by decide +kernel
noncomputable def orders5270_6132 : Rules.Star.Rows := [[0, 1, 2, 15, 14, 18, 16, 17], [13, 15, 19, 20, 21, 18], [2, 3, 4, 19, 14, 13], [10, 11, 17, 13, 18], [0, 13, 16, 11, 12], [9, 10, 16, 13, 14, 21], [4, 5, 6, 20, 14, 15], [6, 7, 8, 21, 14, 19], [8, 9, 18, 14, 20]]
theorem checkedRing5270_6132 : ReverseStar.ringCheck adjRow5270 orders5270_6132 = true := by decide +kernel
noncomputable def orders5271_6133 : Rules.Star.Rows := [[0, 1, 2, 15, 16, 17, 18, 19], [2, 3, 4, 16, 14], [4, 5, 17, 14, 15], [5, 6, 7, 18, 14, 16], [7, 8, 20, 19, 14, 17], [0, 14, 18, 20, 22, 21], [8, 9, 10, 22, 19, 18], [0, 19, 22, 12, 13], [10, 11, 12, 21, 19, 20]]
theorem checkedRing5271_6133 : ReverseStar.ringCheck adjRow5271 orders5271_6133 = true := by decide +kernel
noncomputable def orders5272_6134 : Rules.Star.Rows := [[0, 12, 19, 18, 17, 14, 15, 16], [6, 20, 15, 13, 17, 7], [13, 14, 20, 21, 22, 16], [0, 13, 15, 22, 2, 1], [7, 14, 13, 18, 8], [8, 17, 13, 19, 10, 9], [10, 18, 13, 12, 11], [5, 21, 15, 14, 6], [4, 22, 15, 20, 5], [2, 16, 15, 21, 4, 3]]
theorem checkedRing5272_6134 : ReverseStar.ringCheck adjRow5272 orders5272_6134 = true := by decide +kernel
noncomputable def orders5273_6135 : Rules.Star.Rows := [[8, 9, 17, 16, 14, 15, 18, 19], [0, 1, 15, 13, 16], [1, 20, 18, 13, 14], [0, 14, 13, 17, 11, 12], [9, 10, 11, 16, 13], [13, 15, 20, 22, 21, 19], [6, 7, 8, 13, 18, 21], [1, 2, 22, 18, 15], [4, 5, 6, 19, 18, 22], [2, 3, 4, 21, 18, 20]]
theorem checkedRing5273_6135 : ReverseStar.ringCheck adjRow5273 orders5273_6135 = true := by decide +kernel
noncomputable def orders5274_6136 : Rules.Star.Rows := [[3, 4, 5, 18, 14, 15, 16, 17], [13, 18, 21, 19, 15], [10, 16, 13, 14, 19], [10, 22, 20, 17, 13, 15], [1, 2, 3, 13, 16, 20], [5, 6, 7, 21, 14, 13], [9, 10, 15, 14, 21], [0, 1, 17, 16, 22, 12], [7, 8, 9, 19, 14, 18], [10, 11, 12, 20, 16]]
theorem checkedRing5274_6136 : ReverseStar.ringCheck adjRow5274 orders5274_6136 = true := by decide +kernel
noncomputable def orders5275_6137 : Rules.Star.Rows := [[7, 8, 9, 18, 17, 16, 15, 14], [5, 6, 7, 13, 15, 19], [13, 16, 20, 19, 14], [2, 3, 20, 15, 13, 17], [1, 2, 16, 13, 18, 21], [9, 10, 22, 21, 17, 13], [4, 5, 14, 15, 20], [3, 4, 19, 15, 16], [0, 1, 17, 18, 22, 12], [10, 11, 12, 21, 18]]
theorem checkedRing5275_6137 : ReverseStar.ringCheck adjRow5275 orders5275_6137 = true := by decide +kernel
noncomputable def orders5276_6138 : Rules.Star.Rows := [[2, 3, 19, 14, 15, 17], [13, 19, 21, 22, 16, 15], [0, 17, 13, 14, 16, 18, 11, 12], [7, 20, 18, 15, 14, 22], [0, 1, 2, 13, 15], [9, 10, 11, 15, 16, 20], [3, 4, 21, 14, 13], [7, 8, 9, 18, 16], [4, 5, 22, 14, 19], [5, 6, 7, 16, 14, 21]]
theorem checkedRing5276_6138 : ReverseStar.ringCheck adjRow5276 orders5276_6138 = true := by decide +kernel
noncomputable def orders5277_6139 : Rules.Star.Rows := [[2, 3, 22, 15, 14, 21], [0, 21, 13, 15, 16, 20, 11, 12], [5, 17, 16, 14, 13, 22], [14, 15, 17, 19, 18, 20], [5, 6, 7, 19, 16, 15], [8, 9, 10, 20, 16, 19], [7, 8, 18, 16, 17], [10, 11, 14, 16, 18], [0, 1, 2, 13, 14], [3, 4, 5, 15, 13]]
theorem checkedRing5277_6139 : ReverseStar.ringCheck adjRow5277 orders5277_6139 = true := by decide +kernel
noncomputable def orders5278_6140 : Rules.Star.Rows := [[6, 7, 8, 17, 16, 14, 15, 18], [0, 20, 15, 13, 16], [13, 14, 20, 19, 18], [0, 14, 13, 17, 21], [8, 9, 22, 21, 16, 13], [4, 5, 6, 13, 15, 19], [2, 3, 4, 18, 15, 20], [0, 1, 2, 19, 15, 14], [0, 16, 17, 22, 11, 12], [9, 10, 11, 21, 17]]
theorem checkedRing5278_6140 : ReverseStar.ringCheck adjRow5278 orders5278_6140 = true := by decide +kernel
noncomputable def orders5279_6141 : Rules.Star.Rows := [[6, 7, 8, 16, 17, 18, 14, 15], [2, 19, 15, 13, 18], [4, 5, 6, 13, 14, 19], [8, 9, 10, 20, 17, 13], [13, 16, 20, 22, 21, 18], [1, 2, 14, 13, 17, 21], [2, 3, 4, 15, 14], [10, 11, 22, 17, 16], [0, 1, 18, 17, 22, 12], [11, 12, 21, 17, 20]]
theorem checkedRing5279_6141 : ReverseStar.ringCheck adjRow5279 orders5279_6141 = true := by decide +kernel
noncomputable def orders5280_6142 : Rules.Star.Rows := [[3, 4, 5, 14, 15, 16, 17, 18], [5, 6, 7, 15, 13], [7, 8, 19, 16, 13, 14], [10, 20, 17, 13, 15, 19], [13, 16, 20, 22, 21, 18], [1, 2, 3, 13, 17, 21], [8, 9, 10, 16, 15], [10, 11, 22, 17, 16], [0, 1, 18, 17, 22, 12], [11, 12, 21, 17, 20]]
theorem checkedRing5280_6142 : ReverseStar.ringCheck adjRow5280 orders5280_6142 = true := by decide +kernel
noncomputable def orders5281_6143 : Rules.Star.Rows := [[3, 4, 5, 14, 15, 16, 17, 18], [5, 6, 7, 19, 15, 13], [13, 14, 19, 20, 16], [9, 10, 17, 13, 15, 20], [10, 22, 21, 18, 13, 16], [1, 2, 3, 13, 17, 21], [7, 8, 20, 15, 14], [8, 9, 16, 15, 19], [0, 1, 18, 17, 22, 12], [10, 11, 12, 21, 17]]
theorem checkedRing5281_6143 : ReverseStar.ringCheck adjRow5281 orders5281_6143 = true := by decide +kernel
noncomputable def orders5282_6144 : Rules.Star.Rows := [[6, 7, 8, 14, 15, 16, 17, 18], [8, 9, 19, 15, 13], [13, 14, 19, 22, 20, 16], [1, 2, 17, 13, 15, 20], [2, 21, 18, 13, 16], [4, 5, 6, 13, 17, 21], [9, 10, 22, 15, 14], [0, 1, 16, 15, 22, 12], [2, 3, 4, 18, 17], [10, 11, 12, 20, 15, 19]]
theorem checkedRing5282_6144 : ReverseStar.ringCheck adjRow5282 orders5282_6144 = true := by decide +kernel
noncomputable def orders5283_6145 : Rules.Star.Rows := [[0, 12, 18, 14, 15, 16], [13, 18, 19, 22, 21, 15], [4, 17, 16, 13, 14, 21, 6, 5], [0, 13, 15, 17, 20], [2, 20, 16, 15, 4, 3], [11, 19, 14, 13, 12], [10, 22, 14, 18, 11], [0, 16, 17, 2, 1], [6, 15, 14, 22, 8, 7], [8, 21, 14, 19, 10, 9]]
theorem checkedRing5283_6145 : ReverseStar.ringCheck adjRow5283 orders5283_6145 = true := by decide +kernel
noncomputable def orders5284_6146 : Rules.Star.Rows := [[6, 7, 8, 14, 15, 16, 17, 18], [8, 9, 10, 15, 13], [10, 22, 19, 16, 13, 14], [1, 20, 17, 13, 15, 19], [13, 16, 20, 21, 18], [4, 5, 6, 13, 17, 21], [0, 1, 16, 15, 22, 12], [1, 2, 21, 17, 16], [2, 3, 4, 18, 17, 20], [10, 11, 12, 19, 15]]
theorem checkedRing5284_6146 : ReverseStar.ringCheck adjRow5284 orders5284_6146 = true := by decide +kernel
noncomputable def orders5285_6147 : Rules.Star.Rows := [[6, 7, 8, 18, 17, 16, 15, 14], [5, 6, 13, 15, 19], [2, 3, 19, 14, 13, 16], [1, 2, 15, 13, 17, 20], [13, 18, 21, 20, 16], [8, 9, 22, 21, 17, 13], [3, 4, 5, 14, 15], [0, 1, 16, 17, 21, 12], [11, 12, 20, 17, 18, 22], [9, 10, 11, 21, 18]]
theorem checkedRing5285_6147 : ReverseStar.ringCheck adjRow5285 orders5285_6147 = true := by decide +kernel
noncomputable def orders5286_6148 : Rules.Star.Rows := [[0, 1, 14, 15, 16, 17, 18, 19], [1, 2, 3, 22, 15, 13], [13, 14, 22, 21, 16], [6, 17, 13, 15, 21], [6, 7, 8, 18, 13, 16], [8, 9, 20, 19, 13, 17], [0, 13, 18, 20, 11, 12], [9, 10, 11, 19, 18], [5, 6, 16, 15, 22], [3, 4, 5, 21, 15, 14]]
theorem checkedRing5286_6148 : ReverseStar.ringCheck adjRow5286 orders5286_6148 = true := by decide +kernel
noncomputable def orders5287_6149 : Rules.Star.Rows := [[5, 6, 7, 16, 15, 14, 18, 17], [0, 19, 18, 13, 15, 12], [11, 12, 14, 13, 16, 20], [7, 8, 21, 20, 15, 13], [3, 4, 5, 13, 18, 22], [13, 14, 19, 22, 17], [0, 1, 22, 18, 14], [10, 11, 15, 16, 21], [8, 9, 10, 20, 16], [1, 2, 3, 17, 18, 19]]
theorem checkedRing5287_6149 : ReverseStar.ringCheck adjRow5287 orders5287_6149 = true := by decide +kernel
noncomputable def orders5288_6150 : Rules.Star.Rows := [[6, 7, 8, 15, 16, 17, 18, 14], [4, 5, 6, 13, 18], [8, 9, 10, 19, 16, 13], [13, 15, 19, 22, 20, 17], [1, 21, 18, 13, 16, 20], [3, 4, 14, 13, 17, 21], [10, 11, 22, 16, 15], [0, 1, 17, 16, 22, 12], [1, 2, 3, 18, 17], [11, 12, 20, 16, 19]]
theorem checkedRing5288_6150 : ReverseStar.ringCheck adjRow5288 orders5288_6150 = true := by decide +kernel
noncomputable def orders5289_6151 : Rules.Star.Rows := [[6, 7, 19, 18, 14, 15], [0, 1, 17, 16, 15, 13, 18, 21], [5, 6, 13, 14, 16], [3, 4, 5, 15, 14, 17], [1, 2, 3, 16, 14], [13, 19, 22, 20, 21, 14], [7, 8, 9, 22, 18, 13], [10, 11, 12, 21, 18, 22], [0, 14, 18, 20, 12], [9, 10, 20, 18, 19]]
theorem checkedRing5289_6151 : ReverseStar.ringCheck adjRow5289 orders5289_6151 = true := by decide +kernel
noncomputable def orders5290_6152 : Rules.Star.Rows := [[4, 5, 6, 15, 14, 16, 17, 18], [8, 9, 19, 16, 13, 15], [6, 7, 8, 14, 13], [13, 14, 19, 20, 21, 17], [0, 22, 18, 13, 16, 21], [2, 3, 4, 13, 17, 22], [9, 10, 11, 20, 16, 14], [11, 12, 21, 16, 19], [0, 17, 16, 20, 12], [0, 1, 2, 18, 17]]
theorem checkedRing5290_6152 : ReverseStar.ringCheck adjRow5290 orders5290_6152 = true := by decide +kernel
noncomputable def orders5291_6153 : Rules.Star.Rows := [[0, 1, 16, 15, 14, 17, 18, 19], [7, 8, 17, 13, 15, 22], [13, 16, 21, 20, 22, 14], [1, 2, 3, 21, 15, 13], [8, 9, 18, 13, 14], [9, 10, 11, 19, 13, 17], [0, 13, 18, 11, 12], [4, 5, 22, 15, 21], [3, 4, 20, 15, 16], [5, 6, 7, 14, 15, 20]]
theorem checkedRing5291_6153 : ReverseStar.ringCheck adjRow5291 orders5291_6153 = true := by decide +kernel
noncomputable def orders5292_6154 : Rules.Star.Rows := [[7, 8, 9, 17, 16, 15, 14, 18], [13, 15, 19, 21, 18], [2, 19, 14, 13, 16], [1, 2, 15, 13, 17, 20], [9, 10, 22, 20, 16, 13], [5, 6, 7, 13, 14, 21], [2, 3, 21, 14, 15], [0, 1, 16, 17, 22, 12], [3, 4, 5, 18, 14, 19], [10, 11, 12, 20, 17]]
theorem checkedRing5292_6154 : ReverseStar.ringCheck adjRow5292 orders5292_6154 = true := by decide +kernel
noncomputable def orders5293_6155 : Rules.Star.Rows := [[0, 15, 19, 20, 7, 21, 17, 18], [0, 1, 2, 19, 14], [3, 4, 5, 20, 19], [14, 21, 22, 23, 18], [0, 14, 17, 23, 13], [2, 3, 16, 20, 14, 15], [5, 6, 7, 14, 19, 16], [7, 8, 9, 22, 17, 14], [9, 10, 11, 23, 17, 21], [11, 12, 13, 18, 17, 22]]
theorem checkedRing5293_6155 : ReverseStar.ringCheck adjRow5293 orders5293_6155 = true := by decide +kernel
noncomputable def orders5294_6156 : Rules.Star.Rows := [[0, 16, 15, 20, 7, 17, 22, 18], [9, 20, 14, 16, 21, 10], [0, 13, 12, 21, 15, 14], [5, 23, 22, 14, 7, 6], [0, 14, 22, 19, 2, 1], [2, 18, 22, 23, 4, 3], [7, 14, 15, 9, 8], [10, 15, 16, 12, 11], [14, 17, 23, 19, 18], [4, 19, 22, 17, 5]]
theorem checkedRing5294_6156 : ReverseStar.ringCheck adjRow5294 orders5294_6156 = true := by decide +kernel
noncomputable def orders5295_6157 : Rules.Star.Rows := [[2, 16, 18, 17, 19, 7, 22, 23], [4, 23, 22, 6, 5], [0, 18, 14, 2, 1], [14, 18, 20, 21, 19], [0, 13, 20, 17, 14, 16], [7, 14, 17, 21, 9, 8], [11, 21, 17, 18, 13, 12], [9, 19, 17, 20, 11, 10], [6, 15, 23, 14, 7], [2, 14, 22, 15, 4, 3]]
theorem checkedRing5295_6157 : ReverseStar.ringCheck adjRow5295 orders5295_6157 = true := by decide +kernel
noncomputable def orders5296_6158 : Rules.Star.Rows := [[4, 5, 6, 15, 17, 18, 19, 16], [6, 7, 8, 17, 14], [2, 3, 4, 14, 19], [8, 23, 22, 18, 14, 15], [12, 20, 19, 14, 17, 22], [2, 16, 14, 18, 20, 21], [0, 21, 19, 18, 12, 13], [0, 1, 2, 19, 20], [10, 11, 12, 18, 17, 23], [8, 9, 10, 22, 17]]
theorem checkedRing5296_6158 : ReverseStar.ringCheck adjRow5296 orders5296_6158 = true := by decide +kernel
noncomputable def orders5297_6159 : Rules.Star.Rows := [[8, 9, 19, 18, 15, 16, 17, 20], [0, 1, 2, 16, 14, 18], [2, 3, 17, 14, 15], [3, 4, 21, 20, 14, 16], [0, 15, 14, 19, 22, 23], [9, 10, 11, 22, 18, 14], [6, 7, 8, 14, 17, 21], [4, 5, 6, 20, 17], [11, 12, 23, 18, 19], [0, 18, 22, 12, 13]]
theorem checkedRing5297_6159 : ReverseStar.ringCheck adjRow5297 orders5297_6159 = true := by decide +kernel
noncomputable def orders5298_6160 : Rules.Star.Rows := [[9, 10, 22, 18, 16, 17, 15, 19], [2, 3, 20, 19, 14, 17], [0, 1, 17, 14, 18], [1, 2, 15, 14, 16], [0, 16, 14, 22, 12, 13], [9, 14, 15, 20, 23, 21], [3, 4, 5, 23, 19, 15], [7, 8, 9, 19, 23], [10, 11, 12, 18, 14], [5, 6, 7, 21, 19, 20]]
theorem checkedRing5298_6160 : ReverseStar.ringCheck adjRow5298 orders5298_6160 = true := by decide +kernel
noncomputable def orders5299_6161 : Rules.Star.Rows := [[2, 16, 18, 17, 19, 7, 23, 22], [3, 22, 23, 5, 4], [0, 18, 14, 2, 1], [14, 18, 20, 21, 19], [0, 13, 20, 17, 14, 16], [7, 14, 17, 21, 9, 8], [11, 21, 17, 18, 13, 12], [9, 19, 17, 20, 11, 10], [2, 14, 23, 15, 3], [5, 15, 22, 14, 7, 6]]
theorem checkedRing5299_6161 : ReverseStar.ringCheck adjRow5299 orders5299_6161 = true := by decide +kernel
noncomputable def orders5300_6162 : Rules.Star.Rows := [[0, 16, 15, 17, 18, 19, 20, 21], [4, 5, 17, 14, 16, 23], [0, 1, 2, 23, 15, 14], [5, 6, 7, 18, 14, 15], [7, 8, 22, 19, 14, 17], [10, 11, 20, 14, 18, 22], [11, 12, 21, 14, 19], [0, 14, 20, 12, 13], [8, 9, 10, 19, 18], [2, 3, 4, 15, 16]]
theorem checkedRing5300_6162 : ReverseStar.ringCheck adjRow5300 orders5300_6162 = true := by decide +kernel
noncomputable def orders5301_6163 : Rules.Star.Rows := [[1, 2, 3, 15, 16, 17, 18, 19], [3, 4, 5, 16, 14], [5, 6, 20, 17, 14, 15], [8, 18, 14, 16, 20], [8, 9, 21, 19, 14, 17], [1, 14, 18, 21, 23, 22], [6, 7, 8, 17, 16], [9, 10, 11, 23, 19, 18], [0, 1, 19, 23, 13], [11, 12, 13, 22, 19, 21]]
theorem checkedRing5301_6163 : ReverseStar.ringCheck adjRow5301 orders5301_6163 = true := by decide +kernel
noncomputable def orders5302_6164 : Rules.Star.Rows := [[0, 13, 12, 19, 18, 15, 16, 17], [8, 22, 21, 16, 14, 18], [4, 23, 17, 14, 15, 21], [0, 14, 16, 23, 2, 1], [8, 15, 14, 19, 20], [10, 20, 18, 14, 12, 11], [8, 18, 19, 10, 9], [4, 16, 15, 22, 6, 5], [6, 21, 15, 8, 7], [2, 17, 16, 4, 3]]
theorem checkedRing5302_6164 : ReverseStar.ringCheck adjRow5302 orders5302_6164 = true := by decide +kernel
noncomputable def orders5303_6165 : Rules.Star.Rows := [[2, 17, 16, 23, 9, 21, 19, 20], [5, 19, 21, 7, 6], [14, 17, 18, 22, 23], [0, 18, 16, 14, 2, 1], [0, 13, 12, 22, 16, 17], [4, 20, 14, 21, 15, 5], [2, 14, 19, 4, 3], [7, 15, 19, 14, 9, 8], [11, 23, 16, 18, 12], [9, 14, 16, 22, 11, 10]]
theorem checkedRing5303_6165 : ReverseStar.ringCheck adjRow5303 orders5303_6165 = true := by decide +kernel
noncomputable def orders5304_6166 : Rules.Star.Rows := [[0, 17, 16, 18, 7, 21, 20, 22], [10, 11, 12, 22, 20], [14, 17, 23, 19, 18], [0, 1, 23, 16, 14], [5, 6, 7, 14, 16, 19], [3, 4, 5, 18, 16, 23], [9, 10, 15, 22, 14, 21], [7, 8, 9, 20, 14], [0, 14, 20, 15, 12, 13], [1, 2, 3, 19, 16, 17]]
theorem checkedRing5304_6166 : ReverseStar.ringCheck adjRow5304 orders5304_6166 = true := by decide +kernel
noncomputable def orders5305_6167 : Rules.Star.Rows := [[8, 9, 18, 17, 16, 15, 14, 19], [13, 15, 20, 22, 19], [3, 20, 14, 13, 16], [1, 2, 3, 15, 13, 17], [1, 16, 13, 18, 21], [9, 10, 23, 21, 17, 13], [6, 7, 8, 13, 14, 22], [3, 4, 22, 14, 15], [0, 1, 17, 18, 23, 12], [4, 5, 6, 19, 14, 20], [10, 11, 12, 21, 18]]
theorem checkedRing5305_6167 : ReverseStar.ringCheck adjRow5305 orders5305_6167 = true := by decide +kernel
noncomputable def orders5306_6168 : Rules.Star.Rows := [[3, 16, 15, 14, 9, 19, 18, 17], [8, 9, 13, 15, 20], [13, 16, 21, 20, 14], [3, 4, 5, 21, 15, 13], [1, 2, 3, 13, 18, 22], [13, 19, 23, 22, 17], [9, 10, 11, 23, 18, 13], [7, 8, 14, 15, 21], [5, 6, 7, 20, 15, 16], [0, 1, 17, 18, 23, 12], [11, 12, 22, 18, 19]]
theorem checkedRing5306_6168 : ReverseStar.ringCheck adjRow5306 orders5306_6168 = true := by decide +kernel
noncomputable def orders5307_6169 : Rules.Star.Rows := [[3, 14, 16, 15, 9, 21, 20, 19], [3, 4, 5, 17, 16, 13], [7, 8, 9, 13, 16, 18], [13, 14, 17, 18, 15], [5, 6, 18, 16, 14], [6, 7, 15, 16, 17], [2, 3, 13, 20, 23], [13, 21, 22, 23, 19], [9, 10, 11, 22, 20, 13], [0, 23, 20, 21, 11, 12], [0, 1, 2, 19, 20, 22]]
theorem checkedRing5307_6169 : ReverseStar.ringCheck adjRow5307 orders5307_6169 = true := by decide +kernel
noncomputable def orders5308_6170 : Rules.Star.Rows := [[3, 4, 5, 20, 15, 14, 16, 22], [13, 15, 18, 19, 17, 16], [8, 18, 14, 13, 20, 21], [0, 23, 22, 13, 14, 17], [0, 16, 14, 19, 11, 12], [8, 9, 10, 19, 14, 15], [10, 11, 17, 14, 18], [5, 6, 21, 15, 13], [6, 7, 8, 15, 20], [2, 3, 13, 16, 23], [0, 1, 2, 22, 16]]
theorem checkedRing5308_6170 : ReverseStar.ringCheck adjRow5308 orders5308_6170 = true := by decide +kernel
noncomputable def orders5309_6171 : Rules.Star.Rows := [[0, 1, 15, 14, 16, 21], [8, 9, 17, 16, 13, 15, 18, 19], [1, 2, 18, 14, 13], [13, 14, 17, 22, 21], [9, 10, 22, 16, 14], [2, 3, 23, 19, 14, 15], [7, 8, 14, 18, 23, 20], [5, 6, 7, 19, 23], [0, 13, 16, 22, 11, 12], [10, 11, 21, 16, 17], [3, 4, 5, 20, 19, 18]]
theorem checkedRing5309_6171 : ReverseStar.ringCheck adjRow5309 orders5309_6171 = true := by decide +kernel
noncomputable def orders5310_6172 : Rules.Star.Rows := [[2, 17, 14, 15, 9, 20, 19, 21], [13, 17, 18, 16, 15], [9, 13, 14, 16, 10], [10, 15, 14, 18, 11], [0, 18, 14, 13, 2, 1], [0, 12, 11, 16, 14, 17], [13, 20, 23, 22, 21], [7, 23, 19, 13, 9, 8], [2, 13, 19, 22, 4, 3], [4, 21, 19, 23, 5], [5, 22, 19, 20, 7, 6]]
theorem checkedRing5310_6172 : ReverseStar.ringCheck adjRow5310 orders5310_6172 = true := by decide +kernel
noncomputable def orders5311_6173 : Rules.Star.Rows := [[3, 14, 15, 16, 9, 21, 19, 20], [3, 4, 18, 15, 13], [13, 14, 18, 17, 16], [7, 8, 9, 13, 15, 17], [5, 6, 7, 16, 15, 18], [4, 5, 17, 15, 14], [13, 21, 22, 23, 20], [2, 3, 13, 19, 23], [9, 10, 11, 22, 19, 13], [0, 23, 19, 21, 11, 12], [0, 1, 2, 20, 19, 22]]
theorem checkedRing5311_6173 : ReverseStar.ringCheck adjRow5311 orders5311_6173 = true := by decide +kernel
end DFlat.Cartwheel.Cover
