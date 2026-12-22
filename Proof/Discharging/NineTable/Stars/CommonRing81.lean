import ReverseStar
import AdjProbeRows81
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders5184_6047 : Rules.Star.Rows := [[6, 7, 8, 16, 15, 14, 13, 17], [12, 14, 18, 20, 17], [1, 18, 13, 12, 15], [1, 14, 12, 16, 19], [8, 9, 21, 19, 15, 12], [4, 5, 6, 12, 13, 20], [1, 2, 20, 13, 14], [0, 1, 15, 16, 21, 11], [2, 3, 4, 17, 13, 18], [9, 10, 11, 19, 16]]
theorem checkedRing5184_6047 : ReverseStar.ringCheck adjRow5184 orders5184_6047 = true := by decide +kernel
noncomputable def orders5185_6048 : Rules.Star.Rows := [[5, 6, 18, 17, 16, 15, 14, 13], [3, 4, 5, 12, 14], [1, 2, 3, 13, 12, 15], [1, 14, 12, 16, 19], [11, 19, 15, 12, 17, 20], [12, 18, 21, 20, 16], [6, 7, 8, 21, 17, 12], [0, 1, 15, 16, 11], [10, 11, 16, 17, 21], [8, 9, 10, 20, 17, 18]]
theorem checkedRing5185_6048 : ReverseStar.ringCheck adjRow5185 orders5185_6048 = true := by decide +kernel
noncomputable def orders5186_6049 : Rules.Star.Rows := [[6, 7, 8, 17, 16, 15, 14, 13], [5, 6, 12, 14, 18], [12, 15, 19, 18, 13], [1, 2, 19, 14, 12, 16], [1, 15, 12, 17, 20], [8, 9, 21, 20, 16, 12], [4, 5, 13, 14, 19], [2, 3, 4, 18, 14, 15], [0, 1, 16, 17, 21, 11], [9, 10, 11, 20, 17]]
theorem checkedRing5186_6049 : ReverseStar.ringCheck adjRow5186 orders5186_6049 = true := by decide +kernel
noncomputable def orders5187_6050 : Rules.Star.Rows := [[2, 3, 18, 19, 14, 15, 16, 17], [8, 9, 15, 13, 19], [9, 10, 16, 13, 14], [10, 22, 20, 17, 13, 15], [1, 2, 13, 16, 20], [3, 4, 5, 21, 19, 13], [7, 8, 14, 13, 18, 21], [0, 1, 17, 16, 22, 12], [5, 6, 7, 19, 18], [10, 11, 12, 20, 16]]
theorem checkedRing5187_6050 : ReverseStar.ringCheck adjRow5187 orders5187_6050 = true := by decide +kernel
noncomputable def orders5188_6051 : Rules.Star.Rows := [[2, 15, 19, 16, 17, 7, 20, 22], [4, 22, 20, 6, 5], [0, 19, 13, 2, 1], [13, 19, 21, 18, 17], [7, 13, 16, 18, 9, 8], [9, 17, 16, 21, 11, 10], [0, 12, 21, 16, 13, 15], [6, 14, 22, 13, 7], [11, 18, 16, 19, 12], [2, 13, 20, 14, 4, 3]]
theorem checkedRing5188_6051 : ReverseStar.ringCheck adjRow5188 orders5188_6051 = true := by decide +kernel
noncomputable def orders5189_6052 : Rules.Star.Rows := [[5, 15, 14, 17, 12, 19, 18, 21], [9, 10, 17, 13, 15, 16], [5, 6, 7, 16, 14, 13], [7, 8, 9, 14, 15], [10, 11, 12, 13, 14], [13, 19, 20, 22, 21], [0, 20, 18, 13, 12], [0, 1, 22, 18, 19], [3, 4, 5, 13, 18, 22], [1, 2, 3, 21, 18, 20]]
theorem checkedRing5189_6052 : ReverseStar.ringCheck adjRow5189 orders5189_6052 = true := by decide +kernel
noncomputable def orders5190_6053 : Rules.Star.Rows := [[2, 15, 19, 16, 17, 7, 22, 20], [3, 20, 22, 5, 4], [0, 19, 13, 2, 1], [13, 19, 21, 18, 17], [7, 13, 16, 18, 9, 8], [9, 17, 16, 21, 11, 10], [0, 12, 21, 16, 13, 15], [2, 13, 22, 14, 3], [11, 18, 16, 19, 12], [5, 14, 20, 13, 7, 6]]
theorem checkedRing5190_6053 : ReverseStar.ringCheck adjRow5190 orders5190_6053 = true := by decide +kernel
noncomputable def orders5191_6054 : Rules.Star.Rows := [[2, 15, 17, 16, 19, 6, 18, 22], [3, 22, 18, 5, 4], [0, 17, 13, 2, 1], [13, 17, 20, 21, 19], [0, 12, 20, 16, 13, 15], [5, 14, 22, 13, 6], [6, 13, 16, 21, 8, 7], [10, 21, 16, 17, 12, 11], [8, 19, 16, 20, 10, 9], [2, 13, 18, 14, 3]]
theorem checkedRing5191_6054 : ReverseStar.ringCheck adjRow5191 orders5191_6054 = true := by decide +kernel
noncomputable def orders5192_6055 : Rules.Star.Rows := [[8, 9, 19, 18, 17, 16, 15, 14], [6, 7, 8, 13, 15], [5, 6, 14, 13, 16, 20], [3, 20, 15, 13, 17], [1, 2, 3, 16, 13, 18], [1, 17, 13, 19, 21], [9, 10, 22, 21, 18, 13], [3, 4, 5, 15, 16], [0, 1, 18, 19, 22, 12], [10, 11, 12, 21, 19]]
theorem checkedRing5192_6055 : ReverseStar.ringCheck adjRow5192 orders5192_6055 = true := by decide +kernel
noncomputable def orders5193_6056 : Rules.Star.Rows := [[4, 17, 16, 15, 14, 9, 19, 18], [9, 13, 15, 11, 10], [11, 14, 13, 16, 20, 12], [13, 17, 21, 20, 15], [2, 21, 16, 13, 4, 3], [4, 13, 19, 22, 5], [7, 22, 18, 13, 9, 8], [0, 12, 15, 16, 21, 1], [1, 20, 16, 17, 2], [5, 18, 19, 7, 6]]
theorem checkedRing5193_6056 : ReverseStar.ringCheck adjRow5193 orders5193_6056 = true := by decide +kernel
noncomputable def orders5194_6057 : Rules.Star.Rows := [[4, 5, 17, 16, 15, 14, 18, 19], [11, 21, 18, 13, 15], [10, 11, 14, 13, 16, 20], [7, 8, 20, 15, 13, 17], [5, 6, 7, 16, 13], [2, 19, 13, 14, 21, 22], [2, 3, 4, 13, 18], [8, 9, 10, 15, 16], [0, 22, 18, 14, 11, 12], [0, 1, 2, 18, 21]]
theorem checkedRing5194_6057 : ReverseStar.ringCheck adjRow5194 orders5194_6057 = true := by decide +kernel
noncomputable def orders5195_6058 : Rules.Star.Rows := [[1, 2, 3, 16, 15, 14, 17, 20], [7, 19, 17, 13, 15], [7, 14, 13, 16, 18], [3, 4, 5, 18, 15, 13], [9, 22, 20, 13, 14, 19], [5, 6, 7, 15, 16], [7, 8, 9, 17, 14], [0, 1, 13, 17, 22, 21], [0, 20, 22, 11, 12], [9, 10, 11, 21, 20, 17]]
theorem checkedRing5195_6058 : ReverseStar.ringCheck adjRow5195 orders5195_6058 = true := by decide +kernel
noncomputable def orders5196_6059 : Rules.Star.Rows := [[4, 14, 15, 16, 10, 17, 18, 19], [2, 15, 13, 4, 3], [1, 20, 16, 13, 14, 2], [10, 13, 15, 20, 12, 11], [8, 21, 18, 13, 10, 9], [13, 17, 21, 22, 19], [4, 13, 18, 22, 6, 5], [0, 12, 16, 15, 1], [7, 22, 18, 17, 8], [6, 19, 18, 21, 7]]
theorem checkedRing5196_6059 : ReverseStar.ringCheck adjRow5196 orders5196_6059 = true := by decide +kernel
noncomputable def orders5197_6060 : Rules.Star.Rows := [[2, 3, 4, 18, 16, 14, 15, 17], [9, 10, 21, 15, 13, 16], [0, 17, 13, 14, 21, 22], [9, 14, 13, 18, 19], [0, 1, 2, 13, 15], [4, 5, 20, 19, 16, 13], [7, 8, 9, 16, 18, 20], [5, 6, 7, 19, 18], [10, 11, 22, 15, 14], [0, 15, 21, 11, 12]]
theorem checkedRing5197_6060 : ReverseStar.ringCheck adjRow5197 orders5197_6060 = true := by decide +kernel
noncomputable def orders5198_6061 : Rules.Star.Rows := [[6, 7, 8, 18, 17, 16, 15, 14], [6, 13, 15, 19, 21], [1, 2, 19, 14, 13, 16], [1, 15, 13, 17, 20], [10, 22, 20, 16, 13, 18], [8, 9, 10, 17, 13], [2, 3, 4, 21, 14, 15], [0, 1, 16, 17, 22, 12], [4, 5, 6, 14, 19], [10, 11, 12, 20, 17]]
theorem checkedRing5198_6061 : ReverseStar.ringCheck adjRow5198 orders5198_6061 = true := by decide +kernel
noncomputable def orders5199_6062 : Rules.Star.Rows := [[6, 7, 8, 18, 17, 16, 15, 14], [5, 6, 13, 15, 19], [1, 21, 19, 14, 13, 16], [1, 15, 13, 17, 20], [10, 22, 20, 16, 13, 18], [8, 9, 10, 17, 13], [3, 4, 5, 14, 15, 21], [0, 1, 16, 17, 22, 12], [1, 2, 3, 19, 15], [10, 11, 12, 20, 17]]
theorem checkedRing5199_6062 : ReverseStar.ringCheck adjRow5199 orders5199_6062 = true := by decide +kernel
noncomputable def orders5200_6063 : Rules.Star.Rows := [[0, 12, 20, 16, 18, 17, 14, 15], [2, 15, 13, 17, 21], [0, 13, 14, 2, 1], [6, 18, 13, 20, 22, 7], [4, 21, 14, 13, 18, 5], [5, 17, 13, 16, 6], [9, 22, 20, 11, 10], [11, 19, 22, 16, 13, 12], [2, 14, 17, 4, 3], [7, 16, 20, 19, 9, 8]]
theorem checkedRing5200_6063 : ReverseStar.ringCheck adjRow5200 orders5200_6063 = true := by decide +kernel
noncomputable def orders5201_6064 : Rules.Star.Rows := [[5, 14, 15, 16, 10, 17, 18, 19], [5, 6, 7, 15, 13], [7, 8, 16, 13, 14], [8, 9, 10, 13, 15], [10, 11, 12, 20, 18, 13], [13, 17, 20, 22, 21, 19], [3, 4, 5, 13, 18, 21], [0, 1, 22, 18, 17, 12], [2, 3, 19, 18, 22], [1, 2, 21, 18, 20]]
theorem checkedRing5201_6064 : ReverseStar.ringCheck adjRow5201 orders5201_6064 = true := by decide +kernel
noncomputable def orders5202_6065 : Rules.Star.Rows := [[2, 15, 21, 16, 17, 7, 22, 20], [3, 20, 22, 5, 4], [0, 21, 13, 2, 1], [13, 21, 18, 19, 17], [7, 13, 16, 19, 9, 8], [0, 12, 11, 19, 16, 21], [9, 17, 16, 18, 11, 10], [2, 13, 22, 14, 3], [0, 18, 16, 13, 15], [5, 14, 20, 13, 7, 6]]
theorem checkedRing5202_6065 : ReverseStar.ringCheck adjRow5202 orders5202_6065 = true := by decide +kernel
noncomputable def orders5203_6066 : Rules.Star.Rows := [[6, 7, 17, 16, 15, 14, 18, 19], [0, 1, 18, 13, 15], [0, 14, 13, 16, 20, 12], [9, 10, 20, 15, 13, 17], [7, 8, 9, 16, 13], [1, 2, 22, 19, 13, 14], [6, 13, 18, 22, 21], [10, 11, 12, 15, 16], [4, 5, 6, 19, 22], [2, 3, 4, 21, 19, 18]]
theorem checkedRing5203_6066 : ReverseStar.ringCheck adjRow5203 orders5203_6066 = true := by decide +kernel
noncomputable def orders5204_6067 : Rules.Star.Rows := [[0, 12, 11, 18, 17, 14, 15, 16], [7, 21, 20, 15, 13, 17], [3, 22, 16, 13, 14, 20], [0, 13, 15, 22, 1], [7, 14, 13, 18, 19], [9, 19, 17, 13, 11, 10], [7, 17, 18, 9, 8], [3, 15, 14, 21, 5, 4], [5, 20, 14, 7, 6], [1, 16, 15, 3, 2]]
theorem checkedRing5204_6067 : ReverseStar.ringCheck adjRow5204 orders5204_6067 = true := by decide +kernel
noncomputable def orders5205_6068 : Rules.Star.Rows := [[0, 12, 19, 16, 18, 15, 14, 17], [2, 17, 13, 15, 22], [4, 22, 14, 13, 18], [6, 18, 13, 19, 20, 7], [0, 13, 14, 2, 1], [4, 15, 13, 16, 6, 5], [11, 21, 20, 16, 13, 12], [7, 16, 19, 21, 9, 8], [9, 20, 19, 11, 10], [2, 14, 15, 4, 3]]
theorem checkedRing5205_6068 : ReverseStar.ringCheck adjRow5205 orders5205_6068 = true := by decide +kernel
noncomputable def orders5206_6069 : Rules.Star.Rows := [[4, 17, 16, 15, 14, 9, 19, 18], [9, 13, 15, 11, 10], [11, 14, 13, 16, 20, 12], [13, 17, 21, 20, 15], [2, 21, 16, 13, 4, 3], [4, 13, 19, 22, 6, 5], [8, 22, 18, 13, 9], [0, 12, 15, 16, 21, 1], [1, 20, 16, 17, 2], [6, 18, 19, 8, 7]]
theorem checkedRing5206_6069 : ReverseStar.ringCheck adjRow5206 orders5206_6069 = true := by decide +kernel
noncomputable def orders5207_6070 : Rules.Star.Rows := [[3, 4, 18, 19, 14, 15, 16, 17], [9, 10, 15, 13, 19], [10, 11, 16, 13, 14], [11, 12, 20, 17, 13, 15], [3, 13, 16, 20, 21], [4, 5, 6, 22, 19, 13], [8, 9, 14, 13, 18, 22], [0, 1, 21, 17, 16, 12], [1, 2, 3, 17, 20], [6, 7, 8, 19, 18]]
theorem checkedRing5207_6070 : ReverseStar.ringCheck adjRow5207 orders5207_6070 = true := by decide +kernel
noncomputable def orders5208_6071 : Rules.Star.Rows := [[0, 1, 2, 14, 15, 16, 18, 17], [2, 19, 22, 15, 13], [6, 7, 16, 13, 14, 22], [7, 8, 18, 13, 15], [0, 13, 18, 20, 21], [8, 9, 20, 17, 13, 16], [2, 3, 4, 22, 14], [9, 10, 11, 21, 17, 18], [0, 17, 20, 11, 12], [4, 5, 6, 15, 14, 19]]
theorem checkedRing5208_6071 : ReverseStar.ringCheck adjRow5208 orders5208_6071 = true := by decide +kernel
noncomputable def orders5209_6072 : Rules.Star.Rows := [[3, 4, 18, 19, 14, 15, 16, 17], [10, 11, 15, 13, 19], [11, 12, 16, 13, 14], [0, 1, 17, 13, 15, 12], [1, 2, 3, 13, 16], [4, 20, 22, 21, 19, 13], [9, 10, 14, 13, 18, 21], [4, 5, 6, 22, 18], [8, 9, 19, 18, 22], [6, 7, 8, 21, 18, 20]]
theorem checkedRing5209_6072 : ReverseStar.ringCheck adjRow5209 orders5209_6072 = true := by decide +kernel
noncomputable def orders5210_6073 : Rules.Star.Rows := [[5, 6, 7, 18, 16, 15, 14, 17], [2, 20, 17, 13, 15, 19], [0, 19, 14, 13, 16, 12], [11, 12, 15, 13, 18, 22], [4, 5, 13, 14, 20], [7, 21, 22, 16, 13], [0, 1, 2, 14, 15], [2, 3, 4, 17, 14], [7, 8, 9, 22, 18], [9, 10, 11, 16, 18, 21]]
theorem checkedRing5210_6073 : ReverseStar.ringCheck adjRow5210 orders5210_6073 = true := by decide +kernel
noncomputable def orders5211_6074 : Rules.Star.Rows := [[2, 15, 21, 16, 17, 7, 20, 22], [4, 22, 20, 6, 5], [0, 21, 13, 2, 1], [13, 21, 18, 19, 17], [7, 13, 16, 19, 9, 8], [0, 12, 11, 19, 16, 21], [9, 17, 16, 18, 11, 10], [6, 14, 22, 13, 7], [0, 18, 16, 13, 15], [2, 13, 20, 14, 4, 3]]
theorem checkedRing5211_6074 : ReverseStar.ringCheck adjRow5211 orders5211_6074 = true := by decide +kernel
noncomputable def orders5212_6075 : Rules.Star.Rows := [[3, 15, 16, 17, 9, 18, 19, 20], [3, 4, 5, 16, 14], [5, 6, 21, 17, 14, 15], [8, 9, 14, 16, 21], [9, 10, 11, 19, 14], [11, 23, 22, 20, 14, 18], [1, 2, 3, 14, 19, 22], [6, 7, 8, 17, 16], [0, 1, 20, 19, 23, 13], [11, 12, 13, 22, 19]]
theorem checkedRing5212_6075 : ReverseStar.ringCheck adjRow5212 orders5212_6075 = true := by decide +kernel
noncomputable def orders5213_6076 : Rules.Star.Rows := [[3, 17, 16, 15, 20, 12, 19, 18], [8, 23, 20, 14, 16], [7, 8, 15, 14, 17, 21], [3, 4, 5, 21, 16, 14], [1, 2, 3, 14, 19, 22], [12, 13, 22, 18, 14], [10, 11, 12, 14, 15, 23], [5, 6, 7, 16, 17], [0, 1, 18, 19, 13], [8, 9, 10, 20, 15]]
theorem checkedRing5213_6076 : ReverseStar.ringCheck adjRow5213 orders5213_6076 = true := by decide +kernel
noncomputable def orders5214_6077 : Rules.Star.Rows := [[5, 15, 16, 17, 10, 18, 19, 20], [5, 6, 7, 16, 14], [7, 8, 17, 14, 15], [8, 9, 10, 14, 16], [10, 11, 23, 21, 19, 14], [1, 22, 20, 14, 18, 21], [3, 4, 5, 14, 19, 22], [0, 1, 19, 18, 23, 13], [1, 2, 3, 20, 19], [11, 12, 13, 21, 18]]
theorem checkedRing5214_6077 : ReverseStar.ringCheck adjRow5214 orders5214_6077 = true := by decide +kernel
noncomputable def orders5215_6078 : Rules.Star.Rows := [[2, 15, 16, 17, 9, 18, 19, 20], [1, 21, 16, 14, 2], [11, 17, 14, 15, 21, 23], [9, 14, 16, 11, 10], [7, 19, 14, 9, 8], [6, 22, 20, 14, 18, 7], [2, 14, 19, 22, 4, 3], [0, 13, 23, 16, 15, 1], [4, 20, 19, 6, 5], [11, 16, 21, 13, 12]]
theorem checkedRing5215_6078 : ReverseStar.ringCheck adjRow5215 orders5215_6078 = true := by decide +kernel
noncomputable def orders5216_6079 : Rules.Star.Rows := [[5, 15, 16, 17, 18, 10, 19, 20], [3, 16, 14, 5, 4], [2, 17, 14, 15, 3], [1, 21, 18, 14, 16, 2], [10, 14, 17, 21, 23, 11], [8, 22, 20, 14, 10, 9], [5, 14, 19, 22, 6], [0, 13, 23, 18, 17, 1], [6, 20, 19, 8, 7], [11, 18, 21, 13, 12]]
theorem checkedRing5216_6079 : ReverseStar.ringCheck adjRow5216 orders5216_6079 = true := by decide +kernel
noncomputable def orders5217_6080 : Rules.Star.Rows := [[2, 17, 16, 15, 20, 11, 19, 18], [7, 23, 20, 14, 16], [6, 7, 15, 14, 17, 21], [2, 3, 4, 21, 16, 14], [1, 2, 14, 19, 22], [11, 12, 13, 22, 18, 14], [9, 10, 11, 14, 15, 23], [4, 5, 6, 16, 17], [0, 1, 18, 19, 13], [7, 8, 9, 20, 15]]
theorem checkedRing5217_6080 : ReverseStar.ringCheck adjRow5217 orders5217_6080 = true := by decide +kernel
noncomputable def orders5218_6081 : Rules.Star.Rows := [[2, 14, 13, 18, 8, 17, 16, 15], [12, 14, 19, 22, 18], [0, 19, 13, 12, 2, 1], [2, 12, 16, 20, 4, 3], [12, 17, 21, 20, 15], [6, 21, 16, 12, 8, 7], [8, 12, 13, 22, 10, 9], [0, 11, 22, 13, 14], [4, 15, 16, 21, 5], [5, 20, 16, 17, 6], [10, 18, 13, 19, 11]]
theorem checkedRing5218_6081 : ReverseStar.ringCheck adjRow5218 orders5218_6081 = true := by decide +kernel
noncomputable def orders5219_6082 : Rules.Star.Rows := [[0, 18, 16, 15, 14, 6, 19, 20], [6, 13, 15, 17, 7], [13, 16, 21, 17, 14], [10, 21, 15, 13, 18, 11], [7, 14, 15, 21, 8], [0, 12, 11, 16, 13], [4, 22, 20, 13, 6, 5], [0, 13, 19, 22, 23, 1], [8, 17, 15, 16, 10, 9], [3, 23, 20, 19, 4], [1, 20, 22, 3, 2]]
theorem checkedRing5219_6082 : ReverseStar.ringCheck adjRow5219 orders5219_6082 = true := by decide +kernel
noncomputable def orders5220_6083 : Rules.Star.Rows := [[3, 17, 16, 15, 14, 7, 19, 18], [7, 13, 15, 9, 8], [9, 14, 13, 16, 20], [13, 17, 21, 23, 20, 15], [1, 21, 16, 13, 3, 2], [3, 13, 19, 22, 4], [6, 22, 18, 13, 7], [9, 15, 16, 23, 10], [0, 12, 23, 16, 17, 1], [4, 18, 19, 6, 5], [10, 20, 16, 21, 12, 11]]
theorem checkedRing5220_6083 : ReverseStar.ringCheck adjRow5220 orders5220_6083 = true := by decide +kernel
noncomputable def orders5221_6084 : Rules.Star.Rows := [[4, 14, 15, 16, 17, 10, 18, 19], [2, 15, 13, 4, 3], [2, 20, 16, 13, 14], [13, 15, 20, 21, 17], [10, 13, 16, 21, 12, 11], [10, 22, 23, 19, 13], [4, 13, 18, 23, 6, 5], [1, 21, 16, 15, 2], [0, 12, 17, 16, 20, 1], [8, 23, 18, 10, 9], [6, 19, 18, 22, 8, 7]]
theorem checkedRing5221_6084 : ReverseStar.ringCheck adjRow5221 orders5221_6084 = true := by decide +kernel
noncomputable def orders5222_6085 : Rules.Star.Rows := [[2, 3, 4, 17, 15, 14, 16, 18], [11, 16, 13, 15, 20, 21], [7, 20, 14, 13, 17, 19], [11, 12, 22, 18, 13, 14], [4, 5, 19, 15, 13], [2, 13, 16, 22, 23], [5, 6, 7, 15, 17], [7, 8, 9, 21, 14, 15], [9, 10, 11, 14, 20], [0, 23, 18, 16, 12], [0, 1, 2, 18, 22]]
theorem checkedRing5222_6085 : ReverseStar.ringCheck adjRow5222 orders5222_6085 = true := by decide +kernel
noncomputable def orders5223_6086 : Rules.Star.Rows := [[2, 17, 16, 15, 14, 8, 20, 21], [8, 13, 15, 19, 10, 9], [13, 16, 18, 19, 14], [0, 18, 15, 13, 17], [0, 16, 13, 2, 1], [0, 12, 19, 15, 16], [10, 14, 15, 18, 12, 11], [6, 22, 21, 13, 8, 7], [2, 13, 20, 22, 23, 3], [5, 23, 21, 20, 6], [3, 21, 22, 5, 4]]
theorem checkedRing5223_6086 : ReverseStar.ringCheck adjRow5223 orders5223_6086 = true := by decide +kernel
noncomputable def orders5224_6087 : Rules.Star.Rows := [[3, 16, 15, 14, 9, 19, 18, 17], [8, 9, 13, 15, 20], [13, 16, 21, 20, 14], [3, 4, 5, 21, 15, 13], [1, 2, 3, 13, 18], [1, 17, 13, 19, 22], [9, 10, 23, 22, 18, 13], [7, 8, 14, 15, 21], [5, 6, 7, 20, 15, 16], [0, 1, 18, 19, 23, 12], [10, 11, 12, 22, 19]]
theorem checkedRing5224_6087 : ReverseStar.ringCheck adjRow5224 orders5224_6087 = true := by decide +kernel
noncomputable def orders5225_6088 : Rules.Star.Rows := [[1, 14, 15, 10, 17, 19, 20, 18], [0, 16, 15, 13, 1], [10, 13, 14, 16, 11], [0, 12, 11, 15, 14], [8, 19, 13, 10, 9], [1, 13, 20, 21, 3, 2], [7, 23, 20, 13, 17, 8], [13, 19, 23, 22, 21, 18], [3, 18, 20, 22, 4], [4, 21, 20, 23, 5], [5, 22, 20, 19, 7, 6]]
theorem checkedRing5225_6088 : ReverseStar.ringCheck adjRow5225 orders5225_6088 = true := by decide +kernel
noncomputable def orders5226_6089 : Rules.Star.Rows := [[0, 18, 17, 19, 7, 23, 14, 22], [10, 15, 22, 13, 23, 16], [10, 11, 12, 22, 14], [8, 9, 10, 14, 23], [13, 18, 21, 20, 19], [0, 1, 21, 17, 13], [5, 6, 7, 13, 17, 20], [3, 4, 5, 19, 17, 21], [1, 2, 3, 20, 17, 18], [0, 13, 14, 15, 12], [7, 8, 16, 14, 13]]
theorem checkedRing5226_6089 : ReverseStar.ringCheck adjRow5226 orders5226_6089 = true := by decide +kernel
noncomputable def orders5227_6090 : Rules.Star.Rows := [[2, 14, 15, 16, 8, 17, 18, 19], [2, 3, 20, 15, 13], [13, 14, 20, 21, 16], [6, 7, 8, 13, 15, 21], [8, 9, 10, 18, 13], [10, 23, 22, 19, 13, 17], [1, 2, 13, 18, 22], [3, 4, 21, 15, 14], [4, 5, 6, 16, 15, 20], [0, 1, 19, 18, 23, 12], [10, 11, 12, 22, 18]]
theorem checkedRing5227_6090 : ReverseStar.ringCheck adjRow5227 orders5227_6090 = true := by decide +kernel
noncomputable def orders5228_6091 : Rules.Star.Rows := [[7, 14, 15, 11, 17, 18, 19, 20], [7, 8, 16, 15, 13], [10, 11, 13, 14, 16], [8, 9, 10, 15, 14], [0, 18, 13, 11, 12], [0, 1, 23, 19, 13, 17], [13, 18, 23, 22, 21, 20], [5, 6, 7, 13, 19, 21], [3, 4, 5, 20, 19, 22], [2, 3, 21, 19, 23], [1, 2, 22, 19, 18]]
theorem checkedRing5228_6091 : ReverseStar.ringCheck adjRow5228 orders5228_6091 = true := by decide +kernel
noncomputable def orders5229_6092 : Rules.Star.Rows := [[2, 14, 15, 16, 17, 9, 18, 19], [2, 3, 4, 15, 13], [4, 20, 16, 13, 14], [13, 15, 20, 21, 17], [7, 8, 9, 13, 16, 21], [9, 10, 23, 22, 19, 13], [1, 2, 13, 18, 22], [4, 5, 21, 16, 15], [5, 6, 7, 17, 16, 20], [0, 1, 19, 18, 23, 12], [10, 11, 12, 22, 18]]
theorem checkedRing5229_6092 : ReverseStar.ringCheck adjRow5229 orders5229_6092 = true := by decide +kernel
noncomputable def orders5230_6093 : Rules.Star.Rows := [[1, 14, 19, 22, 20], [1, 15, 17, 21, 8, 16, 19, 13], [0, 18, 17, 14, 1], [6, 19, 14, 8, 7], [14, 15, 18, 23, 21], [0, 12, 23, 17, 15], [5, 22, 13, 14, 16, 6], [1, 13, 22, 3, 2], [8, 14, 17, 23, 10, 9], [3, 20, 13, 19, 5, 4], [10, 21, 17, 18, 12, 11]]
theorem checkedRing5230_6093 : ReverseStar.ringCheck adjRow5230 orders5230_6093 = true := by decide +kernel
noncomputable def orders5231_6094 : Rules.Star.Rows := [[8, 14, 19, 22, 20], [2, 16, 19, 13, 8, 21, 17, 15], [2, 14, 17, 18, 3], [0, 19, 14, 2, 1], [14, 21, 23, 18, 15], [3, 15, 17, 23, 4], [0, 12, 22, 13, 14, 16], [8, 13, 22, 10, 9], [6, 23, 17, 14, 8, 7], [10, 20, 13, 19, 12, 11], [4, 18, 17, 21, 6, 5]]
theorem checkedRing5231_6094 : ReverseStar.ringCheck adjRow5231 orders5231_6094 = true := by decide +kernel
noncomputable def orders5232_6095 : Rules.Star.Rows := [[3, 17, 16, 15, 14, 10, 19, 18], [8, 9, 10, 13, 15], [7, 8, 14, 13, 16, 20], [13, 17, 21, 20, 15], [3, 4, 5, 21, 16, 13], [1, 2, 3, 13, 19, 22], [10, 23, 22, 18, 13], [6, 7, 15, 16, 21], [5, 6, 20, 16, 17], [0, 1, 18, 19, 23, 12], [10, 11, 12, 22, 19]]
theorem checkedRing5232_6095 : ReverseStar.ringCheck adjRow5232 orders5232_6095 = true := by decide +kernel
noncomputable def orders5233_6096 : Rules.Star.Rows := [[3, 17, 16, 15, 14, 10, 19, 18], [8, 9, 10, 13, 15], [8, 14, 13, 16, 20], [13, 17, 21, 20, 15], [3, 4, 5, 21, 16, 13], [1, 2, 3, 13, 19, 22], [10, 23, 22, 18, 13], [7, 8, 15, 16, 21], [5, 6, 7, 20, 16, 17], [0, 1, 18, 19, 23, 12], [10, 11, 12, 22, 19]]
theorem checkedRing5233_6096 : ReverseStar.ringCheck adjRow5233 orders5233_6096 = true := by decide +kernel
noncomputable def orders5234_6097 : Rules.Star.Rows := [[2, 16, 15, 14, 8, 19, 18, 17], [7, 8, 13, 15, 20], [13, 16, 21, 20, 14], [2, 3, 4, 21, 15, 13], [1, 2, 13, 18, 22], [10, 23, 22, 17, 13, 19], [8, 9, 10, 18, 13], [6, 7, 14, 15, 21], [4, 5, 6, 20, 15, 16], [0, 1, 17, 18, 23, 12], [10, 11, 12, 22, 18]]
theorem checkedRing5234_6097 : ReverseStar.ringCheck adjRow5234 orders5234_6097 = true := by decide +kernel
noncomputable def orders5235_6098 : Rules.Star.Rows := [[2, 14, 15, 16, 17, 9, 18, 19], [2, 3, 4, 15, 13], [4, 5, 20, 16, 13, 14], [13, 15, 20, 21, 17], [7, 8, 9, 13, 16, 21], [9, 10, 23, 22, 19, 13], [1, 2, 13, 18, 22], [5, 6, 21, 16, 15], [6, 7, 17, 16, 20], [0, 1, 19, 18, 23, 12], [10, 11, 12, 22, 18]]
theorem checkedRing5235_6098 : ReverseStar.ringCheck adjRow5235 orders5235_6098 = true := by decide +kernel
noncomputable def orders5236_6099 : Rules.Star.Rows := [[2, 17, 16, 15, 14, 8, 20, 21], [8, 13, 15, 19, 10, 9], [13, 16, 18, 19, 14], [0, 18, 15, 13, 17], [0, 16, 13, 2, 1], [0, 12, 19, 15, 16], [10, 14, 15, 18, 12, 11], [7, 23, 22, 21, 13, 8], [2, 13, 20, 22, 4, 3], [4, 21, 20, 23, 5], [5, 22, 20, 7, 6]]
theorem checkedRing5236_6099 : ReverseStar.ringCheck adjRow5236 orders5236_6099 = true := by decide +kernel
noncomputable def orders5237_6100 : Rules.Star.Rows := [[7, 8, 9, 17, 15, 14, 16, 18], [0, 22, 21, 16, 13, 15], [0, 14, 13, 17, 20, 12], [4, 19, 18, 13, 14, 21], [9, 10, 20, 15, 13], [7, 13, 16, 19, 23], [4, 5, 23, 18, 16], [10, 11, 12, 15, 17], [2, 3, 4, 16, 14, 22], [0, 1, 2, 21, 14], [5, 6, 7, 18, 19]]
theorem checkedRing5237_6100 : ReverseStar.ringCheck adjRow5237 orders5237_6100 = true := by decide +kernel
noncomputable def orders5238_6101 : Rules.Star.Rows := [[2, 17, 16, 15, 14, 9, 19, 18], [7, 8, 9, 13, 15], [7, 14, 13, 16, 20], [13, 17, 21, 20, 15], [2, 3, 4, 21, 16, 13], [1, 2, 13, 19, 22], [9, 10, 23, 22, 18, 13], [6, 7, 15, 16, 21], [4, 5, 6, 20, 16, 17], [0, 1, 18, 19, 23, 12], [10, 11, 12, 22, 19]]
theorem checkedRing5238_6101 : ReverseStar.ringCheck adjRow5238 orders5238_6101 = true := by decide +kernel
noncomputable def orders5239_6102 : Rules.Star.Rows := [[2, 17, 16, 15, 14, 9, 19, 18], [7, 8, 9, 13, 15], [6, 7, 14, 13, 16, 20], [13, 17, 21, 20, 15], [2, 3, 4, 21, 16, 13], [1, 2, 13, 19, 22], [9, 10, 23, 22, 18, 13], [5, 6, 15, 16, 21], [4, 5, 20, 16, 17], [0, 1, 18, 19, 23, 12], [10, 11, 12, 22, 19]]
theorem checkedRing5239_6102 : ReverseStar.ringCheck adjRow5239 orders5239_6102 = true := by decide +kernel
noncomputable def orders5240_6103 : Rules.Star.Rows := [[0, 18, 16, 15, 14, 6, 19, 20], [6, 13, 15, 17, 7], [13, 16, 21, 17, 14], [10, 21, 15, 13, 18, 11], [7, 14, 15, 21, 8], [0, 12, 11, 16, 13], [5, 23, 22, 20, 13, 6], [0, 13, 19, 22, 2, 1], [8, 17, 15, 16, 10, 9], [2, 20, 19, 23, 3], [3, 22, 19, 5, 4]]
theorem checkedRing5240_6103 : ReverseStar.ringCheck adjRow5240 orders5240_6103 = true := by decide +kernel
noncomputable def orders5241_6104 : Rules.Star.Rows := [[3, 4, 20, 16, 19], [0, 18, 16, 20, 6, 17, 21, 15], [0, 14, 21, 23, 22], [13, 20, 14, 18, 19], [6, 7, 8, 21, 14], [0, 1, 2, 19, 16, 14], [2, 3, 13, 16, 18], [4, 5, 6, 14, 16, 13], [8, 9, 23, 15, 14, 17], [0, 15, 23, 11, 12], [9, 10, 11, 22, 15, 21]]
theorem checkedRing5241_6104 : ReverseStar.ringCheck adjRow5241 orders5241_6104 = true := by decide +kernel
noncomputable def orders5242_6105 : Rules.Star.Rows := [[2, 15, 14, 11, 19, 18, 17, 16], [11, 13, 15, 20, 12], [1, 20, 14, 13, 2], [2, 13, 17, 4, 3], [4, 16, 13, 18, 21, 5], [13, 19, 22, 23, 21, 17], [9, 22, 18, 13, 11, 10], [0, 12, 14, 15, 1], [5, 17, 18, 23, 6], [8, 23, 18, 19, 9], [6, 21, 18, 22, 8, 7]]
theorem checkedRing5242_6105 : ReverseStar.ringCheck adjRow5242 orders5242_6105 = true := by decide +kernel
noncomputable def orders5243_6106 : Rules.Star.Rows := [[0, 16, 15, 6, 19, 17, 18, 20], [5, 6, 14, 16, 22, 23], [0, 1, 2, 22, 15, 14], [8, 9, 21, 18, 14, 19], [11, 24, 20, 14, 17, 21], [6, 7, 8, 17, 14], [0, 14, 18, 24, 13], [9, 10, 11, 18, 17], [2, 3, 23, 15, 16], [3, 4, 5, 15, 22], [11, 12, 13, 20, 18]]
theorem checkedRing5243_6106 : ReverseStar.ringCheck adjRow5243 orders5243_6106 = true := by decide +kernel
noncomputable def orders5244_6107 : Rules.Star.Rows := [[5, 15, 16, 9, 17, 18, 19, 20], [5, 6, 21, 16, 14], [8, 9, 14, 15, 21], [9, 10, 11, 18, 14], [11, 24, 22, 19, 14, 17], [1, 23, 20, 14, 18, 22], [3, 4, 5, 14, 19, 23], [6, 7, 8, 16, 15], [0, 1, 19, 18, 24, 13], [1, 2, 3, 20, 19], [11, 12, 13, 22, 18]]
theorem checkedRing5244_6107 : ReverseStar.ringCheck adjRow5244 orders5244_6107 = true := by decide +kernel
noncomputable def orders5245_6108 : Rules.Star.Rows := [[5, 15, 16, 13, 20, 18, 17, 19], [3, 22, 16, 14, 5, 4], [0, 13, 14, 15, 22, 23], [7, 19, 14, 18, 21, 8], [10, 21, 17, 14, 20, 24], [5, 14, 17, 7, 6], [12, 24, 18, 14, 13], [8, 17, 18, 10, 9], [2, 23, 16, 15, 3], [0, 16, 22, 2, 1], [10, 18, 20, 12, 11]]
theorem checkedRing5245_6108 : ReverseStar.ringCheck adjRow5245 orders5245_6108 = true := by decide +kernel
noncomputable def orders5246_6109 : Rules.Star.Rows := [[5, 18, 16, 15, 17, 12, 22, 20], [0, 17, 14, 16, 1], [1, 15, 14, 18, 19, 2], [0, 13, 12, 14, 15], [4, 19, 16, 14, 5], [2, 16, 18, 4, 3], [5, 14, 22, 23, 24, 21], [5, 20, 24, 7, 6], [10, 23, 20, 14, 12, 11], [9, 24, 20, 22, 10], [7, 21, 20, 23, 9, 8]]
theorem checkedRing5246_6109 : ReverseStar.ringCheck adjRow5246 orders5246_6109 = true := by decide +kernel
noncomputable def orders5247_6110 : Rules.Star.Rows := [[0, 17, 16, 15, 18, 7, 20, 21], [11, 19, 18, 14, 16], [11, 15, 14, 17, 12], [0, 13, 12, 16, 14], [7, 14, 15, 19, 9, 8], [9, 18, 15, 11, 10], [5, 22, 21, 14, 7, 6], [0, 14, 20, 22, 23, 24], [3, 23, 21, 20, 5, 4], [2, 24, 21, 22, 3], [0, 21, 23, 2, 1]]
theorem checkedRing5247_6110 : ReverseStar.ringCheck adjRow5247 orders5247_6110 = true := by decide +kernel
end DFlat.Cartwheel.Cover
