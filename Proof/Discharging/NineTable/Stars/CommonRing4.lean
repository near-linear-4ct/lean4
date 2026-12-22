import ReverseStar
import AdjProbeRows4
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders273_4210 : Rules.Star.Rows := [[3, 4, 5, 15, 12], [3, 11, 15, 14, 8, 13, 17], [8, 9, 16, 17, 12], [6, 7, 8, 12, 15], [5, 6, 14, 12, 11], [9, 10, 18, 17, 13], [1, 2, 3, 12, 13, 16, 18], [0, 1, 17, 16, 10]]
theorem checkedRing273_4210 : ReverseStar.ringCheck adjRow273 orders273_4210 = true := by decide +kernel
noncomputable def orders306_4211 : Rules.Star.Rows := [[10, 11, 20, 16, 14, 13], [8, 9, 10, 12, 14], [2, 17, 15, 8, 13, 12, 16], [7, 8, 14, 17, 18], [1, 2, 14, 12, 20], [2, 3, 4, 19, 18, 15, 14], [6, 7, 15, 17, 19], [4, 5, 6, 18, 17], [0, 1, 16, 12, 11]]
theorem checkedRing306_4211 : ReverseStar.ringCheck adjRow306 orders306_4211 = true := by decide +kernel
noncomputable def orders256_4212 : Rules.Star.Rows := [[5, 6, 7, 19, 15, 17], [0, 1, 16, 18, 12], [13, 19, 20, 16, 21, 17], [1, 21, 15, 20, 18, 14], [3, 4, 5, 13, 15, 21], [10, 11, 12, 14, 16, 20], [7, 8, 20, 15, 13], [8, 9, 10, 18, 16, 15, 19], [1, 2, 3, 17, 15, 16]]
theorem checkedRing256_4212 : ReverseStar.ringCheck adjRow256 orders256_4212 = true := by decide +kernel
noncomputable def orders257_4213 : Rules.Star.Rows := [[5, 6, 16, 15, 17, 19, 14], [3, 4, 5, 13, 19, 18], [8, 9, 10, 17, 13, 16], [6, 7, 8, 15, 13], [10, 11, 21, 19, 13, 15], [1, 2, 3, 14, 19, 20], [13, 17, 21, 20, 18, 14], [0, 1, 18, 19, 21, 12], [11, 12, 20, 19, 17]]
theorem checkedRing257_4213 : ReverseStar.ringCheck adjRow257 orders257_4213 = true := by decide +kernel
noncomputable def orders258_4214 : Rules.Star.Rows := [[14, 17, 18, 15, 19, 20], [4, 17, 13, 20, 6, 5], [9, 19, 13, 18, 21, 16, 10], [10, 15, 21, 12, 11], [2, 18, 13, 14, 4, 3], [1, 21, 15, 13, 17, 2], [8, 20, 13, 15, 9], [6, 14, 13, 19, 8, 7], [0, 12, 16, 15, 18, 1]]
theorem checkedRing258_4214 : ReverseStar.ringCheck adjRow258 orders258_4214 = true := by decide +kernel
noncomputable def orders259_4215 : Rules.Star.Rows := [[10, 11, 12, 16, 15], [8, 9, 10, 14, 16, 17], [12, 19, 18, 17, 15, 14], [6, 7, 8, 15, 16, 18], [5, 6, 17, 16, 19, 21], [12, 13, 22, 20, 21, 18, 16], [1, 2, 3, 21, 19, 22], [3, 4, 5, 18, 19, 20], [0, 1, 20, 19, 13]]
theorem checkedRing259_4215 : ReverseStar.ringCheck adjRow259 orders259_4215 = true := by decide +kernel
noncomputable def orders260_4216 : Rules.Star.Rows := [[10, 11, 12, 17, 14, 16], [13, 17, 18, 15, 19, 16], [3, 21, 19, 14, 18], [8, 9, 10, 13, 14, 19], [0, 1, 18, 14, 13, 12], [1, 2, 3, 15, 14, 17], [7, 8, 16, 14, 15, 21, 20], [6, 7, 19, 21, 22], [3, 4, 22, 20, 19, 15], [4, 5, 6, 20, 21]]
theorem checkedRing260_4216 : ReverseStar.ringCheck adjRow260 orders260_4216 = true := by decide +kernel
noncomputable def orders261_4217 : Rules.Star.Rows := [[14, 15, 17, 18, 21, 16], [10, 20, 15, 13, 16], [1, 17, 13, 14, 20, 22], [8, 9, 10, 14, 13, 21], [1, 2, 3, 19, 18, 13, 15], [5, 6, 21, 13, 17, 19], [3, 4, 5, 18, 17], [10, 11, 12, 22, 15, 14], [6, 7, 8, 16, 13, 18], [0, 1, 15, 20, 12]]
theorem checkedRing261_4217 : ReverseStar.ringCheck adjRow261 orders261_4217 = true := by decide +kernel
noncomputable def orders262_4218 : Rules.Star.Rows := [[8, 9, 10, 18, 14, 21], [13, 18, 20, 15, 16, 21], [4, 5, 16, 14, 20], [5, 6, 21, 14, 15], [1, 2, 20, 18, 19, 22], [10, 19, 17, 20, 14, 13], [10, 11, 12, 22, 17, 18], [2, 3, 4, 15, 14, 18, 17], [6, 7, 8, 13, 14, 16], [0, 1, 17, 19, 12]]
theorem checkedRing262_4218 : ReverseStar.ringCheck adjRow262 orders262_4218 = true := by decide +kernel
noncomputable def orders263_4219 : Rules.Star.Rows := [[8, 9, 10, 16, 22], [10, 11, 17, 19, 20, 21, 16], [10, 15, 21, 18, 22, 14], [11, 12, 13, 23, 19, 15], [4, 5, 6, 22, 16, 21], [1, 20, 15, 17, 23], [1, 2, 3, 21, 15, 19], [3, 4, 18, 16, 15, 20], [6, 7, 8, 14, 16, 18], [0, 1, 19, 17, 13]]
theorem checkedRing263_4219 : ReverseStar.ringCheck adjRow263 orders263_4219 = true := by decide +kernel
noncomputable def orders264_4220 : Rules.Star.Rows := [[4, 5, 6, 15, 21], [6, 7, 17, 21, 14], [2, 3, 4, 21, 22, 19, 18], [7, 8, 9, 22, 21, 15], [1, 2, 16, 19, 20, 23], [10, 11, 20, 18, 16, 22], [11, 12, 13, 23, 18, 19], [4, 14, 15, 17, 22, 16], [9, 10, 19, 16, 21, 17], [0, 1, 18, 20, 13]]
theorem checkedRing264_4220 : ReverseStar.ringCheck adjRow264 orders264_4220 = true := by decide +kernel
noncomputable def orders265_4221 : Rules.Star.Rows := [[8, 9, 16, 17, 15], [7, 8, 14, 17, 19], [9, 10, 11, 18, 17, 14], [14, 16, 18, 19, 15], [5, 19, 17, 16, 11, 20, 21], [5, 6, 7, 15, 17, 18], [11, 12, 13, 24, 21, 18], [5, 18, 20, 24, 22, 23], [1, 2, 3, 23, 21, 24], [3, 4, 5, 21, 22], [0, 1, 22, 21, 20, 13]]
theorem checkedRing265_4221 : ReverseStar.ringCheck adjRow265 orders265_4221 = true := by decide +kernel
noncomputable def orders267_4222 : Rules.Star.Rows := [[6, 7, 8, 19, 18, 16], [6, 15, 18, 17, 14, 20, 22], [12, 13, 14, 16, 18, 21], [10, 21, 17, 16, 15, 19], [8, 9, 10, 18, 15], [14, 25, 23, 24, 22, 16], [10, 11, 12, 17, 18], [4, 5, 6, 16, 20, 24], [1, 2, 3, 24, 20, 25], [3, 4, 22, 20, 23], [0, 1, 23, 20, 14]]
theorem checkedRing267_4222 : ReverseStar.ringCheck adjRow267 orders267_4222 = true := by decide +kernel
noncomputable def orders268_4223 : Rules.Star.Rows := [[6, 17, 16, 18, 24, 20], [8, 9, 10, 18, 15, 17], [6, 7, 8, 16, 15], [10, 11, 12, 24, 15, 16], [3, 4, 20, 22, 23, 21], [4, 5, 6, 15, 24, 22, 19], [1, 2, 3, 19, 23], [13, 14, 23, 19, 20, 24], [0, 1, 21, 19, 22, 14], [12, 13, 22, 20, 15, 18]]
theorem checkedRing268_4223 : ReverseStar.ringCheck adjRow268 orders268_4223 = true := by decide +kernel
noncomputable def orders269_4224 : Rules.Star.Rows := [[1, 21, 20, 25, 23, 26], [3, 4, 5, 17, 24, 19], [5, 6, 7, 22, 24, 16], [1, 2, 19, 24, 21], [2, 3, 16, 24, 18], [9, 10, 11, 25, 15, 21], [1, 18, 24, 22, 9, 20, 15], [7, 8, 9, 21, 24, 17], [12, 13, 14, 26, 15, 25], [16, 17, 22, 21, 18, 19], [11, 12, 23, 15, 20], [0, 1, 15, 23, 14]]
theorem checkedRing269_4224 : ReverseStar.ringCheck adjRow269 orders269_4224 = true := by decide +kernel
noncomputable def orders270_4225 : Rules.Star.Rows := [[1, 2, 11, 12, 15], [2, 3, 4, 14, 13, 12, 10], [7, 8, 9, 15, 10, 11, 13], [6, 7, 12, 11, 14], [4, 5, 6, 13, 11], [0, 1, 10, 12, 9]]
theorem checkedRing270_4225 : ReverseStar.ringCheck adjRow270 orders270_4225 = true := by decide +kernel
noncomputable def orders271_4226 : Rules.Star.Rows := [[6, 7, 8, 16, 12], [2, 3, 4, 12, 15], [4, 5, 6, 10, 16, 15, 11], [8, 9, 14, 15, 16], [0, 1, 15, 13, 9], [1, 2, 11, 12, 16, 13, 14], [8, 13, 15, 12, 10]]
theorem checkedRing271_4226 : ReverseStar.ringCheck adjRow271 orders271_4226 = true := by decide +kernel
noncomputable def orders272_4227 : Rules.Star.Rows := [[7, 8, 9, 12, 13], [1, 2, 3, 14, 15, 16, 12], [0, 1, 11, 16, 13, 10, 9], [6, 7, 10, 12, 16], [3, 4, 5, 15, 11], [5, 6, 16, 11, 14], [6, 13, 12, 11, 15]]
theorem checkedRing272_4227 : ReverseStar.ringCheck adjRow272 orders272_4227 = true := by decide +kernel
noncomputable def orders274_4228 : Rules.Star.Rows := [[4, 5, 6, 12, 13], [6, 7, 16, 13, 11], [3, 4, 11, 12, 16], [9, 18, 17, 16, 15], [7, 8, 9, 14, 16], [3, 13, 12, 7, 15, 14, 17], [1, 2, 3, 16, 14, 18, 19], [9, 10, 19, 17, 14], [0, 1, 17, 18, 10]]
theorem checkedRing274_4228 : ReverseStar.ringCheck adjRow274 orders274_4228 = true := by decide +kernel
noncomputable def orders275_4229 : Rules.Star.Rows := [[8, 12, 13, 16, 15], [8, 9, 10, 17, 14, 13, 11], [2, 3, 4, 16, 11, 12, 14], [1, 2, 13, 12, 17], [6, 7, 8, 11, 16], [4, 5, 6, 15, 11, 13], [0, 1, 14, 12, 10]]
theorem checkedRing275_4229 : ReverseStar.ringCheck adjRow275 orders275_4229 = true := by decide +kernel
noncomputable def orders276_4230 : Rules.Star.Rows := [[7, 8, 16, 14, 12], [5, 6, 7, 11, 14], [1, 2, 3, 14, 16, 15, 17], [3, 4, 5, 12, 11, 16, 13], [9, 10, 17, 13, 16], [8, 9, 15, 13, 14, 11], [0, 1, 13, 15, 10]]
theorem checkedRing276_4230 : ReverseStar.ringCheck adjRow276 orders276_4230 = true := by decide +kernel
noncomputable def orders277_4231 : Rules.Star.Rows := [[6, 7, 8, 12, 13], [8, 9, 14, 13, 11], [4, 5, 6, 11, 12, 14, 15], [9, 10, 16, 17, 15, 13, 12], [2, 3, 4, 13, 14, 17], [0, 1, 17, 14, 10], [1, 2, 15, 14, 16]]
theorem checkedRing277_4231 : ReverseStar.ringCheck adjRow277 orders277_4231 = true := by decide +kernel
noncomputable def orders278_4232 : Rules.Star.Rows := [[7, 8, 9, 14, 15], [4, 5, 15, 13, 16], [1, 2, 16, 12, 15, 14, 17], [9, 10, 17, 13, 15, 11], [5, 6, 7, 11, 14, 13, 12], [2, 3, 4, 12, 13], [0, 1, 13, 14, 10]]
theorem checkedRing278_4232 : ReverseStar.ringCheck adjRow278 orders278_4232 = true := by decide +kernel
noncomputable def orders279_4233 : Rules.Star.Rows := [[1, 2, 3, 15, 14], [7, 8, 9, 14, 16, 13, 12], [5, 6, 7, 11, 13], [4, 5, 12, 11, 16, 17], [0, 1, 10, 15, 16, 11, 9], [3, 17, 16, 14, 10], [11, 14, 15, 17, 13], [3, 4, 13, 16, 15]]
theorem checkedRing279_4233 : ReverseStar.ringCheck adjRow279 orders279_4233 = true := by decide +kernel
noncomputable def orders280_4234 : Rules.Star.Rows := [[1, 2, 3, 11, 14, 16, 13], [3, 4, 5, 14, 10], [6, 7, 8, 15, 14], [0, 1, 10, 16, 17, 9], [5, 6, 12, 15, 16, 10, 11], [8, 17, 16, 14, 12], [10, 14, 15, 17, 13], [8, 9, 13, 16, 15]]
theorem checkedRing280_4234 : ReverseStar.ringCheck adjRow280 orders280_4234 = true := by decide +kernel
noncomputable def orders281_4235 : Rules.Star.Rows := [[5, 6, 16, 13, 11], [4, 5, 10, 13, 14, 15], [7, 8, 9, 17, 14, 13, 16], [10, 16, 12, 14, 11], [1, 2, 15, 11, 13, 12, 17], [2, 3, 4, 11, 14], [6, 7, 12, 13, 10], [0, 1, 14, 12, 9]]
theorem checkedRing281_4235 : ReverseStar.ringCheck adjRow281 orders281_4235 = true := by decide +kernel
noncomputable def orders282_4236 : Rules.Star.Rows := [[10, 12, 13, 15, 17, 18], [8, 13, 11, 10, 9], [8, 14, 15, 11, 12], [6, 15, 13, 8, 7], [5, 16, 17, 11, 13, 14, 6], [3, 17, 15, 5, 4], [1, 18, 11, 15, 16, 3, 2], [0, 10, 11, 17, 1]]
theorem checkedRing282_4236 : ReverseStar.ringCheck adjRow282 orders282_4236 = true := by decide +kernel
noncomputable def orders283_4237 : Rules.Star.Rows := [[8, 9, 10, 16, 15, 12], [7, 8, 11, 15, 13], [5, 6, 7, 12, 15, 18, 14], [3, 4, 5, 13, 18], [1, 17, 18, 13, 12, 11, 16], [0, 1, 15, 11, 10], [1, 2, 3, 18, 15], [3, 14, 13, 15, 17]]
theorem checkedRing283_4237 : ReverseStar.ringCheck adjRow283 orders283_4237 = true := by decide +kernel
noncomputable def orders284_4238 : Rules.Star.Rows := [[4, 5, 16, 14, 15], [0, 1, 14, 16, 18, 13, 10], [8, 9, 10, 12, 18], [1, 2, 15, 11, 16, 12], [2, 3, 4, 11, 14], [5, 6, 17, 18, 12, 14, 11], [6, 7, 8, 18, 16], [8, 13, 12, 16, 17]]
theorem checkedRing284_4238 : ReverseStar.ringCheck adjRow284 orders284_4238 = true := by decide +kernel
noncomputable def orders285_4239 : Rules.Star.Rows := [[3, 4, 13, 12, 14, 16, 17], [6, 7, 8, 15, 14, 11, 13], [4, 5, 6, 12, 11], [10, 16, 11, 12, 15], [8, 9, 10, 14, 12], [10, 18, 17, 11, 14], [1, 2, 3, 11, 16, 18], [0, 1, 17, 16, 10]]
theorem checkedRing285_4239 : ReverseStar.ringCheck adjRow285 orders285_4239 = true := by decide +kernel
noncomputable def orders286_4240 : Rules.Star.Rows := [[1, 14, 12, 17, 16], [4, 5, 6, 17, 11, 14, 13], [2, 3, 4, 12, 14], [1, 2, 13, 12, 11], [8, 9, 10, 18, 16, 17], [1, 11, 17, 15, 18], [6, 7, 8, 15, 16, 11, 12], [0, 1, 16, 15, 10]]
theorem checkedRing286_4240 : ReverseStar.ringCheck adjRow286 orders286_4240 = true := by decide +kernel
noncomputable def orders287_4241 : Rules.Star.Rows := [[4, 5, 6, 14, 12], [2, 3, 4, 11, 14, 13], [1, 2, 12, 14, 16, 15, 17], [6, 7, 18, 16, 13, 12, 11], [9, 10, 17, 13, 16], [9, 15, 13, 14, 18], [0, 1, 13, 15, 10], [7, 8, 9, 16, 14]]
theorem checkedRing287_4241 : ReverseStar.ringCheck adjRow287 orders287_4241 = true := by decide +kernel
noncomputable def orders288_4242 : Rules.Star.Rows := [[1, 16, 12, 15, 17], [4, 14, 13, 15, 11, 16, 18], [6, 7, 8, 15, 12, 14], [4, 5, 6, 13, 12], [8, 9, 10, 17, 11, 12, 13], [1, 2, 18, 12, 11], [0, 1, 11, 15, 10], [2, 3, 4, 12, 16]]
theorem checkedRing288_4242 : ReverseStar.ringCheck adjRow288 orders288_4242 = true := by decide +kernel
noncomputable def orders289_4243 : Rules.Star.Rows := [[7, 8, 9, 13, 12], [6, 7, 11, 13, 14], [9, 15, 14, 12, 11], [5, 6, 12, 13, 15, 16, 17], [9, 10, 18, 16, 14, 13], [1, 2, 3, 17, 14, 15, 18], [3, 4, 5, 14, 16], [0, 1, 16, 15, 10]]
theorem checkedRing289_4243 : ReverseStar.ringCheck adjRow289 orders289_4243 = true := by decide +kernel
noncomputable def orders290_4244 : Rules.Star.Rows := [[1, 2, 3, 13, 14, 16, 15], [5, 6, 7, 18, 16, 14], [3, 4, 5, 14, 11], [5, 12, 16, 11, 13], [0, 1, 11, 16, 10], [10, 15, 11, 14, 12, 18, 17], [8, 9, 10, 16, 18], [7, 8, 17, 16, 12]]
theorem checkedRing290_4244 : ReverseStar.ringCheck adjRow290 orders290_4244 = true := by decide +kernel
noncomputable def orders291_4245 : Rules.Star.Rows := [[5, 6, 7, 15, 13], [7, 8, 9, 17, 16, 14, 15], [4, 5, 11, 15, 14], [3, 4, 13, 15, 12, 16], [7, 12, 14, 13, 11], [1, 2, 3, 14, 12, 17, 18], [9, 10, 18, 16, 12], [0, 1, 16, 17, 10]]
theorem checkedRing291_4245 : ReverseStar.ringCheck adjRow291 orders291_4245 = true := by decide +kernel
noncomputable def orders292_4246 : Rules.Star.Rows := [[7, 8, 9, 17, 14], [2, 18, 13, 14, 17, 15], [4, 5, 14, 12, 18], [5, 6, 7, 11, 17, 12, 13], [1, 2, 12, 17, 16], [0, 1, 15, 17, 10], [9, 10, 16, 15, 12, 14, 11], [2, 3, 4, 13, 12]]
theorem checkedRing292_4246 : ReverseStar.ringCheck adjRow292 orders292_4246 = true := by decide +kernel
noncomputable def orders293_4247 : Rules.Star.Rows := [[8, 9, 15, 16, 14, 13, 12], [6, 7, 8, 11, 13], [5, 6, 12, 11, 14], [4, 5, 13, 11, 16], [9, 10, 18, 17, 16, 11], [2, 3, 4, 14, 11, 15, 17], [1, 2, 16, 15, 18], [0, 1, 17, 15, 10]]
theorem checkedRing293_4247 : ReverseStar.ringCheck adjRow293 orders293_4247 = true := by decide +kernel
noncomputable def orders294_4248 : Rules.Star.Rows := [[6, 7, 14, 13, 18, 12], [6, 11, 18, 16, 17], [9, 10, 18, 11, 14], [7, 8, 9, 13, 11], [3, 4, 5, 17, 16], [1, 2, 3, 15, 17, 12, 18], [5, 6, 12, 16, 15], [0, 1, 16, 12, 11, 13, 10]]
theorem checkedRing294_4248 : ReverseStar.ringCheck adjRow294 orders294_4248 = true := by decide +kernel
noncomputable def orders295_4249 : Rules.Star.Rows := [[7, 8, 17, 13, 15], [1, 2, 14, 15, 13], [0, 1, 12, 15, 11, 17, 10], [2, 3, 16, 18, 15, 12], [6, 7, 11, 13, 12, 14, 18], [3, 4, 5, 18, 14], [8, 9, 10, 13, 11], [5, 6, 15, 14, 16]]
theorem checkedRing295_4249 : ReverseStar.ringCheck adjRow295 orders295_4249 = true := by decide +kernel
noncomputable def orders296_4250 : Rules.Star.Rows := [[4, 5, 6, 14, 13], [8, 9, 10, 18, 15, 17], [2, 3, 4, 11, 14, 16, 15], [6, 7, 16, 13, 11], [1, 2, 13, 16, 17, 12, 18], [7, 17, 15, 13, 14], [7, 8, 12, 15, 16], [0, 1, 15, 12, 10]]
theorem checkedRing296_4250 : ReverseStar.ringCheck adjRow296 orders296_4250 = true := by decide +kernel
noncomputable def orders297_4251 : Rules.Star.Rows := [[4, 5, 14, 12, 16, 17, 13], [7, 8, 16, 11, 14], [2, 3, 4, 11, 17], [5, 6, 7, 12, 11], [8, 9, 10, 18, 17, 16], [8, 15, 17, 11, 12], [1, 2, 13, 11, 16, 15, 18], [0, 1, 17, 15, 10]]
theorem checkedRing297_4251 : ReverseStar.ringCheck adjRow297 orders297_4251 = true := by decide +kernel
noncomputable def orders298_4252 : Rules.Star.Rows := [[7, 8, 17, 12, 15, 13, 14], [2, 15, 11, 17, 16], [4, 5, 14, 11, 15], [5, 6, 7, 11, 13], [2, 3, 4, 13, 11, 12], [1, 2, 12, 17, 18], [8, 9, 10, 18, 16, 12, 11], [0, 1, 16, 17, 10]]
theorem checkedRing298_4252 : ReverseStar.ringCheck adjRow298 orders298_4252 = true := by decide +kernel
noncomputable def orders299_4253 : Rules.Star.Rows := [[7, 8, 15, 12, 13], [5, 13, 11, 15, 14, 17, 16], [5, 6, 7, 11, 12], [9, 10, 18, 17, 12, 15], [8, 9, 14, 12, 11], [3, 4, 5, 12, 17], [1, 2, 3, 16, 12, 14, 18], [0, 1, 17, 14, 10]]
theorem checkedRing299_4253 : ReverseStar.ringCheck adjRow299 orders299_4253 = true := by decide +kernel
noncomputable def orders300_4254 : Rules.Star.Rows := [[5, 6, 16, 17, 13], [1, 2, 17, 14, 18], [3, 4, 5, 11, 17], [7, 8, 15, 18, 12, 17, 16], [8, 9, 10, 18, 14], [6, 7, 14, 17, 11], [2, 3, 13, 11, 16, 14, 12], [0, 1, 12, 14, 15, 10]]
theorem checkedRing300_4254 : ReverseStar.ringCheck adjRow300 orders300_4254 = true := by decide +kernel
noncomputable def orders301_4255 : Rules.Star.Rows := [[7, 8, 9, 13, 12], [5, 6, 7, 11, 13, 17, 14], [9, 10, 17, 12, 11], [4, 5, 12, 17, 16], [1, 2, 16, 17, 18], [2, 3, 4, 14, 17, 15], [10, 18, 15, 16, 14, 12, 13], [0, 1, 15, 17, 10]]
theorem checkedRing301_4255 : ReverseStar.ringCheck adjRow301 orders301_4255 = true := by decide +kernel
noncomputable def orders302_4256 : Rules.Star.Rows := [[5, 12, 15, 16, 14], [3, 15, 11, 5, 4], [7, 14, 16, 9, 8], [5, 11, 16, 13, 7, 6], [2, 19, 17, 16, 11, 12, 3], [9, 13, 14, 11, 15, 17, 10], [10, 16, 15, 19, 18], [0, 10, 17, 19, 1], [1, 18, 17, 15, 2]]
theorem checkedRing302_4256 : ReverseStar.ringCheck adjRow302 orders302_4256 = true := by decide +kernel
noncomputable def orders303_4257 : Rules.Star.Rows := [[1, 2, 19, 14, 13], [0, 1, 12, 14, 11], [9, 10, 11, 13, 12, 19, 18], [7, 8, 9, 18, 16, 17], [5, 17, 15, 18, 20], [5, 6, 7, 15, 16], [3, 20, 16, 15, 9, 14, 19], [2, 3, 18, 14, 12], [3, 4, 5, 16, 18]]
theorem checkedRing303_4257 : ReverseStar.ringCheck adjRow303 orders303_4257 = true := by decide +kernel
noncomputable def orders304_4258 : Rules.Star.Rows := [[1, 2, 20, 16, 14], [0, 1, 14, 17, 18, 11], [1, 12, 16, 5, 15, 17, 13], [5, 6, 19, 17, 14], [4, 5, 14, 12, 20], [8, 9, 18, 13, 14, 15, 19], [9, 10, 11, 13, 17], [6, 7, 8, 17, 15], [2, 3, 4, 16, 12]]
theorem checkedRing304_4258 : ReverseStar.ringCheck adjRow304 orders304_4258 = true := by decide +kernel
noncomputable def orders305_4259 : Rules.Star.Rows := [[1, 2, 16, 19, 13], [0, 1, 12, 19, 11], [5, 6, 18, 15, 16, 17, 20], [8, 9, 16, 14, 18], [2, 17, 14, 15, 9, 19, 12], [2, 3, 20, 14, 16], [6, 7, 8, 15, 14], [9, 10, 11, 13, 12, 16], [3, 4, 5, 14, 17]]
theorem checkedRing305_4259 : ReverseStar.ringCheck adjRow305 orders305_4259 = true := by decide +kernel
noncomputable def orders307_4260 : Rules.Star.Rows := [[8, 9, 10, 19, 16], [2, 3, 4, 18, 14, 15], [7, 8, 16, 15, 13, 18, 17], [1, 2, 13, 14, 16], [1, 15, 14, 8, 12, 19, 20], [5, 6, 7, 14, 18], [4, 5, 17, 14, 13], [10, 11, 20, 16, 12], [0, 1, 16, 19, 11]]
theorem checkedRing307_4260 : ReverseStar.ringCheck adjRow307 orders307_4260 = true := by decide +kernel
noncomputable def orders308_4261 : Rules.Star.Rows := [[7, 8, 9, 13, 14], [6, 14, 13, 10, 16, 19, 15], [9, 10, 12, 14, 11], [6, 7, 11, 13, 12], [4, 5, 6, 12, 19, 20], [0, 1, 17, 18, 19, 12, 10], [1, 2, 3, 18, 16], [3, 20, 19, 16, 17], [12, 16, 18, 20, 15], [3, 4, 15, 19, 18]]
theorem checkedRing308_4261 : ReverseStar.ringCheck adjRow308 orders308_4261 = true := by decide +kernel
noncomputable def orders309_4262 : Rules.Star.Rows := [[7, 8, 14, 19, 20, 13], [5, 6, 13, 20, 15], [6, 7, 11, 20, 12], [8, 9, 10, 19, 11], [1, 16, 17, 5, 12, 20, 19], [1, 2, 18, 17, 15], [4, 5, 15, 16, 18], [2, 3, 4, 17, 16], [0, 1, 15, 20, 11, 14, 10], [11, 19, 15, 12, 13]]
theorem checkedRing309_4262 : ReverseStar.ringCheck adjRow309 orders309_4262 = true := by decide +kernel
noncomputable def orders310_4263 : Rules.Star.Rows := [[8, 9, 10, 12, 13, 15], [0, 1, 18, 13, 11, 10], [11, 12, 18, 17, 15], [5, 6, 15, 17, 16], [6, 7, 8, 11, 13, 17, 14], [3, 4, 5, 14, 17], [2, 3, 16, 14, 15, 13, 18], [1, 2, 17, 13, 12]]
theorem checkedRing310_4263 : ReverseStar.ringCheck adjRow310 orders310_4263 = true := by decide +kernel
noncomputable def orders311_4264 : Rules.Star.Rows := [[12, 13, 15, 17, 14], [7, 8, 13, 11, 14, 16], [8, 9, 15, 11, 12], [3, 4, 5, 16, 12, 11, 17], [9, 10, 18, 17, 11, 13], [5, 6, 7, 12, 14], [1, 2, 3, 14, 11, 15, 18], [0, 1, 17, 15, 10]]
theorem checkedRing311_4264 : ReverseStar.ringCheck adjRow311 orders311_4264 = true := by decide +kernel
noncomputable def orders312_4265 : Rules.Star.Rows := [[12, 15, 14, 17, 16], [4, 13, 15, 11, 16, 5], [2, 15, 12, 4, 3], [8, 17, 11, 15, 18, 10, 9], [1, 18, 14, 11, 12, 13, 2], [5, 12, 11, 17, 6], [6, 16, 11, 14, 8, 7], [0, 10, 14, 15, 1]]
theorem checkedRing312_4265 : ReverseStar.ringCheck adjRow312 orders312_4265 = true := by decide +kernel
noncomputable def orders313_4266 : Rules.Star.Rows := [[12, 15, 14, 13, 17], [9, 16, 15, 11, 17, 18, 10], [2, 17, 11, 14, 4, 3], [4, 13, 11, 15, 5], [5, 14, 11, 12, 16, 7, 6], [7, 15, 12, 9, 8], [1, 18, 12, 11, 13, 2], [0, 10, 12, 17, 1]]
theorem checkedRing313_4266 : ReverseStar.ringCheck adjRow313 orders313_4266 = true := by decide +kernel
noncomputable def orders314_4267 : Rules.Star.Rows := [[5, 6, 13, 12, 14, 17, 15], [8, 9, 10, 14, 11, 13], [6, 7, 8, 12, 11], [0, 1, 18, 17, 11, 12, 10], [3, 4, 5, 11, 17, 16], [2, 3, 15, 17, 18], [11, 14, 18, 16, 15], [1, 2, 16, 17, 14]]
theorem checkedRing314_4267 : ReverseStar.ringCheck adjRow314 orders314_4267 = true := by decide +kernel
noncomputable def orders315_4268 : Rules.Star.Rows := [[12, 15, 18, 17, 16], [8, 13, 15, 11, 16, 10, 9], [6, 14, 15, 12, 8, 7], [4, 15, 13, 6, 5], [3, 18, 11, 12, 13, 14, 4], [0, 10, 12, 11, 17, 1], [1, 16, 11, 18, 2], [2, 17, 11, 15, 3]]
theorem checkedRing315_4268 : ReverseStar.ringCheck adjRow315 orders315_4268 = true := by decide +kernel
noncomputable def orders316_4269 : Rules.Star.Rows := [[7, 8, 9, 13, 14], [9, 15, 18, 17, 16, 14, 12], [5, 6, 7, 12, 13, 16], [9, 10, 11, 18, 13], [3, 4, 5, 14, 13, 17], [1, 2, 3, 16, 13, 18, 19], [11, 19, 17, 13, 15], [0, 1, 17, 18, 11]]
theorem checkedRing316_4269 : ReverseStar.ringCheck adjRow316 orders316_4269 = true := by decide +kernel
noncomputable def orders317_4270 : Rules.Star.Rows := [[6, 7, 8, 18, 14], [2, 3, 4, 14, 17], [4, 5, 6, 12, 18, 17, 13], [9, 10, 11, 19, 16, 18], [1, 17, 18, 15, 19], [1, 2, 13, 14, 18, 16], [8, 9, 15, 16, 17, 14, 12], [0, 1, 16, 15, 11]]
theorem checkedRing317_4270 : ReverseStar.ringCheck adjRow317 orders317_4270 = true := by decide +kernel
noncomputable def orders318_4271 : Rules.Star.Rows := [[7, 8, 9, 17, 16, 15, 14], [3, 4, 5, 14, 18], [5, 6, 7, 12, 15, 18, 13], [1, 2, 18, 14, 12, 16], [1, 15, 12, 17, 19], [9, 10, 11, 19, 16, 12], [2, 3, 13, 14, 15], [0, 1, 16, 17, 11]]
theorem checkedRing318_4271 : ReverseStar.ringCheck adjRow318 orders318_4271 = true := by decide +kernel
noncomputable def orders319_4272 : Rules.Star.Rows := [[11, 17, 13, 14, 16, 18, 19], [7, 14, 12, 17, 9, 8], [7, 15, 16, 12, 13], [5, 16, 14, 7, 6], [3, 18, 12, 14, 15, 5, 4], [9, 13, 12, 11, 10], [1, 19, 12, 16, 3, 2], [0, 11, 12, 18, 1]]
theorem checkedRing319_4272 : ReverseStar.ringCheck adjRow319 orders319_4272 = true := by decide +kernel
noncomputable def orders266_4273 : Rules.Star.Rows := [[2, 22, 16, 10, 21, 24], [8, 9, 10, 15, 22, 17], [7, 8, 16, 22, 18], [5, 6, 7, 17, 22, 19], [4, 5, 18, 22, 20], [2, 3, 4, 19, 22], [10, 11, 12, 23, 24, 15], [2, 20, 19, 18, 17, 16, 15], [12, 13, 14, 25, 24, 21], [1, 2, 15, 21, 23, 25], [0, 1, 24, 23, 14]]
theorem checkedRing266_4273 : ReverseStar.ringCheck adjRow266 orders266_4273 = true := by decide +kernel
end DFlat.Cartwheel.Cover
