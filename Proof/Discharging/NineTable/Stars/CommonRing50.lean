import ReverseStar
import AdjProbeRows50
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders3200_4274 : Rules.Star.Rows := [[6, 7, 8, 17, 16, 15, 14], [4, 5, 6, 13, 15], [3, 4, 14, 13, 16, 18], [1, 18, 15, 13, 17, 19, 20], [8, 9, 21, 19, 16, 13], [1, 2, 3, 15, 16], [11, 12, 20, 16, 17, 21], [0, 1, 16, 19, 12], [9, 10, 11, 19, 17]]
theorem checkedRing3200_4274 : ReverseStar.ringCheck adjRow3200 orders3200_4274 = true := by decide +kernel
noncomputable def orders3201_4275 : Rules.Star.Rows := [[2, 18, 17, 15, 14, 21, 20], [9, 10, 11, 21, 13, 15, 16], [7, 16, 14, 13, 17], [7, 8, 9, 14, 15], [6, 7, 15, 13, 18, 19], [2, 3, 4, 19, 17, 13], [4, 5, 6, 17, 18], [0, 1, 2, 13, 21], [0, 20, 13, 14, 11, 12]]
theorem checkedRing3201_4275 : ReverseStar.ringCheck adjRow3201 orders3201_4275 = true := by decide +kernel
noncomputable def orders3202_4276 : Rules.Star.Rows := [[0, 14, 15, 16, 17, 18, 19], [0, 1, 2, 15, 13], [2, 3, 4, 16, 13, 14], [4, 5, 17, 13, 15], [5, 6, 7, 18, 13, 16], [7, 8, 9, 20, 19, 13, 17], [0, 13, 18, 20, 21], [9, 10, 11, 21, 19, 18], [0, 19, 20, 11, 12]]
theorem checkedRing3202_4276 : ReverseStar.ringCheck adjRow3202 orders3202_4276 = true := by decide +kernel
noncomputable def orders3203_4277 : Rules.Star.Rows := [[6, 7, 18, 17, 16, 15, 14], [4, 5, 6, 13, 15], [2, 3, 4, 14, 13, 16], [1, 2, 15, 13, 17, 19], [9, 21, 20, 19, 16, 13, 18], [7, 8, 9, 17, 13], [0, 1, 16, 17, 20, 12], [11, 12, 19, 17, 21], [9, 10, 11, 20, 17]]
theorem checkedRing3203_4277 : ReverseStar.ringCheck adjRow3203 orders3203_4277 = true := by decide +kernel
noncomputable def orders3204_4278 : Rules.Star.Rows := [[2, 17, 19, 16, 18, 14, 20], [8, 15, 21, 20, 13, 18, 9], [6, 21, 14, 8, 7], [10, 18, 13, 19, 11], [0, 19, 13, 2, 1], [9, 14, 13, 16, 10], [0, 12, 11, 16, 13, 17], [2, 13, 14, 21, 4, 3], [4, 20, 14, 15, 6, 5]]
theorem checkedRing3204_4278 : ReverseStar.ringCheck adjRow3204 orders3204_4278 = true := by decide +kernel
noncomputable def orders3205_4279 : Rules.Star.Rows := [[8, 9, 18, 17, 16, 15, 14], [6, 7, 8, 13, 15], [5, 6, 14, 13, 16, 19], [1, 2, 3, 19, 15, 13, 17], [1, 16, 13, 18, 20], [9, 10, 21, 20, 17, 13], [3, 4, 5, 15, 16], [0, 1, 17, 18, 21, 12], [10, 11, 12, 20, 18]]
theorem checkedRing3205_4279 : ReverseStar.ringCheck adjRow3205 orders3205_4279 = true := by decide +kernel
noncomputable def orders3206_4280 : Rules.Star.Rows := [[7, 8, 9, 15, 14, 16, 17], [11, 21, 19, 18, 16, 13, 15], [9, 10, 11, 14, 13], [4, 5, 17, 13, 14, 18], [5, 6, 7, 13, 16], [3, 4, 16, 14, 19, 20], [0, 1, 20, 18, 14, 21], [1, 2, 3, 18, 19], [0, 19, 14, 11, 12]]
theorem checkedRing3206_4280 : ReverseStar.ringCheck adjRow3206 orders3206_4280 = true := by decide +kernel
noncomputable def orders3208_4281 : Rules.Star.Rows := [[1, 2, 14, 18, 17, 16, 15], [2, 3, 20, 18, 13], [0, 1, 13, 16, 19, 12], [9, 21, 19, 15, 13, 17], [7, 8, 9, 16, 13, 18], [5, 6, 7, 17, 13, 14, 20], [11, 12, 15, 16, 21], [3, 4, 5, 18, 14], [9, 10, 11, 19, 16]]
theorem checkedRing3208_4281 : ReverseStar.ringCheck adjRow3208 orders3208_4281 = true := by decide +kernel
noncomputable def orders3209_4282 : Rules.Star.Rows := [[1, 2, 3, 14, 15, 16, 17], [3, 4, 18, 15, 13], [6, 7, 8, 16, 13, 14, 18], [8, 9, 19, 17, 13, 15], [1, 13, 16, 19, 21, 20], [4, 5, 6, 15, 14], [9, 10, 21, 17, 16], [0, 1, 17, 21, 12], [10, 11, 12, 20, 17, 19]]
theorem checkedRing3209_4282 : ReverseStar.ringCheck adjRow3209 orders3209_4282 = true := by decide +kernel
noncomputable def orders3210_4283 : Rules.Star.Rows := [[0, 1, 18, 17, 15, 14, 21], [9, 19, 21, 13, 15, 20, 16], [5, 6, 20, 14, 13, 17], [7, 8, 9, 14, 20], [3, 4, 5, 15, 13, 18], [1, 2, 3, 17, 13], [9, 10, 11, 21, 14], [6, 7, 16, 14, 15], [0, 13, 14, 19, 11, 12]]
theorem checkedRing3210_4283 : ReverseStar.ringCheck adjRow3210 orders3210_4283 = true := by decide +kernel
noncomputable def orders3211_4284 : Rules.Star.Rows := [[7, 8, 18, 14, 15, 21, 16], [0, 1, 15, 13, 18, 19, 17], [1, 2, 3, 21, 13, 14], [5, 6, 7, 13, 21], [0, 14, 19, 11, 12], [8, 20, 19, 14, 13], [10, 11, 17, 14, 18, 20], [8, 9, 10, 19, 18], [3, 4, 5, 16, 13, 15]]
theorem checkedRing3211_4284 : ReverseStar.ringCheck adjRow3211 orders3211_4284 = true := by decide +kernel
noncomputable def orders3212_4285 : Rules.Star.Rows := [[6, 7, 8, 16, 15, 14, 18], [0, 19, 18, 13, 15, 17, 12], [10, 17, 14, 13, 16], [8, 9, 10, 15, 13], [10, 11, 12, 14, 15], [5, 6, 13, 14, 19, 20], [0, 1, 21, 20, 18, 14], [3, 4, 5, 18, 19, 21], [1, 2, 3, 20, 19]]
theorem checkedRing3212_4285 : ReverseStar.ringCheck adjRow3212 orders3212_4285 = true := by decide +kernel
noncomputable def orders3213_4286 : Rules.Star.Rows := [[2, 3, 4, 15, 16, 17, 14], [1, 2, 13, 17, 19], [4, 5, 6, 18, 16, 13], [9, 10, 17, 13, 15, 18, 20], [10, 21, 19, 14, 13, 16], [6, 7, 20, 16, 15], [0, 1, 14, 17, 21, 12], [7, 8, 9, 16, 18], [10, 11, 12, 19, 17]]
theorem checkedRing3213_4286 : ReverseStar.ringCheck adjRow3213 orders3213_4286 = true := by decide +kernel
noncomputable def orders3214_4287 : Rules.Star.Rows := [[2, 3, 17, 16, 15, 14, 18], [9, 19, 18, 13, 15], [7, 8, 9, 14, 13, 16], [5, 6, 7, 15, 13, 17], [3, 4, 5, 16, 13], [1, 2, 13, 14, 19, 21, 20], [9, 10, 11, 21, 18, 14], [0, 1, 18, 21, 12], [11, 12, 20, 18, 19]]
theorem checkedRing3214_4287 : ReverseStar.ringCheck adjRow3214 orders3214_4287 = true := by decide +kernel
noncomputable def orders3215_4288 : Rules.Star.Rows := [[2, 3, 4, 17, 16, 15, 14], [1, 2, 13, 15, 18, 20], [10, 11, 18, 14, 13, 16], [9, 10, 15, 13, 17, 19], [4, 5, 6, 21, 19, 16, 13], [11, 12, 20, 14, 15], [8, 9, 16, 17, 21], [0, 1, 14, 18, 12], [6, 7, 8, 19, 17]]
theorem checkedRing3215_4288 : ReverseStar.ringCheck adjRow3215 orders3215_4288 = true := by decide +kernel
noncomputable def orders3216_4289 : Rules.Star.Rows := [[1, 2, 3, 14, 15, 16, 17], [3, 20, 18, 15, 13], [7, 8, 16, 13, 14, 18], [8, 9, 21, 19, 17, 13, 15], [0, 1, 13, 16, 19, 12], [5, 6, 7, 15, 14, 20], [11, 12, 17, 16, 21], [3, 4, 5, 18, 14], [9, 10, 11, 19, 16]]
theorem checkedRing3216_4289 : ReverseStar.ringCheck adjRow3216 orders3216_4289 = true := by decide +kernel
noncomputable def orders3217_4290 : Rules.Star.Rows := [[0, 12, 18, 21, 15, 14, 17], [2, 17, 13, 15, 16, 20, 3], [7, 16, 14, 13, 21, 8], [7, 19, 20, 14, 15], [0, 13, 14, 2, 1], [10, 21, 13, 12, 11], [5, 20, 16, 7, 6], [3, 14, 16, 19, 5, 4], [8, 15, 13, 18, 10, 9]]
theorem checkedRing3217_4290 : ReverseStar.ringCheck adjRow3217 orders3217_4290 = true := by decide +kernel
noncomputable def orders3218_4291 : Rules.Star.Rows := [[0, 12, 20, 21, 16, 15, 14], [0, 13, 15, 2, 1], [2, 14, 13, 16, 17, 4, 3], [9, 18, 17, 15, 13, 21], [4, 15, 16, 18, 19, 5], [7, 19, 17, 16, 9, 8], [5, 17, 18, 7, 6], [10, 21, 13, 12, 11], [9, 16, 13, 20, 10]]
theorem checkedRing3218_4291 : ReverseStar.ringCheck adjRow3218 orders3218_4291 = true := by decide +kernel
noncomputable def orders3219_4292 : Rules.Star.Rows := [[3, 4, 14, 15, 16, 17, 18], [4, 5, 19, 15, 13], [7, 8, 16, 13, 14, 19], [8, 9, 17, 13, 15], [9, 10, 21, 20, 18, 13, 16], [1, 2, 3, 13, 17, 20], [5, 6, 7, 15, 14], [0, 1, 18, 17, 21, 12], [10, 11, 12, 20, 17]]
theorem checkedRing3219_4292 : ReverseStar.ringCheck adjRow3219 orders3219_4292 = true := by decide +kernel
noncomputable def orders3220_4293 : Rules.Star.Rows := [[1, 2, 3, 14, 15, 16, 17], [3, 4, 20, 18, 15, 13], [7, 8, 16, 13, 14, 18], [8, 9, 21, 19, 17, 13, 15], [0, 1, 13, 16, 19, 12], [6, 7, 15, 14, 20], [11, 12, 17, 16, 21], [4, 5, 6, 18, 14], [9, 10, 11, 19, 16]]
theorem checkedRing3220_4293 : ReverseStar.ringCheck adjRow3220 orders3220_4293 = true := by decide +kernel
noncomputable def orders3221_4294 : Rules.Star.Rows := [[0, 1, 2, 14, 15, 16, 17], [2, 3, 4, 21, 18, 15, 13], [7, 8, 16, 13, 14, 18], [8, 9, 19, 17, 13, 15], [0, 13, 16, 19, 20], [6, 7, 15, 14, 21], [9, 10, 11, 20, 17, 16], [0, 17, 19, 11, 12], [4, 5, 6, 18, 14]]
theorem checkedRing3221_4294 : ReverseStar.ringCheck adjRow3221 orders3221_4294 = true := by decide +kernel
noncomputable def orders3222_4295 : Rules.Star.Rows := [[0, 1, 15, 14, 17, 18, 19], [4, 5, 20, 17, 13, 15, 16], [1, 2, 16, 14, 13], [2, 3, 4, 14, 15], [7, 8, 18, 13, 14, 20], [8, 9, 21, 19, 13, 17], [0, 13, 18, 21, 11, 12], [5, 6, 7, 17, 14], [9, 10, 11, 19, 18]]
theorem checkedRing3222_4295 : ReverseStar.ringCheck adjRow3222 orders3222_4295 = true := by decide +kernel
noncomputable def orders3223_4296 : Rules.Star.Rows := [[6, 7, 15, 16, 17, 18, 14], [5, 6, 13, 18, 20], [7, 8, 21, 19, 16, 13], [11, 12, 17, 13, 15, 19], [0, 1, 18, 13, 16, 12], [1, 2, 3, 20, 14, 13, 17], [10, 11, 16, 15, 21], [3, 4, 5, 14, 18], [8, 9, 10, 19, 15]]
theorem checkedRing3223_4296 : ReverseStar.ringCheck adjRow3223 orders3223_4296 = true := by decide +kernel
noncomputable def orders3224_4297 : Rules.Star.Rows := [[9, 10, 14, 15, 16, 17, 18], [10, 21, 19, 15, 13], [1, 2, 16, 13, 14, 19], [2, 3, 4, 17, 13, 15], [4, 5, 6, 20, 18, 13, 16], [8, 9, 13, 17, 20], [0, 1, 15, 14, 21, 12], [6, 7, 8, 18, 17], [10, 11, 12, 19, 14]]
theorem checkedRing3224_4297 : ReverseStar.ringCheck adjRow3224 orders3224_4297 = true := by decide +kernel
noncomputable def orders3225_4298 : Rules.Star.Rows := [[6, 15, 14, 19, 18, 17, 16], [3, 19, 13, 15, 4], [4, 14, 13, 6, 5], [6, 13, 17, 8, 7], [8, 16, 13, 18, 10, 9], [10, 17, 13, 19, 20, 21], [1, 20, 18, 13, 14, 3, 2], [0, 12, 21, 18, 19, 1], [10, 18, 20, 12, 11]]
theorem checkedRing3225_4298 : ReverseStar.ringCheck adjRow3225 orders3225_4298 = true := by decide +kernel
noncomputable def orders3226_4299 : Rules.Star.Rows := [[0, 1, 14, 15, 16, 17, 18], [1, 2, 3, 19, 15, 13], [5, 6, 16, 13, 14, 19], [6, 20, 17, 13, 15], [8, 9, 21, 18, 13, 16, 20], [0, 13, 17, 21, 11, 12], [3, 4, 5, 15, 14], [6, 7, 8, 17, 16], [9, 10, 11, 18, 17]]
theorem checkedRing3226_4299 : ReverseStar.ringCheck adjRow3226 orders3226_4299 = true := by decide +kernel
noncomputable def orders3227_4300 : Rules.Star.Rows := [[1, 2, 3, 20, 19, 15, 14], [0, 1, 13, 15, 16, 17, 18], [8, 9, 16, 14, 13, 19], [9, 10, 17, 14, 15], [10, 11, 18, 14, 16], [0, 14, 17, 11, 12], [7, 8, 15, 13, 20, 21], [3, 4, 5, 21, 19, 13], [5, 6, 7, 19, 20]]
theorem checkedRing3227_4300 : ReverseStar.ringCheck adjRow3227 orders3227_4300 = true := by decide +kernel
noncomputable def orders3228_4301 : Rules.Star.Rows := [[11, 15, 14, 17, 19, 18, 20], [6, 17, 13, 15, 16, 8, 7], [10, 16, 14, 13, 11], [8, 14, 15, 10, 9], [5, 19, 13, 14, 6], [2, 21, 20, 13, 19, 3], [3, 18, 13, 17, 5, 4], [0, 12, 11, 13, 18, 21], [0, 20, 18, 2, 1]]
theorem checkedRing3228_4301 : ReverseStar.ringCheck adjRow3228 orders3228_4301 = true := by decide +kernel
noncomputable def orders3229_4302 : Rules.Star.Rows := [[0, 1, 21, 20, 19, 15, 14], [0, 13, 15, 16, 17, 18, 12], [7, 8, 16, 14, 13, 19], [8, 9, 17, 14, 15], [9, 10, 18, 14, 16], [10, 11, 12, 14, 17], [5, 6, 7, 15, 13, 20], [3, 4, 5, 19, 13, 21], [1, 2, 3, 20, 13]]
theorem checkedRing3229_4302 : ReverseStar.ringCheck adjRow3229 orders3229_4302 = true := by decide +kernel
noncomputable def orders3230_4303 : Rules.Star.Rows := [[6, 7, 15, 14, 16, 17, 20], [0, 1, 16, 13, 15, 21, 19], [7, 8, 9, 21, 14, 13], [1, 2, 17, 13, 14], [2, 18, 20, 13, 16], [2, 3, 4, 20, 17], [0, 14, 21, 11, 12], [4, 5, 6, 13, 17, 18], [9, 10, 11, 19, 14, 15]]
theorem checkedRing3230_4303 : ReverseStar.ringCheck adjRow3230 orders3230_4303 = true := by decide +kernel
noncomputable def orders3231_4304 : Rules.Star.Rows := [[4, 5, 18, 15, 14, 16, 17], [10, 11, 20, 16, 13, 15, 19], [7, 8, 19, 14, 13, 18], [0, 21, 17, 13, 14, 20], [2, 3, 4, 13, 16, 21], [5, 6, 7, 15, 13], [8, 9, 10, 14, 15], [0, 16, 14, 11, 12], [0, 1, 2, 17, 16]]
theorem checkedRing3231_4304 : ReverseStar.ringCheck adjRow3231 orders3231_4304 = true := by decide +kernel
noncomputable def orders3232_4305 : Rules.Star.Rows := [[5, 6, 18, 17, 16, 15, 14], [3, 4, 5, 13, 15], [1, 2, 3, 14, 13, 16], [1, 15, 13, 17, 19, 20], [8, 9, 21, 19, 16, 13, 18], [6, 7, 8, 17, 13], [11, 12, 20, 16, 17, 21], [0, 1, 16, 19, 12], [9, 10, 11, 19, 17]]
theorem checkedRing3232_4305 : ReverseStar.ringCheck adjRow3232 orders3232_4305 = true := by decide +kernel
noncomputable def orders3233_4306 : Rules.Star.Rows := [[5, 6, 15, 16, 17, 18, 14], [3, 4, 5, 13, 18], [6, 7, 21, 19, 16, 13], [10, 11, 17, 13, 15, 19], [11, 12, 20, 18, 13, 16], [1, 2, 3, 14, 13, 17, 20], [9, 10, 16, 15, 21], [0, 1, 18, 17, 12], [7, 8, 9, 19, 15]]
theorem checkedRing3233_4306 : ReverseStar.ringCheck adjRow3233 orders3233_4306 = true := by decide +kernel
noncomputable def orders3234_4307 : Rules.Star.Rows := [[3, 4, 5, 15, 14, 17, 16], [9, 17, 13, 15, 18], [5, 6, 7, 18, 14, 13], [1, 2, 3, 13, 17, 19, 20], [9, 21, 19, 16, 13, 14], [7, 8, 9, 14, 15], [11, 12, 20, 16, 17, 21], [0, 1, 16, 19, 12], [9, 10, 11, 19, 17]]
theorem checkedRing3234_4307 : ReverseStar.ringCheck adjRow3234 orders3234_4307 = true := by decide +kernel
noncomputable def orders3235_4308 : Rules.Star.Rows := [[7, 8, 20, 17, 21, 14, 16], [0, 15, 19, 18, 16, 13, 21], [0, 1, 2, 19, 14], [5, 6, 7, 13, 14, 18], [10, 11, 21, 13, 20], [4, 5, 16, 14, 19], [2, 3, 4, 18, 14, 15], [8, 9, 10, 17, 13], [0, 14, 13, 17, 11, 12]]
theorem checkedRing3235_4308 : ReverseStar.ringCheck adjRow3235 orders3235_4308 = true := by decide +kernel
noncomputable def orders3236_4309 : Rules.Star.Rows := [[2, 3, 4, 15, 16, 17, 14], [1, 2, 13, 17, 19, 20], [4, 5, 6, 18, 16, 13], [8, 9, 17, 13, 15, 18], [9, 10, 21, 19, 14, 13, 16], [6, 7, 8, 16, 15], [12, 20, 14, 17, 21], [0, 1, 14, 19, 12], [10, 11, 12, 19, 17]]
theorem checkedRing3236_4309 : ReverseStar.ringCheck adjRow3236 orders3236_4309 = true := by decide +kernel
noncomputable def orders3237_4310 : Rules.Star.Rows := [[3, 4, 5, 16, 17, 14, 15], [1, 15, 13, 17, 19], [1, 2, 3, 13, 14], [5, 6, 20, 18, 17, 13], [10, 21, 19, 14, 13, 16, 18], [8, 9, 10, 17, 16, 20], [0, 1, 14, 17, 21, 12], [6, 7, 8, 18, 16], [10, 11, 12, 19, 17]]
theorem checkedRing3237_4310 : ReverseStar.ringCheck adjRow3237 orders3237_4310 = true := by decide +kernel
noncomputable def orders3238_4311 : Rules.Star.Rows := [[2, 3, 18, 17, 16, 15, 14], [1, 2, 13, 15, 19], [10, 21, 19, 14, 13, 16], [8, 9, 10, 15, 13, 17], [6, 7, 8, 16, 13, 18, 20], [3, 4, 20, 17, 13], [0, 1, 14, 15, 21, 12], [4, 5, 6, 17, 18], [10, 11, 12, 19, 15]]
theorem checkedRing3238_4311 : ReverseStar.ringCheck adjRow3238 orders3238_4311 = true := by decide +kernel
noncomputable def orders3239_4312 : Rules.Star.Rows := [[0, 1, 17, 14, 15, 16, 12], [5, 15, 13, 17, 19], [5, 6, 7, 18, 16, 13, 14], [11, 12, 13, 15, 18, 20], [1, 2, 3, 19, 14, 13], [7, 8, 21, 20, 16, 15], [3, 4, 5, 14, 17], [10, 11, 16, 18, 21], [8, 9, 10, 20, 18]]
theorem checkedRing3239_4312 : ReverseStar.ringCheck adjRow3239 orders3239_4312 = true := by decide +kernel
noncomputable def orders3240_4313 : Rules.Star.Rows := [[6, 7, 16, 15, 14, 17, 18], [2, 17, 13, 15, 19, 20, 21], [9, 19, 14, 13, 16], [7, 8, 9, 15, 13], [2, 3, 4, 18, 13, 14], [4, 5, 6, 13, 17], [9, 10, 11, 20, 14, 15], [0, 21, 14, 19, 11, 12], [0, 1, 2, 14, 20]]
theorem checkedRing3240_4313 : ReverseStar.ringCheck adjRow3240 orders3240_4313 = true := by decide +kernel
noncomputable def orders3241_4314 : Rules.Star.Rows := [[5, 14, 15, 16, 17, 18, 19], [5, 6, 7, 15, 13], [7, 8, 20, 16, 13, 14], [10, 21, 17, 13, 15, 20], [0, 1, 18, 13, 16, 21, 12], [1, 2, 3, 19, 13, 17], [3, 4, 5, 13, 18], [8, 9, 10, 16, 15], [10, 11, 12, 17, 16]]
theorem checkedRing3241_4314 : ReverseStar.ringCheck adjRow3241 orders3241_4314 = true := by decide +kernel
noncomputable def orders3242_4315 : Rules.Star.Rows := [[7, 18, 17, 16, 15, 14, 19], [12, 20, 19, 13, 15], [0, 12, 14, 13, 16, 1], [1, 15, 13, 17, 3, 2], [3, 16, 13, 18, 5, 4], [5, 17, 13, 7, 6], [7, 13, 14, 20, 21, 9, 8], [11, 21, 19, 14, 12], [9, 19, 20, 11, 10]]
theorem checkedRing3242_4315 : ReverseStar.ringCheck adjRow3242 orders3242_4315 = true := by decide +kernel
noncomputable def orders3243_4316 : Rules.Star.Rows := [[1, 2, 17, 16, 15, 14, 18], [10, 21, 18, 13, 15], [9, 10, 14, 13, 16, 19], [6, 7, 19, 15, 13, 17, 20], [2, 3, 4, 20, 16, 13], [0, 1, 13, 14, 21, 12], [7, 8, 9, 15, 16], [4, 5, 6, 16, 17], [10, 11, 12, 18, 14]]
theorem checkedRing3243_4316 : ReverseStar.ringCheck adjRow3243 orders3243_4316 = true := by decide +kernel
noncomputable def orders3244_4317 : Rules.Star.Rows := [[5, 6, 18, 16, 14, 17, 20], [0, 15, 17, 13, 16, 21, 19], [0, 1, 2, 17, 14], [8, 9, 21, 14, 13, 18], [2, 3, 20, 13, 14, 15], [6, 7, 8, 16, 13], [0, 14, 21, 11, 12], [3, 4, 5, 13, 17], [9, 10, 11, 19, 14, 16]]
theorem checkedRing3244_4317 : ReverseStar.ringCheck adjRow3244 orders3244_4317 = true := by decide +kernel
noncomputable def orders3246_4318 : Rules.Star.Rows := [[0, 1, 2, 13, 14, 17, 18], [2, 3, 16, 21, 15, 14, 12], [8, 20, 17, 12, 13, 15], [7, 8, 14, 13, 21], [3, 4, 5, 21, 13], [12, 14, 20, 19, 18], [0, 12, 17, 19, 11], [10, 11, 18, 17, 20], [8, 9, 10, 19, 17, 14], [5, 6, 7, 15, 13, 16]]
theorem checkedRing3246_4318 : ReverseStar.ringCheck adjRow3246 orders3246_4318 = true := by decide +kernel
noncomputable def orders3247_4319 : Rules.Star.Rows := [[7, 8, 17, 16, 15, 14, 13], [6, 7, 12, 14, 18], [12, 15, 19, 18, 13], [1, 2, 3, 19, 14, 12, 16], [1, 15, 12, 17, 20], [8, 9, 21, 20, 16, 12], [5, 6, 13, 14, 19], [3, 4, 5, 18, 14, 15], [0, 1, 16, 17, 21, 11], [9, 10, 11, 20, 17]]
theorem checkedRing3247_4319 : ReverseStar.ringCheck adjRow3247 orders3247_4319 = true := by decide +kernel
noncomputable def orders3249_4320 : Rules.Star.Rows := [[7, 8, 14, 13, 17, 19, 18], [0, 1, 2, 17, 12, 14, 15], [8, 9, 16, 15, 13, 12], [0, 13, 14, 16, 11], [9, 10, 11, 15, 14], [2, 3, 21, 19, 12, 13], [5, 6, 7, 12, 19, 20], [12, 17, 21, 20, 18], [4, 5, 18, 19, 21], [3, 4, 20, 19, 17]]
theorem checkedRing3249_4320 : ReverseStar.ringCheck adjRow3249 orders3249_4320 = true := by decide +kernel
noncomputable def orders3250_4321 : Rules.Star.Rows := [[0, 1, 13, 14, 20, 21, 15], [1, 2, 3, 17, 16, 14, 12], [7, 20, 12, 13, 16, 19], [0, 12, 21, 10, 11], [13, 17, 18, 19, 14], [3, 4, 5, 18, 16, 13], [5, 6, 19, 16, 17], [6, 7, 14, 16, 18], [7, 8, 21, 12, 14], [8, 9, 10, 15, 12, 20]]
theorem checkedRing3250_4321 : ReverseStar.ringCheck adjRow3250 orders3250_4321 = true := by decide +kernel
noncomputable def orders3251_4322 : Rules.Star.Rows := [[3, 16, 15, 14, 19, 18, 17], [7, 8, 19, 13, 15], [5, 6, 7, 14, 13, 16], [3, 4, 5, 15, 13], [1, 2, 3, 13, 18], [1, 17, 13, 19, 20, 22, 21], [8, 9, 20, 18, 13, 14], [9, 10, 11, 22, 18, 19], [0, 1, 18, 22, 12], [11, 12, 21, 18, 20]]
theorem checkedRing3251_4322 : ReverseStar.ringCheck adjRow3251 orders3251_4322 = true := by decide +kernel
noncomputable def orders3252_4323 : Rules.Star.Rows := [[1, 2, 15, 21, 22, 16, 14], [0, 1, 13, 16, 17, 18, 19], [2, 3, 4, 21, 13], [7, 8, 17, 14, 13, 22], [8, 9, 18, 14, 16], [9, 10, 20, 19, 14, 17], [0, 14, 18, 20, 12], [10, 11, 12, 19, 18], [4, 5, 22, 13, 15], [5, 6, 7, 16, 13, 21]]
theorem checkedRing3252_4323 : ReverseStar.ringCheck adjRow3252 orders3252_4323 = true := by decide +kernel
noncomputable def orders3253_4324 : Rules.Star.Rows := [[1, 2, 17, 18, 14, 15, 16], [8, 15, 13, 18, 21], [8, 9, 19, 16, 13, 14], [1, 13, 15, 19, 22, 20], [2, 3, 4, 18, 13], [4, 5, 6, 21, 14, 13, 17], [9, 10, 11, 22, 16, 15], [0, 1, 16, 22, 12], [6, 7, 8, 14, 18], [11, 12, 20, 16, 19]]
theorem checkedRing3253_4324 : ReverseStar.ringCheck adjRow3253 orders3253_4324 = true := by decide +kernel
noncomputable def orders3254_4325 : Rules.Star.Rows := [[2, 3, 4, 16, 15, 14, 17], [8, 20, 17, 13, 15], [7, 8, 14, 13, 16, 18], [4, 19, 18, 15, 13], [1, 2, 13, 14, 20, 22, 21], [6, 7, 15, 16, 19], [4, 5, 6, 18, 16], [8, 9, 10, 22, 17, 14], [0, 1, 17, 22, 12], [10, 11, 12, 21, 17, 20]]
theorem checkedRing3254_4325 : ReverseStar.ringCheck adjRow3254 orders3254_4325 = true := by decide +kernel
noncomputable def orders3255_4326 : Rules.Star.Rows := [[0, 12, 20, 19, 18, 14, 15], [3, 16, 15, 13, 18, 5, 4], [0, 13, 14, 16, 17], [2, 17, 15, 14, 3], [0, 15, 16, 2, 1], [5, 14, 13, 19, 22, 6], [8, 22, 18, 13, 20, 21], [10, 21, 19, 13, 12, 11], [8, 19, 20, 10, 9], [6, 18, 19, 8, 7]]
theorem checkedRing3255_4326 : ReverseStar.ringCheck adjRow3255 orders3255_4326 = true := by decide +kernel
noncomputable def orders3256_4327 : Rules.Star.Rows := [[2, 3, 4, 17, 16, 15, 14], [1, 2, 13, 15, 18], [11, 12, 18, 14, 13, 16], [10, 11, 15, 13, 17, 19], [4, 20, 22, 21, 19, 16, 13], [0, 1, 14, 15, 12], [9, 10, 16, 17, 21], [4, 5, 6, 22, 17], [8, 9, 19, 17, 22], [6, 7, 8, 21, 17, 20]]
theorem checkedRing3256_4327 : ReverseStar.ringCheck adjRow3256 orders3256_4327 = true := by decide +kernel
noncomputable def orders3257_4328 : Rules.Star.Rows := [[4, 5, 18, 22, 21, 14, 15], [10, 11, 17, 16, 15, 13, 21], [4, 13, 14, 16, 19], [0, 20, 19, 15, 14, 17], [0, 16, 14, 11, 12], [5, 6, 7, 22, 13], [2, 3, 4, 15, 16, 20], [0, 1, 2, 19, 16], [8, 9, 10, 14, 13, 22], [7, 8, 21, 13, 18]]
theorem checkedRing3257_4328 : ReverseStar.ringCheck adjRow3257 orders3257_4328 = true := by decide +kernel
noncomputable def orders3258_4329 : Rules.Star.Rows := [[0, 12, 22, 21, 17, 14, 15], [7, 19, 18, 16, 15, 13, 17], [0, 13, 14, 16, 1], [1, 15, 14, 18, 2], [7, 14, 13, 21, 8], [2, 16, 14, 19, 20, 3], [5, 20, 18, 14, 7, 6], [3, 18, 19, 5, 4], [8, 17, 13, 22, 10, 9], [10, 21, 13, 12, 11]]
theorem checkedRing3258_4329 : ReverseStar.ringCheck adjRow3258 orders3258_4329 = true := by decide +kernel
noncomputable def orders3259_4330 : Rules.Star.Rows := [[1, 2, 17, 21, 16, 15, 14], [0, 1, 13, 15, 18, 20, 19], [7, 8, 18, 14, 13, 16], [6, 7, 15, 13, 21], [2, 3, 4, 21, 13], [8, 22, 20, 14, 15], [0, 14, 20, 11, 12], [10, 11, 19, 14, 18, 22], [4, 5, 6, 16, 13, 17], [8, 9, 10, 20, 18]]
theorem checkedRing3259_4330 : ReverseStar.ringCheck adjRow3259 orders3259_4330 = true := by decide +kernel
noncomputable def orders3260_4331 : Rules.Star.Rows := [[1, 2, 17, 18, 14, 15, 16], [8, 15, 13, 18, 21], [8, 9, 19, 16, 13, 14], [1, 13, 15, 19, 22, 20], [2, 3, 4, 18, 13], [4, 5, 6, 21, 14, 13, 17], [9, 10, 22, 16, 15], [0, 1, 16, 22, 12], [6, 7, 8, 14, 18], [10, 11, 12, 20, 16, 19]]
theorem checkedRing3260_4331 : ReverseStar.ringCheck adjRow3260 orders3260_4331 = true := by decide +kernel
noncomputable def orders3262_4332 : Rules.Star.Rows := [[4, 18, 14, 15, 16, 17, 22], [0, 21, 20, 15, 13, 18, 19], [9, 16, 13, 14, 20], [7, 17, 13, 15, 9, 8], [6, 22, 13, 16, 7], [2, 19, 14, 13, 4, 3], [0, 14, 18, 2, 1], [9, 15, 14, 21, 11, 10], [0, 12, 11, 20, 14], [4, 13, 17, 6, 5]]
theorem checkedRing3262_4332 : ReverseStar.ringCheck adjRow3262 orders3262_4332 = true := by decide +kernel
end DFlat.Cartwheel.Cover
