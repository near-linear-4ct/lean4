import ReverseStar
import AdjProbeRows51
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders3264_4333 : Rules.Star.Rows := [[4, 5, 6, 17, 15, 14, 19], [12, 21, 20, 19, 13, 15, 16], [8, 18, 16, 14, 13, 17], [10, 11, 12, 14, 15, 18], [6, 7, 8, 15, 13], [8, 9, 10, 16, 15], [2, 3, 4, 13, 14, 20], [2, 19, 14, 21, 22], [0, 22, 20, 14, 12], [0, 1, 2, 20, 21]]
theorem checkedRing3264_4333 : ReverseStar.ringCheck adjRow3264 orders3264_4333 = true := by decide +kernel
noncomputable def orders3265_4334 : Rules.Star.Rows := [[6, 7, 8, 17, 16, 15, 14], [5, 6, 13, 15, 18], [1, 20, 18, 14, 13, 16], [1, 15, 13, 17, 19], [8, 9, 22, 21, 19, 16, 13], [3, 4, 5, 14, 15, 20], [0, 1, 16, 17, 21, 12], [1, 2, 3, 18, 15], [11, 12, 19, 17, 22], [9, 10, 11, 21, 17]]
theorem checkedRing3265_4334 : ReverseStar.ringCheck adjRow3265 orders3265_4334 = true := by decide +kernel
noncomputable def orders3266_4335 : Rules.Star.Rows := [[7, 8, 9, 17, 16, 15, 14], [7, 13, 15, 18, 20], [2, 3, 18, 14, 13, 16], [2, 15, 13, 17, 19], [9, 10, 22, 21, 19, 16, 13], [3, 4, 5, 20, 14, 15], [1, 2, 16, 17, 21], [5, 6, 7, 14, 18], [0, 1, 19, 17, 22, 12], [10, 11, 12, 21, 17]]
theorem checkedRing3266_4335 : ReverseStar.ringCheck adjRow3266 orders3266_4335 = true := by decide +kernel
noncomputable def orders3267_4336 : Rules.Star.Rows := [[0, 1, 14, 20, 16, 15, 17], [1, 2, 21, 22, 20, 13], [10, 11, 17, 13, 16, 18, 19], [6, 18, 15, 13, 20], [0, 13, 15, 11, 12], [6, 7, 8, 19, 15, 16], [8, 9, 10, 15, 18], [5, 6, 16, 13, 14, 22], [2, 3, 4, 22, 14], [4, 5, 20, 14, 21]]
theorem checkedRing3267_4336 : ReverseStar.ringCheck adjRow3267 orders3267_4336 = true := by decide +kernel
noncomputable def orders3268_4337 : Rules.Star.Rows := [[2, 3, 4, 16, 15, 14, 17], [9, 19, 17, 13, 15], [8, 9, 14, 13, 16, 18], [4, 5, 20, 18, 15, 13], [1, 2, 13, 14, 19, 22, 21], [7, 8, 15, 16, 20], [9, 10, 22, 17, 14], [5, 6, 7, 18, 16], [0, 1, 17, 22, 12], [10, 11, 12, 21, 17, 19]]
theorem checkedRing3268_4337 : ReverseStar.ringCheck adjRow3268 orders3268_4337 = true := by decide +kernel
noncomputable def orders3269_4338 : Rules.Star.Rows := [[1, 2, 16, 15, 14, 18, 17], [7, 8, 18, 13, 15], [7, 14, 13, 16, 19, 21], [2, 3, 19, 15, 13], [0, 1, 13, 18, 20, 12], [8, 9, 22, 20, 17, 13, 14], [3, 4, 5, 21, 15, 16], [11, 12, 17, 18, 22], [5, 6, 7, 15, 19], [9, 10, 11, 20, 18]]
theorem checkedRing3269_4338 : ReverseStar.ringCheck adjRow3269 orders3269_4338 = true := by decide +kernel
noncomputable def orders3270_4339 : Rules.Star.Rows := [[4, 5, 6, 19, 15, 14, 20], [0, 21, 20, 13, 15, 16, 17], [8, 9, 16, 14, 13, 19], [9, 10, 18, 17, 14, 15], [0, 14, 16, 18, 12], [10, 11, 12, 17, 16], [6, 7, 8, 15, 13], [4, 13, 14, 21, 22], [0, 1, 2, 22, 20, 14], [2, 3, 4, 20, 21]]
theorem checkedRing3270_4339 : ReverseStar.ringCheck adjRow3270 orders3270_4339 = true := by decide +kernel
noncomputable def orders3272_4340 : Rules.Star.Rows := [[1, 2, 3, 14, 15, 16, 17], [3, 4, 5, 15, 13], [5, 6, 21, 18, 16, 13, 14], [9, 19, 17, 13, 15, 18], [1, 13, 16, 19, 22, 20], [8, 9, 16, 15, 21], [9, 10, 22, 17, 16], [0, 1, 17, 22, 12], [6, 7, 8, 18, 15], [10, 11, 12, 20, 17, 19]]
theorem checkedRing3272_4340 : ReverseStar.ringCheck adjRow3272 orders3272_4340 = true := by decide +kernel
noncomputable def orders3273_4341 : Rules.Star.Rows := [[4, 16, 15, 14, 17, 18, 20], [0, 12, 11, 19, 17, 13, 15], [0, 14, 13, 16, 2, 1], [2, 15, 13, 4, 3], [9, 18, 13, 14, 19], [9, 21, 20, 13, 17], [9, 17, 14, 11, 10], [4, 13, 18, 21, 22, 5], [7, 22, 20, 18, 9, 8], [5, 20, 21, 7, 6]]
theorem checkedRing3273_4341 : ReverseStar.ringCheck adjRow3273 orders3273_4341 = true := by decide +kernel
noncomputable def orders3274_4342 : Rules.Star.Rows := [[4, 5, 6, 14, 20], [6, 7, 22, 19, 20, 13], [2, 20, 19, 18, 10, 17, 16], [1, 2, 15, 17, 21], [10, 11, 12, 21, 16, 15], [8, 9, 10, 15, 19, 22], [14, 22, 18, 15, 20], [2, 3, 4, 13, 14, 19, 15], [0, 1, 16, 17, 12], [7, 8, 18, 19, 14]]
theorem checkedRing3274_4342 : ReverseStar.ringCheck adjRow3274 orders3274_4342 = true := by decide +kernel
noncomputable def orders3275_4343 : Rules.Star.Rows := [[1, 2, 16, 15, 14, 18, 17], [7, 8, 18, 13, 15], [6, 7, 14, 13, 16, 19], [2, 20, 19, 15, 13], [0, 1, 13, 18, 21, 12], [8, 9, 22, 21, 17, 13, 14], [4, 5, 6, 15, 16, 20], [2, 3, 4, 19, 16], [11, 12, 17, 18, 22], [9, 10, 11, 21, 18]]
theorem checkedRing3275_4343 : ReverseStar.ringCheck adjRow3275 orders3275_4343 = true := by decide +kernel
noncomputable def orders3276_4344 : Rules.Star.Rows := [[5, 15, 18, 20, 12, 22, 16], [0, 1, 17, 16, 22], [5, 6, 21, 18, 13], [3, 4, 5, 13, 22, 14, 17], [1, 2, 3, 16, 14], [13, 15, 21, 19, 20], [8, 9, 10, 20, 18, 21], [10, 11, 12, 13, 18, 19], [6, 7, 8, 19, 18, 15], [0, 14, 16, 13, 12]]
theorem checkedRing3276_4344 : ReverseStar.ringCheck adjRow3276 orders3276_4344 = true := by decide +kernel
noncomputable def orders3277_4345 : Rules.Star.Rows := [[2, 3, 4, 15, 14, 17, 16], [9, 17, 13, 15, 18], [4, 5, 20, 18, 14, 13], [1, 2, 13, 17, 19], [9, 22, 21, 19, 16, 13, 14], [7, 8, 9, 14, 15, 20], [0, 1, 16, 17, 21, 12], [5, 6, 7, 18, 15], [11, 12, 19, 17, 22], [9, 10, 11, 21, 17]]
theorem checkedRing3277_4345 : ReverseStar.ringCheck adjRow3277 orders3277_4345 = true := by decide +kernel
noncomputable def orders3278_4346 : Rules.Star.Rows := [[2, 15, 14, 6, 19, 17, 18], [5, 6, 13, 15, 16], [2, 3, 16, 14, 13], [3, 4, 5, 14, 15], [13, 19, 20, 21, 18], [0, 1, 2, 13, 17, 21, 22], [6, 7, 8, 20, 17, 13], [8, 9, 10, 21, 17, 19], [10, 11, 22, 18, 17, 20], [0, 18, 21, 11, 12]]
theorem checkedRing3278_4346 : ReverseStar.ringCheck adjRow3278 orders3278_4346 = true := by decide +kernel
noncomputable def orders3279_4347 : Rules.Star.Rows := [[2, 3, 17, 16, 15, 14, 18], [9, 20, 18, 13, 15], [7, 8, 9, 14, 13, 16], [6, 7, 15, 13, 17, 19], [3, 4, 19, 16, 13], [1, 2, 13, 14, 20, 22, 21], [4, 5, 6, 16, 17], [9, 10, 22, 18, 14], [0, 1, 18, 22, 12], [10, 11, 12, 21, 18, 20]]
theorem checkedRing3279_4347 : ReverseStar.ringCheck adjRow3279 orders3279_4347 = true := by decide +kernel
noncomputable def orders3280_4348 : Rules.Star.Rows := [[2, 16, 15, 14, 19, 18, 17], [6, 7, 19, 13, 15], [5, 6, 14, 13, 16, 20], [2, 3, 20, 15, 13], [1, 2, 13, 18, 21], [9, 10, 22, 21, 17, 13, 19], [7, 8, 9, 18, 13, 14], [3, 4, 5, 15, 16], [0, 1, 17, 18, 22, 12], [10, 11, 12, 21, 18]]
theorem checkedRing3280_4348 : ReverseStar.ringCheck adjRow3280 orders3280_4348 = true := by decide +kernel
noncomputable def orders3281_4349 : Rules.Star.Rows := [[0, 1, 2, 16, 14, 17, 21], [9, 17, 13, 16, 15, 18, 19], [4, 5, 18, 14, 16], [2, 3, 4, 15, 14, 13], [9, 10, 22, 21, 13, 14], [5, 6, 20, 19, 14, 15], [8, 9, 14, 18, 20], [6, 7, 8, 19, 18], [0, 13, 17, 22, 12], [10, 11, 12, 21, 17]]
theorem checkedRing3281_4349 : ReverseStar.ringCheck adjRow3281 orders3281_4349 = true := by decide +kernel
noncomputable def orders3282_4350 : Rules.Star.Rows := [[7, 8, 9, 17, 14, 15, 16], [4, 15, 13, 17, 18, 19, 20], [4, 5, 16, 13, 14], [5, 6, 7, 13, 15], [9, 10, 11, 18, 14, 13], [11, 12, 19, 14, 17], [0, 21, 20, 14, 18, 12], [3, 4, 14, 19, 21, 22], [0, 1, 22, 20, 19], [1, 2, 3, 20, 21]]
theorem checkedRing3282_4350 : ReverseStar.ringCheck adjRow3282 orders3282_4350 = true := by decide +kernel
noncomputable def orders3283_4351 : Rules.Star.Rows := [[4, 16, 15, 14, 18, 19, 21], [9, 10, 11, 20, 18, 13, 15], [8, 9, 14, 13, 16, 17], [4, 5, 6, 17, 15, 13], [6, 7, 8, 15, 16], [0, 19, 13, 14, 20], [0, 22, 21, 13, 18], [0, 18, 14, 11, 12], [2, 3, 4, 13, 19, 22], [0, 1, 2, 21, 19]]
theorem checkedRing3283_4351 : ReverseStar.ringCheck adjRow3283 orders3283_4351 = true := by decide +kernel
noncomputable def orders3284_4352 : Rules.Star.Rows := [[1, 2, 3, 15, 14, 17, 16], [7, 17, 13, 15, 18], [3, 4, 5, 18, 14, 13], [1, 13, 17, 20, 22, 21, 19], [7, 8, 20, 16, 13, 14], [5, 6, 7, 14, 15], [0, 1, 16, 21, 12], [8, 9, 22, 16, 17], [11, 12, 19, 16, 22], [9, 10, 11, 21, 16, 20]]
theorem checkedRing3284_4352 : ReverseStar.ringCheck adjRow3284 orders3284_4352 = true := by decide +kernel
noncomputable def orders3285_4353 : Rules.Star.Rows := [[6, 7, 15, 22, 17, 14, 16], [4, 16, 13, 17, 18, 19, 20], [7, 8, 9, 22, 13], [4, 5, 6, 13, 14], [11, 18, 14, 13, 22], [11, 12, 19, 14, 17], [0, 21, 20, 14, 18, 12], [2, 3, 4, 14, 19, 21], [0, 1, 2, 20, 19], [9, 10, 11, 17, 13, 15]]
theorem checkedRing3285_4353 : ReverseStar.ringCheck adjRow3285 orders3285_4353 = true := by decide +kernel
noncomputable def orders3286_4354 : Rules.Star.Rows := [[0, 12, 11, 15, 14, 16, 17], [7, 18, 22, 16, 13, 15, 19], [9, 19, 14, 13, 11, 10], [3, 20, 17, 13, 14, 22], [0, 13, 16, 20, 21], [5, 22, 14, 7, 6], [7, 14, 15, 9, 8], [2, 21, 17, 16, 3], [0, 17, 20, 2, 1], [3, 16, 14, 18, 5, 4]]
theorem checkedRing3286_4354 : ReverseStar.ringCheck adjRow3286 orders3286_4354 = true := by decide +kernel
noncomputable def orders3287_4355 : Rules.Star.Rows := [[0, 1, 16, 15, 14, 21, 22], [8, 9, 21, 13, 15], [7, 8, 14, 13, 16, 17, 19], [1, 2, 17, 15, 13], [2, 18, 19, 15, 16], [2, 3, 4, 20, 19, 17], [6, 7, 15, 17, 18, 20], [4, 5, 6, 19, 18], [9, 10, 11, 22, 13, 14], [0, 13, 21, 11, 12]]
theorem checkedRing3287_4355 : ReverseStar.ringCheck adjRow3287 orders3287_4355 = true := by decide +kernel
noncomputable def orders3288_4356 : Rules.Star.Rows := [[8, 9, 19, 17, 15, 14, 16], [5, 6, 16, 13, 15, 18, 20], [0, 18, 14, 13, 17], [6, 7, 8, 13, 14], [0, 15, 13, 19, 11, 12], [0, 21, 22, 20, 14, 15], [9, 10, 11, 17, 13], [4, 5, 14, 18, 22], [0, 1, 2, 22, 18], [2, 3, 4, 20, 18, 21]]
theorem checkedRing3288_4356 : ReverseStar.ringCheck adjRow3288 orders3288_4356 = true := by decide +kernel
noncomputable def orders3289_4357 : Rules.Star.Rows := [[0, 12, 15, 14, 16, 18, 19], [9, 20, 17, 16, 13, 15, 10], [10, 14, 13, 12, 11], [4, 18, 13, 14, 17], [4, 16, 14, 20, 21], [2, 19, 13, 16, 4, 3], [0, 13, 18, 2, 1], [8, 22, 21, 17, 14, 9], [4, 17, 20, 22, 6, 5], [6, 21, 20, 8, 7]]
theorem checkedRing3289_4357 : ReverseStar.ringCheck adjRow3289 orders3289_4357 = true := by decide +kernel
noncomputable def orders3290_4358 : Rules.Star.Rows := [[4, 17, 16, 10, 15, 14, 18], [13, 15, 19, 21, 18], [10, 11, 12, 19, 14, 13], [9, 10, 13, 17, 20], [4, 5, 6, 22, 20, 16, 13], [2, 3, 4, 13, 14, 21], [0, 1, 21, 14, 15, 12], [8, 9, 16, 17, 22], [1, 2, 18, 14, 19], [6, 7, 8, 20, 17]]
theorem checkedRing3290_4358 : ReverseStar.ringCheck adjRow3290 orders3290_4358 = true := by decide +kernel
noncomputable def orders3291_4359 : Rules.Star.Rows := [[8, 9, 17, 16, 15, 14, 18], [4, 20, 18, 13, 15], [2, 3, 4, 14, 13, 16], [2, 15, 13, 17, 19], [9, 10, 22, 21, 19, 16, 13], [6, 7, 8, 13, 14, 20], [1, 2, 16, 17, 21], [4, 5, 6, 18, 14], [0, 1, 19, 17, 22, 12], [10, 11, 12, 21, 17]]
theorem checkedRing3291_4359 : ReverseStar.ringCheck adjRow3291 orders3291_4359 = true := by decide +kernel
noncomputable def orders3292_4360 : Rules.Star.Rows := [[0, 12, 17, 16, 15, 14, 19], [5, 21, 20, 19, 13, 15, 6], [6, 14, 13, 16, 8, 7], [8, 15, 13, 17, 18], [10, 18, 16, 13, 12, 11], [8, 16, 17, 10, 9], [0, 13, 14, 20, 22], [2, 22, 19, 14, 21, 3], [3, 20, 14, 5, 4], [0, 19, 20, 2, 1]]
theorem checkedRing3292_4360 : ReverseStar.ringCheck adjRow3292 orders3292_4360 = true := by decide +kernel
noncomputable def orders3294_4361 : Rules.Star.Rows := [[5, 6, 17, 18, 14, 15, 16], [12, 19, 15, 13, 18], [3, 16, 13, 14, 19, 21], [3, 4, 5, 13, 15], [6, 7, 8, 22, 20, 18, 13], [11, 12, 14, 13, 17, 20], [0, 1, 21, 15, 14, 12], [10, 11, 18, 17, 22], [1, 2, 3, 15, 19], [8, 9, 10, 20, 17]]
theorem checkedRing3294_4361 : ReverseStar.ringCheck adjRow3294 orders3294_4361 = true := by decide +kernel
noncomputable def orders3295_4362 : Rules.Star.Rows := [[8, 14, 15, 16, 17, 18, 19], [6, 15, 13, 8, 7], [4, 16, 13, 14, 6, 5], [3, 20, 17, 13, 15, 4], [0, 12, 18, 13, 16, 20, 1], [11, 21, 19, 13, 17, 12], [8, 13, 18, 21, 22], [1, 17, 16, 3, 2], [10, 22, 19, 18, 11], [8, 19, 21, 10, 9]]
theorem checkedRing3295_4362 : ReverseStar.ringCheck adjRow3295 orders3295_4362 = true := by decide +kernel
noncomputable def orders3296_4363 : Rules.Star.Rows := [[7, 8, 18, 17, 16, 15, 14], [6, 7, 13, 15, 19], [3, 4, 19, 14, 13, 16], [3, 15, 13, 17, 20], [10, 22, 21, 20, 16, 13, 18], [8, 9, 10, 17, 13], [4, 5, 6, 14, 15], [1, 2, 3, 16, 17, 21], [0, 1, 20, 17, 22, 12], [10, 11, 12, 21, 17]]
theorem checkedRing3296_4363 : ReverseStar.ringCheck adjRow3296 orders3296_4363 = true := by decide +kernel
noncomputable def orders3297_4364 : Rules.Star.Rows := [[4, 5, 6, 17, 16, 15, 14], [3, 4, 13, 15, 19, 20, 21], [11, 19, 14, 13, 16, 18], [8, 9, 18, 15, 13, 17], [6, 7, 8, 16, 13], [9, 10, 11, 15, 16], [11, 12, 20, 14, 15], [0, 22, 21, 14, 19, 12], [2, 3, 14, 20, 22], [0, 1, 2, 21, 20]]
theorem checkedRing3297_4364 : ReverseStar.ringCheck adjRow3297 orders3297_4364 = true := by decide +kernel
noncomputable def orders3298_4365 : Rules.Star.Rows := [[4, 15, 18, 20, 11, 16, 22], [2, 3, 22, 16, 17], [4, 5, 21, 18, 13], [0, 17, 14, 22, 13, 11, 12], [0, 1, 2, 14, 16], [13, 15, 21, 19, 20], [7, 8, 9, 20, 18, 21], [9, 10, 11, 13, 18, 19], [5, 6, 7, 19, 18, 15], [3, 4, 13, 16, 14]]
theorem checkedRing3298_4365 : ReverseStar.ringCheck adjRow3298 orders3298_4365 = true := by decide +kernel
noncomputable def orders3299_4366 : Rules.Star.Rows := [[3, 17, 16, 9, 15, 14, 18], [13, 15, 19, 21, 18], [9, 10, 11, 19, 14, 13], [8, 9, 13, 17, 20], [3, 4, 5, 22, 20, 16, 13], [1, 2, 3, 13, 14, 21], [11, 12, 21, 14, 15], [7, 8, 16, 17, 22], [0, 1, 18, 14, 19, 12], [5, 6, 7, 20, 17]]
theorem checkedRing3299_4366 : ReverseStar.ringCheck adjRow3299 orders3299_4366 = true := by decide +kernel
noncomputable def orders3300_4367 : Rules.Star.Rows := [[4, 5, 17, 14, 15, 21, 22], [10, 11, 16, 15, 13, 17, 18], [0, 21, 13, 14, 16], [0, 15, 14, 11, 12], [5, 19, 18, 14, 13], [9, 10, 14, 17, 19, 20], [5, 6, 7, 20, 18, 17], [7, 8, 9, 18, 19], [0, 1, 2, 22, 13, 15], [2, 3, 4, 13, 21]]
theorem checkedRing3300_4367 : ReverseStar.ringCheck adjRow3300 orders3300_4367 = true := by decide +kernel
noncomputable def orders3301_4368 : Rules.Star.Rows := [[5, 6, 17, 16, 15, 14, 18], [11, 12, 19, 20, 18, 13, 15], [10, 11, 14, 13, 16], [8, 9, 10, 15, 13, 17], [6, 7, 8, 16, 13], [4, 5, 13, 14, 20], [0, 21, 20, 14, 12], [4, 18, 14, 19, 21, 22], [0, 1, 2, 22, 20, 19], [2, 3, 4, 20, 21]]
theorem checkedRing3301_4368 : ReverseStar.ringCheck adjRow3301 orders3301_4368 = true := by decide +kernel
noncomputable def orders3302_4369 : Rules.Star.Rows := [[7, 8, 19, 18, 16, 14, 15], [0, 1, 2, 20, 15, 13, 16], [7, 13, 14, 20, 21], [0, 14, 13, 18, 17], [0, 16, 18, 11, 12], [10, 11, 17, 16, 13, 19], [8, 9, 10, 18, 13], [2, 3, 22, 21, 15, 14], [5, 6, 7, 15, 20, 22], [3, 4, 5, 21, 20]]
theorem checkedRing3302_4369 : ReverseStar.ringCheck adjRow3302 orders3302_4369 = true := by decide +kernel
noncomputable def orders3303_4370 : Rules.Star.Rows := [[0, 14, 16, 21, 17, 20, 22], [0, 1, 15, 19, 18, 16, 13], [1, 2, 3, 19, 14], [6, 7, 21, 13, 14, 18], [9, 10, 20, 13, 21], [5, 6, 16, 14, 19], [3, 4, 5, 18, 14, 15], [10, 11, 22, 13, 17], [7, 8, 9, 17, 13, 16], [0, 13, 20, 11, 12]]
theorem checkedRing3303_4370 : ReverseStar.ringCheck adjRow3303 orders3303_4370 = true := by decide +kernel
noncomputable def orders3304_4371 : Rules.Star.Rows := [[1, 2, 21, 20, 18, 17, 14], [0, 1, 13, 17, 15, 19, 16], [8, 9, 19, 14, 17], [0, 14, 19, 22, 12], [7, 8, 15, 14, 13, 18], [6, 7, 17, 13, 20], [9, 10, 22, 16, 14, 15], [4, 5, 6, 18, 13, 21], [2, 3, 4, 20, 13], [10, 11, 12, 16, 19]]
theorem checkedRing3304_4371 : ReverseStar.ringCheck adjRow3304 orders3304_4371 = true := by decide +kernel
noncomputable def orders3305_4372 : Rules.Star.Rows := [[2, 18, 17, 16, 15, 14, 19], [9, 20, 19, 13, 15], [7, 8, 9, 14, 13, 16], [6, 7, 15, 13, 17], [4, 5, 6, 16, 13, 18], [2, 3, 4, 17, 13], [1, 2, 13, 14, 20, 22, 21], [9, 10, 11, 22, 19, 14], [0, 1, 19, 22, 12], [11, 12, 21, 19, 20]]
theorem checkedRing3305_4372 : ReverseStar.ringCheck adjRow3305 orders3305_4372 = true := by decide +kernel
noncomputable def orders3306_4373 : Rules.Star.Rows := [[0, 1, 2, 15, 14, 20, 22], [7, 8, 20, 13, 15, 18, 19], [2, 16, 18, 14, 13], [2, 3, 4, 18, 15], [8, 9, 10, 21, 20], [4, 5, 19, 14, 15, 16], [5, 6, 7, 14, 18], [8, 17, 21, 22, 13, 14], [10, 11, 22, 20, 17], [0, 13, 20, 21, 11, 12]]
theorem checkedRing3306_4373 : ReverseStar.ringCheck adjRow3306 orders3306_4373 = true := by decide +kernel
noncomputable def orders3307_4374 : Rules.Star.Rows := [[6, 7, 18, 17, 16, 15, 14], [4, 5, 6, 13, 15], [2, 3, 4, 14, 13, 16], [1, 2, 15, 13, 17, 19, 21], [11, 19, 16, 13, 18, 20], [7, 8, 22, 20, 17, 13], [11, 12, 21, 16, 17], [10, 11, 17, 18, 22], [0, 1, 16, 19, 12], [8, 9, 10, 20, 18]]
theorem checkedRing3307_4374 : ReverseStar.ringCheck adjRow3307 orders3307_4374 = true := by decide +kernel
noncomputable def orders3308_4375 : Rules.Star.Rows := [[0, 17, 14, 16, 20, 15, 21], [2, 3, 18, 19, 16, 13, 17], [9, 22, 21, 13, 20], [7, 20, 13, 14, 19], [0, 1, 2, 14, 13], [3, 4, 5, 19, 14], [5, 6, 7, 16, 14, 18], [7, 8, 9, 15, 13, 16], [0, 13, 15, 22, 11, 12], [9, 10, 11, 21, 15]]
theorem checkedRing3308_4375 : ReverseStar.ringCheck adjRow3308 orders3308_4375 = true := by decide +kernel
noncomputable def orders3309_4376 : Rules.Star.Rows := [[1, 2, 21, 19, 16, 17, 14], [0, 1, 13, 17, 15, 20, 18], [8, 9, 20, 14, 17], [6, 7, 17, 13, 19], [7, 8, 15, 14, 13, 16], [0, 14, 20, 11, 12], [6, 16, 13, 21, 22], [9, 10, 11, 18, 14, 15], [2, 3, 4, 22, 19, 13], [4, 5, 6, 19, 21]]
theorem checkedRing3309_4376 : ReverseStar.ringCheck adjRow3309 orders3309_4376 = true := by decide +kernel
noncomputable def orders3310_4377 : Rules.Star.Rows := [[8, 9, 18, 14, 15, 16, 17], [1, 15, 13, 18, 20], [1, 2, 3, 16, 13, 14], [3, 19, 17, 13, 15], [6, 7, 8, 13, 16, 19, 21], [9, 10, 22, 20, 14, 13], [3, 4, 21, 17, 16], [0, 1, 14, 18, 22, 12], [4, 5, 6, 17, 19], [10, 11, 12, 20, 18]]
theorem checkedRing3310_4377 : ReverseStar.ringCheck adjRow3310 orders3310_4377 = true := by decide +kernel
noncomputable def orders3311_4378 : Rules.Star.Rows := [[6, 7, 20, 19, 18, 14, 15], [0, 1, 16, 15, 13, 18, 21], [6, 13, 14, 16, 22, 17], [1, 2, 22, 15, 14], [4, 5, 6, 15, 22], [11, 21, 14, 13, 19], [9, 10, 11, 18, 13, 20], [7, 8, 9, 19, 13], [0, 14, 18, 11, 12], [2, 3, 4, 17, 15, 16]]
theorem checkedRing3311_4378 : ReverseStar.ringCheck adjRow3311 orders3311_4378 = true := by decide +kernel
noncomputable def orders3312_4379 : Rules.Star.Rows := [[5, 15, 14, 17, 19, 18, 20], [8, 9, 10, 17, 13, 15, 16], [5, 6, 16, 14, 13], [6, 7, 8, 14, 15], [10, 11, 19, 13, 14], [0, 21, 20, 13, 19], [0, 18, 13, 17, 11, 12], [4, 5, 13, 18, 21, 22], [0, 1, 2, 22, 20, 18], [2, 3, 4, 20, 21]]
theorem checkedRing3312_4379 : ReverseStar.ringCheck adjRow3312 orders3312_4379 = true := by decide +kernel
noncomputable def orders3313_4380 : Rules.Star.Rows := [[10, 16, 15, 14, 18, 19, 20], [3, 18, 13, 15, 17, 5, 4], [7, 17, 14, 13, 16, 8], [8, 15, 13, 10, 9], [5, 14, 15, 7, 6], [2, 19, 13, 14, 3], [1, 22, 20, 13, 18, 2], [10, 13, 19, 22, 21, 11], [0, 12, 11, 20, 22], [0, 21, 20, 19, 1]]
theorem checkedRing3313_4380 : ReverseStar.ringCheck adjRow3313 orders3313_4380 = true := by decide +kernel
noncomputable def orders3316_4381 : Rules.Star.Rows := [[5, 15, 14, 17, 19, 18, 20], [7, 8, 9, 16, 17, 13, 15], [5, 6, 7, 14, 13], [9, 10, 11, 17, 14], [11, 19, 13, 14, 16], [0, 21, 20, 13, 19], [0, 18, 13, 17, 11, 12], [4, 5, 13, 18, 21, 22], [0, 1, 2, 22, 20, 18], [2, 3, 4, 20, 21]]
theorem checkedRing3316_4381 : ReverseStar.ringCheck adjRow3316 orders3316_4381 = true := by decide +kernel
noncomputable def orders3317_4382 : Rules.Star.Rows := [[4, 5, 15, 14, 16, 17, 18], [10, 11, 21, 16, 13, 15, 20], [5, 6, 22, 20, 14, 13], [0, 17, 13, 14, 21], [0, 19, 18, 13, 16], [2, 3, 4, 13, 17, 19], [0, 1, 2, 18, 17], [8, 9, 10, 14, 15, 22], [0, 16, 14, 11, 12], [6, 7, 8, 20, 15]]
theorem checkedRing3317_4382 : ReverseStar.ringCheck adjRow3317 orders3317_4382 = true := by decide +kernel
noncomputable def orders3318_4383 : Rules.Star.Rows := [[2, 3, 19, 17, 14, 18, 16], [11, 18, 13, 17, 21, 15, 22], [8, 9, 22, 14, 21], [0, 1, 2, 13, 18], [7, 21, 14, 13, 19, 20], [0, 16, 13, 14, 11, 12], [3, 4, 5, 20, 17, 13], [5, 6, 7, 17, 19], [7, 8, 15, 14, 17], [9, 10, 11, 14, 15]]
theorem checkedRing3318_4383 : ReverseStar.ringCheck adjRow3318 orders3318_4383 = true := by decide +kernel
noncomputable def orders3319_4384 : Rules.Star.Rows := [[4, 5, 17, 18, 14, 15, 16], [11, 12, 15, 13, 18], [12, 21, 19, 16, 13, 14], [3, 4, 13, 15, 19], [5, 6, 7, 22, 20, 18, 13], [10, 11, 14, 13, 17, 20], [1, 2, 3, 16, 15, 21], [9, 10, 18, 17, 22], [0, 1, 19, 15, 12], [7, 8, 9, 20, 17]]
theorem checkedRing3319_4384 : ReverseStar.ringCheck adjRow3319 orders3319_4384 = true := by decide +kernel
noncomputable def orders3320_4385 : Rules.Star.Rows := [[8, 17, 16, 15, 14, 19, 18], [1, 19, 13, 15, 2], [2, 14, 13, 16, 3], [3, 15, 13, 17, 20, 4], [6, 20, 16, 13, 8, 7], [8, 13, 19, 21, 22, 9], [0, 12, 21, 18, 13, 14, 1], [4, 16, 17, 6, 5], [11, 22, 18, 19, 12], [9, 18, 21, 11, 10]]
theorem checkedRing3320_4385 : ReverseStar.ringCheck adjRow3320 orders3320_4385 = true := by decide +kernel
noncomputable def orders3321_4386 : Rules.Star.Rows := [[6, 17, 14, 16, 18, 19, 20], [0, 16, 13, 17, 22, 15, 1], [1, 14, 22, 3, 2], [0, 12, 18, 13, 14], [5, 22, 14, 13, 6], [10, 19, 13, 16, 12, 11], [10, 21, 20, 13, 18], [6, 13, 19, 21, 8, 7], [8, 20, 19, 10, 9], [3, 15, 14, 17, 5, 4]]
theorem checkedRing3321_4386 : ReverseStar.ringCheck adjRow3321 orders3321_4386 = true := by decide +kernel
noncomputable def orders3322_4387 : Rules.Star.Rows := [[2, 3, 17, 16, 15, 14, 18], [9, 20, 18, 13, 15], [8, 9, 14, 13, 16], [7, 8, 15, 13, 17, 19], [3, 4, 5, 19, 16, 13], [1, 2, 13, 14, 20, 22, 21], [5, 6, 7, 16, 17], [9, 10, 11, 22, 18, 14], [0, 1, 18, 22, 12], [11, 12, 21, 18, 20]]
theorem checkedRing3322_4387 : ReverseStar.ringCheck adjRow3322 orders3322_4387 = true := by decide +kernel
noncomputable def orders3323_4388 : Rules.Star.Rows := [[0, 1, 19, 18, 15, 14, 16], [7, 8, 9, 20, 16, 13, 15], [6, 7, 14, 13, 18], [0, 13, 14, 20, 17], [0, 16, 20, 11, 12], [6, 15, 13, 19, 21, 22], [1, 2, 21, 18, 13], [9, 10, 11, 17, 16, 14], [2, 3, 4, 22, 18, 19], [4, 5, 6, 18, 21]]
theorem checkedRing3323_4388 : ReverseStar.ringCheck adjRow3323 orders3323_4388 = true := by decide +kernel
noncomputable def orders3324_4389 : Rules.Star.Rows := [[0, 1, 2, 16, 14, 19, 17], [6, 21, 20, 19, 13, 16, 18], [2, 3, 4, 18, 16], [2, 15, 18, 14, 13], [0, 13, 19, 22, 12], [4, 5, 6, 14, 16, 15], [10, 22, 17, 13, 14, 20], [8, 9, 10, 19, 14, 21], [6, 7, 8, 20, 14], [10, 11, 12, 17, 19]]
theorem checkedRing3324_4389 : ReverseStar.ringCheck adjRow3324 orders3324_4389 = true := by decide +kernel
noncomputable def orders3325_4390 : Rules.Star.Rows := [[2, 16, 15, 7, 19, 18, 17], [6, 7, 14, 16, 20], [2, 3, 4, 20, 15, 14], [1, 2, 14, 18, 21, 22], [9, 10, 23, 21, 17, 14, 19], [7, 8, 9, 18, 14], [4, 5, 6, 15, 16], [12, 13, 22, 17, 18, 23], [0, 1, 17, 21, 13], [10, 11, 12, 21, 18]]
theorem checkedRing3325_4390 : ReverseStar.ringCheck adjRow3325 orders3325_4390 = true := by decide +kernel
noncomputable def orders3315_4391 : Rules.Star.Rows := [[4, 14, 16, 18, 15], [4, 5, 6, 20, 19, 16, 13], [3, 4, 13, 18, 22, 21, 17], [9, 10, 18, 13, 14, 19], [1, 2, 3, 15, 21], [10, 11, 22, 15, 13, 16], [8, 9, 16, 14, 20], [6, 7, 8, 19, 14], [0, 1, 17, 15, 22, 12], [11, 12, 21, 15, 18]]
theorem checkedRing3315_4391 : ReverseStar.ringCheck adjRow3315 orders3315_4391 = true := by decide +kernel
noncomputable def orders3326_4392 : Rules.Star.Rows := [[11, 12, 13, 18, 15], [11, 14, 18, 21, 22, 19, 16], [6, 23, 20, 17, 11, 15, 19], [9, 10, 11, 16, 20], [0, 1, 21, 15, 14, 13], [4, 5, 6, 16, 15, 22], [8, 9, 17, 16, 23], [1, 2, 3, 22, 15, 18], [3, 4, 19, 15, 21], [6, 7, 8, 20, 16]]
theorem checkedRing3326_4392 : ReverseStar.ringCheck adjRow3326 orders3326_4392 = true := by decide +kernel
end DFlat.Cartwheel.Cover
