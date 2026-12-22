import ReverseStar
import AdjProbeRows52
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders3366_4393 : Rules.Star.Rows := [[1, 2, 17, 21, 18], [2, 3, 4, 19, 16], [2, 15, 19, 22, 23, 20, 17], [2, 16, 20, 10, 24, 21, 14], [0, 1, 14, 21, 13], [4, 5, 22, 16, 15], [8, 9, 10, 17, 16, 23], [12, 13, 18, 14, 17, 24], [5, 6, 7, 23, 16, 19], [7, 8, 20, 16, 22], [10, 11, 12, 21, 17]]
theorem checkedRing3366_4393 : ReverseStar.ringCheck adjRow3366 orders3366_4393 = true := by decide +kernel
noncomputable def orders3328_4394 : Rules.Star.Rows := [[2, 3, 4, 15, 17, 18, 19], [4, 16, 20, 12, 17, 14], [4, 5, 23, 22, 21, 20, 15], [12, 13, 18, 14, 15], [0, 19, 14, 17, 13], [0, 1, 2, 14, 18], [10, 11, 12, 15, 16, 21], [8, 9, 10, 20, 16, 22], [7, 8, 21, 16, 23], [5, 6, 7, 22, 16]]
theorem checkedRing3328_4394 : ReverseStar.ringCheck adjRow3328 orders3328_4394 = true := by decide +kernel
noncomputable def orders3329_4395 : Rules.Star.Rows := [[2, 17, 16, 15, 9, 19, 18], [7, 8, 9, 14, 16], [6, 7, 15, 14, 17, 20], [2, 3, 4, 20, 16, 14], [1, 2, 14, 19, 21], [9, 10, 23, 22, 21, 18, 14], [4, 5, 6, 16, 17], [0, 1, 18, 19, 22, 13], [12, 13, 21, 19, 23], [10, 11, 12, 22, 19]]
theorem checkedRing3329_4395 : ReverseStar.ringCheck adjRow3329 orders3329_4395 = true := by decide +kernel
noncomputable def orders3330_4396 : Rules.Star.Rows := [[6, 7, 8, 20, 19, 18, 15], [0, 16, 22, 17, 6, 14, 18], [0, 1, 2, 22, 15], [5, 6, 15, 22, 23], [0, 15, 14, 19, 21, 13], [10, 11, 21, 18, 14, 20], [8, 9, 10, 19, 14], [11, 12, 13, 18, 19], [2, 3, 23, 17, 15, 16], [3, 4, 5, 17, 22]]
theorem checkedRing3330_4396 : ReverseStar.ringCheck adjRow3330 orders3330_4396 = true := by decide +kernel
noncomputable def orders3331_4397 : Rules.Star.Rows := [[2, 15, 16, 10, 17, 18, 19], [1, 20, 16, 14, 2], [10, 14, 15, 20, 23, 11], [9, 21, 18, 14, 10], [6, 22, 19, 14, 17, 21, 7], [2, 14, 18, 22, 4, 3], [0, 13, 23, 16, 15, 1], [7, 18, 17, 9, 8], [4, 19, 18, 6, 5], [11, 16, 20, 13, 12]]
theorem checkedRing3331_4397 : ReverseStar.ringCheck adjRow3331 orders3331_4397 = true := by decide +kernel
noncomputable def orders3332_4398 : Rules.Star.Rows := [[3, 16, 15, 8, 19, 18, 17], [7, 8, 14, 16, 20], [3, 4, 5, 20, 15, 14], [1, 2, 3, 14, 18, 21], [11, 23, 21, 17, 14, 19, 22], [8, 9, 22, 18, 14], [5, 6, 7, 15, 16], [0, 1, 17, 18, 23, 13], [9, 10, 11, 18, 19], [11, 12, 13, 21, 18]]
theorem checkedRing3332_4398 : ReverseStar.ringCheck adjRow3332 orders3332_4398 = true := by decide +kernel
noncomputable def orders3334_4399 : Rules.Star.Rows := [[0, 15, 16, 5, 20, 19, 18], [0, 1, 17, 16, 14], [3, 4, 5, 14, 15, 17], [1, 2, 3, 16, 15], [0, 14, 19, 21, 12, 13], [9, 10, 21, 18, 14, 20, 22], [5, 23, 22, 19, 14], [10, 11, 12, 18, 19], [7, 8, 9, 19, 20, 23], [5, 6, 7, 22, 20]]
theorem checkedRing3334_4399 : ReverseStar.ringCheck adjRow3334 orders3334_4399 = true := by decide +kernel
noncomputable def orders3335_4400 : Rules.Star.Rows := [[0, 15, 17, 5, 18, 19, 20], [0, 1, 2, 16, 17, 14], [2, 3, 4, 17, 15], [4, 5, 14, 15, 16], [5, 6, 7, 23, 22, 19, 14], [10, 21, 20, 14, 18, 22], [0, 14, 19, 21, 12, 13], [10, 11, 12, 20, 19], [9, 10, 19, 18, 23], [7, 8, 9, 22, 18]]
theorem checkedRing3335_4400 : ReverseStar.ringCheck adjRow3335 orders3335_4400 = true := by decide +kernel
noncomputable def orders3336_4401 : Rules.Star.Rows := [[4, 16, 15, 9, 19, 18, 17], [8, 9, 14, 16, 20], [4, 5, 6, 20, 15, 14], [2, 3, 4, 14, 18], [1, 2, 17, 14, 19, 21, 22], [9, 10, 23, 21, 18, 14], [6, 7, 8, 15, 16], [12, 13, 22, 18, 19, 23], [0, 1, 18, 21, 13], [10, 11, 12, 21, 19]]
theorem checkedRing3336_4401 : ReverseStar.ringCheck adjRow3336 orders3336_4401 = true := by decide +kernel
noncomputable def orders3337_4402 : Rules.Star.Rows := [[3, 16, 15, 8, 19, 18, 17], [7, 8, 14, 16, 20], [3, 4, 5, 20, 15, 14], [1, 2, 3, 14, 18], [1, 17, 14, 19, 21, 23, 22], [8, 9, 10, 21, 18, 14], [5, 6, 7, 15, 16], [10, 11, 12, 23, 18, 19], [0, 1, 18, 23, 13], [12, 13, 22, 18, 21]]
theorem checkedRing3337_4402 : ReverseStar.ringCheck adjRow3337 orders3337_4402 = true := by decide +kernel
noncomputable def orders3338_4403 : Rules.Star.Rows := [[3, 15, 19, 8, 18, 17, 16], [3, 4, 21, 19, 14], [1, 2, 3, 14, 17], [1, 16, 14, 18, 20, 23, 22], [8, 9, 10, 20, 17, 14], [6, 7, 8, 14, 15, 21], [10, 11, 12, 23, 17, 18], [4, 5, 6, 19, 15], [0, 1, 17, 23, 13], [12, 13, 22, 17, 20]]
theorem checkedRing3338_4403 : ReverseStar.ringCheck adjRow3338 orders3338_4403 = true := by decide +kernel
noncomputable def orders3339_4404 : Rules.Star.Rows := [[2, 18, 17, 8, 15, 21, 22], [7, 16, 21, 14, 8], [5, 21, 15, 7, 6], [8, 14, 18, 19, 23, 20, 9], [0, 19, 17, 14, 2, 1], [0, 13, 12, 23, 17, 18], [9, 17, 23, 11, 10], [4, 22, 14, 15, 16, 5], [2, 14, 21, 4, 3], [11, 20, 17, 19, 12]]
theorem checkedRing3339_4404 : ReverseStar.ringCheck adjRow3339 orders3339_4404 = true := by decide +kernel
noncomputable def orders3340_4405 : Rules.Star.Rows := [[2, 15, 21, 22, 8, 17, 18], [2, 3, 4, 21, 14], [4, 5, 6, 22, 21], [8, 9, 20, 23, 19, 18, 14], [0, 1, 2, 14, 17, 19], [0, 18, 17, 23, 12, 13], [9, 10, 11, 23, 17], [4, 16, 22, 14, 15], [6, 7, 8, 14, 21, 16], [11, 12, 19, 17, 20]]
theorem checkedRing3340_4405 : ReverseStar.ringCheck adjRow3340 orders3340_4405 = true := by decide +kernel
noncomputable def orders3341_4406 : Rules.Star.Rows := [[3, 16, 15, 8, 19, 18, 17], [7, 8, 14, 16, 20], [3, 4, 5, 20, 15, 14], [1, 2, 3, 14, 18], [1, 17, 14, 19, 21, 23, 22], [8, 9, 10, 21, 18, 14], [5, 6, 7, 15, 16], [10, 11, 23, 18, 19], [0, 1, 18, 23, 13], [11, 12, 13, 22, 18, 21]]
theorem checkedRing3341_4406 : ReverseStar.ringCheck adjRow3341 orders3341_4406 = true := by decide +kernel
noncomputable def orders3342_4407 : Rules.Star.Rows := [[2, 18, 17, 8, 15, 21, 22], [6, 21, 14, 8, 7], [4, 22, 21, 6, 5], [8, 14, 18, 19, 23, 20, 9], [0, 19, 17, 14, 2, 1], [0, 13, 12, 23, 17, 18], [9, 17, 23, 11, 10], [6, 16, 22, 14, 15], [2, 14, 21, 16, 4, 3], [11, 20, 17, 19, 12]]
theorem checkedRing3342_4407 : ReverseStar.ringCheck adjRow3342 orders3342_4407 = true := by decide +kernel
noncomputable def orders3343_4408 : Rules.Star.Rows := [[2, 17, 16, 15, 9, 19, 18], [7, 8, 9, 14, 16], [6, 7, 15, 14, 17, 20], [2, 3, 4, 20, 16, 14], [1, 2, 14, 19, 21, 23, 22], [9, 10, 21, 18, 14], [4, 5, 6, 16, 17], [10, 11, 23, 18, 19], [0, 1, 18, 23, 13], [11, 12, 13, 22, 18, 21]]
theorem checkedRing3343_4408 : ReverseStar.ringCheck adjRow3343 orders3343_4408 = true := by decide +kernel
noncomputable def orders3344_4409 : Rules.Star.Rows := [[2, 15, 17, 11, 20, 19, 18], [0, 16, 17, 14, 2, 1], [0, 13, 12, 17, 15], [11, 14, 15, 16, 12], [2, 14, 19, 22, 23, 4, 3], [7, 22, 18, 14, 20, 21], [9, 21, 19, 14, 11, 10], [7, 19, 20, 9, 8], [6, 23, 18, 19, 7], [4, 18, 22, 6, 5]]
theorem checkedRing3344_4409 : ReverseStar.ringCheck adjRow3344 orders3344_4409 = true := by decide +kernel
noncomputable def orders3345_4410 : Rules.Star.Rows := [[4, 16, 15, 12, 19, 18, 17], [12, 14, 16, 20, 13], [3, 22, 20, 15, 14, 4], [4, 14, 18, 6, 5], [6, 17, 14, 19, 21, 23, 7], [10, 21, 18, 14, 12, 11], [0, 13, 15, 16, 22, 1], [9, 23, 18, 19, 10], [1, 20, 16, 3, 2], [7, 18, 21, 9, 8]]
theorem checkedRing3345_4410 : ReverseStar.ringCheck adjRow3345 orders3345_4410 = true := by decide +kernel
noncomputable def orders3347_4411 : Rules.Star.Rows := [[3, 15, 14, 7, 18, 17, 16], [6, 7, 13, 15, 19], [3, 4, 19, 14, 13], [1, 2, 3, 13, 17, 20], [13, 18, 21, 22, 20, 16], [7, 8, 9, 23, 21, 17, 13], [4, 5, 6, 14, 15], [0, 1, 16, 17, 22, 12], [11, 22, 17, 18, 23], [11, 12, 20, 17, 21], [9, 10, 11, 21, 18]]
theorem checkedRing3347_4411 : ReverseStar.ringCheck adjRow3347 orders3347_4411 = true := by decide +kernel
noncomputable def orders3348_4412 : Rules.Star.Rows := [[1, 14, 15, 7, 20, 19, 22], [0, 16, 18, 17, 15, 13, 1], [7, 13, 14, 17, 9, 8], [0, 12, 11, 18, 14], [9, 15, 14, 18, 10], [10, 17, 14, 16, 11], [13, 20, 21, 23, 22], [6, 21, 19, 13, 7], [5, 23, 19, 20, 6], [1, 13, 19, 23, 3, 2], [3, 22, 19, 21, 5, 4]]
theorem checkedRing3348_4412 : ReverseStar.ringCheck adjRow3348 orders3348_4412 = true := by decide +kernel
noncomputable def orders3349_4413 : Rules.Star.Rows := [[0, 1, 14, 15, 16], [1, 2, 17, 15, 13], [13, 14, 17, 18, 16], [0, 13, 15, 18, 11, 12], [2, 3, 4, 18, 15, 14], [4, 19, 20, 11, 16, 15, 17], [4, 5, 22, 21, 23, 20, 18], [9, 10, 11, 18, 19, 23], [7, 8, 23, 19, 22], [5, 6, 7, 21, 19], [8, 9, 20, 19, 21]]
theorem checkedRing3349_4413 : ReverseStar.ringCheck adjRow3349 orders3349_4413 = true := by decide +kernel
noncomputable def orders3350_4414 : Rules.Star.Rows := [[3, 4, 5, 17, 16, 14, 23], [13, 16, 18, 15, 23], [9, 10, 11, 23, 14, 18], [7, 8, 18, 14, 13, 17], [5, 6, 7, 16, 13], [8, 9, 15, 14, 16], [11, 22, 21, 20, 23], [1, 2, 3, 23, 19, 21], [0, 1, 20, 19, 22], [0, 21, 19, 11, 12], [3, 13, 14, 15, 11, 19, 20]]
theorem checkedRing3350_4414 : ReverseStar.ringCheck adjRow3350 orders3350_4414 = true := by decide +kernel
noncomputable def orders3352_4415 : Rules.Star.Rows := [[2, 17, 16, 9, 15, 14, 18], [13, 15, 19, 21, 18], [8, 19, 14, 13, 9], [9, 13, 17, 20, 11, 10], [1, 22, 20, 16, 13, 2], [2, 13, 14, 21, 23, 4, 3], [7, 21, 14, 15, 8], [11, 16, 17, 22, 12], [6, 23, 18, 14, 19, 7], [0, 12, 20, 17, 1], [4, 18, 21, 6, 5]]
theorem checkedRing3352_4415 : ReverseStar.ringCheck adjRow3352 orders3352_4415 = true := by decide +kernel
noncomputable def orders3354_4416 : Rules.Star.Rows := [[2, 16, 15, 14, 8, 17, 19], [8, 13, 15, 23, 9], [13, 16, 22, 23, 14], [0, 18, 22, 15, 13, 2, 1], [7, 20, 19, 13, 8], [0, 12, 11, 22, 16], [2, 13, 17, 20, 21, 3], [5, 21, 19, 17, 7, 6], [3, 19, 20, 5, 4], [10, 23, 15, 16, 18, 11], [9, 14, 15, 22, 10]]
theorem checkedRing3354_4416 : ReverseStar.ringCheck adjRow3354 orders3354_4416 = true := by decide +kernel
noncomputable def orders3355_4417 : Rules.Star.Rows := [[0, 1, 19, 14, 15], [13, 19, 20, 21, 15], [0, 13, 14, 21, 7, 18, 16], [0, 15, 18, 17, 11, 12], [9, 10, 11, 16, 18, 23], [7, 23, 17, 16, 15], [1, 2, 20, 14, 13], [2, 3, 22, 21, 14, 19], [5, 6, 7, 15, 14, 20, 22], [3, 4, 5, 21, 20], [7, 8, 9, 17, 18]]
theorem checkedRing3355_4417 : ReverseStar.ringCheck adjRow3355 orders3355_4417 = true := by decide +kernel
noncomputable def orders3357_4418 : Rules.Star.Rows := [[4, 17, 16, 11, 15, 14, 18], [13, 15, 19, 21, 18], [10, 19, 14, 13, 11], [11, 13, 17, 20, 22, 12], [2, 20, 16, 13, 4, 3], [4, 13, 14, 21, 23, 6, 5], [9, 21, 14, 15, 10], [1, 22, 16, 17, 2], [8, 23, 18, 14, 19, 9], [0, 12, 16, 20, 1], [6, 18, 21, 8, 7]]
theorem checkedRing3357_4418 : ReverseStar.ringCheck adjRow3357 orders3357_4418 = true := by decide +kernel
noncomputable def orders3358_4419 : Rules.Star.Rows := [[5, 15, 14, 9, 18, 17, 16], [8, 9, 13, 15, 19], [5, 6, 19, 14, 13], [3, 4, 5, 13, 17, 20], [13, 18, 21, 20, 16], [9, 10, 23, 22, 21, 17, 13], [6, 7, 8, 14, 15], [1, 2, 3, 16, 17, 21], [1, 20, 17, 18, 22], [0, 1, 21, 18, 23, 12], [10, 11, 12, 22, 18]]
theorem checkedRing3358_4419 : ReverseStar.ringCheck adjRow3358 orders3358_4419 = true := by decide +kernel
noncomputable def orders3359_4420 : Rules.Star.Rows := [[5, 15, 14, 9, 18, 17, 16], [8, 9, 13, 15, 19], [5, 6, 19, 14, 13], [3, 4, 5, 13, 17, 20], [13, 18, 21, 20, 16], [9, 10, 23, 22, 21, 17, 13], [6, 7, 8, 14, 15], [2, 3, 16, 17, 21], [1, 2, 20, 17, 18, 22], [0, 1, 21, 18, 23, 12], [10, 11, 12, 22, 18]]
theorem checkedRing3359_4420 : ReverseStar.ringCheck adjRow3359 orders3359_4420 = true := by decide +kernel
noncomputable def orders3361_4421 : Rules.Star.Rows := [[4, 15, 19, 11, 16, 17, 21], [4, 5, 6, 20, 23, 19, 14], [11, 12, 22, 17, 14], [0, 18, 21, 14, 16, 22], [0, 1, 2, 21, 17], [11, 14, 15, 23, 24], [6, 7, 8, 23, 15], [2, 3, 4, 14, 17, 18], [0, 17, 16, 12, 13], [8, 9, 24, 19, 15, 20], [9, 10, 11, 19, 23]]
theorem checkedRing3361_4421 : ReverseStar.ringCheck adjRow3361 orders3361_4421 = true := by decide +kernel
noncomputable def orders3363_4422 : Rules.Star.Rows := [[1, 16, 19, 7, 18, 15, 20], [10, 24, 22, 20, 14, 18, 23], [1, 2, 17, 21, 19, 14], [2, 3, 4, 21, 16], [7, 8, 23, 15, 14], [6, 7, 14, 16, 21], [0, 1, 14, 15, 22], [4, 5, 6, 19, 16, 17], [0, 20, 15, 24, 12, 13], [8, 9, 10, 15, 18], [10, 11, 12, 22, 15]]
theorem checkedRing3363_4422 : ReverseStar.ringCheck adjRow3363 orders3363_4422 = true := by decide +kernel
noncomputable def orders3367_4423 : Rules.Star.Rows := [[2, 15, 22, 10, 17, 18, 16], [2, 21, 24, 23, 20, 22, 14], [0, 1, 2, 14, 18], [10, 11, 19, 18, 14], [0, 16, 14, 17, 19, 13], [11, 12, 13, 18, 17], [7, 8, 22, 15, 23], [2, 3, 4, 24, 15], [8, 9, 10, 14, 15, 20], [6, 7, 20, 15, 24], [4, 5, 6, 23, 15, 21]]
theorem checkedRing3367_4423 : ReverseStar.ringCheck adjRow3367 orders3367_4423 = true := by decide +kernel
noncomputable def orders3368_4424 : Rules.Star.Rows := [[1, 16, 19, 9, 20, 15, 18], [4, 23, 18, 14, 20, 22, 24], [0, 17, 21, 19, 14, 1], [0, 13, 12, 21, 16], [1, 14, 15, 23, 2], [9, 14, 16, 21, 10], [8, 22, 15, 14, 9], [10, 19, 16, 17, 12, 11], [6, 24, 15, 20, 8, 7], [2, 18, 15, 4, 3], [4, 15, 22, 6, 5]]
theorem checkedRing3368_4424 : ReverseStar.ringCheck adjRow3368 orders3368_4424 = true := by decide +kernel
noncomputable def orders3369_4425 : Rules.Star.Rows := [[2, 15, 16, 10, 19, 17, 18], [0, 24, 16, 14, 2, 1], [10, 14, 15, 24, 23, 11], [5, 22, 18, 14, 19, 20, 6], [2, 14, 17, 22, 3], [10, 21, 20, 17, 14], [6, 17, 19, 21, 8, 7], [8, 20, 19, 10, 9], [3, 18, 17, 5, 4], [11, 16, 24, 13, 12], [0, 13, 23, 16, 15]]
theorem checkedRing3369_4425 : ReverseStar.ringCheck adjRow3369 orders3369_4425 = true := by decide +kernel
noncomputable def orders3370_4426 : Rules.Star.Rows := [[0, 15, 16, 7, 21, 23, 19], [0, 24, 18, 17, 16, 14], [7, 14, 15, 17, 9, 8], [9, 16, 15, 18, 11, 10], [11, 17, 15, 24, 12], [0, 14, 23, 20, 1], [1, 19, 23, 3, 2], [6, 22, 23, 14, 7], [4, 23, 21, 6, 5], [3, 20, 19, 14, 21, 22, 4], [0, 13, 12, 18, 15]]
theorem checkedRing3370_4426 : ReverseStar.ringCheck adjRow3370 orders3370_4426 = true := by decide +kernel
noncomputable def orders3371_4427 : Rules.Star.Rows := [[3, 16, 15, 9, 19, 18, 17], [8, 9, 14, 16, 20], [3, 4, 22, 20, 15, 14], [1, 2, 3, 14, 18], [1, 17, 14, 19, 21, 24, 23], [9, 10, 21, 18, 14], [6, 7, 8, 15, 16, 22], [10, 11, 12, 24, 18, 19], [4, 5, 6, 20, 16], [0, 1, 18, 24, 13], [12, 13, 23, 18, 21]]
theorem checkedRing3371_4427 : ReverseStar.ringCheck adjRow3371 orders3371_4427 = true := by decide +kernel
noncomputable def orders3372_4428 : Rules.Star.Rows := [[2, 15, 23, 9, 16, 17, 20], [2, 3, 19, 22, 18, 23, 14], [9, 10, 21, 17, 14], [12, 24, 20, 14, 16, 21], [6, 7, 23, 15, 22], [3, 4, 5, 22, 15], [0, 1, 2, 14, 17, 24], [10, 11, 12, 17, 16], [5, 6, 18, 15, 19], [7, 8, 9, 14, 15, 18], [0, 20, 17, 12, 13]]
theorem checkedRing3372_4428 : ReverseStar.ringCheck adjRow3372 orders3372_4428 = true := by decide +kernel
noncomputable def orders3373_4429 : Rules.Star.Rows := [[0, 18, 15, 20, 8, 16, 19], [2, 3, 22, 23, 20, 14, 18], [8, 9, 17, 21, 19, 14], [9, 10, 11, 21, 16], [0, 1, 2, 15, 14], [0, 14, 16, 21, 13], [8, 14, 15, 23, 24], [11, 12, 13, 19, 16, 17], [3, 4, 5, 23, 15], [5, 6, 24, 20, 15, 22], [6, 7, 8, 20, 23]]
theorem checkedRing3373_4429 : ReverseStar.ringCheck adjRow3373 orders3373_4429 = true := by decide +kernel
noncomputable def orders3377_4430 : Rules.Star.Rows := [[1, 2, 3, 15, 18, 21], [3, 16, 19, 22, 12, 18, 14], [3, 17, 20, 24, 23, 19, 15], [3, 4, 5, 20, 16], [12, 13, 21, 14, 15], [9, 10, 22, 15, 16, 23], [5, 6, 24, 16, 17], [0, 1, 14, 18, 13], [10, 11, 12, 15, 19], [8, 9, 19, 16, 24], [6, 7, 8, 23, 16, 20]]
theorem checkedRing3377_4430 : ReverseStar.ringCheck adjRow3377 orders3377_4430 = true := by decide +kernel
noncomputable def orders3378_4431 : Rules.Star.Rows := [[1, 15, 17, 16, 8, 20, 22], [0, 19, 17, 14, 1], [8, 14, 17, 10, 9], [10, 16, 14, 15, 19, 18, 11], [11, 17, 19, 13, 12], [0, 13, 18, 17, 15], [8, 23, 24, 21, 22, 14], [3, 22, 20, 24, 4], [1, 14, 20, 21, 3, 2], [6, 24, 20, 8, 7], [4, 21, 20, 23, 6, 5]]
theorem checkedRing3378_4431 : ReverseStar.ringCheck adjRow3378 orders3378_4431 = true := by decide +kernel
noncomputable def orders3382_4432 : Rules.Star.Rows := [[1, 16, 19, 9, 20, 15, 18], [3, 18, 14, 20, 23, 22, 4], [0, 17, 21, 19, 14, 1], [0, 13, 12, 21, 16], [1, 14, 15, 3, 2], [9, 14, 16, 21, 10], [9, 24, 23, 15, 14], [10, 19, 16, 17, 12, 11], [4, 15, 23, 6, 5], [6, 22, 15, 20, 24, 7], [7, 23, 20, 9, 8]]
theorem checkedRing3382_4432 : ReverseStar.ringCheck adjRow3382 orders3382_4432 = true := by decide +kernel
noncomputable def orders3385_4433 : Rules.Star.Rows := [[1, 15, 17, 16, 8, 20, 22], [0, 19, 17, 14, 1], [8, 14, 17, 18, 9], [11, 18, 16, 14, 15, 19, 12], [9, 16, 17, 11, 10], [0, 13, 12, 17, 15], [6, 21, 22, 14, 8, 7], [5, 24, 22, 20, 6], [1, 14, 20, 21, 24, 23], [1, 22, 24, 3, 2], [3, 23, 22, 21, 5, 4]]
theorem checkedRing3385_4433 : ReverseStar.ringCheck adjRow3385 orders3385_4433 = true := by decide +kernel
noncomputable def orders3386_4434 : Rules.Star.Rows := [[2, 16, 19, 11, 20, 15, 18], [5, 21, 18, 14, 20, 23, 22], [0, 17, 19, 14, 2, 1], [0, 13, 24, 19, 16], [2, 14, 15, 21, 3], [11, 14, 16, 17, 24], [9, 23, 15, 14, 11, 10], [3, 18, 15, 5, 4], [5, 15, 23, 7, 6], [7, 22, 15, 20, 9, 8], [11, 19, 17, 13, 12]]
theorem checkedRing3386_4434 : ReverseStar.ringCheck adjRow3386 orders3386_4434 = true := by decide +kernel
noncomputable def orders3389_4435 : Rules.Star.Rows := [[3, 19, 18, 23, 9, 15, 22], [8, 17, 16, 22, 14, 9], [5, 22, 15, 17, 6], [6, 16, 15, 8, 7], [12, 24, 23, 14, 19, 20, 21], [1, 20, 18, 14, 3, 2], [0, 21, 18, 19, 1], [0, 13, 12, 18, 20], [3, 14, 15, 16, 5, 4], [9, 14, 18, 24, 10], [10, 23, 18, 12, 11]]
theorem checkedRing3389_4435 : ReverseStar.ringCheck adjRow3389 orders3389_4435 = true := by decide +kernel
noncomputable def orders3391_4436 : Rules.Star.Rows := [[3, 15, 22, 9, 23, 18, 19], [3, 4, 17, 16, 22, 14], [6, 7, 22, 15, 17], [4, 5, 6, 16, 15], [12, 21, 20, 19, 14, 23, 24], [1, 2, 3, 14, 18, 20], [0, 1, 19, 18, 21], [0, 20, 18, 12, 13], [7, 8, 9, 14, 15, 16], [9, 10, 24, 18, 14], [10, 11, 12, 18, 23]]
theorem checkedRing3391_4436 : ReverseStar.ringCheck adjRow3391 orders3391_4436 = true := by decide +kernel
noncomputable def orders3365_4437 : Rules.Star.Rows := [[3, 4, 5, 20, 17], [1, 2, 3, 16, 18, 22, 21], [3, 17, 19, 11, 18, 15], [3, 14, 20, 24, 23, 19, 16], [11, 12, 22, 15, 16], [9, 10, 11, 16, 17, 23], [5, 6, 7, 24, 17, 14], [0, 1, 15, 22, 13], [12, 13, 21, 15, 18], [8, 9, 19, 17, 24], [7, 8, 23, 17, 20]]
theorem checkedRing3365_4437 : ReverseStar.ringCheck adjRow3365 orders3365_4437 = true := by decide +kernel
noncomputable def orders3375_4438 : Rules.Star.Rows := [[3, 4, 5, 15, 18], [5, 16, 19, 23, 22, 18, 14], [5, 17, 20, 9, 24, 19, 15], [5, 6, 21, 20, 16], [1, 2, 3, 14, 15, 22], [11, 12, 23, 15, 16, 24], [8, 9, 16, 17, 21], [6, 7, 8, 20, 17], [0, 1, 18, 15, 23, 13], [12, 13, 22, 15, 19], [9, 10, 11, 19, 16]]
theorem checkedRing3375_4438 : ReverseStar.ringCheck adjRow3375 orders3375_4438 = true := by decide +kernel
noncomputable def orders3379_4439 : Rules.Star.Rows := [[3, 4, 5, 20, 17], [1, 2, 3, 16, 18, 22, 21], [3, 17, 19, 11, 18, 15], [3, 14, 20, 24, 23, 19, 16], [11, 12, 22, 15, 16], [9, 10, 11, 16, 17, 23], [5, 6, 24, 17, 14], [0, 1, 15, 22, 13], [12, 13, 21, 15, 18], [8, 9, 19, 17, 24], [6, 7, 8, 23, 17, 20]]
theorem checkedRing3379_4439 : ReverseStar.ringCheck adjRow3379 orders3379_4439 = true := by decide +kernel
noncomputable def orders3384_4440 : Rules.Star.Rows := [[8, 9, 10, 20, 17], [6, 7, 8, 16, 18, 22, 21], [2, 18, 15, 8, 17, 19], [8, 14, 20, 24, 23, 19, 16], [2, 3, 22, 15, 16], [1, 2, 16, 17, 23], [10, 11, 12, 24, 17, 14], [4, 5, 6, 15, 22], [3, 4, 21, 15, 18], [0, 1, 19, 17, 24, 13], [12, 13, 23, 17, 20]]
theorem checkedRing3384_4440 : ReverseStar.ringCheck adjRow3384 orders3384_4440 = true := by decide +kernel
end DFlat.Cartwheel.Cover
