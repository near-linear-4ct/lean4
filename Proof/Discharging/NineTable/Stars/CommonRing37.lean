import ReverseStar
import AdjProbeRows37
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders2368_3348 : Rules.Star.Rows := [[3, 4, 23, 22, 16, 18, 15, 19], [1, 19, 14, 18, 17, 21, 20], [7, 8, 18, 14, 22], [10, 11, 21, 15, 18], [8, 9, 10, 17, 15, 14, 16], [1, 2, 3, 14, 15], [0, 1, 15, 21, 13], [11, 12, 13, 20, 15, 17], [6, 7, 16, 14, 23], [4, 5, 6, 22, 14]]
theorem checkedRing2368_3348 : ReverseStar.ringCheck adjRow2368 orders2368_3348 = true := by decide +kernel
noncomputable def orders2369_3349 : Rules.Star.Rows := [[8, 9, 10, 16, 15], [7, 8, 14, 16, 19, 18, 17, 21], [10, 11, 19, 15, 14], [4, 5, 21, 15, 18, 22, 20], [12, 13, 23, 22, 17, 15, 19], [11, 12, 18, 15, 16], [2, 3, 4, 17, 22], [5, 6, 7, 15, 17], [1, 2, 20, 17, 18, 23], [0, 1, 22, 18, 13]]
theorem checkedRing2369_3349 : ReverseStar.ringCheck adjRow2369 orders2369_3349 = true := by decide +kernel
noncomputable def orders2371_3350 : Rules.Star.Rows := [[4, 5, 6, 16, 17, 15, 19], [13, 21, 22, 19, 14, 17, 18], [6, 7, 8, 17, 14], [8, 9, 23, 20, 18, 15, 14, 16], [12, 13, 15, 17, 20], [3, 4, 14, 15, 22], [11, 12, 18, 17, 23], [0, 1, 22, 15, 13], [1, 2, 3, 19, 15, 21], [9, 10, 11, 20, 17]]
theorem checkedRing2371_3350 : ReverseStar.ringCheck adjRow2371 orders2371_3350 = true := by decide +kernel
noncomputable def orders2379_3351 : Rules.Star.Rows := [[4, 5, 6, 20, 17, 18, 19], [8, 9, 10, 15, 20], [10, 11, 16, 20, 14], [11, 23, 17, 20, 15], [13, 20, 16, 23, 18], [12, 21, 22, 19, 13, 17, 23], [3, 4, 13, 18, 22], [6, 7, 8, 14, 15, 16, 17, 13], [0, 1, 22, 18, 12], [1, 2, 3, 19, 18, 21], [11, 12, 18, 17, 16]]
theorem checkedRing2379_3351 : ReverseStar.ringCheck adjRow2379 orders2379_3351 = true := by decide +kernel
noncomputable def orders2380_3352 : Rules.Star.Rows := [[10, 11, 12, 22, 15, 14], [9, 10, 13, 15, 16], [1, 18, 19, 16, 14, 13, 22], [8, 9, 14, 15, 19, 20, 17], [7, 8, 16, 20, 21], [1, 2, 23, 19, 15], [15, 18, 23, 20, 16], [3, 4, 5, 21, 17, 16, 19, 23], [5, 6, 7, 17, 20], [0, 1, 15, 13, 12], [2, 3, 20, 19, 18]]
theorem checkedRing2380_3352 : ReverseStar.ringCheck adjRow2380 orders2380_3352 = true := by decide +kernel
noncomputable def orders2381_3353 : Rules.Star.Rows := [[8, 9, 17, 19, 20], [6, 7, 8, 20, 16], [5, 6, 15, 20, 21, 18, 24], [9, 10, 11, 19, 14], [1, 2, 3, 24, 16, 21], [11, 12, 13, 22, 23, 20, 14, 17], [8, 14, 19, 23, 21, 16, 15], [1, 18, 16, 20, 23], [0, 1, 23, 19, 13], [1, 21, 20, 19, 22], [3, 4, 5, 16, 18]]
theorem checkedRing2381_3353 : ReverseStar.ringCheck adjRow2381 orders2381_3353 = true := by decide +kernel
noncomputable def orders2385_3354 : Rules.Star.Rows := [[9, 21, 20, 19, 18, 23, 22], [11, 12, 13, 16, 19, 20], [0, 1, 19, 15, 13], [2, 3, 4, 23, 18], [2, 17, 23, 14, 19], [1, 2, 18, 14, 20, 15, 16], [11, 15, 19, 14, 21], [9, 10, 11, 20, 14], [8, 9, 14, 23, 24], [4, 5, 6, 24, 22, 14, 18, 17], [6, 7, 8, 22, 23]]
theorem checkedRing2385_3354 : ReverseStar.ringCheck adjRow2385 orders2385_3354 = true := by decide +kernel
noncomputable def orders2390_3355 : Rules.Star.Rows := [[3, 4, 19, 15, 23], [12, 13, 22, 23, 14, 19, 17], [7, 8, 9, 20, 21], [12, 15, 19, 20, 24], [5, 6, 21, 20, 19], [4, 5, 18, 20, 17, 15, 14], [9, 10, 24, 17, 19, 18, 21, 16], [6, 7, 16, 20, 18], [0, 1, 23, 15, 13], [1, 2, 3, 14, 15, 22], [10, 11, 12, 17, 20]]
theorem checkedRing2390_3355 : ReverseStar.ringCheck adjRow2390 orders2390_3355 = true := by decide +kernel
noncomputable def orders2392_3356 : Rules.Star.Rows := [[11, 12, 13, 24, 17, 20, 22, 21], [1, 19, 18, 16, 23, 20, 17], [4, 5, 6, 23, 15, 18], [1, 15, 20, 14, 24], [3, 4, 16, 15, 19], [1, 2, 3, 18, 15], [7, 8, 22, 14, 17, 15, 23], [9, 10, 11, 14, 22], [8, 9, 21, 14, 20], [6, 7, 20, 15, 16], [0, 1, 17, 14, 13]]
theorem checkedRing2392_3356 : ReverseStar.ringCheck adjRow2392 orders2392_3356 = true := by decide +kernel
noncomputable def orders2402_3357 : Rules.Star.Rows := [[11, 12, 21, 18, 15], [10, 11, 14, 18, 20], [6, 7, 18, 17, 24], [3, 4, 24, 16, 18, 21, 23], [7, 19, 20, 15, 14, 21, 17, 16], [7, 8, 9, 20, 18], [9, 10, 15, 18, 19], [12, 13, 22, 23, 17, 18, 14], [0, 1, 23, 21, 13], [1, 2, 3, 17, 21, 22], [4, 5, 6, 16, 17]]
theorem checkedRing2402_3357 : ReverseStar.ringCheck adjRow2402 orders2402_3357 = true := by decide +kernel
noncomputable def orders2408_3358 : Rules.Star.Rows := [[6, 7, 17, 22, 15], [6, 14, 22, 21, 20], [11, 12, 13, 25, 19, 18, 24], [7, 8, 9, 22, 14], [2, 3, 24, 16, 19], [1, 2, 18, 16, 25], [5, 6, 15, 21, 23], [15, 22, 24, 23, 20], [9, 10, 11, 24, 21, 15, 14, 17], [3, 4, 5, 20, 21, 24], [3, 23, 21, 22, 11, 16, 18], [0, 1, 19, 16, 13]]
theorem checkedRing2408_3358 : ReverseStar.ringCheck adjRow2408 orders2408_3358 = true := by decide +kernel
noncomputable def orders2409_3359 : Rules.Star.Rows := [[7, 8, 16, 23, 20], [2, 3, 21, 18, 19], [8, 24, 17, 23, 14], [16, 24, 22, 21, 23], [11, 12, 13, 25, 19, 15, 21], [1, 2, 15, 18, 25], [5, 6, 7, 14, 23], [3, 23, 17, 22, 11, 18, 15], [9, 10, 11, 21, 17, 24], [3, 4, 5, 20, 14, 16, 17, 21], [8, 9, 22, 17, 16], [0, 1, 19, 18, 13]]
theorem checkedRing2409_3359 : ReverseStar.ringCheck adjRow2409 orders2409_3359 = true := by decide +kernel
noncomputable def orders2410_3360 : Rules.Star.Rows := [[6, 7, 8, 24, 15], [4, 5, 6, 14, 24, 20, 21, 23], [3, 4, 23, 17, 19], [16, 23, 22, 18, 19], [1, 2, 19, 17, 22, 25], [2, 3, 16, 17, 18], [9, 10, 21, 15, 24], [10, 11, 23, 15, 20], [11, 12, 13, 25, 18, 17, 23], [4, 15, 21, 11, 22, 17, 16], [8, 9, 20, 15, 14], [0, 1, 18, 22, 13]]
theorem checkedRing2410_3360 : ReverseStar.ringCheck adjRow2410 orders2410_3360 = true := by decide +kernel
noncomputable def orders2411_3361 : Rules.Star.Rows := [[3, 15, 20, 23, 21], [3, 4, 5, 18, 19, 20, 14], [10, 11, 20, 19, 17], [9, 10, 16, 19, 18, 22], [5, 6, 7, 22, 17, 19, 15], [15, 18, 17, 16, 20], [11, 12, 13, 23, 14, 15, 19, 16], [1, 2, 3, 14, 23], [7, 8, 9, 17, 18], [0, 1, 21, 14, 20, 13]]
theorem checkedRing2411_3361 : ReverseStar.ringCheck adjRow2411 orders2411_3361 = true := by decide +kernel
noncomputable def orders2414_3362 : Rules.Star.Rows := [[6, 7, 8, 19, 20, 21, 22], [9, 10, 11, 18, 20, 19], [3, 4, 5, 22, 21], [12, 13, 23, 20, 18], [11, 12, 17, 20, 15], [8, 9, 15, 20, 14], [14, 19, 15, 18, 17, 23, 21], [1, 2, 3, 16, 22, 14, 20, 23], [5, 6, 14, 21, 16], [0, 1, 21, 20, 17, 13]]
theorem checkedRing2414_3362 : ReverseStar.ringCheck adjRow2414 orders2414_3362 = true := by decide +kernel
noncomputable def orders2417_3363 : Rules.Star.Rows := [[1, 2, 18, 22, 20], [2, 3, 4, 16, 18], [4, 5, 6, 17, 18, 15], [6, 7, 8, 19, 21, 18, 16], [2, 15, 16, 17, 21, 22, 14], [8, 9, 10, 23, 21, 17], [0, 1, 14, 22, 13], [17, 19, 23, 22, 18], [11, 12, 13, 20, 14, 18, 21, 23], [10, 11, 22, 21, 19]]
theorem checkedRing2417_3363 : ReverseStar.ringCheck adjRow2417 orders2417_3363 = true := by decide +kernel
noncomputable def orders2418_3364 : Rules.Star.Rows := [[10, 18, 21, 22, 23], [5, 6, 22, 19, 24], [12, 13, 14, 20, 21, 18], [10, 11, 12, 17, 21, 15], [1, 2, 3, 24, 16, 22, 21], [0, 1, 21, 17, 14], [1, 19, 22, 15, 18, 17, 20], [6, 7, 8, 23, 15, 21, 19, 16], [8, 9, 10, 15, 22], [3, 4, 5, 16, 19]]
theorem checkedRing2418_3364 : ReverseStar.ringCheck adjRow2418 orders2418_3364 = true := by decide +kernel
noncomputable def orders2425_3365 : Rules.Star.Rows := [[4, 5, 22, 18, 16], [2, 3, 4, 15, 18], [12, 21, 24, 18, 19, 23, 20], [1, 2, 16, 15, 22, 19, 17, 24], [6, 7, 8, 23, 17, 18, 22], [10, 11, 12, 17, 23], [12, 13, 14, 24, 17], [5, 6, 19, 18, 15], [8, 9, 10, 20, 17, 19], [0, 1, 18, 17, 21, 14]]
theorem checkedRing2425_3365 : ReverseStar.ringCheck adjRow2425 orders2425_3365 = true := by decide +kernel
noncomputable def orders2429_3366 : Rules.Star.Rows := [[11, 12, 18, 19, 16, 17, 15], [9, 10, 11, 14, 17], [5, 6, 7, 20, 17, 14, 19, 21], [9, 15, 14, 16, 20], [12, 13, 24, 22, 23, 19, 14], [14, 18, 23, 21, 16], [7, 8, 9, 17, 16], [4, 5, 16, 19, 23], [1, 2, 3, 23, 18, 24], [3, 4, 21, 19, 18, 22], [0, 1, 22, 18, 13]]
theorem checkedRing2429_3366 : ReverseStar.ringCheck adjRow2429 orders2429_3366 = true := by decide +kernel
noncomputable def orders2370_3367 : Rules.Star.Rows := [[12, 13, 20, 16, 15, 18, 19], [3, 4, 5, 17, 18, 14, 16], [1, 2, 3, 15, 14, 20], [5, 6, 22, 18, 15], [8, 23, 21, 19, 14, 15, 17, 22], [11, 12, 14, 18, 21], [0, 1, 16, 14, 13], [10, 11, 19, 18, 23], [6, 7, 8, 18, 17], [8, 9, 10, 21, 18]]
theorem checkedRing2370_3367 : ReverseStar.ringCheck adjRow2370 orders2370_3367 = true := by decide +kernel
noncomputable def orders2372_3368 : Rules.Star.Rows := [[10, 11, 14, 16, 18, 19, 15, 13], [8, 9, 10, 12, 15, 22], [0, 1, 16, 12, 11], [12, 19, 21, 22, 13], [1, 2, 3, 20, 18, 12, 14], [4, 5, 19, 18, 20], [12, 16, 20, 17, 19], [5, 6, 21, 15, 12, 18, 17], [3, 4, 17, 18, 16], [6, 7, 22, 15, 19], [7, 8, 13, 15, 21]]
theorem checkedRing2372_3368 : ReverseStar.ringCheck adjRow2372 orders2372_3368 = true := by decide +kernel
noncomputable def orders2373_3369 : Rules.Star.Rows := [[10, 11, 17, 13, 14, 19, 16, 15], [1, 2, 3, 18, 14, 12, 17], [12, 13, 18, 20, 19], [9, 10, 12, 16, 21], [12, 19, 22, 21, 15], [0, 1, 13, 12, 11], [3, 4, 20, 14, 13], [5, 6, 22, 16, 12, 14, 20], [4, 5, 19, 14, 18], [8, 9, 15, 16, 22], [6, 7, 8, 21, 16, 19]]
theorem checkedRing2373_3369 : ReverseStar.ringCheck adjRow2373 orders2373_3369 = true := by decide +kernel
noncomputable def orders2374_3370 : Rules.Star.Rows := [[0, 1, 15, 19, 12], [1, 22, 17, 20, 15], [1, 14, 20, 19, 13], [5, 6, 7, 20, 17, 21, 23], [14, 22, 21, 16, 20], [8, 9, 10, 19, 20], [10, 11, 12, 13, 15, 20, 18], [7, 8, 18, 19, 15, 14, 17, 16], [2, 3, 23, 16, 17, 22], [1, 2, 21, 17, 14], [3, 4, 5, 16, 21]]
theorem checkedRing2374_3370 : ReverseStar.ringCheck adjRow2374 orders2374_3370 = true := by decide +kernel
noncomputable def orders2375_3371 : Rules.Star.Rows := [[11, 12, 17, 19, 21], [1, 2, 3, 18, 17, 22], [6, 7, 8, 16, 20], [8, 9, 23, 21, 19, 20, 15], [12, 22, 14, 18, 20, 19, 13], [3, 4, 20, 17, 14], [13, 17, 20, 16, 21], [4, 5, 6, 15, 16, 19, 17, 18], [11, 13, 19, 16, 23], [0, 1, 14, 17, 12], [9, 10, 11, 21, 16]]
theorem checkedRing2375_3371 : ReverseStar.ringCheck adjRow2375 orders2375_3371 = true := by decide +kernel
noncomputable def orders2376_3372 : Rules.Star.Rows := [[3, 4, 21, 19, 18, 22], [1, 2, 16, 15, 23], [10, 11, 12, 23, 14, 16, 20], [2, 17, 20, 15, 14], [2, 22, 18, 20, 16], [13, 19, 20, 17, 22], [6, 7, 8, 20, 18, 13, 21], [8, 9, 10, 15, 16, 17, 18, 19], [4, 5, 6, 19, 13], [2, 3, 13, 18, 17], [0, 1, 14, 15, 12]]
theorem checkedRing2376_3372 : ReverseStar.ringCheck adjRow2376 orders2376_3372 = true := by decide +kernel
noncomputable def orders2377_3373 : Rules.Star.Rows := [[5, 6, 18, 17, 16, 15, 14, 20], [1, 2, 3, 20, 13, 15, 21], [13, 16, 23, 21, 14], [11, 23, 15, 13, 17], [11, 16, 13, 18, 19], [6, 7, 8, 22, 19, 17, 13], [10, 11, 17, 18, 22], [3, 4, 5, 13, 14], [0, 1, 14, 15, 23, 12], [8, 9, 10, 19, 18], [11, 12, 21, 15, 16]]
theorem checkedRing2377_3373 : ReverseStar.ringCheck adjRow2377 orders2377_3373 = true := by decide +kernel
noncomputable def orders2378_3374 : Rules.Star.Rows := [[11, 12, 19, 17, 15, 16, 18, 14], [10, 11, 13, 18, 20], [13, 17, 23, 21, 16], [5, 6, 18, 13, 15, 21], [1, 2, 3, 23, 15, 13, 19], [6, 7, 22, 20, 14, 13, 16], [0, 1, 17, 13, 12], [9, 10, 14, 18, 22], [4, 5, 16, 15, 23], [7, 8, 9, 20, 18], [3, 4, 21, 15, 17]]
theorem checkedRing2378_3374 : ReverseStar.ringCheck adjRow2378 orders2378_3374 = true := by decide +kernel
noncomputable def orders2382_3375 : Rules.Star.Rows := [[6, 7, 8, 15, 16], [8, 21, 17, 16, 14], [4, 5, 6, 14, 15, 17, 18], [11, 12, 19, 18, 16, 15, 21, 20], [4, 16, 17, 19, 23], [12, 13, 24, 22, 23, 18, 17], [9, 10, 11, 17, 21], [8, 9, 20, 17, 15], [1, 2, 3, 23, 19, 24], [3, 4, 18, 19, 22], [0, 1, 22, 19, 13]]
theorem checkedRing2382_3375 : ReverseStar.ringCheck adjRow2382 orders2382_3375 = true := by decide +kernel
noncomputable def orders2383_3376 : Rules.Star.Rows := [[5, 6, 21, 20, 19, 16, 15, 17], [1, 2, 22, 17, 14, 16], [1, 15, 14, 19, 24], [4, 5, 14, 15, 22], [10, 11, 20, 21, 23], [11, 12, 13, 24, 16, 14, 20], [11, 19, 14, 21, 18], [6, 7, 8, 23, 18, 20, 14], [2, 3, 4, 17, 15], [8, 9, 10, 18, 21], [0, 1, 16, 19, 13]]
theorem checkedRing2383_3376 : ReverseStar.ringCheck adjRow2383 orders2383_3376 = true := by decide +kernel
noncomputable def orders2384_3377 : Rules.Star.Rows := [[7, 8, 17, 15, 22], [4, 5, 22, 14, 17, 18, 20], [9, 10, 11, 21, 17], [8, 9, 16, 21, 19, 18, 15, 14], [2, 20, 15, 17, 19], [1, 2, 18, 17, 21, 23, 24], [2, 3, 4, 15, 18], [11, 23, 19, 17, 16], [5, 6, 7, 14, 15], [11, 12, 13, 24, 19, 21], [0, 1, 19, 23, 13]]
theorem checkedRing2384_3377 : ReverseStar.ringCheck adjRow2384 orders2384_3377 = true := by decide +kernel
noncomputable def orders2386_3378 : Rules.Star.Rows := [[11, 12, 13, 24, 20, 16], [6, 7, 8, 18, 21, 22, 23], [11, 14, 20, 18, 17], [9, 10, 11, 16, 18], [8, 9, 17, 16, 20, 19, 21, 15], [2, 3, 21, 18, 20], [1, 2, 19, 18, 16, 14, 24], [3, 22, 15, 18, 19], [3, 4, 23, 15, 21], [4, 5, 6, 15, 22], [0, 1, 20, 14, 13]]
theorem checkedRing2386_3378 : ReverseStar.ringCheck adjRow2386 orders2386_3378 = true := by decide +kernel
noncomputable def orders2387_3379 : Rules.Star.Rows := [[8, 9, 23, 22, 15, 16, 17], [1, 2, 16, 14, 22, 18, 24], [2, 3, 19, 20, 21, 17, 14, 15], [7, 8, 14, 16, 21], [11, 12, 13, 24, 15, 22], [3, 4, 5, 20, 16], [5, 6, 21, 16, 19], [6, 7, 17, 16, 20], [11, 18, 15, 14, 23], [9, 10, 11, 22, 14], [0, 1, 15, 18, 13]]
theorem checkedRing2387_3379 : ReverseStar.ringCheck adjRow2387 orders2387_3379 = true := by decide +kernel
noncomputable def orders2388_3380 : Rules.Star.Rows := [[1, 17, 22, 15, 18], [4, 20, 18, 14, 22, 6, 5], [10, 19, 22, 17, 23], [1, 24, 21, 23, 16, 22, 14], [1, 14, 15, 20, 2], [8, 22, 16, 10, 9], [2, 18, 15, 4, 3], [12, 23, 17, 24, 13], [6, 15, 14, 17, 16, 19, 8, 7], [10, 16, 17, 21, 12, 11], [0, 13, 21, 17, 1]]
theorem checkedRing2388_3380 : ReverseStar.ringCheck adjRow2388 orders2388_3380 = true := by decide +kernel
noncomputable def orders2389_3381 : Rules.Star.Rows := [[3, 21, 20, 16, 22], [12, 16, 20, 19, 23], [12, 13, 24, 22, 14, 20, 15], [4, 5, 6, 20, 21], [6, 7, 8, 19, 20], [8, 9, 10, 23, 15, 20, 18], [6, 18, 19, 15, 16, 14, 21, 17], [3, 4, 17, 20, 14], [1, 2, 3, 14, 16, 24], [10, 11, 12, 15, 19], [0, 1, 22, 16, 13]]
theorem checkedRing2389_3381 : ReverseStar.ringCheck adjRow2389 orders2389_3381 = true := by decide +kernel
noncomputable def orders2391_3382 : Rules.Star.Rows := [[9, 18, 16, 17, 15, 20, 21, 19], [3, 4, 5, 20, 14, 17, 23], [12, 17, 14, 18, 24], [12, 13, 22, 23, 15, 14, 16], [9, 10, 24, 16, 14], [7, 8, 9, 14, 21], [5, 6, 21, 14, 15], [6, 7, 19, 14, 20], [0, 1, 23, 17, 13], [1, 2, 3, 15, 17, 22], [10, 11, 12, 16, 18]]
theorem checkedRing2391_3382 : ReverseStar.ringCheck adjRow2391 orders2391_3382 = true := by decide +kernel
noncomputable def orders2393_3383 : Rules.Star.Rows := [[9, 10, 16, 17, 15, 19, 20, 18], [13, 22, 23, 21, 19, 14, 17], [10, 11, 24, 17, 14], [13, 15, 14, 16, 24], [7, 8, 9, 14, 20], [4, 5, 6, 20, 14, 15, 21], [6, 7, 18, 14, 19], [3, 4, 19, 15, 23], [0, 1, 23, 15, 13], [1, 2, 3, 21, 15, 22], [11, 12, 13, 17, 16]]
theorem checkedRing2393_3383 : ReverseStar.ringCheck adjRow2393 orders2393_3383 = true := by decide +kernel
noncomputable def orders2394_3384 : Rules.Star.Rows := [[12, 13, 20, 18, 17], [7, 23, 21, 17, 16, 22], [3, 4, 24, 22, 15, 17, 18], [10, 11, 12, 14, 18, 16, 15, 21], [1, 2, 3, 16, 17, 14, 20], [8, 9, 10, 21, 23], [0, 1, 18, 14, 13], [10, 17, 15, 23, 19], [6, 7, 15, 16, 24], [7, 8, 19, 21, 15], [4, 5, 6, 22, 16]]
theorem checkedRing2394_3384 : ReverseStar.ringCheck adjRow2394 orders2394_3384 = true := by decide +kernel
noncomputable def orders2395_3385 : Rules.Star.Rows := [[11, 12, 16, 20, 22], [1, 2, 3, 18, 17, 23, 24], [12, 17, 18, 20, 14], [12, 23, 15, 18, 16], [3, 4, 21, 19, 20, 16, 17, 15], [6, 7, 8, 20, 18, 21], [8, 9, 22, 14, 16, 18, 19], [4, 5, 6, 19, 18], [9, 10, 11, 14, 20], [12, 13, 24, 15, 17], [0, 1, 15, 23, 13]]
theorem checkedRing2395_3385 : ReverseStar.ringCheck adjRow2395 orders2395_3385 = true := by decide +kernel
noncomputable def orders2396_3386 : Rules.Star.Rows := [[6, 7, 19, 17, 15], [6, 14, 17, 16, 22], [3, 24, 22, 15, 17, 18, 21], [9, 10, 20, 18, 16, 15, 14, 19], [12, 13, 23, 21, 16, 17, 20], [7, 8, 9, 17, 14], [10, 11, 12, 18, 17], [1, 2, 3, 16, 18, 23], [5, 6, 15, 16, 24], [0, 1, 21, 18, 13], [3, 4, 5, 22, 16]]
theorem checkedRing2396_3386 : ReverseStar.ringCheck adjRow2396 orders2396_3386 = true := by decide +kernel
noncomputable def orders2397_3387 : Rules.Star.Rows := [[2, 3, 18, 19, 21, 15, 17], [9, 10, 22, 17, 14, 21, 23, 16], [7, 8, 9, 15, 23], [1, 2, 14, 15, 22, 20, 24], [3, 4, 5, 19, 14], [5, 6, 21, 14, 18], [11, 12, 13, 24, 17, 22], [6, 23, 15, 14, 19], [10, 11, 20, 17, 15], [6, 7, 16, 15, 21], [0, 1, 17, 20, 13]]
theorem checkedRing2397_3387 : ReverseStar.ringCheck adjRow2397 orders2397_3387 = true := by decide +kernel
noncomputable def orders2398_3388 : Rules.Star.Rows := [[4, 5, 17, 19, 20, 21, 15, 16], [12, 13, 23, 18, 16, 14, 21], [3, 4, 14, 15, 18], [5, 6, 7, 24, 22, 19, 14], [1, 2, 3, 16, 15, 23], [10, 20, 14, 17, 22], [10, 11, 21, 14, 19], [11, 12, 15, 14, 20], [9, 10, 19, 17, 24], [0, 1, 18, 15, 13], [7, 8, 9, 22, 17]]
theorem checkedRing2398_3388 : ReverseStar.ringCheck adjRow2398 orders2398_3388 = true := by decide +kernel
noncomputable def orders2399_3389 : Rules.Star.Rows := [[4, 5, 6, 21, 18], [11, 12, 19, 20, 23], [3, 18, 21, 17, 22], [12, 13, 24, 22, 16, 21, 19], [3, 4, 14, 21, 16], [12, 17, 21, 20, 15], [7, 8, 9, 23, 15, 19, 21], [6, 7, 20, 19, 17, 16, 18, 14], [1, 2, 3, 16, 17, 24], [9, 10, 11, 15, 20], [0, 1, 22, 17, 13]]
theorem checkedRing2399_3389 : ReverseStar.ringCheck adjRow2399 orders2399_3389 = true := by decide +kernel
noncomputable def orders2400_3390 : Rules.Star.Rows := [[2, 3, 4, 15, 22, 20], [4, 5, 6, 22, 14], [8, 9, 10, 18, 23], [12, 13, 24, 19, 20, 22, 23, 21], [10, 11, 21, 23, 16], [1, 2, 20, 17, 24], [2, 14, 22, 17, 19], [11, 12, 17, 23, 18], [6, 7, 23, 17, 20, 14, 15], [7, 8, 16, 18, 21, 17, 22], [0, 1, 19, 17, 13]]
theorem checkedRing2400_3390 : ReverseStar.ringCheck adjRow2400 orders2400_3390 = true := by decide +kernel
noncomputable def orders2401_3391 : Rules.Star.Rows := [[11, 12, 17, 20, 15], [10, 11, 14, 20, 16], [8, 9, 10, 15, 20], [12, 13, 23, 19, 18, 20, 14], [3, 24, 22, 21, 20, 17, 19], [1, 2, 3, 18, 17, 23], [7, 8, 16, 15, 14, 17, 18, 21], [6, 7, 20, 18, 22], [5, 6, 21, 18, 24], [0, 1, 19, 17, 13], [3, 4, 5, 22, 18]]
theorem checkedRing2401_3391 : ReverseStar.ringCheck adjRow2401 orders2401_3391 = true := by decide +kernel
noncomputable def orders2403_3392 : Rules.Star.Rows := [[3, 20, 21, 8, 17, 19, 22, 24], [9, 10, 11, 19, 17], [8, 9, 16, 19, 15], [5, 6, 7, 21, 20], [11, 12, 13, 22, 15, 17, 16], [3, 4, 5, 18, 21, 15], [7, 8, 15, 20, 18], [13, 23, 24, 15, 19], [13, 14, 25, 24, 22], [1, 2, 3, 15, 22, 23, 25], [0, 1, 24, 23, 14]]
theorem checkedRing2403_3392 : ReverseStar.ringCheck adjRow2403 orders2403_3392 = true := by decide +kernel
noncomputable def orders2404_3393 : Rules.Star.Rows := [[4, 5, 6, 17, 21], [11, 12, 22, 23, 24], [6, 7, 20, 21, 15], [1, 2, 22, 19, 25], [12, 13, 14, 25, 18, 22], [7, 23, 22, 21, 17], [2, 3, 4, 15, 17, 20, 22], [2, 21, 20, 23, 16, 12, 19, 18], [7, 8, 9, 24, 16, 22, 20], [9, 10, 11, 16, 23], [0, 1, 18, 19, 14]]
theorem checkedRing2404_3393 : ReverseStar.ringCheck adjRow2404 orders2404_3393 = true := by decide +kernel
noncomputable def orders2405_3394 : Rules.Star.Rows := [[2, 3, 23, 18, 15], [1, 2, 14, 18, 25], [6, 7, 17, 19, 22, 24], [7, 8, 9, 19, 16], [11, 12, 13, 25, 15, 14, 23], [9, 10, 11, 23, 22, 16, 17], [5, 24, 22, 23, 21], [3, 4, 5, 20, 23], [16, 19, 23, 20, 24], [3, 21, 20, 22, 19, 11, 18, 14], [5, 6, 16, 22, 20], [0, 1, 15, 18, 13]]
theorem checkedRing2405_3394 : ReverseStar.ringCheck adjRow2405 orders2405_3394 = true := by decide +kernel
noncomputable def orders2406_3395 : Rules.Star.Rows := [[8, 9, 20, 19, 21], [2, 3, 23, 22, 18], [3, 4, 5, 17, 23], [5, 6, 24, 21, 19, 23, 16], [1, 2, 15, 22, 25], [14, 20, 23, 17, 21], [9, 10, 11, 23, 19, 14], [8, 14, 19, 17, 24], [11, 12, 13, 25, 18, 15, 23], [3, 16, 17, 19, 20, 11, 22, 15], [6, 7, 8, 21, 17], [0, 1, 18, 22, 13]]
theorem checkedRing2406_3395 : ReverseStar.ringCheck adjRow2406 orders2406_3395 = true := by decide +kernel
noncomputable def orders2407_3396 : Rules.Star.Rows := [[5, 6, 18, 19, 21, 15, 16, 17], [1, 2, 16, 14, 21, 22, 23], [2, 20, 17, 14, 15], [4, 5, 14, 16, 20], [6, 7, 8, 19, 14], [8, 24, 21, 14, 18], [2, 3, 4, 17, 16], [11, 22, 15, 14, 19, 24, 25], [11, 12, 13, 23, 15, 21], [0, 1, 15, 22, 13], [8, 9, 25, 21, 19], [9, 10, 11, 21, 24]]
theorem checkedRing2407_3396 : ReverseStar.ringCheck adjRow2407 orders2407_3396 = true := by decide +kernel
noncomputable def orders2412_3397 : Rules.Star.Rows := [[15, 21, 16, 17, 22], [6, 21, 14, 22, 7], [2, 18, 17, 14, 21, 4, 3], [9, 22, 14, 16, 18, 19, 11, 10], [2, 20, 19, 17, 16], [11, 17, 18, 20, 23, 13, 12], [1, 23, 19, 18, 2], [4, 16, 14, 15, 6, 5], [7, 15, 14, 17, 9, 8], [0, 13, 19, 20, 1]]
theorem checkedRing2412_3397 : ReverseStar.ringCheck adjRow2412 orders2412_3397 = true := by decide +kernel
noncomputable def orders2413_3398 : Rules.Star.Rows := [[5, 6, 7, 16, 17, 18, 15], [3, 4, 5, 14, 18, 21], [7, 8, 9, 20, 19, 17, 14], [12, 13, 23, 22, 18, 14, 16, 19], [14, 17, 22, 21, 15], [11, 12, 17, 16, 20], [9, 10, 11, 19, 16], [2, 3, 15, 18, 22], [1, 2, 21, 18, 17, 23], [0, 1, 22, 17, 13]]
theorem checkedRing2413_3398 : ReverseStar.ringCheck adjRow2413 orders2413_3398 = true := by decide +kernel
noncomputable def orders2415_3399 : Rules.Star.Rows := [[6, 7, 17, 15, 20], [2, 3, 4, 20, 14, 17, 16, 23], [15, 17, 19, 18, 21, 22, 23], [7, 8, 9, 19, 16, 15, 14], [10, 11, 12, 21, 16, 19], [9, 10, 18, 16, 17], [4, 5, 6, 14, 15], [12, 13, 22, 16, 18], [0, 1, 23, 16, 21, 13], [1, 2, 15, 16, 22]]
theorem checkedRing2415_3399 : ReverseStar.ringCheck adjRow2415 orders2415_3399 = true := by decide +kernel
noncomputable def orders2416_3400 : Rules.Star.Rows := [[10, 11, 12, 19, 16, 15], [8, 9, 10, 14, 16, 18, 17], [14, 19, 21, 22, 23, 18, 15], [7, 8, 15, 18, 20], [3, 4, 5, 20, 17, 15, 16, 23], [12, 13, 21, 16, 14], [5, 6, 7, 17, 18], [0, 1, 22, 16, 19, 13], [1, 2, 23, 16, 21], [2, 3, 18, 16, 22]]
theorem checkedRing2416_3400 : ReverseStar.ringCheck adjRow2416 orders2416_3400 = true := by decide +kernel
noncomputable def orders2419_3401 : Rules.Star.Rows := [[1, 16, 18, 17, 24], [1, 2, 3, 22, 18, 15], [12, 13, 14, 24, 15, 18, 20], [7, 19, 20, 17, 15, 16, 22, 23], [7, 8, 21, 20, 18], [10, 11, 12, 17, 18, 19, 21], [8, 9, 10, 20, 19], [3, 4, 5, 23, 18, 16], [5, 6, 7, 18, 22], [0, 1, 15, 17, 14]]
theorem checkedRing2419_3401 : ReverseStar.ringCheck adjRow2419 orders2419_3401 = true := by decide +kernel
noncomputable def orders2420_3402 : Rules.Star.Rows := [[6, 7, 8, 18, 16], [5, 6, 15, 18, 17, 19, 21, 20], [9, 10, 11, 23, 19, 16, 18], [8, 9, 17, 16, 15], [13, 21, 16, 17, 23], [3, 4, 5, 16, 21, 22], [13, 14, 24, 22, 20, 16, 19], [1, 2, 3, 20, 21, 24], [11, 12, 13, 19, 17], [0, 1, 22, 21, 14]]
theorem checkedRing2420_3402 : ReverseStar.ringCheck adjRow2420 orders2420_3402 = true := by decide +kernel
noncomputable def orders2421_3403 : Rules.Star.Rows := [[11, 12, 13, 16, 20, 18, 19, 17], [13, 14, 23, 21, 22, 20, 15], [9, 10, 11, 15, 19], [6, 7, 8, 19, 15, 20, 24], [8, 9, 17, 15, 18], [4, 24, 18, 15, 16, 22], [1, 2, 22, 16, 23], [2, 3, 4, 20, 16, 21], [0, 1, 21, 16, 14], [4, 5, 6, 18, 20]]
theorem checkedRing2421_3403 : ReverseStar.ringCheck adjRow2421 orders2421_3403 = true := by decide +kernel
noncomputable def orders2422_3404 : Rules.Star.Rows := [[2, 3, 16, 22, 17], [3, 4, 20, 22, 15], [1, 2, 15, 22, 18, 19, 24], [10, 11, 12, 19, 17, 22], [12, 13, 14, 24, 17, 18], [4, 5, 6, 21, 23, 22, 16], [6, 7, 8, 23, 20], [9, 10, 18, 17, 15, 16, 20, 23], [8, 9, 22, 20, 21], [0, 1, 17, 19, 14]]
theorem checkedRing2422_3404 : ReverseStar.ringCheck adjRow2422 orders2422_3404 = true := by decide +kernel
noncomputable def orders2423_3405 : Rules.Star.Rows := [[1, 2, 22, 16, 20], [12, 13, 14, 20, 15, 22, 23], [5, 6, 7, 19, 22, 18, 24], [2, 3, 24, 17, 22], [7, 8, 9, 21, 22, 17], [0, 1, 15, 16, 14], [9, 10, 23, 22, 19], [2, 18, 17, 19, 21, 23, 16, 15], [10, 11, 12, 16, 22, 21], [3, 4, 5, 17, 18]]
theorem checkedRing2423_3405 : ReverseStar.ringCheck adjRow2423 orders2423_3405 = true := by decide +kernel
noncomputable def orders2424_3406 : Rules.Star.Rows := [[10, 11, 12, 22, 23], [7, 8, 23, 19, 20], [12, 13, 14, 21, 22], [1, 2, 3, 19, 22, 21], [3, 4, 24, 20, 16, 23, 22, 18], [6, 7, 16, 19, 24], [0, 1, 18, 22, 17, 14], [12, 17, 21, 18, 19, 23, 15], [8, 9, 10, 15, 22, 19, 16], [4, 5, 6, 20, 19]]
theorem checkedRing2424_3406 : ReverseStar.ringCheck adjRow2424 orders2424_3406 = true := by decide +kernel
noncomputable def orders2426_3407 : Rules.Star.Rows := [[3, 4, 5, 16, 15, 14, 18, 17], [13, 15, 21, 22, 18], [7, 8, 23, 21, 14, 13, 16], [5, 6, 7, 15, 13], [1, 2, 3, 13, 18, 20, 19], [13, 14, 22, 20, 17], [0, 1, 17, 20, 12], [11, 12, 19, 17, 18, 22], [10, 11, 22, 14, 15, 23], [11, 20, 18, 14, 21], [8, 9, 10, 21, 15]]
theorem checkedRing2426_3407 : ReverseStar.ringCheck adjRow2426 orders2426_3407 = true := by decide +kernel
noncomputable def orders2427_3408 : Rules.Star.Rows := [[14, 15, 18, 19, 20], [11, 16, 15, 13, 20, 12], [8, 17, 18, 13, 14, 16, 9], [9, 15, 14, 11, 10], [6, 18, 15, 8, 7], [5, 21, 22, 19, 13, 15, 17, 6], [13, 18, 22, 23, 20], [12, 14, 13, 19, 23], [3, 22, 18, 5, 4], [1, 23, 19, 18, 21, 3, 2], [0, 12, 20, 19, 22, 1]]
theorem checkedRing2427_3408 : ReverseStar.ringCheck adjRow2427 orders2427_3408 = true := by decide +kernel
noncomputable def orders2428_3409 : Rules.Star.Rows := [[14, 20, 15, 18, 23], [8, 20, 13, 23, 10, 9], [0, 12, 18, 13, 20, 19, 1], [3, 19, 22, 17, 4], [4, 16, 22, 21, 5], [11, 23, 13, 15, 12], [1, 15, 20, 22, 16, 3, 2], [7, 21, 22, 19, 15, 13, 14, 8], [5, 17, 22, 20, 7, 6], [16, 19, 20, 21, 17], [10, 14, 13, 18, 11]]
theorem checkedRing2428_3409 : ReverseStar.ringCheck adjRow2428 orders2428_3409 = true := by decide +kernel
noncomputable def orders2430_3410 : Rules.Star.Rows := [[6, 15, 20, 19, 22, 18, 17, 16], [4, 20, 14, 6, 5], [6, 14, 17, 23, 24, 8, 7], [14, 18, 21, 23, 16], [11, 21, 17, 14, 22, 13, 12], [1, 22, 14, 20, 2], [2, 19, 14, 15, 4, 3], [10, 23, 17, 18, 11], [0, 13, 18, 14, 19, 1], [10, 24, 16, 17, 21], [8, 16, 23, 10, 9]]
theorem checkedRing2430_3410 : ReverseStar.ringCheck adjRow2430 orders2430_3410 = true := by decide +kernel
noncomputable def orders2431_3411 : Rules.Star.Rows := [[2, 3, 4, 17, 19, 23], [1, 23, 19, 16, 24], [11, 12, 13, 24, 15, 19, 22], [4, 5, 18, 19, 14], [5, 6, 21, 19, 17], [14, 17, 18, 21, 22, 16, 15, 23], [8, 9, 10, 22, 21], [6, 7, 8, 20, 22, 19, 18], [10, 11, 16, 19, 21, 20], [1, 2, 14, 19, 15], [0, 1, 15, 16, 13]]
theorem checkedRing2431_3411 : ReverseStar.ringCheck adjRow2431 orders2431_3411 = true := by decide +kernel
end DFlat.Cartwheel.Cover
