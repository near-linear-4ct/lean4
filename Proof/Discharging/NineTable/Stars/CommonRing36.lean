import ReverseStar
import AdjProbeRows36
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders2304_3284 : Rules.Star.Rows := [[3, 4, 5, 17, 14, 15, 16], [8, 9, 18, 19, 15, 13, 17, 22], [13, 14, 19, 21, 16], [1, 2, 3, 13, 15, 21, 20], [5, 6, 22, 14, 13], [9, 10, 11, 19, 14], [11, 21, 15, 14, 18], [0, 1, 16, 21, 12], [11, 12, 20, 16, 15, 19], [6, 7, 8, 14, 17]]
theorem checkedRing2304_3284 : ReverseStar.ringCheck adjRow2304 orders2304_3284 = true := by decide +kernel
noncomputable def orders2305_3285 : Rules.Star.Rows := [[8, 9, 10, 17, 15, 16, 14], [8, 13, 16, 18, 19], [13, 17, 20, 22, 16], [3, 4, 5, 18, 14, 13, 15, 22], [10, 11, 12, 21, 20, 15, 13], [5, 6, 19, 14, 16], [6, 7, 8, 14, 18], [1, 2, 22, 15, 17, 21], [0, 1, 20, 17, 12], [2, 3, 16, 15, 20]]
theorem checkedRing2305_3285 : ReverseStar.ringCheck adjRow2305 orders2305_3285 = true := by decide +kernel
noncomputable def orders2309_3286 : Rules.Star.Rows := [[2, 3, 14, 20, 18, 17, 15], [3, 4, 5, 20, 13], [1, 2, 13, 17, 22], [8, 9, 10, 21, 19], [13, 18, 21, 22, 15], [6, 7, 19, 21, 17, 13, 20], [7, 8, 16, 21, 18], [5, 6, 18, 13, 14], [10, 11, 12, 22, 17, 18, 19, 16], [0, 1, 15, 17, 21, 12]]
theorem checkedRing2309_3286 : ReverseStar.ringCheck adjRow2309 orders2309_3286 = true := by decide +kernel
noncomputable def orders2310_3287 : Rules.Star.Rows := [[9, 10, 15, 18, 17, 16, 14], [7, 8, 9, 13, 16], [10, 11, 12, 20, 19, 18, 13], [6, 7, 14, 13, 17, 21], [13, 18, 22, 21, 16], [2, 3, 4, 22, 17, 13, 15, 19], [1, 2, 18, 15, 20], [0, 1, 19, 15, 12], [5, 6, 16, 17, 22], [4, 5, 21, 17, 18]]
theorem checkedRing2310_3287 : ReverseStar.ringCheck adjRow2310 orders2310_3287 = true := by decide +kernel
noncomputable def orders2315_3288 : Rules.Star.Rows := [[8, 9, 10, 17, 21, 14, 20], [3, 4, 15, 16, 20, 13, 21, 19], [4, 5, 6, 16, 14], [6, 7, 20, 14, 15], [10, 11, 12, 22, 18, 21, 13], [1, 2, 19, 21, 17, 22], [2, 3, 14, 21, 18], [7, 8, 13, 14, 16], [13, 17, 18, 19, 14], [0, 1, 18, 17, 12]]
theorem checkedRing2315_3288 : ReverseStar.ringCheck adjRow2315 orders2315_3288 = true := by decide +kernel
noncomputable def orders2318_3289 : Rules.Star.Rows := [[10, 15, 22, 17, 19, 14, 21], [5, 6, 7, 16, 21, 13, 19, 18], [10, 11, 12, 22, 13], [7, 8, 9, 21, 14], [1, 2, 3, 20, 19, 13, 22], [4, 5, 14, 19, 20], [13, 17, 20, 18, 14], [3, 4, 18, 19, 17], [9, 10, 13, 14, 16], [0, 1, 17, 13, 15, 12]]
theorem checkedRing2318_3289 : ReverseStar.ringCheck adjRow2318 orders2318_3289 = true := by decide +kernel
noncomputable def orders2326_3290 : Rules.Star.Rows := [[8, 9, 21, 17, 20], [6, 7, 8, 20, 19], [1, 18, 20, 17, 23], [11, 12, 13, 23, 16, 20, 14, 21], [1, 2, 22, 19, 20, 16], [4, 5, 6, 15, 20, 18, 22], [8, 14, 17, 16, 18, 19, 15], [9, 10, 11, 17, 14], [2, 3, 4, 19, 18], [0, 1, 16, 17, 13]]
theorem checkedRing2326_3290 : ReverseStar.ringCheck adjRow2326 orders2326_3290 = true := by decide +kernel
noncomputable def orders2328_3291 : Rules.Star.Rows := [[12, 13, 23, 15, 16], [1, 2, 3, 21, 17, 16, 14, 23], [11, 12, 14, 15, 17, 20, 18], [5, 20, 16, 15, 21], [9, 10, 11, 16, 20, 19, 22], [6, 7, 22, 18, 20], [5, 6, 19, 18, 16, 17], [3, 4, 5, 17, 15], [7, 8, 9, 18, 19], [0, 1, 15, 14, 13]]
theorem checkedRing2328_3291 : ReverseStar.ringCheck adjRow2328 orders2328_3291 = true := by decide +kernel
noncomputable def orders2329_3292 : Rules.Star.Rows := [[10, 15, 19, 16, 21], [8, 19, 14, 10, 9], [1, 23, 20, 21, 14, 19, 18], [5, 22, 18, 19, 6], [1, 16, 19, 17, 22, 3, 2], [6, 17, 18, 16, 14, 15, 8, 7], [12, 21, 16, 23, 13], [10, 14, 16, 20, 12, 11], [3, 18, 17, 5, 4], [0, 13, 20, 16, 1]]
theorem checkedRing2329_3292 : ReverseStar.ringCheck adjRow2329 orders2329_3292 = true := by decide +kernel
noncomputable def orders2330_3293 : Rules.Star.Rows := [[5, 6, 7, 15, 19], [7, 8, 21, 19, 14], [8, 9, 20, 17, 21], [11, 12, 13, 23, 18, 21, 16, 20], [1, 22, 21, 17, 23], [3, 4, 5, 14, 15, 21, 22], [9, 10, 11, 17, 16], [8, 16, 17, 18, 22, 19, 15], [1, 2, 3, 19, 21, 18], [0, 1, 18, 17, 13]]
theorem checkedRing2330_3293 : ReverseStar.ringCheck adjRow2330 orders2330_3293 = true := by decide +kernel
noncomputable def orders2334_3294 : Rules.Star.Rows := [[7, 15, 16, 22, 17], [7, 8, 9, 16, 14], [9, 10, 11, 22, 14, 15], [6, 7, 14, 22, 18, 20, 21], [1, 20, 17, 22, 23], [3, 4, 5, 21, 20], [1, 2, 3, 19, 21, 17, 18], [5, 6, 17, 20, 19], [11, 12, 13, 23, 18, 17, 14, 16], [0, 1, 18, 22, 13]]
theorem checkedRing2334_3294 : ReverseStar.ringCheck adjRow2334 orders2334_3294 = true := by decide +kernel
noncomputable def orders2339_3295 : Rules.Star.Rows := [[8, 9, 22, 17, 18], [3, 4, 5, 16, 21], [5, 6, 19, 18, 21, 15], [11, 12, 13, 23, 20, 18, 14, 22], [8, 14, 17, 20, 21, 16, 19], [6, 7, 8, 18, 16], [1, 21, 18, 17, 23], [1, 2, 3, 15, 16, 18, 20], [9, 10, 11, 17, 14], [0, 1, 20, 17, 13]]
theorem checkedRing2339_3295 : ReverseStar.ringCheck adjRow2339 orders2339_3295 = true := by decide +kernel
noncomputable def orders2341_3296 : Rules.Star.Rows := [[0, 1, 18, 15, 13], [11, 12, 13, 14, 18, 17], [9, 17, 22, 20, 23], [9, 10, 11, 15, 18, 22, 16], [1, 22, 17, 15, 14], [2, 3, 21, 20, 22], [5, 6, 7, 23, 16, 22, 19, 21], [3, 4, 5, 20, 19], [1, 2, 19, 20, 16, 17, 18], [7, 8, 9, 16, 20]]
theorem checkedRing2341_3296 : ReverseStar.ringCheck adjRow2341 orders2341_3296 = true := by decide +kernel
noncomputable def orders2343_3297 : Rules.Star.Rows := [[5, 6, 7, 15, 21], [7, 8, 16, 21, 14], [8, 9, 17, 21, 15], [9, 18, 20, 21, 16], [9, 10, 11, 19, 22, 20, 17], [11, 12, 13, 23, 22, 18], [1, 2, 3, 21, 17, 18, 22], [3, 4, 5, 14, 15, 16, 17, 20], [1, 20, 18, 19, 23], [0, 1, 22, 19, 13]]
theorem checkedRing2343_3297 : ReverseStar.ringCheck adjRow2343 orders2343_3297 = true := by decide +kernel
noncomputable def orders2353_3298 : Rules.Star.Rows := [[2, 17, 18, 22, 21], [7, 8, 9, 18, 17, 16], [6, 7, 15, 17, 20], [2, 3, 19, 20, 16, 15, 18, 14], [9, 10, 11, 22, 14, 17, 15], [3, 4, 5, 20, 17], [5, 6, 16, 17, 19], [1, 2, 14, 22, 23], [11, 12, 13, 23, 21, 14, 18], [0, 1, 21, 22, 13]]
theorem checkedRing2353_3298 : ReverseStar.ringCheck adjRow2353 orders2353_3298 = true := by decide +kernel
noncomputable def orders2354_3299 : Rules.Star.Rows := [[1, 2, 21, 22, 23], [4, 5, 19, 16, 18], [7, 8, 9, 20, 17, 18, 15, 19], [3, 18, 16, 20, 21], [3, 4, 15, 16, 17], [5, 6, 7, 16, 15], [9, 10, 11, 22, 21, 17, 16], [2, 3, 17, 20, 22, 14], [11, 12, 13, 23, 14, 21, 20], [0, 1, 14, 22, 13]]
theorem checkedRing2354_3299 : ReverseStar.ringCheck adjRow2354 orders2354_3299 = true := by decide +kernel
noncomputable def orders2355_3300 : Rules.Star.Rows := [[11, 12, 13, 23, 22, 16, 18], [7, 8, 9, 18, 17], [2, 21, 17, 18, 14, 22], [6, 7, 15, 18, 16, 21, 20, 19], [9, 10, 11, 14, 16, 17, 15], [4, 5, 6, 17, 20], [3, 4, 19, 17, 21], [2, 3, 20, 17, 16], [1, 2, 16, 14, 23], [0, 1, 22, 14, 13]]
theorem checkedRing2355_3300 : ReverseStar.ringCheck adjRow2355 orders2355_3300 = true := by decide +kernel
noncomputable def orders2357_3301 : Rules.Star.Rows := [[6, 7, 8, 20, 21, 18, 19, 15], [4, 5, 6, 14, 19, 16, 17], [12, 13, 23, 22, 17, 15, 19], [2, 3, 4, 15, 16, 22], [11, 12, 19, 14, 21], [12, 16, 15, 14, 18], [8, 9, 10, 21, 14], [10, 11, 18, 14, 20], [1, 2, 17, 16, 23], [0, 1, 22, 16, 13]]
theorem checkedRing2357_3301 : ReverseStar.ringCheck adjRow2357 orders2357_3301 = true := by decide +kernel
noncomputable def orders2358_3302 : Rules.Star.Rows := [[12, 13, 23, 22, 18, 17, 15], [11, 12, 14, 17, 16], [9, 10, 11, 15, 17, 19, 21, 20], [4, 5, 19, 16, 15, 14, 18], [2, 3, 4, 17, 14, 22], [5, 6, 21, 16, 17], [7, 8, 9, 16, 21], [6, 7, 20, 16, 19], [1, 2, 18, 14, 23], [0, 1, 22, 14, 13]]
theorem checkedRing2358_3302 : ReverseStar.ringCheck adjRow2358 orders2358_3302 = true := by decide +kernel
noncomputable def orders2361_3303 : Rules.Star.Rows := [[2, 3, 19, 18, 22], [8, 9, 10, 16, 21], [10, 11, 17, 21, 15], [11, 12, 13, 23, 18, 21, 16], [6, 21, 17, 23, 22, 14, 19, 20], [3, 4, 20, 18, 14], [4, 5, 6, 18, 19], [6, 7, 8, 15, 16, 17, 18], [1, 2, 14, 18, 23], [0, 1, 22, 18, 17, 13]]
theorem checkedRing2361_3303 : ReverseStar.ringCheck adjRow2361 orders2361_3303 = true := by decide +kernel
noncomputable def orders2362_3304 : Rules.Star.Rows := [[9, 10, 19, 18, 21], [5, 6, 7, 22, 18], [1, 2, 17, 20, 23], [2, 3, 4, 18, 19, 20, 16], [4, 5, 15, 22, 21, 14, 19, 17], [10, 11, 20, 17, 18, 14], [11, 12, 13, 23, 16, 17, 19], [8, 9, 14, 18, 22], [7, 8, 21, 18, 15], [0, 1, 16, 20, 13]]
theorem checkedRing2362_3304 : ReverseStar.ringCheck adjRow2362 orders2362_3304 = true := by decide +kernel
noncomputable def orders2363_3305 : Rules.Star.Rows := [[9, 10, 22, 17, 15, 18, 21, 23], [3, 4, 5, 18, 14, 17], [1, 2, 17, 20, 19], [2, 3, 15, 14, 22, 20, 16], [5, 6, 21, 14, 15], [0, 1, 16, 20, 13], [11, 12, 13, 19, 16, 17, 22], [6, 7, 23, 14, 18], [10, 11, 20, 17, 14], [7, 8, 9, 14, 21]]
theorem checkedRing2363_3305 : ReverseStar.ringCheck adjRow2363 orders2363_3305 = true := by decide +kernel
noncomputable def orders2366_3306 : Rules.Star.Rows := [[11, 12, 13, 20, 16, 15], [9, 10, 11, 14, 16, 17, 18], [1, 2, 23, 17, 15, 14, 20], [4, 21, 22, 19, 18, 15, 16, 23], [8, 9, 15, 17, 19], [7, 8, 18, 17, 22], [0, 1, 16, 14, 13], [4, 5, 6, 22, 17], [6, 7, 19, 17, 21], [2, 3, 4, 17, 16]]
theorem checkedRing2366_3306 : ReverseStar.ringCheck adjRow2366 orders2366_3306 = true := by decide +kernel
noncomputable def orders2306_3307 : Rules.Star.Rows := [[6, 7, 8, 14, 18, 17], [8, 9, 10, 19, 15, 21, 18, 13], [2, 21, 14, 19, 20], [4, 5, 17, 18, 21], [5, 6, 13, 18, 16], [13, 14, 21, 16, 17], [10, 11, 12, 22, 20, 15, 14], [1, 2, 15, 19, 22], [2, 3, 4, 16, 18, 14, 15], [0, 1, 20, 19, 12]]
theorem checkedRing2306_3307 : ReverseStar.ringCheck adjRow2306 orders2306_3307 = true := by decide +kernel
noncomputable def orders2307_3308 : Rules.Star.Rows := [[6, 7, 15, 21, 18], [8, 9, 10, 16, 19, 17, 21, 15], [7, 8, 14, 21, 13], [10, 11, 12, 22, 20, 19, 14], [2, 3, 4, 18, 21, 14, 19], [4, 5, 6, 13, 21, 17], [2, 17, 14, 16, 20], [1, 2, 19, 16, 22], [13, 15, 14, 17, 18], [0, 1, 20, 16, 12]]
theorem checkedRing2307_3308 : ReverseStar.ringCheck adjRow2307 orders2307_3308 = true := by decide +kernel
noncomputable def orders2308_3309 : Rules.Star.Rows := [[4, 5, 16, 20, 14], [3, 4, 13, 20, 19], [1, 2, 19, 21, 22], [5, 6, 17, 18, 20, 13], [6, 7, 8, 18, 16], [8, 9, 10, 21, 19, 20, 16, 17], [2, 3, 14, 20, 18, 21, 15], [13, 16, 18, 19, 14], [10, 11, 12, 22, 15, 19, 18], [0, 1, 15, 21, 12]]
theorem checkedRing2308_3309 : ReverseStar.ringCheck adjRow2308 orders2308_3309 = true := by decide +kernel
noncomputable def orders2311_3310 : Rules.Star.Rows := [[2, 3, 14, 19, 21], [3, 18, 15, 19, 13], [8, 9, 10, 20, 19, 14, 18, 16], [7, 8, 15, 18, 17], [5, 6, 7, 16, 18], [3, 4, 5, 17, 16, 15, 14], [13, 14, 15, 20, 21], [10, 11, 12, 22, 21, 19, 15], [1, 2, 13, 19, 20, 22], [0, 1, 21, 20, 12]]
theorem checkedRing2311_3310 : ReverseStar.ringCheck adjRow2311 orders2311_3310 = true := by decide +kernel
noncomputable def orders2312_3311 : Rules.Star.Rows := [[7, 8, 9, 16, 14], [6, 7, 13, 16, 15, 17, 20, 19], [10, 11, 12, 22, 17, 14, 16], [9, 10, 15, 14, 13], [14, 15, 22, 21, 20], [3, 4, 5, 19, 20], [5, 6, 14, 20, 18], [2, 3, 18, 19, 14, 17, 21], [1, 2, 20, 17, 22], [0, 1, 21, 17, 15, 12]]
theorem checkedRing2312_3311 : ReverseStar.ringCheck adjRow2312 orders2312_3311 = true := by decide +kernel
noncomputable def orders2313_3312 : Rules.Star.Rows := [[9, 10, 18, 17, 16, 15, 14, 19], [4, 5, 6, 21, 19, 13, 15], [3, 4, 14, 13, 16], [1, 2, 3, 15, 13, 17, 20], [13, 18, 22, 20, 16], [10, 11, 22, 17, 13], [8, 9, 13, 14, 21], [0, 1, 16, 17, 22, 12], [6, 7, 8, 19, 14], [11, 12, 20, 17, 18]]
theorem checkedRing2313_3312 : ReverseStar.ringCheck adjRow2313 orders2313_3312 = true := by decide +kernel
noncomputable def orders2314_3313 : Rules.Star.Rows := [[3, 4, 5, 14, 17, 19, 22], [5, 6, 15, 17, 13], [6, 7, 8, 20, 16, 17, 14], [10, 11, 17, 15, 20], [11, 12, 18, 19, 13, 14, 15, 16], [0, 1, 21, 19, 17, 12], [13, 17, 18, 21, 22], [8, 9, 10, 16, 15], [1, 2, 22, 19, 18], [2, 3, 13, 19, 21]]
theorem checkedRing2314_3313 : ReverseStar.ringCheck adjRow2314 orders2314_3313 = true := by decide +kernel
noncomputable def orders2316_3314 : Rules.Star.Rows := [[6, 7, 18, 16, 14, 15, 17], [11, 12, 22, 21, 15, 13, 16, 19], [2, 3, 4, 17, 13, 14, 21], [13, 18, 20, 19, 14], [4, 5, 6, 13, 15], [7, 8, 20, 16, 13], [9, 10, 11, 14, 16, 20], [8, 9, 19, 16, 18], [1, 2, 15, 14, 22], [0, 1, 21, 14, 12]]
theorem checkedRing2316_3314 : ReverseStar.ringCheck adjRow2316 orders2316_3314 = true := by decide +kernel
noncomputable def orders2317_3315 : Rules.Star.Rows := [[7, 8, 9, 20, 19, 16, 14], [6, 7, 13, 16, 15], [4, 5, 6, 14, 16], [3, 4, 15, 14, 13, 19, 18, 17], [1, 2, 3, 16, 18, 22], [11, 12, 22, 17, 16, 19, 21], [13, 20, 21, 18, 16], [9, 10, 21, 19, 13], [10, 11, 18, 19, 20], [0, 1, 17, 18, 12]]
theorem checkedRing2317_3315 : ReverseStar.ringCheck adjRow2317 orders2317_3315 = true := by decide +kernel
noncomputable def orders2319_3316 : Rules.Star.Rows := [[10, 20, 16, 19, 22], [4, 16, 17, 6, 5], [3, 18, 19, 14, 20, 17, 15, 4], [6, 15, 16, 20, 23], [1, 21, 19, 16, 3, 2], [12, 22, 14, 16, 18, 21, 13], [8, 23, 17, 16, 14, 10, 9], [0, 13, 19, 18, 1], [10, 14, 19, 12, 11], [6, 17, 20, 8, 7]]
theorem checkedRing2319_3316 : ReverseStar.ringCheck adjRow2319 orders2319_3316 = true := by decide +kernel
noncomputable def orders2320_3317 : Rules.Star.Rows := [[10, 11, 18, 20, 23], [11, 12, 13, 16, 18], [13, 21, 17, 18, 15], [1, 2, 3, 22, 18, 16, 21], [11, 15, 16, 17, 22, 19, 20, 14], [5, 6, 20, 18, 22], [6, 7, 8, 23, 14, 18, 19], [0, 1, 17, 16, 13], [3, 4, 5, 19, 18, 17], [8, 9, 10, 14, 20]]
theorem checkedRing2320_3317 : ReverseStar.ringCheck adjRow2320 orders2320_3317 = true := by decide +kernel
noncomputable def orders2321_3318 : Rules.Star.Rows := [[5, 6, 7, 19, 18], [11, 12, 13, 20, 21, 18, 17], [7, 8, 9, 17, 19], [9, 10, 11, 15, 18, 19, 16], [4, 5, 14, 19, 17, 15, 21, 22], [7, 16, 17, 18, 14], [0, 1, 21, 15, 13], [1, 23, 22, 18, 15, 20], [3, 4, 18, 21, 23], [1, 2, 3, 22, 21]]
theorem checkedRing2321_3318 : ReverseStar.ringCheck adjRow2321 orders2321_3318 = true := by decide +kernel
noncomputable def orders2322_3319 : Rules.Star.Rows := [[13, 15, 19, 16, 20, 22, 23], [11, 21, 18, 19, 14, 13, 12], [4, 20, 14, 19, 5], [7, 19, 18, 9, 8], [9, 17, 19, 15, 21], [5, 16, 14, 15, 18, 17, 7, 6], [2, 22, 14, 16, 4, 3], [9, 18, 15, 11, 10], [1, 23, 14, 20, 2], [0, 13, 14, 22, 1]]
theorem checkedRing2322_3319 : ReverseStar.ringCheck adjRow2322 orders2322_3319 = true := by decide +kernel
noncomputable def orders2323_3320 : Rules.Star.Rows := [[11, 12, 20, 19, 16, 15, 18, 17], [7, 18, 14, 16, 22], [3, 4, 5, 22, 15, 14, 19], [9, 10, 11, 14, 18, 23], [7, 23, 17, 14, 15], [1, 2, 3, 16, 14, 20, 21], [12, 13, 21, 19, 14], [0, 1, 19, 20, 13], [5, 6, 7, 15, 16], [7, 8, 9, 17, 18]]
theorem checkedRing2323_3320 : ReverseStar.ringCheck adjRow2323 orders2323_3320 = true := by decide +kernel
noncomputable def orders2324_3321 : Rules.Star.Rows := [[10, 11, 12, 16, 19, 17, 22, 23], [2, 3, 4, 19, 16, 21], [12, 13, 20, 21, 15, 19, 14], [7, 22, 14, 19, 18], [5, 6, 7, 17, 19], [4, 5, 18, 17, 14, 16, 15], [0, 1, 21, 16, 13], [1, 2, 15, 16, 20], [7, 8, 23, 14, 17], [8, 9, 10, 14, 22]]
theorem checkedRing2324_3321 : ReverseStar.ringCheck adjRow2324 orders2324_3321 = true := by decide +kernel
noncomputable def orders2325_3322 : Rules.Star.Rows := [[9, 10, 16, 20, 21, 19, 18, 17], [12, 13, 23, 20, 16], [10, 11, 12, 15, 20, 14], [7, 8, 9, 14, 18], [6, 7, 17, 14, 19], [6, 18, 14, 21, 22], [1, 2, 21, 14, 16, 15, 23], [2, 3, 4, 22, 19, 14, 20], [4, 5, 6, 19, 21], [0, 1, 20, 15, 13]]
theorem checkedRing2325_3322 : ReverseStar.ringCheck adjRow2325 orders2325_3322 = true := by decide +kernel
noncomputable def orders2327_3323 : Rules.Star.Rows := [[8, 9, 10, 21, 22, 16, 18], [5, 6, 7, 18, 16], [5, 15, 18, 14, 22, 19, 20, 17], [3, 4, 5, 16, 20], [7, 8, 14, 16, 15], [12, 13, 23, 20, 16, 22], [1, 2, 3, 17, 16, 19, 23], [10, 11, 12, 22, 14], [12, 19, 16, 14, 21], [0, 1, 20, 19, 13]]
theorem checkedRing2327_3323 : ReverseStar.ringCheck adjRow2327 orders2327_3323 = true := by decide +kernel
noncomputable def orders2331_3324 : Rules.Star.Rows := [[1, 16, 19, 22, 23], [10, 11, 22, 19, 18], [1, 2, 3, 17, 19, 14], [3, 4, 5, 19, 16], [8, 9, 10, 15, 19, 20, 21], [5, 20, 18, 15, 22, 14, 16, 17], [5, 6, 21, 18, 19], [6, 7, 8, 18, 20], [11, 12, 13, 23, 14, 19, 15], [0, 1, 14, 22, 13]]
theorem checkedRing2331_3324 : ReverseStar.ringCheck adjRow2331 orders2331_3324 = true := by decide +kernel
noncomputable def orders2332_3325 : Rules.Star.Rows := [[3, 4, 19, 18, 22], [1, 22, 18, 16, 23], [11, 12, 13, 23, 15, 18, 17], [9, 10, 11, 16, 18, 20, 21], [6, 20, 17, 16, 15, 22, 14, 19], [4, 5, 6, 18, 14], [6, 7, 21, 17, 18], [7, 8, 9, 17, 20], [1, 2, 3, 14, 18, 15], [0, 1, 15, 16, 13]]
theorem checkedRing2332_3325 : ReverseStar.ringCheck adjRow2332 orders2332_3325 = true := by decide +kernel
noncomputable def orders2333_3326 : Rules.Star.Rows := [[10, 11, 17, 16, 20, 19, 18, 21], [3, 4, 5, 19, 20], [1, 20, 14, 17, 23], [11, 12, 13, 23, 16, 14], [5, 6, 7, 22, 21, 14, 19], [5, 18, 14, 20, 15], [1, 2, 3, 15, 19, 14, 16], [9, 10, 14, 18, 22], [7, 8, 9, 21, 18], [0, 1, 16, 17, 13]]
theorem checkedRing2333_3326 : ReverseStar.ringCheck adjRow2333 orders2333_3326 = true := by decide +kernel
noncomputable def orders2335_3327 : Rules.Star.Rows := [[4, 17, 22, 21, 19], [11, 16, 22, 17, 18], [9, 22, 15, 11, 10], [2, 20, 18, 15, 22, 14, 4, 3], [11, 15, 17, 20, 23, 13, 12], [4, 14, 21, 6, 5], [1, 23, 18, 17, 2], [6, 19, 14, 22, 8, 7], [8, 21, 14, 17, 15, 16, 9], [0, 13, 18, 20, 1]]
theorem checkedRing2335_3327 : ReverseStar.ringCheck adjRow2335 orders2335_3327 = true := by decide +kernel
noncomputable def orders2336_3328 : Rules.Star.Rows := [[11, 12, 13, 15, 21, 20, 16], [0, 1, 21, 14, 13], [10, 11, 14, 20, 17, 18], [7, 8, 18, 16, 20], [8, 9, 10, 16, 17], [1, 2, 3, 23, 22, 20, 21], [6, 7, 17, 16, 14, 21, 19, 22], [1, 19, 20, 14, 15], [5, 6, 20, 19, 23], [3, 4, 5, 22, 19]]
theorem checkedRing2336_3328 : ReverseStar.ringCheck adjRow2336 orders2336_3328 = true := by decide +kernel
noncomputable def orders2337_3329 : Rules.Star.Rows := [[6, 16, 17, 20, 18], [10, 11, 17, 16, 19], [6, 7, 8, 19, 15, 17, 14], [11, 12, 21, 22, 20, 14, 16, 15], [4, 5, 6, 14, 20], [8, 9, 10, 15, 16], [3, 4, 18, 14, 17, 22], [12, 13, 23, 22, 17], [1, 2, 3, 20, 17, 21, 23], [0, 1, 22, 21, 13]]
theorem checkedRing2337_3329 : ReverseStar.ringCheck adjRow2337 orders2337_3329 = true := by decide +kernel
noncomputable def orders2338_3330 : Rules.Star.Rows := [[5, 17, 15, 21, 19], [10, 20, 22, 23, 21, 14, 17, 16], [9, 10, 15, 17, 18], [5, 6, 7, 18, 16, 15, 14], [7, 8, 9, 16, 17], [3, 4, 5, 14, 21], [10, 11, 12, 22, 15], [1, 2, 3, 19, 14, 15, 23], [12, 13, 23, 15, 20], [0, 1, 21, 15, 22, 13]]
theorem checkedRing2338_3330 : ReverseStar.ringCheck adjRow2338 orders2338_3330 = true := by decide +kernel
noncomputable def orders2340_3331 : Rules.Star.Rows := [[8, 9, 10, 19, 20, 15, 18], [3, 4, 5, 17, 18, 14, 20, 16], [1, 2, 3, 15, 20, 22, 21], [5, 6, 23, 18, 15], [8, 14, 15, 17, 23], [10, 11, 12, 20, 14], [12, 22, 16, 15, 14, 19], [0, 1, 16, 22, 13], [12, 13, 21, 16, 20], [6, 7, 8, 18, 17]]
theorem checkedRing2340_3331 : ReverseStar.ringCheck adjRow2340 orders2340_3331 = true := by decide +kernel
noncomputable def orders2342_3332 : Rules.Star.Rows := [[11, 12, 13, 23, 17, 20], [2, 3, 4, 16, 22], [4, 5, 18, 22, 15], [1, 22, 20, 14, 23], [5, 6, 7, 21, 19, 22, 16], [9, 20, 22, 18, 21], [9, 10, 11, 14, 17, 22, 19], [7, 8, 9, 19, 18], [1, 2, 15, 16, 18, 19, 20, 17], [0, 1, 17, 14, 13]]
theorem checkedRing2342_3332 : ReverseStar.ringCheck adjRow2342 orders2342_3332 = true := by decide +kernel
noncomputable def orders2344_3333 : Rules.Star.Rows := [[5, 6, 7, 17, 21, 15, 22], [1, 2, 23, 22, 14, 21, 19], [10, 11, 12, 18, 21], [7, 8, 9, 21, 14], [12, 13, 20, 19, 21, 16], [1, 15, 21, 18, 20], [0, 1, 19, 18, 13], [9, 10, 16, 18, 19, 15, 14, 17], [4, 5, 14, 15, 23], [2, 3, 4, 22, 15]]
theorem checkedRing2344_3333 : ReverseStar.ringCheck adjRow2344 orders2344_3333 = true := by decide +kernel
noncomputable def orders2345_3334 : Rules.Star.Rows := [[12, 13, 23, 22, 20, 17, 15, 16], [6, 7, 18, 19, 16, 14, 17], [11, 12, 14, 15, 19], [6, 15, 14, 20, 21], [7, 8, 9, 19, 15], [9, 10, 11, 16, 15, 18], [2, 3, 4, 21, 17, 14, 22], [4, 5, 6, 17, 20], [1, 2, 20, 14, 23], [0, 1, 22, 14, 13]]
theorem checkedRing2345_3334 : ReverseStar.ringCheck adjRow2345 orders2345_3334 = true := by decide +kernel
noncomputable def orders2346_3335 : Rules.Star.Rows := [[6, 17, 16, 15, 19, 18, 21], [11, 19, 14, 16, 20], [8, 9, 20, 15, 14, 17], [6, 7, 8, 16, 14], [2, 3, 4, 21, 14, 19, 22], [11, 12, 13, 23, 22, 18, 14, 15], [9, 10, 11, 15, 16], [4, 5, 6, 14, 18], [1, 2, 18, 19, 23], [0, 1, 22, 19, 13]]
theorem checkedRing2346_3335 : ReverseStar.ringCheck adjRow2346 orders2346_3335 = true := by decide +kernel
noncomputable def orders2347_3336 : Rules.Star.Rows := [[7, 8, 23, 21, 19, 20, 16], [1, 2, 3, 18, 22], [5, 6, 7, 14, 20], [11, 12, 13, 22, 18, 20, 19], [3, 20, 17, 22, 15], [11, 17, 20, 14, 21], [3, 4, 5, 16, 14, 19, 17, 18], [10, 11, 19, 14, 23], [0, 1, 15, 18, 17, 13], [8, 9, 10, 21, 14]]
theorem checkedRing2347_3336 : ReverseStar.ringCheck adjRow2347 orders2347_3336 = true := by decide +kernel
noncomputable def orders2348_3337 : Rules.Star.Rows := [[11, 16, 19, 18, 20], [3, 4, 17, 16, 22], [11, 12, 21, 22, 15, 17, 19, 14], [4, 5, 19, 16, 15], [7, 8, 9, 20, 14, 19], [5, 6, 7, 18, 14, 16, 17], [9, 10, 11, 14, 18], [12, 13, 23, 22, 16], [1, 2, 3, 15, 16, 21, 23], [0, 1, 22, 21, 13]]
theorem checkedRing2348_3337 : ReverseStar.ringCheck adjRow2348 orders2348_3337 = true := by decide +kernel
noncomputable def orders2349_3338 : Rules.Star.Rows := [[10, 11, 15, 20, 21, 22, 18], [11, 12, 13, 23, 16, 20, 14], [1, 19, 17, 20, 15, 23], [3, 4, 20, 16, 19], [8, 9, 10, 14, 22], [1, 2, 3, 17, 16], [4, 5, 6, 21, 14, 15, 16, 17], [6, 7, 22, 14, 20], [7, 8, 18, 14, 21], [0, 1, 16, 15, 13]]
theorem checkedRing2349_3338 : ReverseStar.ringCheck adjRow2349 orders2349_3338 = true := by decide +kernel
noncomputable def orders2350_3339 : Rules.Star.Rows := [[11, 12, 13, 21, 22, 20, 16], [8, 9, 10, 16, 17], [10, 11, 14, 20, 18, 19, 17, 15], [7, 8, 15, 16, 19], [2, 3, 23, 19, 16, 20], [5, 6, 7, 17, 16, 18, 23], [2, 18, 16, 14, 22], [0, 1, 22, 14, 13], [1, 2, 20, 14, 21], [3, 4, 5, 19, 18]]
theorem checkedRing2350_3339 : ReverseStar.ringCheck adjRow2350 orders2350_3339 = true := by decide +kernel
noncomputable def orders2351_3340 : Rules.Star.Rows := [[11, 15, 16, 18, 19], [10, 20, 16, 14, 11], [7, 17, 18, 14, 15, 20, 8], [5, 18, 16, 7, 6], [3, 22, 19, 14, 16, 17, 5, 4], [11, 14, 18, 22, 21, 12], [8, 16, 15, 10, 9], [12, 19, 22, 23, 13], [1, 23, 21, 19, 18, 3, 2], [0, 13, 21, 22, 1]]
theorem checkedRing2351_3340 : ReverseStar.ringCheck adjRow2351 orders2351_3340 = true := by decide +kernel
noncomputable def orders2352_3341 : Rules.Star.Rows := [[10, 11, 17, 15, 16, 18, 19, 20], [2, 16, 14, 17, 22], [2, 3, 4, 18, 14, 15], [11, 12, 13, 23, 22, 15, 14], [4, 5, 19, 14, 16], [5, 6, 7, 21, 20, 14, 18], [9, 10, 14, 19, 21], [7, 8, 9, 20, 19], [1, 2, 15, 17, 23], [0, 1, 22, 17, 13]]
theorem checkedRing2352_3341 : ReverseStar.ringCheck adjRow2352 orders2352_3341 = true := by decide +kernel
noncomputable def orders2356_3342 : Rules.Star.Rows := [[11, 12, 13, 17, 15], [9, 10, 11, 14, 17, 18, 19, 16], [8, 9, 15, 19, 23], [13, 22, 20, 21, 18, 15, 14], [4, 19, 15, 17, 21], [4, 5, 6, 23, 16, 15, 18], [1, 2, 21, 17, 22], [2, 3, 4, 18, 17, 20], [0, 1, 20, 17, 13], [6, 7, 8, 16, 19]]
theorem checkedRing2356_3342 : ReverseStar.ringCheck adjRow2356 orders2356_3342 = true := by decide +kernel
noncomputable def orders2359_3343 : Rules.Star.Rows := [[6, 7, 8, 15, 19], [8, 9, 10, 16, 17, 19, 14], [10, 11, 18, 17, 15], [4, 5, 19, 15, 16, 18, 21, 20], [11, 12, 21, 17, 16], [5, 6, 14, 15, 17], [2, 3, 4, 17, 21, 22], [12, 13, 23, 22, 20, 17, 18], [1, 2, 20, 21, 23], [0, 1, 22, 21, 13]]
theorem checkedRing2359_3343 : ReverseStar.ringCheck adjRow2359 orders2359_3343 = true := by decide +kernel
noncomputable def orders2360_3344 : Rules.Star.Rows := [[3, 19, 16, 18, 15, 21, 22], [12, 13, 21, 14, 18, 20, 17, 23], [5, 6, 18, 14, 19], [9, 10, 23, 15, 20], [6, 7, 8, 20, 15, 14, 16], [3, 4, 5, 16, 14], [8, 9, 17, 15, 18], [0, 1, 22, 14, 15, 13], [1, 2, 3, 14, 21], [10, 11, 12, 15, 17]]
theorem checkedRing2360_3344 : ReverseStar.ringCheck adjRow2360 orders2360_3344 = true := by decide +kernel
noncomputable def orders2364_3345 : Rules.Star.Rows := [[9, 10, 19, 18, 16, 17, 22, 15], [8, 9, 14, 22, 21], [2, 3, 17, 14, 18], [3, 4, 22, 14, 16], [1, 2, 16, 14, 19, 20, 23], [10, 11, 20, 18, 14], [11, 12, 13, 23, 18, 19], [6, 7, 8, 15, 22], [4, 5, 6, 21, 15, 14, 17], [0, 1, 18, 20, 13]]
theorem checkedRing2364_3345 : ReverseStar.ringCheck adjRow2364 orders2364_3345 = true := by decide +kernel
noncomputable def orders2365_3346 : Rules.Star.Rows := [[7, 8, 22, 15, 18], [2, 16, 18, 14, 22, 21, 19, 20], [2, 3, 17, 18, 15], [3, 4, 5, 18, 16], [5, 6, 7, 14, 15, 16, 17], [11, 12, 13, 23, 20, 15, 21], [1, 2, 15, 19, 23], [9, 10, 11, 19, 15, 22], [8, 9, 21, 15, 14], [0, 1, 20, 19, 13]]
theorem checkedRing2365_3346 : ReverseStar.ringCheck adjRow2365 orders2365_3346 = true := by decide +kernel
noncomputable def orders2367_3347 : Rules.Star.Rows := [[1, 2, 3, 20, 15, 17, 23], [9, 10, 16, 17, 14, 20, 19], [10, 11, 12, 17, 15], [12, 13, 23, 14, 15, 16], [7, 8, 19, 20, 22], [8, 9, 15, 20, 18], [3, 4, 21, 22, 18, 19, 15, 14], [4, 5, 6, 22, 20], [6, 7, 18, 20, 21], [0, 1, 14, 17, 13]]
theorem checkedRing2367_3347 : ReverseStar.ringCheck adjRow2367 orders2367_3347 = true := by decide +kernel
end DFlat.Cartwheel.Cover
