import ReverseStar
import AdjProbeRows85
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders5466_6299 : Rules.Star.Rows := [[5, 14, 13, 9, 17, 16, 19], [8, 9, 12, 14, 15], [5, 6, 15, 13, 12], [6, 7, 8, 13, 14], [0, 1, 21, 20, 19, 12, 17, 18], [9, 10, 18, 16, 12], [0, 16, 17, 10, 11], [4, 5, 12, 16, 20], [3, 4, 19, 16, 21], [1, 2, 3, 20, 16]]
theorem checkedRing5466_6299 : ReverseStar.ringCheck adjRow5466 orders5466_6299 = true := by decide +kernel
noncomputable def orders5470_6300 : Rules.Star.Rows := [[0, 1, 2, 13, 14, 15, 16, 17], [2, 3, 4, 14, 12], [4, 5, 15, 12, 13], [5, 6, 18, 16, 12, 14], [8, 9, 19, 17, 12, 15, 18], [0, 12, 16, 19, 11], [6, 7, 8, 16, 15], [9, 10, 11, 17, 16]]
theorem checkedRing5470_6300 : ReverseStar.ringCheck adjRow5470 orders5470_6300 = true := by decide +kernel
noncomputable def orders5471_6301 : Rules.Star.Rows := [[2, 3, 4, 14, 16, 17, 15, 13], [0, 1, 2, 12, 15], [4, 5, 6, 16, 12], [0, 13, 12, 17, 18], [6, 7, 19, 17, 12, 14], [9, 10, 18, 15, 12, 16, 19], [0, 15, 17, 10, 11], [7, 8, 9, 17, 16]]
theorem checkedRing5471_6301 : ReverseStar.ringCheck adjRow5471 orders5471_6301 = true := by decide +kernel
noncomputable def orders5476_6302 : Rules.Star.Rows := [[0, 1, 20, 19, 15, 13, 14, 16], [6, 7, 18, 17, 14, 12, 15], [10, 16, 12, 13, 17], [5, 6, 13, 12, 19], [0, 12, 14, 10, 11], [9, 10, 14, 13, 18], [7, 8, 9, 17, 13], [3, 4, 5, 15, 12, 20], [1, 2, 3, 19, 12]]
theorem checkedRing5476_6302 : ReverseStar.ringCheck adjRow5476 orders5476_6302 = true := by decide +kernel
noncomputable def orders5477_6303 : Rules.Star.Rows := [[3, 4, 5, 14, 13, 17, 16, 15], [7, 8, 17, 12, 14], [5, 6, 7, 13, 12], [1, 2, 3, 12, 16], [1, 15, 12, 17, 18, 19], [8, 9, 20, 18, 16, 12, 13], [11, 19, 16, 17, 20], [0, 1, 16, 18, 11], [9, 10, 11, 18, 17]]
theorem checkedRing5477_6303 : ReverseStar.ringCheck adjRow5477 orders5477_6303 = true := by decide +kernel
noncomputable def orders5483_6304 : Rules.Star.Rows := [[10, 11, 16, 13, 14, 18, 19], [2, 3, 4, 15, 14, 12, 16, 17], [6, 18, 12, 13, 15], [4, 5, 6, 14, 13], [0, 17, 13, 12, 11], [0, 1, 2, 13, 16], [6, 20, 19, 12, 14], [8, 9, 10, 12, 18, 20], [6, 7, 8, 19, 18]]
theorem checkedRing5483_6304 : ReverseStar.ringCheck adjRow5483 orders5483_6304 = true := by decide +kernel
noncomputable def orders5494_6305 : Rules.Star.Rows := [[5, 6, 7, 16, 14, 13, 15, 17], [2, 15, 12, 14, 18, 20, 19], [9, 10, 18, 13, 12, 16], [2, 3, 17, 12, 13], [7, 8, 9, 14, 12], [3, 4, 5, 12, 15], [10, 21, 20, 13, 14], [0, 1, 2, 13, 20], [0, 19, 13, 18, 21], [0, 20, 18, 10, 11]]
theorem checkedRing5494_6305 : ReverseStar.ringCheck adjRow5494 orders5494_6305 = true := by decide +kernel
noncomputable def orders5440_6306 : Rules.Star.Rows := [[3, 21, 17, 18, 11, 23, 24, 25], [16, 21, 22, 20, 19, 18], [9, 10, 11, 16, 17, 19], [7, 8, 9, 18, 17, 20], [5, 6, 7, 19, 17, 22], [3, 4, 22, 17, 16], [4, 5, 20, 17, 21], [11, 12, 13, 24, 16], [13, 14, 26, 25, 16, 23], [2, 3, 16, 24, 26, 27], [0, 27, 25, 24, 14, 15], [0, 1, 2, 25, 26]]
theorem checkedRing5440_6306 : ReverseStar.ringCheck adjRow5440 orders5440_6306 = true := by decide +kernel
noncomputable def orders5441_6307 : Rules.Star.Rows := [[1, 18, 17, 12, 23, 22, 21, 20], [12, 16, 18, 19, 14, 13], [0, 19, 17, 16, 1], [0, 15, 14, 17, 18], [1, 16, 21, 24, 3, 2], [5, 24, 20, 16, 22, 26], [16, 23, 27, 25, 26, 21], [10, 27, 22, 16, 12, 11], [3, 20, 21, 5, 4], [7, 26, 22, 27, 9, 8], [5, 21, 22, 25, 7, 6], [9, 25, 22, 23, 10]]
theorem checkedRing5441_6307 : ReverseStar.ringCheck adjRow5441 orders5441_6307 = true := by decide +kernel
noncomputable def orders5442_6308 : Rules.Star.Rows := [[1, 18, 17, 12, 23, 22, 21, 20], [12, 16, 18, 19, 14, 13], [0, 19, 17, 16, 1], [0, 15, 14, 17, 18], [1, 16, 21, 24, 3, 2], [5, 24, 20, 16, 22, 26], [16, 23, 27, 25, 26, 21], [10, 27, 22, 16, 12, 11], [3, 20, 21, 5, 4], [6, 26, 22, 27, 8, 7], [5, 21, 22, 25, 6], [8, 25, 22, 23, 10, 9]]
theorem checkedRing5442_6308 : ReverseStar.ringCheck adjRow5442 orders5442_6308 = true := by decide +kernel
noncomputable def orders5443_6309 : Rules.Star.Rows := [[0, 18, 17, 5, 20, 21, 22, 23], [3, 4, 5, 16, 18, 19], [0, 1, 19, 17, 16], [1, 2, 3, 17, 18], [5, 6, 7, 24, 21, 16], [9, 26, 22, 16, 20, 24], [16, 21, 26, 25, 27, 23], [0, 16, 22, 27, 14, 15], [7, 8, 9, 21, 20], [10, 11, 12, 27, 22, 26], [9, 10, 25, 22, 21], [12, 13, 14, 23, 22, 25]]
theorem checkedRing5443_6309 : ReverseStar.ringCheck adjRow5443 orders5443_6309 = true := by decide +kernel
noncomputable def orders5444_6310 : Rules.Star.Rows := [[0, 18, 17, 5, 20, 21, 22, 23], [3, 4, 5, 16, 18, 19], [0, 1, 19, 17, 16], [1, 2, 3, 17, 18], [5, 6, 7, 24, 21, 16], [9, 26, 22, 16, 20, 24], [16, 21, 26, 25, 27, 23], [0, 16, 22, 27, 14, 15], [7, 8, 9, 21, 20], [11, 12, 13, 27, 22, 26], [9, 10, 11, 25, 22, 21], [13, 14, 23, 22, 25]]
theorem checkedRing5444_6310 : ReverseStar.ringCheck adjRow5444 orders5444_6310 = true := by decide +kernel
noncomputable def orders5445_6311 : Rules.Star.Rows := [[4, 19, 18, 13, 17, 16, 21, 20], [15, 17, 22, 25, 21], [11, 22, 16, 15, 13, 12], [13, 15, 19, 23, 26, 14], [2, 23, 18, 15, 4, 3], [4, 15, 21, 24, 6, 5], [15, 16, 25, 27, 24, 20], [10, 25, 16, 17, 11], [1, 26, 18, 19, 2], [6, 20, 21, 27, 8, 7], [10, 27, 21, 16, 22], [0, 14, 18, 23, 1], [8, 24, 21, 25, 10, 9]]
theorem checkedRing5445_6311 : ReverseStar.ringCheck adjRow5445 orders5445_6311 = true := by decide +kernel
noncomputable def orders5446_6312 : Rules.Star.Rows := [[5, 18, 17, 16, 21, 12, 20, 19], [15, 17, 22, 26, 21], [15, 18, 23, 22, 16], [3, 23, 17, 15, 5, 4], [5, 15, 20, 25, 27, 24], [10, 25, 19, 15, 12, 11], [12, 15, 16, 26, 14, 13], [1, 26, 16, 17, 23], [1, 22, 17, 18, 3, 2], [5, 19, 27, 7, 6], [9, 27, 19, 20, 10], [0, 14, 21, 16, 22, 1], [7, 24, 19, 25, 9, 8]]
theorem checkedRing5446_6312 : ReverseStar.ringCheck adjRow5446 orders5446_6312 = true := by decide +kernel
noncomputable def orders5447_6313 : Rules.Star.Rows := [[3, 17, 19, 20, 18, 12, 25, 24], [3, 4, 5, 19, 16], [11, 12, 16, 20, 21], [5, 6, 23, 20, 16, 17], [16, 19, 23, 22, 21, 18], [10, 11, 18, 20, 22], [8, 9, 10, 21, 20, 23], [6, 7, 8, 22, 20, 19], [3, 16, 25, 28, 27, 26], [12, 13, 14, 28, 24, 16], [1, 2, 3, 24, 27], [0, 1, 26, 24, 28], [0, 27, 24, 25, 14, 15]]
theorem checkedRing5447_6313 : ReverseStar.ringCheck adjRow5447 orders5447_6313 = true := by decide +kernel
noncomputable def orders5448_6314 : Rules.Star.Rows := [[2, 17, 19, 20, 18, 11, 25, 24], [2, 3, 4, 19, 16], [10, 11, 16, 20, 22], [4, 5, 21, 20, 16, 17], [16, 19, 21, 23, 22, 18], [5, 6, 7, 23, 20, 19], [8, 9, 10, 18, 20, 23], [7, 8, 22, 20, 21], [2, 16, 25, 26, 27, 28], [11, 12, 13, 26, 24, 16], [13, 14, 15, 27, 24, 25], [0, 28, 24, 26, 15], [0, 1, 2, 24, 27]]
theorem checkedRing5448_6314 : ReverseStar.ringCheck adjRow5448 orders5448_6314 = true := by decide +kernel
noncomputable def orders5449_6315 : Rules.Star.Rows := [[0, 18, 17, 7, 21, 19, 20, 22], [7, 16, 18, 23, 27, 28], [0, 1, 2, 23, 17, 16], [9, 10, 25, 20, 16, 21], [16, 19, 25, 26, 24, 22], [7, 8, 9, 19, 16], [0, 16, 20, 24, 15], [2, 3, 27, 17, 18], [14, 15, 22, 20, 26], [10, 11, 12, 26, 20, 19], [12, 13, 14, 24, 20, 25], [3, 4, 5, 28, 17, 23], [5, 6, 7, 17, 27]]
theorem checkedRing5449_6315 : ReverseStar.ringCheck adjRow5449 orders5449_6315 = true := by decide +kernel
noncomputable def orders5450_6316 : Rules.Star.Rows := [[0, 18, 20, 19, 17, 7, 24, 25], [7, 16, 19, 9, 8], [0, 15, 22, 20, 16], [9, 17, 16, 20, 21, 10], [16, 18, 22, 23, 21, 19], [10, 19, 20, 23, 12, 11], [13, 23, 20, 18, 15, 14], [12, 21, 20, 22, 13], [7, 28, 27, 26, 25, 16], [0, 16, 24, 26, 2, 1], [2, 25, 24, 27, 3], [3, 26, 24, 28, 5, 4], [5, 27, 24, 7, 6]]
theorem checkedRing5450_6316 : ReverseStar.ringCheck adjRow5450 orders5450_6316 = true := by decide +kernel
noncomputable def orders5451_6317 : Rules.Star.Rows := [[3, 17, 18, 12, 22, 20, 19, 21], [1, 23, 18, 16, 3, 2], [12, 16, 17, 23, 28, 24], [5, 21, 16, 20, 26, 6], [16, 22, 25, 27, 26, 19], [3, 16, 19, 5, 4], [11, 25, 20, 16, 12], [0, 28, 18, 17, 1], [12, 18, 28, 14, 13], [10, 27, 20, 22, 11], [6, 19, 20, 27, 8, 7], [8, 26, 20, 25, 10, 9], [0, 15, 14, 24, 18, 23]]
theorem checkedRing5451_6317 : ReverseStar.ringCheck adjRow5451 orders5451_6317 = true := by decide +kernel
noncomputable def orders5452_6318 : Rules.Star.Rows := [[4, 17, 19, 20, 18, 13, 25, 24], [4, 5, 6, 19, 16], [12, 13, 16, 20, 22], [6, 7, 21, 20, 16, 17], [16, 19, 21, 23, 22, 18], [7, 8, 9, 23, 20, 19], [10, 11, 12, 18, 20, 23], [9, 10, 22, 20, 21], [2, 3, 4, 16, 25, 26], [13, 28, 27, 26, 24, 16], [0, 1, 2, 24, 25, 27], [0, 26, 25, 28, 15], [13, 14, 15, 27, 25]]
theorem checkedRing5452_6318 : ReverseStar.ringCheck adjRow5452 orders5452_6318 = true := by decide +kernel
noncomputable def orders5453_6319 : Rules.Star.Rows := [[0, 18, 20, 19, 17, 7, 24, 25], [7, 16, 19, 9, 8], [0, 15, 22, 20, 16], [9, 17, 16, 20, 21, 10], [16, 18, 22, 23, 21, 19], [10, 19, 20, 23, 12, 11], [13, 23, 20, 18, 15, 14], [12, 21, 20, 22, 13], [5, 27, 25, 16, 7, 6], [0, 16, 24, 27, 28, 26], [0, 25, 28, 2, 1], [4, 28, 25, 24, 5], [2, 26, 25, 27, 4, 3]]
theorem checkedRing5453_6319 : ReverseStar.ringCheck adjRow5453 orders5453_6319 = true := by decide +kernel
noncomputable def orders5455_6320 : Rules.Star.Rows := [[5, 6, 7, 18, 19, 15, 16, 17], [14, 19, 23, 20, 16], [14, 15, 20, 24, 21, 17], [3, 4, 5, 14, 16, 21], [7, 8, 9, 22, 19, 14], [14, 18, 22, 25, 23, 15], [13, 24, 16, 15, 23], [1, 2, 3, 17, 16, 24], [9, 10, 11, 25, 19, 18], [13, 20, 15, 19, 25], [0, 1, 21, 16, 20, 13], [11, 12, 13, 23, 19, 22]]
theorem checkedRing5455_6320 : ReverseStar.ringCheck adjRow5455 orders5455_6320 = true := by decide +kernel
noncomputable def orders5458_6321 : Rules.Star.Rows := [[1, 20, 19, 22, 9, 18, 17, 24], [16, 18, 27, 28, 25, 24], [9, 10, 11, 27, 17, 16], [16, 20, 21, 26, 23, 22], [1, 2, 3, 21, 19, 16], [3, 4, 5, 26, 19, 20], [8, 9, 16, 19, 23], [7, 8, 22, 19, 26], [0, 1, 16, 17, 25], [0, 24, 17, 28, 15], [5, 6, 7, 23, 19, 21], [11, 12, 13, 28, 17, 18], [13, 14, 15, 25, 17, 27]]
theorem checkedRing5458_6321 : ReverseStar.ringCheck adjRow5458 orders5458_6321 = true := by decide +kernel
noncomputable def orders5459_6322 : Rules.Star.Rows := [[0, 22, 19, 20, 8, 18, 17, 24], [16, 18, 27, 28, 25, 24], [6, 27, 17, 16, 8, 7], [16, 22, 23, 26, 21, 20], [8, 16, 19, 21, 10, 9], [10, 20, 19, 26, 12, 11], [0, 15, 23, 19, 16], [14, 26, 19, 22, 15], [0, 16, 17, 25, 1], [1, 24, 17, 28, 2], [12, 21, 19, 23, 14, 13], [4, 28, 17, 18, 6, 5], [2, 25, 17, 27, 4, 3]]
theorem checkedRing5459_6322 : ReverseStar.ringCheck adjRow5459 orders5459_6322 = true := by decide +kernel
noncomputable def orders5460_6323 : Rules.Star.Rows := [[3, 20, 19, 12, 18, 17, 22, 21], [16, 18, 23, 27, 22], [10, 23, 17, 16, 12, 11], [12, 16, 20, 24, 14, 13], [3, 25, 28, 24, 19, 16], [3, 16, 22, 26, 5, 4], [16, 17, 27, 29, 26, 21], [9, 27, 17, 18, 10], [14, 19, 20, 28, 15], [1, 28, 20, 3, 2], [5, 21, 22, 29, 7, 6], [9, 29, 22, 17, 23], [0, 15, 24, 20, 25, 1], [7, 26, 22, 27, 9, 8]]
theorem checkedRing5460_6323 : ReverseStar.ringCheck adjRow5460 orders5460_6323 = true := by decide +kernel
noncomputable def orders5461_6324 : Rules.Star.Rows := [[4, 5, 14, 13, 12, 17, 16, 15], [8, 18, 17, 11, 13], [7, 8, 12, 11, 14], [5, 6, 7, 13, 11], [2, 3, 4, 11, 16], [1, 2, 15, 11, 17], [0, 1, 16, 11, 12, 18, 10], [8, 9, 10, 17, 12]]
theorem checkedRing5461_6324 : ReverseStar.ringCheck adjRow5461 orders5461_6324 = true := by decide +kernel
noncomputable def orders5462_6325 : Rules.Star.Rows := [[1, 16, 13, 14, 6, 20, 19, 18], [9, 15, 14, 12, 16, 17, 10], [6, 12, 13, 15, 7], [7, 14, 13, 9, 8], [0, 17, 13, 12, 1], [0, 11, 10, 13, 16], [1, 12, 19, 3, 2], [3, 18, 12, 20, 4], [4, 19, 12, 6, 5]]
theorem checkedRing5462_6325 : ReverseStar.ringCheck adjRow5462 orders5462_6325 = true := by decide +kernel
noncomputable def orders5463_6326 : Rules.Star.Rows := [[4, 5, 6, 13, 20], [6, 7, 14, 20, 12], [7, 8, 9, 20, 13], [9, 10, 11, 19, 18, 17, 16, 20], [3, 4, 20, 15, 17], [2, 3, 16, 15, 18], [1, 2, 17, 15, 19], [0, 1, 18, 15, 11], [4, 12, 13, 14, 9, 15, 16]]
theorem checkedRing5463_6326 : ReverseStar.ringCheck adjRow5463 orders5463_6326 = true := by decide +kernel
noncomputable def orders5464_6327 : Rules.Star.Rows := [[3, 13, 14, 15, 8, 16, 17, 18], [3, 4, 5, 14, 12], [5, 6, 15, 12, 13], [6, 7, 8, 12, 14], [8, 9, 10, 17, 12], [10, 11, 20, 19, 18, 12, 16], [2, 3, 12, 17, 19], [1, 2, 18, 17, 20], [0, 1, 19, 17, 11]]
theorem checkedRing5464_6327 : ReverseStar.ringCheck adjRow5464 orders5464_6327 = true := by decide +kernel
noncomputable def orders5465_6328 : Rules.Star.Rows := [[0, 13, 14, 15, 5, 16, 17, 18], [0, 1, 2, 14, 12], [2, 3, 15, 12, 13], [3, 4, 5, 12, 14], [5, 6, 7, 17, 12], [7, 19, 18, 12, 16], [0, 12, 17, 19, 20, 10, 11], [7, 8, 20, 18, 17], [8, 9, 10, 18, 19]]
theorem checkedRing5465_6328 : ReverseStar.ringCheck adjRow5465 orders5465_6328 = true := by decide +kernel
noncomputable def orders5467_6329 : Rules.Star.Rows := [[2, 13, 14, 10, 15, 16, 17, 18], [1, 19, 14, 12, 2], [10, 12, 13, 19, 11], [8, 16, 12, 10, 9], [8, 20, 17, 12, 15], [4, 18, 12, 16, 20, 21, 5], [2, 12, 17, 4, 3], [0, 11, 14, 13, 1], [7, 21, 17, 16, 8], [5, 17, 20, 7, 6]]
theorem checkedRing5467_6329 : ReverseStar.ringCheck adjRow5467 orders5467_6329 = true := by decide +kernel
noncomputable def orders5472_6330 : Rules.Star.Rows := [[1, 2, 13, 14, 15, 16, 17, 18], [2, 3, 4, 14, 12], [4, 19, 15, 12, 13], [6, 7, 16, 12, 14, 19], [7, 8, 9, 20, 17, 12, 15], [11, 18, 12, 16, 20], [0, 1, 12, 17, 11], [4, 5, 6, 15, 14], [9, 10, 11, 17, 16]]
theorem checkedRing5472_6330 : ReverseStar.ringCheck adjRow5472 orders5472_6330 = true := by decide +kernel
noncomputable def orders5473_6331 : Rules.Star.Rows := [[10, 15, 14, 13, 18, 17, 19, 20], [2, 3, 4, 18, 12, 14, 16], [0, 16, 13, 12, 15], [0, 14, 12, 10, 11], [0, 1, 2, 13, 14], [5, 6, 19, 12, 18], [4, 5, 17, 12, 13], [6, 7, 8, 20, 12, 17], [8, 9, 10, 12, 19]]
theorem checkedRing5473_6331 : ReverseStar.ringCheck adjRow5473 orders5473_6331 = true := by decide +kernel
noncomputable def orders5474_6332 : Rules.Star.Rows := [[3, 4, 16, 15, 14, 13, 18, 17], [9, 20, 18, 12, 14], [8, 9, 13, 12, 15], [8, 14, 12, 16, 19], [4, 5, 6, 19, 15, 12], [1, 2, 3, 12, 18], [0, 1, 17, 12, 13, 20, 11], [6, 7, 8, 15, 16], [9, 10, 11, 18, 13]]
theorem checkedRing5474_6332 : ReverseStar.ringCheck adjRow5474 orders5474_6332 = true := by decide +kernel
noncomputable def orders5475_6333 : Rules.Star.Rows := [[5, 13, 14, 15, 16, 17, 18, 19], [5, 6, 7, 14, 12], [7, 8, 15, 12, 13], [8, 9, 16, 12, 14], [9, 20, 17, 12, 15], [0, 1, 18, 12, 16, 20, 11], [1, 2, 3, 19, 12, 17], [3, 4, 5, 12, 18], [9, 10, 11, 17, 16]]
theorem checkedRing5475_6333 : ReverseStar.ringCheck adjRow5475 orders5475_6333 = true := by decide +kernel
noncomputable def orders5478_6334 : Rules.Star.Rows := [[8, 9, 10, 18, 16, 13, 14], [4, 5, 15, 14, 12, 16, 17, 19], [7, 8, 12, 13, 15], [5, 6, 7, 14, 13], [0, 17, 13, 12, 18], [0, 20, 19, 13, 16], [0, 16, 12, 10, 11], [2, 3, 4, 13, 17, 20], [0, 1, 2, 19, 17]]
theorem checkedRing5478_6334 : ReverseStar.ringCheck adjRow5478 orders5478_6334 = true := by decide +kernel
noncomputable def orders5479_6335 : Rules.Star.Rows := [[0, 14, 13, 16, 17, 18, 19, 20], [7, 16, 12, 14, 15, 9, 8], [0, 11, 15, 13, 12], [9, 13, 14, 11, 10], [6, 17, 12, 13, 7], [5, 18, 12, 16, 6], [3, 19, 12, 17, 5, 4], [2, 20, 12, 18, 3], [0, 12, 19, 2, 1]]
theorem checkedRing5479_6335 : ReverseStar.ringCheck adjRow5479 orders5479_6335 = true := by decide +kernel
noncomputable def orders5481_6336 : Rules.Star.Rows := [[3, 4, 5, 17, 13, 14, 15, 16], [10, 14, 12, 17, 19], [10, 11, 15, 12, 13], [11, 18, 16, 12, 14], [1, 2, 3, 12, 15, 18], [5, 6, 7, 20, 19, 13, 12], [0, 1, 16, 15, 11], [9, 10, 13, 17, 20], [7, 8, 9, 19, 17]]
theorem checkedRing5481_6336 : ReverseStar.ringCheck adjRow5481 orders5481_6336 = true := by decide +kernel
noncomputable def orders5482_6337 : Rules.Star.Rows := [[2, 3, 4, 17, 13, 14, 15, 16], [9, 14, 12, 17, 19], [9, 10, 15, 12, 13], [10, 11, 18, 16, 12, 14], [1, 2, 12, 15, 18], [4, 5, 6, 20, 19, 13, 12], [0, 1, 16, 15, 11], [8, 9, 13, 17, 20], [6, 7, 8, 19, 17]]
theorem checkedRing5482_6337 : ReverseStar.ringCheck adjRow5482 orders5482_6337 = true := by decide +kernel
noncomputable def orders5484_6338 : Rules.Star.Rows := [[8, 9, 10, 17, 16, 13, 14], [4, 5, 15, 14, 12, 16, 18, 19], [7, 8, 12, 13, 15], [5, 6, 7, 14, 13], [0, 18, 13, 12, 17], [0, 16, 12, 10, 11], [0, 1, 20, 19, 13, 16], [3, 4, 13, 18, 20], [1, 2, 3, 19, 18]]
theorem checkedRing5484_6338 : ReverseStar.ringCheck adjRow5484 orders5484_6338 = true := by decide +kernel
noncomputable def orders5486_6339 : Rules.Star.Rows := [[3, 16, 15, 13, 14, 18, 19, 20], [0, 11, 10, 17, 14, 12, 15], [8, 18, 12, 13, 17], [0, 13, 12, 16, 1], [1, 15, 12, 3, 2], [8, 14, 13, 10, 9], [6, 19, 12, 14, 8, 7], [5, 20, 12, 18, 6], [3, 12, 19, 5, 4]]
theorem checkedRing5486_6339 : ReverseStar.ringCheck adjRow5486 orders5486_6339 = true := by decide +kernel
noncomputable def orders5487_6340 : Rules.Star.Rows := [[3, 16, 15, 13, 14, 18, 19, 20], [0, 11, 10, 17, 14, 12, 15], [8, 18, 12, 13, 17], [0, 13, 12, 16, 1], [1, 15, 12, 3, 2], [8, 14, 13, 10, 9], [7, 19, 12, 14, 8], [5, 20, 12, 18, 7, 6], [3, 12, 19, 5, 4]]
theorem checkedRing5487_6340 : ReverseStar.ringCheck adjRow5487 orders5487_6340 = true := by decide +kernel
noncomputable def orders5488_6341 : Rules.Star.Rows := [[0, 14, 13, 15, 17, 18, 20, 19], [8, 16, 15, 12, 14, 10, 9], [0, 11, 10, 13, 12], [6, 17, 12, 13, 16], [6, 15, 13, 8, 7], [5, 18, 12, 15, 6], [4, 20, 12, 17, 5], [0, 12, 20, 2, 1], [2, 19, 12, 18, 4, 3]]
theorem checkedRing5488_6341 : ReverseStar.ringCheck adjRow5488 orders5488_6341 = true := by decide +kernel
noncomputable def orders5489_6342 : Rules.Star.Rows := [[3, 14, 13, 15, 17, 18, 19, 20], [5, 6, 7, 16, 15, 12, 14], [3, 4, 5, 13, 12], [9, 17, 12, 13, 16], [7, 8, 9, 15, 13], [9, 10, 18, 12, 15], [0, 19, 12, 17, 10, 11], [0, 1, 20, 12, 18], [1, 2, 3, 12, 19]]
theorem checkedRing5489_6342 : ReverseStar.ringCheck adjRow5489 orders5489_6342 = true := by decide +kernel
noncomputable def orders5490_6343 : Rules.Star.Rows := [[6, 14, 13, 15, 20, 16, 17, 18], [2, 19, 15, 12, 14, 4, 3], [4, 13, 12, 6, 5], [0, 20, 12, 13, 19], [9, 17, 12, 20, 10], [8, 18, 12, 16, 9], [6, 12, 17, 8, 7], [0, 15, 13, 2, 1], [0, 11, 10, 16, 12, 15]]
theorem checkedRing5490_6343 : ReverseStar.ringCheck adjRow5490 orders5490_6343 = true := by decide +kernel
noncomputable def orders5491_6344 : Rules.Star.Rows := [[6, 13, 14, 15, 16, 17, 18, 19], [6, 7, 8, 14, 12], [8, 9, 15, 12, 13], [9, 20, 16, 12, 14], [0, 1, 17, 12, 15, 20, 11], [1, 2, 18, 12, 16], [2, 3, 4, 19, 12, 17], [4, 5, 6, 12, 18], [9, 10, 11, 16, 15]]
theorem checkedRing5491_6344 : ReverseStar.ringCheck adjRow5491 orders5491_6344 = true := by decide +kernel
noncomputable def orders5495_6345 : Rules.Star.Rows := [[4, 14, 15, 16, 17, 10, 19, 18], [4, 5, 6, 15, 13], [6, 7, 16, 13, 14], [7, 8, 17, 13, 15], [8, 9, 10, 13, 16], [3, 4, 13, 19, 22, 20, 21], [10, 11, 12, 22, 18, 13], [0, 1, 21, 18, 22], [1, 2, 3, 18, 20], [0, 20, 18, 19, 12]]
theorem checkedRing5495_6345 : ReverseStar.ringCheck adjRow5495 orders5495_6345 = true := by decide +kernel
noncomputable def orders5496_6346 : Rules.Star.Rows := [[3, 14, 15, 16, 10, 17, 18, 19], [1, 15, 13, 3, 2], [1, 20, 16, 13, 14], [10, 13, 15, 20, 12, 11], [8, 18, 13, 10, 9], [8, 21, 19, 13, 17], [3, 13, 18, 21, 22, 5, 4], [0, 12, 16, 15, 1], [7, 22, 19, 18, 8], [5, 19, 21, 7, 6]]
theorem checkedRing5496_6346 : ReverseStar.ringCheck adjRow5496 orders5496_6346 = true := by decide +kernel
noncomputable def orders5497_6347 : Rules.Star.Rows := [[2, 17, 16, 15, 14, 9, 18, 21], [9, 13, 15, 11, 10], [11, 14, 13, 16, 12], [0, 12, 15, 13, 17], [0, 16, 13, 2, 1], [9, 19, 20, 21, 13], [7, 20, 18, 9, 8], [6, 22, 21, 18, 19, 7], [2, 13, 18, 20, 22, 4, 3], [4, 21, 20, 6, 5]]
theorem checkedRing5497_6347 : ReverseStar.ringCheck adjRow5497 orders5497_6347 = true := by decide +kernel
noncomputable def orders5498_6348 : Rules.Star.Rows := [[6, 15, 14, 16, 11, 20, 18, 19], [9, 16, 13, 15, 17], [6, 7, 17, 14, 13], [9, 10, 11, 13, 14], [7, 8, 9, 14, 15], [3, 4, 19, 13, 20, 21, 22], [4, 5, 6, 13, 18], [0, 21, 18, 13, 11, 12], [0, 1, 22, 18, 20], [1, 2, 3, 18, 21]]
theorem checkedRing5498_6348 : ReverseStar.ringCheck adjRow5498 orders5498_6348 = true := by decide +kernel
noncomputable def orders5499_6349 : Rules.Star.Rows := [[2, 17, 16, 15, 14, 8, 19, 18], [8, 13, 15, 10, 9], [10, 14, 13, 16, 11], [11, 15, 13, 17, 20, 12], [1, 20, 16, 13, 2], [2, 13, 19, 21, 22, 4, 3], [7, 21, 18, 13, 8], [0, 12, 16, 17, 1], [6, 22, 18, 19, 7], [4, 18, 21, 6, 5]]
theorem checkedRing5499_6349 : ReverseStar.ringCheck adjRow5499 orders5499_6349 = true := by decide +kernel
noncomputable def orders5500_6350 : Rules.Star.Rows := [[6, 15, 14, 10, 17, 18, 19, 20], [9, 10, 13, 15, 16], [6, 7, 16, 14, 13], [7, 8, 9, 14, 15], [10, 11, 12, 18, 13], [0, 19, 13, 17, 12], [0, 1, 22, 21, 20, 13, 18], [4, 5, 6, 13, 19, 21], [3, 4, 20, 19, 22], [1, 2, 3, 21, 19]]
theorem checkedRing5500_6350 : ReverseStar.ringCheck adjRow5500 orders5500_6350 = true := by decide +kernel
noncomputable def orders5501_6351 : Rules.Star.Rows := [[3, 14, 15, 16, 17, 9, 18, 19], [1, 15, 13, 3, 2], [1, 20, 16, 13, 14], [11, 17, 13, 15, 20, 12], [9, 13, 16, 11, 10], [8, 21, 19, 13, 9], [3, 13, 18, 21, 22, 5, 4], [0, 12, 16, 15, 1], [7, 22, 19, 18, 8], [5, 19, 21, 7, 6]]
theorem checkedRing5501_6351 : ReverseStar.ringCheck adjRow5501 orders5501_6351 = true := by decide +kernel
noncomputable def orders5502_6352 : Rules.Star.Rows := [[2, 17, 16, 15, 14, 11, 19, 18], [9, 10, 11, 13, 15], [8, 9, 14, 13, 16], [7, 8, 15, 13, 17, 20], [2, 3, 4, 22, 20, 16, 13], [1, 2, 13, 19, 21], [11, 12, 21, 18, 13], [6, 7, 16, 17, 22], [0, 1, 18, 19, 12], [4, 5, 6, 20, 17]]
theorem checkedRing5502_6352 : ReverseStar.ringCheck adjRow5502 orders5502_6352 = true := by decide +kernel
noncomputable def orders5503_6353 : Rules.Star.Rows := [[2, 16, 15, 14, 7, 19, 18, 17], [5, 6, 7, 13, 15], [4, 5, 14, 13, 16], [2, 3, 4, 15, 13], [1, 2, 13, 18, 20], [10, 22, 20, 17, 13, 19, 21], [7, 8, 21, 18, 13], [0, 1, 17, 18, 22, 12], [8, 9, 10, 18, 19], [10, 11, 12, 20, 18]]
theorem checkedRing5503_6353 : ReverseStar.ringCheck adjRow5503 orders5503_6353 = true := by decide +kernel
end DFlat.Cartwheel.Cover
