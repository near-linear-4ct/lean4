import ReverseStar
import AdjProbeRows86
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders5509_6354 : Rules.Star.Rows := [[0, 1, 18, 14, 22, 19, 20, 21], [3, 16, 15, 7, 22, 13, 18], [6, 7, 14, 16, 17], [3, 4, 17, 15, 14], [4, 5, 6, 15, 16], [1, 2, 3, 14, 13], [9, 10, 20, 13, 22], [10, 11, 21, 13, 19], [0, 13, 20, 11, 12], [7, 8, 9, 19, 13, 14]]
theorem checkedRing5509_6354 : ReverseStar.ringCheck adjRow5509 orders5509_6354 = true := by decide +kernel
noncomputable def orders5510_6355 : Rules.Star.Rows := [[2, 3, 19, 14, 22, 16, 15, 20], [5, 17, 21, 10, 22, 13, 19], [0, 20, 13, 16, 12], [11, 12, 15, 13, 22], [5, 6, 18, 21, 14], [6, 7, 8, 21, 17], [3, 4, 5, 14, 13], [0, 1, 2, 13, 15], [8, 9, 10, 14, 17, 18], [10, 11, 16, 13, 14]]
theorem checkedRing5510_6355 : ReverseStar.ringCheck adjRow5510 orders5510_6355 = true := by decide +kernel
noncomputable def orders5511_6356 : Rules.Star.Rows := [[8, 9, 20, 14, 21], [3, 4, 5, 22, 21, 13, 20], [1, 2, 3, 20, 19, 18, 17, 16], [0, 1, 15, 17, 12], [11, 12, 16, 15, 18], [10, 11, 17, 15, 19], [9, 10, 18, 15, 20], [3, 14, 13, 9, 19, 15], [7, 8, 13, 14, 22], [5, 6, 7, 21, 14]]
theorem checkedRing5511_6356 : ReverseStar.ringCheck adjRow5511 orders5511_6356 = true := by decide +kernel
noncomputable def orders5527_6357 : Rules.Star.Rows := [[2, 3, 16, 13, 14, 18, 20], [6, 7, 8, 15, 14, 12, 16, 17], [12, 13, 15, 19, 18], [8, 9, 19, 14, 13], [3, 4, 17, 13, 12], [4, 5, 6, 13, 16], [0, 20, 12, 14, 19, 11], [9, 10, 11, 18, 14, 15], [0, 1, 2, 12, 18]]
theorem checkedRing5527_6357 : ReverseStar.ringCheck adjRow5527 orders5527_6357 = true := by decide +kernel
noncomputable def orders5531_6358 : Rules.Star.Rows := [[1, 2, 3, 13, 14, 15, 16, 17], [3, 4, 18, 14, 12], [12, 13, 18, 19, 15], [7, 8, 20, 16, 12, 14, 19], [10, 11, 17, 12, 15, 20], [0, 1, 12, 16, 11], [4, 5, 19, 14, 13], [5, 6, 7, 15, 14, 18], [8, 9, 10, 16, 15]]
theorem checkedRing5531_6358 : ReverseStar.ringCheck adjRow5531 orders5531_6358 = true := by decide +kernel
noncomputable def orders5542_6359 : Rules.Star.Rows := [[4, 5, 6, 15, 14, 18, 17, 16], [8, 9, 18, 13, 15], [6, 7, 8, 14, 13], [2, 3, 4, 13, 17], [1, 2, 16, 13, 18, 19, 20], [9, 21, 19, 17, 13, 14], [11, 12, 20, 17, 18, 21], [0, 1, 17, 19, 12], [9, 10, 11, 19, 18]]
theorem checkedRing5542_6359 : ReverseStar.ringCheck adjRow5542 orders5542_6359 = true := by decide +kernel
noncomputable def orders5543_6360 : Rules.Star.Rows := [[5, 6, 7, 16, 17, 18, 14, 15], [1, 19, 15, 13, 18], [3, 4, 5, 13, 14, 19], [7, 8, 9, 17, 13], [9, 21, 20, 18, 13, 16], [0, 1, 14, 13, 17, 20, 12], [1, 2, 3, 15, 14], [11, 12, 18, 17, 21], [9, 10, 11, 20, 17]]
theorem checkedRing5543_6360 : ReverseStar.ringCheck adjRow5543 orders5543_6360 = true := by decide +kernel
noncomputable def orders5546_6361 : Rules.Star.Rows := [[4, 5, 6, 14, 15, 16, 17, 18], [6, 7, 8, 15, 13], [8, 19, 16, 13, 14], [10, 21, 20, 17, 13, 15, 19], [1, 2, 18, 13, 16, 20], [2, 3, 4, 13, 17], [8, 9, 10, 16, 15], [0, 1, 17, 16, 21, 12], [10, 11, 12, 20, 16]]
theorem checkedRing5546_6361 : ReverseStar.ringCheck adjRow5546 orders5546_6361 = true := by decide +kernel
noncomputable def orders5548_6362 : Rules.Star.Rows := [[0, 1, 19, 18, 15, 14, 20], [8, 9, 10, 17, 20, 13, 15, 16], [6, 16, 14, 13, 18, 21], [6, 7, 8, 14, 15], [10, 11, 12, 20, 14], [3, 4, 21, 15, 13, 19], [1, 2, 3, 18, 13], [0, 13, 14, 17, 12], [4, 5, 6, 15, 18]]
theorem checkedRing5548_6362 : ReverseStar.ringCheck adjRow5548 orders5548_6362 = true := by decide +kernel
noncomputable def orders5550_6363 : Rules.Star.Rows := [[0, 1, 2, 14, 15, 16, 17], [2, 3, 4, 18, 15, 13], [6, 16, 13, 14, 18], [6, 7, 19, 17, 13, 15], [0, 13, 16, 19, 20, 21, 11, 12], [4, 5, 6, 15, 14], [7, 8, 20, 17, 16], [8, 9, 21, 17, 19], [9, 10, 11, 17, 20]]
theorem checkedRing5550_6363 : ReverseStar.ringCheck adjRow5550 orders5550_6363 = true := by decide +kernel
noncomputable def orders5564_6364 : Rules.Star.Rows := [[6, 7, 8, 18, 17, 16, 15, 14], [4, 5, 6, 13, 15], [3, 4, 14, 13, 16], [1, 2, 3, 15, 13, 17], [1, 16, 13, 18, 19, 21, 20], [8, 9, 10, 19, 17, 13], [10, 11, 21, 17, 18], [0, 1, 17, 21, 12], [11, 12, 20, 17, 19]]
theorem checkedRing5564_6364 : ReverseStar.ringCheck adjRow5564 orders5564_6364 = true := by decide +kernel
noncomputable def orders5504_6365 : Rules.Star.Rows := [[2, 15, 14, 11, 19, 18, 17, 16], [11, 13, 15, 20, 12], [1, 20, 14, 13, 2], [2, 13, 17, 4, 3], [4, 16, 13, 18, 21, 5], [7, 21, 17, 13, 19, 22, 8], [10, 22, 18, 13, 11], [0, 12, 14, 15, 1], [5, 17, 18, 7, 6], [8, 18, 19, 10, 9]]
theorem checkedRing5504_6365 : ReverseStar.ringCheck adjRow5504 orders5504_6365 = true := by decide +kernel
noncomputable def orders5505_6366 : Rules.Star.Rows := [[4, 14, 15, 16, 17, 10, 18, 19], [2, 15, 13, 4, 3], [1, 16, 13, 14, 2], [1, 20, 17, 13, 15], [10, 13, 16, 20, 12, 11], [9, 21, 19, 13, 10], [4, 13, 18, 21, 22, 6, 5], [0, 12, 17, 16, 1], [8, 22, 19, 18, 9], [6, 19, 21, 8, 7]]
theorem checkedRing5505_6366 : ReverseStar.ringCheck adjRow5505 orders5505_6366 = true := by decide +kernel
noncomputable def orders5506_6367 : Rules.Star.Rows := [[2, 16, 15, 14, 7, 19, 18, 17], [5, 6, 7, 13, 15], [4, 5, 14, 13, 16], [2, 3, 4, 15, 13], [1, 2, 13, 18, 20], [9, 22, 21, 20, 17, 13, 19], [7, 8, 9, 18, 13], [0, 1, 17, 18, 21, 12], [11, 12, 20, 18, 22], [9, 10, 11, 21, 18]]
theorem checkedRing5506_6367 : ReverseStar.ringCheck adjRow5506 orders5506_6367 = true := by decide +kernel
noncomputable def orders5507_6368 : Rules.Star.Rows := [[3, 17, 16, 15, 14, 11, 19, 18], [9, 10, 11, 13, 15], [9, 14, 13, 16, 20], [5, 6, 22, 20, 15, 13, 17], [3, 4, 5, 16, 13], [1, 2, 3, 13, 19, 21], [11, 12, 21, 18, 13], [8, 9, 15, 16, 22], [0, 1, 18, 19, 12], [6, 7, 8, 20, 16]]
theorem checkedRing5507_6368 : ReverseStar.ringCheck adjRow5507 orders5507_6368 = true := by decide +kernel
noncomputable def orders5508_6369 : Rules.Star.Rows := [[6, 15, 14, 16, 11, 20, 18, 19], [8, 17, 16, 13, 15], [6, 7, 8, 14, 13], [10, 11, 13, 14, 17], [8, 9, 10, 16, 14], [3, 4, 19, 13, 20, 21, 22], [4, 5, 6, 13, 18], [0, 21, 18, 13, 11, 12], [0, 1, 22, 18, 20], [1, 2, 3, 18, 21]]
theorem checkedRing5508_6369 : ReverseStar.ringCheck adjRow5508 orders5508_6369 = true := by decide +kernel
noncomputable def orders5512_6370 : Rules.Star.Rows := [[2, 14, 13, 10, 18, 17, 16, 15], [10, 12, 14, 19, 11], [1, 19, 13, 12, 2], [2, 12, 16, 4, 3], [4, 15, 12, 17, 20, 22, 5], [12, 18, 21, 20, 16], [8, 21, 17, 12, 10, 9], [0, 11, 13, 14, 1], [7, 22, 16, 17, 21], [7, 20, 17, 18, 8], [5, 16, 20, 7, 6]]
theorem checkedRing5512_6370 : ReverseStar.ringCheck adjRow5512 orders5512_6370 = true := by decide +kernel
noncomputable def orders5513_6371 : Rules.Star.Rows := [[1, 14, 21, 19, 6, 16, 15, 20], [0, 18, 21, 13, 1], [4, 17, 20, 13, 16], [4, 15, 13, 6, 5], [2, 20, 15, 4, 3], [0, 12, 11, 21, 14], [6, 13, 21, 22, 23], [1, 13, 15, 17, 2], [10, 22, 19, 13, 14, 18, 11], [8, 23, 19, 21, 10, 9], [6, 19, 22, 8, 7]]
theorem checkedRing5513_6371 : ReverseStar.ringCheck adjRow5513 orders5513_6371 = true := by decide +kernel
noncomputable def orders5514_6372 : Rules.Star.Rows := [[1, 14, 21, 19, 6, 16, 15, 20], [0, 18, 21, 13, 1], [3, 20, 13, 16, 17], [5, 17, 15, 13, 6], [3, 15, 16, 5, 4], [0, 12, 11, 21, 14], [6, 13, 21, 22, 23], [1, 13, 15, 3, 2], [10, 22, 19, 13, 14, 18, 11], [8, 23, 19, 21, 10, 9], [6, 19, 22, 8, 7]]
theorem checkedRing5514_6372 : ReverseStar.ringCheck adjRow5514 orders5514_6372 = true := by decide +kernel
noncomputable def orders5515_6373 : Rules.Star.Rows := [[2, 14, 15, 6, 16, 17, 18, 19], [2, 3, 20, 15, 13], [5, 6, 13, 14, 20], [6, 7, 8, 17, 13], [8, 9, 23, 21, 18, 13, 16], [12, 22, 19, 13, 17, 21], [1, 2, 13, 18, 22], [3, 4, 5, 15, 14], [11, 12, 18, 17, 23], [0, 1, 19, 18, 12], [9, 10, 11, 21, 17]]
theorem checkedRing5515_6373 : ReverseStar.ringCheck adjRow5515 orders5515_6373 = true := by decide +kernel
noncomputable def orders5517_6374 : Rules.Star.Rows := [[3, 17, 16, 7, 15, 14, 19, 18], [9, 21, 19, 13, 15], [7, 8, 9, 14, 13], [6, 7, 13, 17, 20], [3, 4, 20, 16, 13], [1, 2, 3, 13, 19], [1, 18, 13, 14, 21, 23, 22], [4, 5, 6, 16, 17], [9, 10, 11, 23, 19, 14], [0, 1, 19, 23, 12], [11, 12, 22, 19, 21]]
theorem checkedRing5517_6374 : ReverseStar.ringCheck adjRow5517 orders5517_6374 = true := by decide +kernel
noncomputable def orders5518_6375 : Rules.Star.Rows := [[0, 15, 14, 16, 7, 21, 19, 20], [2, 3, 18, 17, 16, 13, 15], [0, 1, 2, 14, 13], [6, 7, 13, 14, 17], [5, 6, 16, 14, 18], [3, 4, 5, 17, 14], [10, 22, 20, 13, 21, 23], [0, 13, 19, 22, 12], [7, 8, 23, 19, 13], [10, 11, 12, 20, 19], [8, 9, 10, 19, 21]]
theorem checkedRing5518_6375 : ReverseStar.ringCheck adjRow5518 orders5518_6375 = true := by decide +kernel
noncomputable def orders5519_6376 : Rules.Star.Rows := [[2, 15, 14, 6, 19, 18, 17, 16], [5, 6, 13, 15, 20], [2, 3, 20, 14, 13], [1, 2, 13, 17, 21], [11, 12, 21, 16, 13, 18], [11, 17, 13, 19, 22], [6, 7, 8, 23, 22, 18, 13], [3, 4, 5, 14, 15], [0, 1, 16, 17, 12], [10, 11, 18, 19, 23], [8, 9, 10, 22, 19]]
theorem checkedRing5519_6376 : ReverseStar.ringCheck adjRow5519 orders5519_6376 = true := by decide +kernel
noncomputable def orders5520_6377 : Rules.Star.Rows := [[3, 15, 14, 7, 19, 18, 17, 16], [6, 7, 13, 15, 20], [3, 4, 20, 14, 13], [1, 2, 3, 13, 17], [1, 16, 13, 18, 21, 22], [9, 10, 23, 21, 17, 13, 19], [7, 8, 9, 18, 13], [4, 5, 6, 14, 15], [12, 22, 17, 18, 23], [0, 1, 17, 21, 12], [10, 11, 12, 21, 18]]
theorem checkedRing5520_6377 : ReverseStar.ringCheck adjRow5520 orders5520_6377 = true := by decide +kernel
noncomputable def orders5521_6378 : Rules.Star.Rows := [[4, 14, 15, 16, 17, 8, 18, 19], [2, 15, 13, 4, 3], [1, 16, 13, 14, 2], [1, 22, 23, 20, 17, 13, 15], [8, 13, 16, 20, 9], [7, 21, 19, 13, 8], [4, 13, 18, 21, 5], [9, 17, 16, 23, 11, 10], [5, 19, 18, 7, 6], [0, 12, 23, 16, 1], [11, 20, 16, 22, 12]]
theorem checkedRing5521_6378 : ReverseStar.ringCheck adjRow5521 orders5521_6378 = true := by decide +kernel
noncomputable def orders5523_6379 : Rules.Star.Rows := [[3, 16, 15, 14, 19, 7, 18, 17], [12, 22, 19, 13, 15], [12, 14, 13, 16, 20], [1, 20, 15, 13, 3, 2], [3, 13, 18, 21, 4], [6, 21, 17, 13, 7], [7, 13, 14, 22, 23, 9, 8], [0, 12, 15, 16, 1], [4, 17, 18, 6, 5], [11, 23, 19, 14, 12], [9, 19, 22, 11, 10]]
theorem checkedRing5523_6379 : ReverseStar.ringCheck adjRow5523 orders5523_6379 = true := by decide +kernel
noncomputable def orders5528_6380 : Rules.Star.Rows := [[6, 7, 8, 17, 13, 14, 15, 16], [0, 1, 19, 14, 12, 17, 18], [12, 13, 19, 20, 15], [4, 16, 12, 14, 20], [4, 5, 6, 12, 15], [8, 9, 10, 18, 13, 12], [0, 13, 17, 10, 11], [1, 2, 3, 20, 14, 13], [3, 4, 15, 14, 19]]
theorem checkedRing5528_6380 : ReverseStar.ringCheck adjRow5528 orders5528_6380 = true := by decide +kernel
noncomputable def orders5529_6381 : Rules.Star.Rows := [[0, 1, 2, 13, 14, 15, 16, 17], [2, 3, 4, 14, 12], [4, 5, 18, 15, 12, 13], [12, 14, 18, 19, 16], [7, 8, 20, 17, 12, 15, 19], [0, 12, 16, 20, 10, 11], [5, 6, 19, 15, 14], [6, 7, 16, 15, 18], [8, 9, 10, 17, 16]]
theorem checkedRing5529_6381 : ReverseStar.ringCheck adjRow5529 orders5529_6381 = true := by decide +kernel
noncomputable def orders5532_6382 : Rules.Star.Rows := [[1, 2, 3, 15, 16, 17, 13, 14], [12, 17, 20, 18, 14], [0, 1, 12, 13, 18, 11], [3, 4, 5, 16, 12], [5, 6, 19, 17, 12, 15], [8, 9, 20, 13, 12, 16, 19], [10, 11, 14, 13, 20], [6, 7, 8, 17, 16], [9, 10, 18, 13, 17]]
theorem checkedRing5532_6382 : ReverseStar.ringCheck adjRow5532 orders5532_6382 = true := by decide +kernel
noncomputable def orders5533_6383 : Rules.Star.Rows := [[5, 6, 18, 17, 16, 15, 14, 13], [3, 4, 5, 12, 14], [2, 3, 13, 12, 15], [1, 2, 14, 12, 16, 19], [12, 17, 20, 19, 15], [8, 9, 10, 20, 16, 12, 18], [6, 7, 8, 17, 12], [0, 1, 15, 16, 20, 11], [10, 11, 19, 16, 17]]
theorem checkedRing5533_6383 : ReverseStar.ringCheck adjRow5533 orders5533_6383 = true := by decide +kernel
noncomputable def orders5534_6384 : Rules.Star.Rows := [[1, 2, 14, 15, 16, 17, 18, 19], [2, 3, 4, 15, 13], [4, 5, 16, 13, 14], [5, 20, 17, 13, 15], [7, 8, 9, 18, 13, 16, 20], [9, 10, 21, 19, 13, 17], [0, 1, 13, 18, 21, 12], [5, 6, 7, 17, 16], [10, 11, 12, 19, 18]]
theorem checkedRing5534_6384 : ReverseStar.ringCheck adjRow5534 orders5534_6384 = true := by decide +kernel
noncomputable def orders5535_6385 : Rules.Star.Rows := [[5, 6, 7, 18, 17, 16, 15, 14], [3, 4, 5, 13, 15], [2, 3, 14, 13, 16], [1, 2, 15, 13, 17, 19], [12, 19, 16, 13, 18, 20], [7, 8, 9, 21, 20, 17, 13], [0, 1, 16, 17, 12], [11, 12, 17, 18, 21], [9, 10, 11, 20, 18]]
theorem checkedRing5535_6385 : ReverseStar.ringCheck adjRow5535 orders5535_6385 = true := by decide +kernel
noncomputable def orders5537_6386 : Rules.Star.Rows := [[1, 2, 3, 14, 15, 16, 17, 18], [3, 4, 5, 15, 13], [5, 19, 16, 13, 14], [7, 8, 20, 17, 13, 15, 19], [10, 21, 18, 13, 16, 20], [0, 1, 13, 17, 21, 12], [5, 6, 7, 16, 15], [8, 9, 10, 17, 16], [10, 11, 12, 18, 17]]
theorem checkedRing5537_6386 : ReverseStar.ringCheck adjRow5537 orders5537_6386 = true := by decide +kernel
noncomputable def orders5538_6387 : Rules.Star.Rows := [[9, 16, 15, 14, 18, 19, 20, 21], [0, 1, 2, 17, 18, 13, 15], [0, 14, 13, 16, 11, 12], [9, 10, 11, 15, 13], [2, 3, 4, 18, 14], [4, 19, 13, 14, 17], [4, 5, 6, 20, 13, 18], [6, 7, 21, 13, 19], [7, 8, 9, 13, 20]]
theorem checkedRing5538_6387 : ReverseStar.ringCheck adjRow5538 orders5538_6387 = true := by decide +kernel
noncomputable def orders5539_6388 : Rules.Star.Rows := [[3, 4, 5, 15, 14, 18, 17, 16], [7, 8, 18, 13, 15], [5, 6, 7, 14, 13], [1, 2, 3, 13, 17, 19], [12, 19, 16, 13, 18, 20], [8, 9, 21, 20, 17, 13, 14], [0, 1, 16, 17, 12], [11, 12, 17, 18, 21], [9, 10, 11, 20, 18]]
theorem checkedRing5539_6388 : ReverseStar.ringCheck adjRow5539 orders5539_6388 = true := by decide +kernel
noncomputable def orders5540_6389 : Rules.Star.Rows := [[3, 4, 5, 17, 18, 14, 15, 16], [11, 12, 15, 13, 18], [12, 19, 16, 13, 14], [1, 2, 3, 13, 15, 19], [5, 6, 7, 21, 20, 18, 13], [10, 11, 14, 13, 17, 20], [0, 1, 16, 15, 12], [9, 10, 18, 17, 21], [7, 8, 9, 20, 17]]
theorem checkedRing5540_6389 : ReverseStar.ringCheck adjRow5540 orders5540_6389 = true := by decide +kernel
noncomputable def orders5541_6390 : Rules.Star.Rows := [[2, 3, 4, 17, 18, 14, 15, 16], [9, 10, 15, 13, 18], [10, 21, 19, 16, 13, 14], [1, 2, 13, 15, 19], [4, 5, 20, 18, 13], [7, 8, 9, 14, 13, 17, 20], [0, 1, 16, 15, 21, 12], [5, 6, 7, 18, 17], [10, 11, 12, 19, 15]]
theorem checkedRing5541_6390 : ReverseStar.ringCheck adjRow5541 orders5541_6390 = true := by decide +kernel
noncomputable def orders5544_6391 : Rules.Star.Rows := [[6, 7, 8, 18, 17, 16, 15, 14], [4, 5, 6, 13, 15], [3, 4, 14, 13, 16], [1, 2, 3, 15, 13, 17], [1, 16, 13, 18, 19, 21, 20], [8, 9, 19, 17, 13], [9, 10, 21, 17, 18], [0, 1, 17, 21, 12], [10, 11, 12, 20, 17, 19]]
theorem checkedRing5544_6391 : ReverseStar.ringCheck adjRow5544 orders5544_6391 = true := by decide +kernel
noncomputable def orders5545_6392 : Rules.Star.Rows := [[3, 4, 5, 16, 15, 14, 18, 17], [8, 20, 18, 13, 15], [7, 8, 14, 13, 16], [5, 6, 7, 15, 13], [1, 2, 3, 13, 18, 19], [10, 21, 19, 17, 13, 14, 20], [0, 1, 17, 18, 21, 12], [8, 9, 10, 18, 14], [10, 11, 12, 19, 18]]
theorem checkedRing5545_6392 : ReverseStar.ringCheck adjRow5545 orders5545_6392 = true := by decide +kernel
noncomputable def orders5547_6393 : Rules.Star.Rows := [[4, 15, 14, 20, 19, 18, 17, 16], [1, 20, 13, 15, 2], [2, 14, 13, 4, 3], [4, 13, 17, 6, 5], [6, 16, 13, 18, 8, 7], [8, 17, 13, 19, 9], [9, 18, 13, 20, 21, 10], [0, 12, 21, 19, 13, 14, 1], [10, 19, 20, 12, 11]]
theorem checkedRing5547_6393 : ReverseStar.ringCheck adjRow5547 orders5547_6393 = true := by decide +kernel
noncomputable def orders5551_6394 : Rules.Star.Rows := [[0, 1, 2, 14, 15, 16, 17, 18], [2, 3, 4, 15, 13], [4, 19, 16, 13, 14], [6, 20, 17, 13, 15, 19], [8, 9, 21, 18, 13, 16, 20], [0, 13, 17, 21, 11, 12], [4, 5, 6, 16, 15], [6, 7, 8, 17, 16], [9, 10, 11, 18, 17]]
theorem checkedRing5551_6394 : ReverseStar.ringCheck adjRow5551 orders5551_6394 = true := by decide +kernel
noncomputable def orders5552_6395 : Rules.Star.Rows := [[0, 1, 2, 14, 15, 16, 17, 18], [2, 3, 4, 15, 13], [4, 19, 16, 13, 14], [6, 7, 8, 17, 13, 15, 19], [8, 9, 20, 18, 13, 16], [0, 13, 17, 20, 21, 12], [4, 5, 6, 16, 15], [9, 10, 21, 18, 17], [10, 11, 12, 18, 20]]
theorem checkedRing5552_6395 : ReverseStar.ringCheck adjRow5552 orders5552_6395 = true := by decide +kernel
noncomputable def orders5553_6396 : Rules.Star.Rows := [[9, 18, 17, 16, 15, 14, 20, 19], [1, 20, 13, 15, 2], [2, 14, 13, 16, 3], [3, 15, 13, 17, 5, 4], [5, 16, 13, 18, 7, 6], [7, 17, 13, 9, 8], [9, 13, 20, 21, 10], [0, 12, 21, 19, 13, 14, 1], [10, 19, 20, 12, 11]]
theorem checkedRing5553_6396 : ReverseStar.ringCheck adjRow5553 orders5553_6396 = true := by decide +kernel
noncomputable def orders5554_6397 : Rules.Star.Rows := [[6, 7, 16, 17, 18, 19, 14, 15], [3, 4, 15, 13, 19], [4, 5, 6, 13, 14], [7, 8, 9, 21, 20, 17, 13], [12, 18, 13, 16, 20], [0, 1, 19, 13, 17, 12], [1, 2, 3, 14, 13, 18], [11, 12, 17, 16, 21], [9, 10, 11, 20, 16]]
theorem checkedRing5554_6397 : ReverseStar.ringCheck adjRow5554 orders5554_6397 = true := by decide +kernel
noncomputable def orders5555_6398 : Rules.Star.Rows := [[4, 5, 6, 14, 18, 17, 16, 15], [6, 7, 8, 18, 13], [3, 4, 13, 16, 19], [0, 1, 19, 15, 13, 17, 12], [11, 12, 16, 13, 18, 20], [8, 21, 20, 17, 13, 14], [1, 2, 3, 15, 16], [10, 11, 17, 18, 21], [8, 9, 10, 20, 18]]
theorem checkedRing5555_6398 : ReverseStar.ringCheck adjRow5555 orders5555_6398 = true := by decide +kernel
noncomputable def orders5556_6399 : Rules.Star.Rows := [[0, 1, 2, 14, 15, 16, 17, 18], [2, 3, 19, 15, 13], [5, 20, 16, 13, 14, 19], [7, 8, 9, 17, 13, 15, 20], [9, 21, 18, 13, 16], [0, 13, 17, 21, 11, 12], [3, 4, 5, 15, 14], [5, 6, 7, 16, 15], [9, 10, 11, 18, 17]]
theorem checkedRing5556_6399 : ReverseStar.ringCheck adjRow5556 orders5556_6399 = true := by decide +kernel
noncomputable def orders5557_6400 : Rules.Star.Rows := [[2, 3, 4, 14, 15, 16, 17, 18], [4, 5, 6, 15, 13], [6, 19, 16, 13, 14], [8, 9, 10, 17, 13, 15, 19], [10, 21, 20, 18, 13, 16], [1, 2, 13, 17, 20], [6, 7, 8, 16, 15], [0, 1, 18, 17, 21, 12], [10, 11, 12, 20, 17]]
theorem checkedRing5557_6400 : ReverseStar.ringCheck adjRow5557 orders5557_6400 = true := by decide +kernel
noncomputable def orders5558_6401 : Rules.Star.Rows := [[0, 1, 2, 14, 15, 16, 17, 18], [2, 3, 4, 15, 13], [4, 5, 21, 19, 16, 13, 14], [8, 9, 17, 13, 15, 19], [9, 20, 18, 13, 16], [0, 13, 17, 20, 11, 12], [7, 8, 16, 15, 21], [9, 10, 11, 18, 17], [5, 6, 7, 19, 15]]
theorem checkedRing5558_6401 : ReverseStar.ringCheck adjRow5558 orders5558_6401 = true := by decide +kernel
noncomputable def orders5559_6402 : Rules.Star.Rows := [[0, 1, 2, 14, 15, 16, 17, 18], [2, 3, 19, 15, 13], [6, 7, 16, 13, 14, 19, 21], [7, 8, 9, 17, 13, 15], [9, 20, 18, 13, 16], [0, 13, 17, 20, 11, 12], [3, 4, 21, 15, 14], [9, 10, 11, 18, 17], [4, 5, 6, 15, 19]]
theorem checkedRing5559_6402 : ReverseStar.ringCheck adjRow5559 orders5559_6402 = true := by decide +kernel
noncomputable def orders5560_6403 : Rules.Star.Rows := [[0, 1, 14, 15, 16, 17, 18, 12], [1, 2, 3, 15, 13], [3, 4, 19, 16, 13, 14], [6, 7, 17, 13, 15, 19], [7, 8, 21, 20, 18, 13, 16], [11, 12, 13, 17, 20], [4, 5, 6, 16, 15], [10, 11, 18, 17, 21], [8, 9, 10, 20, 17]]
theorem checkedRing5560_6403 : ReverseStar.ringCheck adjRow5560 orders5560_6403 = true := by decide +kernel
noncomputable def orders5561_6404 : Rules.Star.Rows := [[2, 3, 4, 14, 18, 15, 16], [4, 5, 20, 19, 18, 13], [0, 16, 13, 18, 17], [0, 1, 2, 13, 15], [0, 15, 18, 11, 12], [9, 10, 11, 17, 15, 13, 14, 19], [9, 18, 14, 20, 21], [5, 6, 7, 21, 19, 14], [7, 8, 9, 19, 20]]
theorem checkedRing5561_6404 : ReverseStar.ringCheck adjRow5561 orders5561_6404 = true := by decide +kernel
noncomputable def orders5562_6405 : Rules.Star.Rows := [[4, 5, 6, 18, 17, 16, 15, 14], [2, 3, 4, 13, 15], [1, 2, 14, 13, 16], [0, 1, 15, 13, 17, 12], [11, 12, 16, 13, 18, 19], [6, 7, 21, 20, 19, 17, 13], [10, 11, 17, 18, 20], [9, 10, 19, 18, 21], [7, 8, 9, 20, 18]]
theorem checkedRing5562_6405 : ReverseStar.ringCheck adjRow5562 orders5562_6405 = true := by decide +kernel
noncomputable def orders5563_6406 : Rules.Star.Rows := [[0, 1, 16, 15, 14, 18, 17, 12], [6, 7, 18, 13, 15], [5, 6, 14, 13, 16, 19], [1, 2, 3, 19, 15, 13], [11, 12, 13, 18, 20], [7, 8, 21, 20, 17, 13, 14], [3, 4, 5, 15, 16], [10, 11, 17, 18, 21], [8, 9, 10, 20, 18]]
theorem checkedRing5563_6406 : ReverseStar.ringCheck adjRow5563 orders5563_6406 = true := by decide +kernel
noncomputable def orders5565_6407 : Rules.Star.Rows := [[3, 17, 16, 14, 15, 19, 20, 21], [0, 12, 11, 18, 15, 13, 16], [9, 19, 13, 14, 18], [0, 14, 13, 17, 1], [1, 16, 13, 3, 2], [9, 15, 14, 11, 10], [7, 20, 13, 15, 9, 8], [5, 21, 13, 19, 7, 6], [3, 13, 20, 5, 4]]
theorem checkedRing5565_6407 : ReverseStar.ringCheck adjRow5565 orders5565_6407 = true := by decide +kernel
noncomputable def orders5566_6408 : Rules.Star.Rows := [[3, 15, 14, 17, 18, 19, 20, 21], [6, 7, 8, 17, 13, 15, 16], [3, 4, 16, 14, 13], [4, 5, 6, 14, 15], [8, 9, 10, 18, 13, 14], [10, 11, 12, 19, 13, 17], [0, 20, 13, 18, 12], [0, 1, 21, 13, 19], [1, 2, 3, 13, 20]]
theorem checkedRing5566_6408 : ReverseStar.ringCheck adjRow5566 orders5566_6408 = true := by decide +kernel
noncomputable def orders5567_6409 : Rules.Star.Rows := [[11, 12, 17, 16, 15, 14, 19, 18], [5, 6, 19, 13, 15], [3, 4, 5, 14, 13, 16], [1, 2, 3, 15, 13, 17], [0, 1, 16, 13, 12], [10, 11, 13, 19, 20], [6, 7, 21, 20, 18, 13, 14], [9, 10, 18, 19, 21], [7, 8, 9, 20, 19]]
theorem checkedRing5567_6409 : ReverseStar.ringCheck adjRow5567 orders5567_6409 = true := by decide +kernel
end DFlat.Cartwheel.Cover
