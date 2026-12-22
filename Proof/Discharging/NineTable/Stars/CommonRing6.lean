import ReverseStar
import AdjProbeRows6
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders415_5420 : Rules.Star.Rows := [[1, 18, 19, 9, 21, 20, 22], [7, 8, 9, 19, 15], [6, 7, 14, 19, 16], [4, 5, 6, 15, 19, 17], [3, 4, 16, 19, 18], [1, 2, 3, 17, 19, 13], [9, 13, 18, 17, 16, 15, 14], [11, 12, 22, 13, 21], [9, 10, 11, 20, 13], [0, 1, 13, 20, 12]]
theorem checkedRing415_5420 : ReverseStar.ringCheck adjRow415 orders415_5420 = true := by decide +kernel
noncomputable def orders384_5421 : Rules.Star.Rows := [[7, 8, 9, 19, 14], [1, 18, 17, 16, 14, 19, 20], [5, 6, 7, 12, 19, 13, 16], [9, 10, 11, 20, 19], [4, 5, 14, 13, 17], [3, 4, 16, 13, 18], [1, 2, 3, 17, 13], [9, 15, 20, 13, 14, 12], [0, 1, 13, 19, 15, 11]]
theorem checkedRing384_5421 : ReverseStar.ringCheck adjRow384 orders384_5421 = true := by decide +kernel
noncomputable def orders385_5422 : Rules.Star.Rows := [[8, 9, 10, 13, 15, 16], [10, 17, 14, 15, 12], [3, 4, 5, 15, 13, 17, 18], [5, 6, 16, 12, 13, 14], [6, 7, 8, 12, 15], [10, 11, 20, 19, 18, 14, 13], [2, 3, 14, 17, 19], [1, 2, 18, 17, 20], [0, 1, 19, 17, 11]]
theorem checkedRing385_5422 : ReverseStar.ringCheck adjRow385 orders385_5422 = true := by decide +kernel
noncomputable def orders386_5423 : Rules.Star.Rows := [[6, 7, 13, 14, 15], [7, 8, 9, 14, 12], [9, 18, 17, 16, 15, 12, 13], [4, 5, 6, 12, 14, 16], [3, 4, 15, 14, 17], [2, 3, 16, 14, 18, 19], [9, 10, 11, 20, 19, 17, 14], [1, 2, 17, 18, 20], [0, 1, 19, 18, 11]]
theorem checkedRing386_5423 : ReverseStar.ringCheck adjRow386 orders386_5423 = true := by decide +kernel
noncomputable def orders387_5424 : Rules.Star.Rows := [[10, 11, 20, 19, 17], [5, 6, 7, 14, 16], [7, 8, 15, 16, 13], [8, 9, 17, 18, 16, 14], [3, 4, 5, 13, 14, 15, 18], [9, 10, 12, 19, 18, 15], [3, 16, 15, 17, 19], [1, 2, 3, 18, 17, 12, 20], [0, 1, 19, 12, 11]]
theorem checkedRing387_5424 : ReverseStar.ringCheck adjRow387 orders387_5424 = true := by decide +kernel
noncomputable def orders388_5425 : Rules.Star.Rows := [[2, 3, 18, 13, 14, 15, 19], [5, 6, 14, 12, 18], [6, 7, 8, 15, 12, 13], [8, 16, 19, 12, 14], [8, 9, 17, 19, 15], [9, 10, 11, 20, 19, 16], [3, 4, 5, 13, 12], [1, 2, 12, 15, 16, 17, 20], [0, 1, 19, 17, 11]]
theorem checkedRing388_5425 : ReverseStar.ringCheck adjRow388 orders388_5425 = true := by decide +kernel
noncomputable def orders389_5426 : Rules.Star.Rows := [[4, 14, 13, 19, 16, 15, 18], [6, 7, 19, 12, 14], [4, 5, 6, 13, 12], [1, 2, 18, 12, 16, 17, 20], [9, 17, 15, 12, 19], [9, 10, 11, 20, 15, 16], [2, 3, 4, 12, 15], [7, 8, 9, 16, 12, 13], [0, 1, 15, 17, 11]]
theorem checkedRing389_5426 : ReverseStar.ringCheck adjRow389 orders389_5426 = true := by decide +kernel
noncomputable def orders390_5427 : Rules.Star.Rows := [[8, 9, 10, 17, 18], [1, 2, 3, 16, 14, 19], [6, 7, 18, 19, 13, 16, 15], [4, 5, 6, 14, 16], [3, 4, 15, 14, 13], [10, 11, 20, 18, 12], [7, 8, 12, 17, 20, 19, 14], [1, 13, 14, 18, 20], [0, 1, 19, 18, 17, 11]]
theorem checkedRing390_5427 : ReverseStar.ringCheck adjRow390 orders390_5427 = true := by decide +kernel
noncomputable def orders391_5428 : Rules.Star.Rows := [[4, 13, 16, 15, 14, 18, 17], [4, 5, 6, 16, 12], [9, 10, 18, 12, 15], [7, 8, 9, 14, 12, 16], [6, 7, 15, 12, 13], [2, 3, 4, 12, 18, 19], [10, 11, 20, 19, 17, 12, 14], [1, 2, 17, 18, 20], [0, 1, 19, 18, 11]]
theorem checkedRing391_5428 : ReverseStar.ringCheck adjRow391 orders391_5428 = true := by decide +kernel
noncomputable def orders392_5429 : Rules.Star.Rows := [[3, 4, 16, 17, 19], [6, 7, 14, 16, 20], [7, 8, 9, 15, 16, 13], [9, 10, 17, 16, 14], [4, 20, 13, 14, 15, 17, 12], [10, 11, 18, 19, 12, 16, 15], [0, 1, 19, 17, 11], [1, 2, 3, 12, 17, 18], [4, 5, 6, 13, 16]]
theorem checkedRing392_5429 : ReverseStar.ringCheck adjRow392 orders392_5429 = true := by decide +kernel
noncomputable def orders393_5430 : Rules.Star.Rows := [[9, 13, 19, 18, 17], [7, 15, 19, 12, 9, 8], [1, 16, 17, 18, 2], [5, 19, 13, 7, 6], [0, 11, 17, 14, 1], [9, 12, 18, 14, 16, 11, 10], [2, 14, 17, 12, 19, 20, 3], [5, 20, 18, 12, 13, 15], [3, 18, 19, 5, 4]]
theorem checkedRing393_5430 : ReverseStar.ringCheck adjRow393 orders393_5430 = true := by decide +kernel
noncomputable def orders394_5431 : Rules.Star.Rows := [[6, 7, 8, 17, 16], [9, 10, 11, 20, 14, 15, 19], [1, 2, 15, 13, 20], [2, 3, 18, 17, 19, 13, 14], [4, 5, 6, 12, 17, 18], [8, 19, 15, 18, 16, 12], [3, 4, 16, 17, 15], [8, 9, 13, 15, 17], [0, 1, 14, 13, 11]]
theorem checkedRing394_5431 : ReverseStar.ringCheck adjRow394 orders394_5431 = true := by decide +kernel
noncomputable def orders395_5432 : Rules.Star.Rows := [[7, 8, 15, 19, 13], [6, 7, 12, 19, 16], [9, 10, 11, 18, 15], [8, 9, 14, 18, 20, 19, 12], [4, 5, 6, 13, 19, 17], [2, 3, 4, 16, 19], [0, 1, 20, 15, 14, 11], [2, 17, 16, 13, 12, 15, 20], [1, 2, 19, 15, 18]]
theorem checkedRing395_5432 : ReverseStar.ringCheck adjRow395 orders395_5432 = true := by decide +kernel
noncomputable def orders396_5433 : Rules.Star.Rows := [[2, 15, 16, 14, 10, 18, 19], [8, 9, 10, 13, 16, 17], [2, 3, 21, 16, 13], [5, 6, 17, 14, 13, 15, 21], [6, 7, 8, 14, 16], [10, 11, 12, 20, 19, 13], [1, 2, 13, 18, 20], [0, 1, 19, 18, 12], [3, 4, 5, 16, 15]]
theorem checkedRing396_5433 : ReverseStar.ringCheck adjRow396 orders396_5433 = true := by decide +kernel
noncomputable def orders397_5434 : Rules.Star.Rows := [[9, 10, 19, 15, 14], [7, 8, 9, 13, 15], [5, 6, 7, 14, 13, 19], [1, 2, 17, 20, 19, 18, 21], [2, 3, 4, 20, 16], [10, 11, 12, 21, 16, 19], [5, 15, 13, 10, 18, 16, 20], [4, 5, 19, 16, 17], [0, 1, 16, 18, 12]]
theorem checkedRing397_5434 : ReverseStar.ringCheck adjRow397 orders397_5434 = true := by decide +kernel
noncomputable def orders398_5435 : Rules.Star.Rows := [[8, 9, 10, 18, 14, 17], [5, 6, 17, 13, 18, 15], [3, 4, 5, 14, 18], [2, 3, 18, 19, 20], [6, 7, 8, 13, 14], [3, 15, 14, 13, 10, 19, 16], [10, 11, 12, 21, 20, 16, 18], [1, 2, 16, 19, 21], [0, 1, 20, 19, 12]]
theorem checkedRing398_5435 : ReverseStar.ringCheck adjRow398 orders398_5435 = true := by decide +kernel
noncomputable def orders399_5436 : Rules.Star.Rows := [[3, 17, 16, 18, 10, 19, 20], [7, 8, 18, 16, 15], [5, 6, 7, 15, 17], [7, 13, 16, 17, 14], [12, 17, 15, 13, 18], [3, 4, 5, 14, 15, 16, 12], [8, 9, 10, 12, 16, 13], [10, 11, 21, 20, 12], [1, 2, 3, 12, 19, 21], [0, 1, 20, 19, 11]]
theorem checkedRing399_5436 : ReverseStar.ringCheck adjRow399 orders399_5436 = true := by decide +kernel
noncomputable def orders400_5437 : Rules.Star.Rows := [[6, 15, 19, 13, 11, 18, 16], [0, 11, 12, 19, 21, 14, 1], [1, 13, 21, 3, 2], [4, 20, 19, 12, 6, 5], [6, 12, 18, 17, 8, 7], [8, 16, 18, 10, 9], [10, 17, 16, 12, 11], [12, 15, 20, 21, 13], [3, 21, 19, 15, 4], [3, 14, 13, 19, 20]]
theorem checkedRing400_5437 : ReverseStar.ringCheck adjRow400 orders400_5437 = true := by decide +kernel
noncomputable def orders401_5438 : Rules.Star.Rows := [[8, 9, 10, 15, 14, 16, 19], [1, 2, 3, 18, 15, 17], [4, 16, 12, 15, 18], [10, 11, 17, 13, 18, 14, 12], [4, 5, 20, 19, 12, 14], [0, 1, 13, 15, 11], [3, 4, 14, 15, 13], [8, 12, 16, 20, 21], [5, 6, 21, 19, 16], [6, 7, 8, 19, 20]]
theorem checkedRing401_5438 : ReverseStar.ringCheck adjRow401 orders401_5438 = true := by decide +kernel
noncomputable def orders402_5439 : Rules.Star.Rows := [[3, 4, 14, 15, 13, 17, 19], [7, 18, 16, 17, 12, 15], [4, 5, 6, 15, 12], [6, 7, 13, 12, 14], [10, 17, 13, 18, 20], [10, 11, 21, 19, 12, 13, 16], [7, 8, 20, 16, 13], [1, 2, 3, 12, 17, 21], [8, 9, 10, 16, 18], [0, 1, 19, 17, 11]]
theorem checkedRing402_5439 : ReverseStar.ringCheck adjRow402 orders402_5439 = true := by decide +kernel
noncomputable def orders403_5440 : Rules.Star.Rows := [[7, 8, 9, 18, 15, 13], [3, 19, 20, 7, 12, 15, 14], [1, 2, 3, 13, 15, 16, 17], [12, 18, 16, 14, 13], [10, 11, 17, 14, 15, 18], [0, 1, 14, 16, 11], [9, 10, 16, 15, 12], [3, 4, 21, 20, 13], [6, 7, 13, 19, 21], [4, 5, 6, 20, 19]]
theorem checkedRing403_5440 : ReverseStar.ringCheck adjRow403 orders403_5440 = true := by decide +kernel
noncomputable def orders404_5441 : Rules.Star.Rows := [[7, 8, 13, 20, 14], [8, 9, 18, 20, 12], [6, 7, 12, 20, 17, 16], [1, 2, 18, 19, 21], [4, 5, 6, 14, 17], [2, 3, 4, 16, 14, 20, 18], [2, 17, 20, 13, 9, 19, 15], [9, 10, 11, 21, 15, 18], [12, 13, 18, 17, 14], [0, 1, 15, 19, 11]]
theorem checkedRing404_5441 : ReverseStar.ringCheck adjRow404 orders404_5441 = true := by decide +kernel
noncomputable def orders405_5442 : Rules.Star.Rows := [[3, 4, 5, 15, 14, 17, 16], [16, 18, 19, 21, 20], [7, 8, 17, 12, 15], [5, 6, 7, 14, 12], [3, 12, 17, 9, 18, 13, 20], [8, 9, 16, 12, 14], [9, 10, 19, 13, 16], [10, 11, 21, 13, 18], [1, 2, 3, 16, 13, 21], [0, 1, 20, 13, 19, 11]]
theorem checkedRing405_5442 : ReverseStar.ringCheck adjRow405 orders405_5442 = true := by decide +kernel
noncomputable def orders406_5443 : Rules.Star.Rows := [[1, 16, 14, 15, 7, 20, 19], [9, 15, 14, 21, 10], [12, 16, 21, 13, 15], [7, 12, 14, 13, 9, 8], [0, 11, 21, 14, 12, 1], [3, 19, 18, 5, 4], [5, 17, 19, 20, 6], [1, 12, 20, 18, 17, 3, 2], [6, 18, 19, 12, 7], [10, 13, 14, 16, 11]]
theorem checkedRing406_5443 : ReverseStar.ringCheck adjRow406 orders406_5443 = true := by decide +kernel
noncomputable def orders407_5444 : Rules.Star.Rows := [[10, 11, 14, 16, 18], [7, 8, 9, 18, 16, 17], [5, 17, 16, 12, 11, 19, 21], [1, 2, 3, 20, 19], [12, 14, 17, 13, 18], [5, 6, 7, 13, 16, 14], [9, 10, 12, 16, 13], [0, 1, 15, 20, 21, 14, 11], [3, 4, 21, 19, 15], [4, 5, 14, 19, 20]]
theorem checkedRing407_5444 : ReverseStar.ringCheck adjRow407 orders407_5444 = true := by decide +kernel
noncomputable def orders408_5445 : Rules.Star.Rows := [[1, 2, 21, 20, 19, 15, 22], [6, 7, 8, 20, 21], [10, 11, 12, 22, 13, 19], [3, 4, 5, 17, 18], [5, 6, 21, 18, 16], [2, 3, 16, 17, 21], [8, 9, 10, 15, 13, 20], [8, 19, 13, 21, 14], [2, 18, 17, 6, 14, 20, 13], [0, 1, 13, 15, 12]]
theorem checkedRing408_5445 : ReverseStar.ringCheck adjRow408 orders408_5445 = true := by decide +kernel
noncomputable def orders409_5446 : Rules.Star.Rows := [[1, 15, 16, 19, 22], [1, 2, 17, 21, 15], [1, 14, 21, 18, 8, 16, 13], [8, 9, 10, 19, 13, 15], [2, 3, 4, 21, 14], [7, 8, 15, 21, 20], [10, 11, 12, 22, 13, 16], [5, 6, 7, 18, 21], [4, 5, 20, 18, 15, 14, 17], [0, 1, 13, 19, 12]]
theorem checkedRing409_5446 : ReverseStar.ringCheck adjRow409 orders409_5446 = true := by decide +kernel
noncomputable def orders410_5447 : Rules.Star.Rows := [[6, 7, 8, 20, 21], [1, 2, 21, 20, 22], [10, 11, 12, 22, 20, 19], [2, 3, 17, 18, 21], [3, 4, 5, 18, 16], [5, 6, 21, 16, 17], [8, 9, 10, 15, 20], [8, 19, 15, 22, 14, 21, 13], [2, 16, 18, 6, 13, 20, 14], [0, 1, 14, 20, 15, 12]]
theorem checkedRing410_5447 : ReverseStar.ringCheck adjRow410 orders410_5447 = true := by decide +kernel
noncomputable def orders411_5448 : Rules.Star.Rows := [[6, 7, 8, 14, 21], [8, 9, 20, 21, 13], [3, 4, 5, 20, 17, 22], [0, 1, 17, 19, 12], [1, 22, 15, 20, 18, 19, 16], [9, 10, 19, 17, 20], [10, 11, 12, 16, 17, 18], [5, 21, 14, 9, 18, 17, 15], [5, 6, 13, 14, 20], [1, 2, 3, 15, 17]]
theorem checkedRing411_5448 : ReverseStar.ringCheck adjRow411 orders411_5448 = true := by decide +kernel
noncomputable def orders412_5449 : Rules.Star.Rows := [[3, 17, 18, 7, 14, 15, 19], [7, 8, 9, 20, 15, 13], [11, 21, 19, 13, 14, 20], [4, 5, 6, 18, 17], [3, 4, 16, 18, 13], [6, 7, 13, 17, 16], [1, 2, 3, 13, 15, 21, 22], [9, 10, 11, 15, 14], [11, 12, 22, 19, 15], [0, 1, 19, 21, 12]]
theorem checkedRing412_5449 : ReverseStar.ringCheck adjRow412 orders412_5449 = true := by decide +kernel
noncomputable def orders413_5450 : Rules.Star.Rows := [[7, 8, 9, 20, 14], [6, 7, 13, 20, 17], [1, 19, 22, 21, 17, 16, 18], [10, 11, 12, 18, 15, 17], [6, 14, 20, 10, 16, 15, 21], [0, 1, 15, 16, 12], [1, 2, 3, 22, 15], [9, 10, 17, 14, 13], [4, 5, 6, 17, 15, 22], [3, 4, 21, 15, 19]]
theorem checkedRing413_5450 : ReverseStar.ringCheck adjRow413 orders413_5450 = true := by decide +kernel
noncomputable def orders414_5451 : Rules.Star.Rows := [[7, 8, 16, 21, 20], [0, 1, 22, 17, 19, 12], [2, 3, 4, 21, 16], [2, 15, 21, 13, 8, 17, 22], [8, 9, 18, 19, 14, 22, 16], [9, 10, 11, 19, 17], [11, 12, 14, 17, 18], [5, 6, 7, 13, 21], [4, 5, 20, 13, 16, 15], [1, 2, 16, 17, 14]]
theorem checkedRing414_5451 : ReverseStar.ringCheck adjRow414 orders414_5451 = true := by decide +kernel
noncomputable def orders416_5452 : Rules.Star.Rows := [[10, 11, 12, 15, 19, 16], [7, 8, 20, 21, 18], [0, 1, 19, 13, 12], [9, 10, 13, 19, 17], [2, 22, 21, 20, 9, 16, 19], [5, 6, 7, 14, 21], [1, 2, 17, 16, 13, 15], [8, 9, 17, 21, 14], [4, 5, 18, 14, 20, 17, 22], [2, 3, 4, 21, 17]]
theorem checkedRing416_5452 : ReverseStar.ringCheck adjRow416 orders416_5452 = true := by decide +kernel
noncomputable def orders417_5453 : Rules.Star.Rows := [[11, 12, 22, 15, 18, 16, 20], [2, 3, 19, 21, 18], [1, 2, 18, 13, 22], [8, 9, 20, 13, 18], [5, 6, 7, 21, 19], [2, 14, 21, 8, 16, 13, 15], [3, 4, 5, 17, 21, 14], [9, 10, 11, 13, 16], [7, 8, 18, 14, 19, 17], [0, 1, 15, 13, 12]]
theorem checkedRing417_5453 : ReverseStar.ringCheck adjRow417 orders417_5453 = true := by decide +kernel
noncomputable def orders418_5454 : Rules.Star.Rows := [[8, 9, 10, 21, 20, 15], [4, 5, 18, 19, 15], [1, 2, 3, 16, 17], [4, 13, 19, 8, 12, 20, 16], [3, 4, 15, 20, 22, 17, 14], [0, 1, 14, 16, 22, 11], [5, 6, 7, 19, 13], [7, 8, 15, 13, 18], [12, 21, 22, 16, 15], [10, 11, 22, 20, 12], [11, 17, 16, 20, 21]]
theorem checkedRing418_5454 : ReverseStar.ringCheck adjRow418 orders418_5454 = true := by decide +kernel
noncomputable def orders419_5455 : Rules.Star.Rows := [[10, 11, 12, 19, 17], [0, 1, 16, 15, 19, 12], [3, 4, 20, 19, 14, 16], [1, 2, 3, 15, 14], [9, 10, 13, 19, 18], [8, 9, 17, 19, 20], [12, 14, 15, 20, 18, 17, 13], [4, 22, 21, 8, 18, 19, 15], [7, 8, 20, 22, 23], [4, 5, 23, 21, 20], [5, 6, 7, 21, 22]]
theorem checkedRing419_5455 : ReverseStar.ringCheck adjRow419 orders419_5455 = true := by decide +kernel
noncomputable def orders420_5456 : Rules.Star.Rows := [[5, 6, 7, 15, 13], [4, 5, 12, 15, 14, 16], [13, 15, 17, 18, 16], [7, 8, 9, 17, 14, 13, 12], [2, 3, 4, 13, 14, 18], [9, 10, 11, 19, 18, 14, 15], [1, 2, 16, 14, 17, 19], [0, 1, 18, 17, 11]]
theorem checkedRing420_5456 : ReverseStar.ringCheck adjRow420 orders420_5456 = true := by decide +kernel
noncomputable def orders421_5457 : Rules.Star.Rows := [[2, 3, 4, 13, 14, 16], [4, 5, 6, 17, 14, 12], [12, 13, 17, 18, 16], [8, 9, 10, 18, 17], [1, 2, 12, 14, 18, 19], [6, 7, 8, 15, 18, 14, 13], [10, 11, 19, 16, 14, 17, 15], [0, 1, 16, 18, 11]]
theorem checkedRing421_5457 : ReverseStar.ringCheck adjRow421 orders421_5457 = true := by decide +kernel
noncomputable def orders422_5458 : Rules.Star.Rows := [[9, 10, 11, 18, 17, 13, 14], [4, 5, 15, 14, 12, 17, 16], [7, 8, 9, 12, 13, 15], [5, 6, 7, 14, 13], [2, 3, 4, 13, 17, 19], [12, 18, 19, 16, 13], [0, 1, 19, 17, 12, 11], [1, 2, 16, 17, 18]]
theorem checkedRing422_5458 : ReverseStar.ringCheck adjRow422 orders422_5458 = true := by decide +kernel
noncomputable def orders423_5459 : Rules.Star.Rows := [[7, 8, 9, 18, 17, 16, 14], [3, 4, 5, 14, 16], [5, 6, 7, 12, 16, 13], [0, 1, 19, 17, 18, 11], [2, 3, 13, 14, 12, 17, 19], [12, 18, 15, 19, 16], [9, 10, 11, 15, 17, 12], [1, 2, 16, 17, 15]]
theorem checkedRing423_5459 : ReverseStar.ringCheck adjRow423 orders423_5459 = true := by decide +kernel
noncomputable def orders424_5460 : Rules.Star.Rows := [[8, 15, 14, 20, 18, 16, 19], [10, 11, 12, 20, 13, 15], [8, 9, 10, 14, 13], [3, 4, 5, 17, 19, 13, 18], [5, 6, 7, 19, 16], [1, 2, 3, 16, 13, 20], [7, 8, 13, 16, 17], [0, 1, 18, 13, 14, 12]]
theorem checkedRing424_5460 : ReverseStar.ringCheck adjRow424 orders424_5460 = true := by decide +kernel
noncomputable def orders425_5461 : Rules.Star.Rows := [[5, 6, 7, 12, 14, 18, 16], [7, 8, 9, 14, 11], [1, 2, 3, 16, 19, 15], [9, 10, 17, 18, 11, 12], [0, 1, 13, 19, 17, 10], [3, 4, 5, 11, 18, 19, 13], [10, 15, 19, 18, 14], [11, 14, 17, 19, 16], [13, 16, 18, 17, 15]]
theorem checkedRing425_5461 : ReverseStar.ringCheck adjRow425 orders425_5461 = true := by decide +kernel
noncomputable def orders426_5462 : Rules.Star.Rows := [[4, 5, 6, 13, 14], [8, 9, 10, 17, 18, 13], [6, 7, 8, 12, 18, 14, 11], [3, 4, 11, 13, 18, 19, 15], [1, 2, 3, 14, 19, 16], [0, 1, 15, 19, 17, 10], [10, 16, 19, 18, 12], [12, 17, 19, 14, 13], [14, 18, 17, 16, 15]]
theorem checkedRing426_5462 : ReverseStar.ringCheck adjRow426 orders426_5462 = true := by decide +kernel
noncomputable def orders427_5463 : Rules.Star.Rows := [[13, 15, 16, 14, 19, 18], [8, 15, 12, 18, 10, 9], [3, 19, 12, 16, 17, 5, 4], [7, 16, 12, 13, 8], [7, 17, 14, 12, 15], [5, 14, 16, 7, 6], [10, 13, 12, 19, 20, 11], [1, 20, 18, 12, 14, 3, 2], [0, 11, 18, 19, 1]]
theorem checkedRing427_5463 : ReverseStar.ringCheck adjRow427 orders427_5463 = true := by decide +kernel
noncomputable def orders428_5464 : Rules.Star.Rows := [[13, 14, 15, 19, 20, 16], [8, 14, 12, 16, 9], [8, 17, 15, 12, 13], [5, 18, 19, 12, 14, 17, 6], [9, 13, 12, 20, 11, 10], [6, 15, 14, 8, 7], [3, 19, 15, 5, 4], [1, 20, 12, 15, 18, 3, 2], [0, 11, 16, 12, 19, 1]]
theorem checkedRing428_5464 : ReverseStar.ringCheck adjRow428 orders428_5464 = true := by decide +kernel
noncomputable def orders429_5465 : Rules.Star.Rows := [[6, 7, 18, 13, 17], [12, 18, 19, 14, 16, 17], [1, 2, 15, 16, 13, 19, 20], [2, 3, 4, 16, 14], [4, 17, 13, 14, 15], [4, 5, 6, 12, 13, 16], [7, 8, 9, 19, 13, 12], [9, 10, 11, 20, 14, 13, 18], [0, 1, 14, 19, 11]]
theorem checkedRing429_5465 : ReverseStar.ringCheck adjRow429 orders429_5465 = true := by decide +kernel
noncomputable def orders430_5466 : Rules.Star.Rows := [[8, 13, 18, 15, 14, 17], [7, 19, 18, 12, 8], [12, 15, 20, 16, 17], [1, 20, 14, 12, 18, 3, 2], [9, 17, 14, 20, 11, 10], [8, 12, 14, 16, 9], [3, 15, 12, 13, 19, 5, 4], [5, 18, 13, 7, 6], [0, 11, 16, 14, 15, 1]]
theorem checkedRing430_5466 : ReverseStar.ringCheck adjRow430 orders430_5466 = true := by decide +kernel
noncomputable def orders431_5467 : Rules.Star.Rows := [[7, 8, 9, 20, 17, 15, 14], [1, 2, 3, 15, 17, 19], [6, 7, 12, 15, 16], [3, 4, 16, 14, 12, 17, 13], [4, 5, 6, 14, 15], [12, 20, 18, 19, 13, 15], [10, 11, 19, 17, 20], [0, 1, 13, 17, 18, 11], [9, 10, 18, 17, 12]]
theorem checkedRing431_5467 : ReverseStar.ringCheck adjRow431 orders431_5467 = true := by decide +kernel
noncomputable def orders432_5468 : Rules.Star.Rows := [[9, 10, 11, 20, 16, 15, 14], [6, 7, 8, 14, 15], [8, 9, 12, 15, 13], [5, 6, 13, 14, 12, 16, 17], [12, 20, 19, 18, 17, 15], [3, 4, 5, 15, 16, 18], [2, 3, 17, 16, 19], [1, 2, 18, 16, 20], [0, 1, 19, 16, 12, 11]]
theorem checkedRing432_5468 : ReverseStar.ringCheck adjRow432 orders432_5468 = true := by decide +kernel
noncomputable def orders433_5469 : Rules.Star.Rows := [[7, 8, 9, 13, 19, 17, 16], [9, 10, 11, 20, 19, 12], [2, 3, 17, 19, 15], [1, 2, 14, 19, 20], [6, 7, 12, 17, 18], [3, 4, 18, 16, 12, 19, 14], [4, 5, 6, 16, 17], [12, 13, 20, 15, 14, 17], [0, 1, 15, 19, 13, 11]]
theorem checkedRing433_5469 : ReverseStar.ringCheck adjRow433 orders433_5469 = true := by decide +kernel
noncomputable def orders434_5470 : Rules.Star.Rows := [[13, 14, 16, 17, 15], [3, 4, 14, 12, 15, 20, 18], [4, 5, 6, 19, 16, 12, 13], [10, 11, 20, 13, 12, 17], [8, 9, 17, 12, 14, 19], [9, 10, 15, 12, 16], [1, 2, 3, 13, 20], [6, 7, 8, 16, 14], [0, 1, 18, 13, 15, 11]]
theorem checkedRing434_5470 : ReverseStar.ringCheck adjRow434 orders434_5470 = true := by decide +kernel
noncomputable def orders435_5471 : Rules.Star.Rows := [[7, 8, 9, 17, 15, 14, 19], [1, 2, 16, 15, 17, 20], [3, 18, 19, 12, 15, 16], [12, 17, 13, 16, 14], [2, 3, 14, 15, 13], [9, 10, 11, 20, 13, 15, 12], [3, 4, 5, 19, 14], [5, 6, 7, 12, 14, 18], [0, 1, 13, 17, 11]]
theorem checkedRing435_5471 : ReverseStar.ringCheck adjRow435 orders435_5471 = true := by decide +kernel
noncomputable def orders436_5472 : Rules.Star.Rows := [[7, 8, 9, 16, 18, 19], [5, 6, 19, 18, 14], [4, 5, 13, 18, 17, 20], [0, 1, 17, 16, 11], [9, 10, 11, 15, 17, 18, 12], [1, 2, 20, 14, 18, 16, 15], [12, 16, 17, 14, 13, 19], [6, 7, 12, 18, 13], [2, 3, 4, 14, 17]]
theorem checkedRing436_5472 : ReverseStar.ringCheck adjRow436 orders436_5472 = true := by decide +kernel
noncomputable def orders437_5473 : Rules.Star.Rows := [[9, 10, 11, 20, 13, 14, 19], [1, 2, 17, 14, 12, 20], [12, 13, 17, 15, 16, 18, 19], [3, 4, 16, 14, 17], [4, 5, 18, 14, 15], [2, 3, 15, 14, 13], [5, 6, 7, 19, 14, 16], [7, 8, 9, 12, 14, 18], [0, 1, 13, 12, 11]]
theorem checkedRing437_5473 : ReverseStar.ringCheck adjRow437 orders437_5473 = true := by decide +kernel
noncomputable def orders438_5474 : Rules.Star.Rows := [[13, 14, 19, 18, 17, 16, 15], [3, 4, 14, 12, 15], [4, 5, 6, 19, 12, 13], [2, 3, 13, 12, 16], [1, 2, 15, 12, 17, 20], [9, 10, 11, 20, 16, 12, 18], [7, 8, 9, 17, 12, 19], [6, 7, 18, 12, 14], [0, 1, 16, 17, 11]]
theorem checkedRing438_5474 : ReverseStar.ringCheck adjRow438 orders438_5474 = true := by decide +kernel
noncomputable def orders439_5475 : Rules.Star.Rows := [[9, 17, 13, 14, 19], [12, 17, 15, 16, 14], [1, 20, 19, 12, 13, 16, 2], [6, 18, 16, 13, 17, 7], [2, 14, 13, 15, 18, 4, 3], [7, 15, 13, 12, 9, 8], [4, 16, 15, 6, 5], [9, 12, 14, 20, 11, 10], [0, 11, 19, 14, 1]]
theorem checkedRing439_5475 : ReverseStar.ringCheck adjRow439 orders439_5475 = true := by decide +kernel
noncomputable def orders440_5476 : Rules.Star.Rows := [[8, 9, 14, 15, 13], [7, 8, 12, 15, 16], [9, 10, 11, 20, 19, 15, 12], [12, 14, 19, 18, 16, 13], [5, 6, 7, 13, 15, 18], [2, 3, 4, 18, 19], [4, 5, 16, 15, 19, 17], [1, 2, 17, 18, 15, 14, 20], [0, 1, 19, 14, 11]]
theorem checkedRing440_5476 : ReverseStar.ringCheck adjRow440 orders440_5476 = true := by decide +kernel
noncomputable def orders441_5477 : Rules.Star.Rows := [[4, 5, 15, 14, 17], [6, 7, 16, 14, 15], [12, 15, 13, 16, 19, 18, 17], [5, 6, 13, 14, 12], [7, 8, 9, 19, 14, 13], [2, 3, 4, 12, 14, 18], [1, 2, 17, 14, 19, 20], [9, 10, 11, 20, 18, 14, 16], [0, 1, 18, 19, 11]]
theorem checkedRing441_5477 : ReverseStar.ringCheck adjRow441 orders441_5477 = true := by decide +kernel
noncomputable def orders442_5478 : Rules.Star.Rows := [[5, 6, 17, 14, 13], [3, 4, 5, 12, 14, 16], [12, 17, 19, 20, 15, 16, 13], [1, 2, 16, 14, 20], [2, 3, 13, 14, 15], [6, 7, 8, 18, 19, 14, 12], [8, 9, 10, 19, 17], [10, 11, 20, 14, 17, 18], [0, 1, 15, 14, 19, 11]]
theorem checkedRing442_5478 : ReverseStar.ringCheck adjRow442 orders442_5478 = true := by decide +kernel
noncomputable def orders443_5479 : Rules.Star.Rows := [[13, 17, 15, 16, 14, 19, 18], [8, 9, 17, 12, 18], [4, 5, 6, 19, 12, 16], [1, 2, 16, 12, 17, 20], [2, 3, 4, 14, 12, 15], [9, 10, 11, 20, 15, 12, 13], [7, 8, 13, 12, 19], [6, 7, 18, 12, 14], [0, 1, 15, 17, 11]]
theorem checkedRing443_5479 : ReverseStar.ringCheck adjRow443 orders443_5479 = true := by decide +kernel
noncomputable def orders444_5480 : Rules.Star.Rows := [[8, 9, 10, 19, 13, 16], [12, 19, 14, 17, 16], [4, 5, 6, 17, 13, 19, 15], [3, 4, 14, 19, 20, 18], [7, 8, 12, 13, 17], [6, 7, 16, 13, 14], [1, 2, 3, 15, 20], [10, 11, 20, 15, 14, 13, 12], [0, 1, 18, 15, 19, 11]]
theorem checkedRing444_5480 : ReverseStar.ringCheck adjRow444 orders444_5480 = true := by decide +kernel
noncomputable def orders445_5481 : Rules.Star.Rows := [[6, 7, 8, 14, 16, 17], [3, 4, 17, 19, 20, 18], [8, 9, 15, 16, 12], [9, 10, 19, 16, 14], [12, 14, 15, 19, 17], [4, 5, 6, 12, 16, 19, 13], [1, 2, 3, 13, 20], [10, 11, 20, 13, 17, 16, 15], [0, 1, 18, 13, 19, 11]]
theorem checkedRing445_5481 : ReverseStar.ringCheck adjRow445 orders445_5481 = true := by decide +kernel
noncomputable def orders446_5482 : Rules.Star.Rows := [[8, 9, 18, 16, 13, 19, 14], [12, 16, 17, 15, 19], [6, 7, 8, 12, 19], [2, 3, 4, 19, 13, 17], [1, 17, 13, 12, 18, 20], [1, 2, 15, 13, 16], [9, 10, 11, 20, 16, 12], [4, 5, 6, 14, 12, 13, 15], [0, 1, 16, 18, 11]]
theorem checkedRing446_5482 : ReverseStar.ringCheck adjRow446 orders446_5482 = true := by decide +kernel
noncomputable def orders447_5483 : Rules.Star.Rows := [[6, 7, 18, 19, 14], [9, 15, 17, 20, 16, 19, 18], [4, 5, 6, 12, 19, 16], [9, 10, 11, 17, 13], [2, 3, 4, 14, 19, 13, 20], [0, 1, 20, 13, 15, 11], [7, 8, 9, 13, 19, 12], [12, 18, 13, 16, 14], [1, 2, 16, 13, 17]]
theorem checkedRing447_5483 : ReverseStar.ringCheck adjRow447 orders447_5483 = true := by decide +kernel
end DFlat.Cartwheel.Cover
