import ReverseStar
import AdjProbeRows24
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders1536_2455 : Rules.Star.Rows := [[7, 8, 9, 20, 19], [17, 21, 23, 26, 22, 19, 18], [11, 12, 13, 25, 21, 16, 18], [11, 17, 16, 19, 20], [6, 7, 15, 20, 18, 16, 22], [9, 10, 11, 18, 19, 15], [16, 17, 25, 24, 23], [4, 5, 6, 19, 16, 26], [1, 2, 3, 26, 16, 21, 24], [0, 1, 23, 21, 25, 14], [13, 14, 24, 21, 17], [3, 4, 22, 16, 23]]
theorem checkedRing1536_2455 : ReverseStar.ringCheck adjRow1536 orders1536_2455 = true := by decide +kernel
noncomputable def orders1537_2456 : Rules.Star.Rows := [[6, 7, 8, 23, 21], [17, 19, 26, 24, 25, 18, 21], [16, 21, 23, 22, 19], [3, 4, 5, 21, 16, 25], [13, 26, 16, 17, 22], [9, 10, 11, 22, 23], [5, 6, 15, 23, 17, 16, 18], [11, 12, 13, 19, 17, 23, 20], [8, 9, 20, 22, 17, 21, 15], [0, 1, 25, 16, 26, 14], [1, 2, 3, 18, 16, 24], [13, 14, 24, 16, 19]]
theorem checkedRing1537_2456 : ReverseStar.ringCheck adjRow1537 orders1537_2456 = true := by decide +kernel
noncomputable def orders1538_2457 : Rules.Star.Rows := [[3, 4, 25, 16, 21, 17, 18], [6, 7, 19, 22, 21, 15, 25], [15, 21, 23, 20, 24, 26, 18], [1, 2, 3, 15, 17, 26], [7, 8, 9, 22, 16], [11, 12, 13, 24, 17, 23], [15, 16, 22, 23, 17], [9, 10, 11, 23, 21, 16, 19], [11, 20, 17, 21, 22], [13, 14, 26, 17, 20], [4, 5, 6, 16, 15], [0, 1, 18, 17, 24, 14]]
theorem checkedRing1538_2457 : ReverseStar.ringCheck adjRow1538 orders1538_2457 = true := by decide +kernel
noncomputable def orders1539_2458 : Rules.Star.Rows := [[9, 10, 11, 25, 26, 18, 17], [8, 9, 16, 18, 20], [16, 26, 24, 19, 21, 20, 17], [1, 2, 21, 18, 24, 27], [6, 7, 8, 17, 18, 21, 22], [2, 23, 22, 20, 18, 19], [4, 5, 6, 20, 21, 23], [2, 3, 4, 22, 21], [13, 14, 15, 27, 19, 18, 26], [11, 12, 13, 26, 16], [13, 24, 18, 16, 25], [0, 1, 19, 24, 15]]
theorem checkedRing1539_2458 : ReverseStar.ringCheck adjRow1539 orders1539_2458 = true := by decide +kernel
noncomputable def orders1540_2459 : Rules.Star.Rows := [[13, 14, 15, 25, 17, 19, 21], [16, 25, 27, 22, 18, 19], [4, 5, 6, 23, 19, 17, 22], [8, 20, 21, 16, 17, 18, 23], [8, 9, 10, 26, 24, 21, 19], [13, 16, 19, 20, 24], [2, 3, 4, 18, 17, 27], [6, 7, 8, 19, 18], [12, 13, 21, 20, 26], [0, 1, 27, 17, 16, 15], [10, 11, 12, 24, 20], [1, 2, 22, 17, 25]]
theorem checkedRing1540_2459 : ReverseStar.ringCheck adjRow1540 orders1540_2459 = true := by decide +kernel
noncomputable def orders1541_2460 : Rules.Star.Rows := [[3, 4, 5, 20, 18, 22, 21], [8, 9, 10, 26, 22, 18], [7, 8, 17, 22, 16, 20], [12, 13, 14, 23, 21, 26], [5, 6, 7, 18, 16], [3, 16, 22, 26, 19, 23, 24], [16, 18, 17, 26, 21], [14, 15, 27, 25, 24, 21, 19], [2, 3, 21, 23, 25], [1, 2, 24, 23, 27], [10, 11, 12, 19, 21, 22, 17], [0, 1, 25, 23, 15]]
theorem checkedRing1541_2460 : ReverseStar.ringCheck adjRow1541 orders1541_2460 = true := by decide +kernel
noncomputable def orders1542_2461 : Rules.Star.Rows := [[10, 11, 12, 26, 20, 25], [13, 14, 15, 27, 18, 20, 26], [1, 2, 22, 19, 20, 17, 27], [4, 5, 21, 20, 18, 22], [16, 26, 17, 18, 19, 21, 25], [5, 6, 23, 24, 25, 20, 19], [2, 3, 4, 19, 18], [6, 7, 8, 24, 21], [8, 9, 25, 21, 23], [9, 10, 16, 20, 21, 24], [12, 13, 17, 20, 16], [0, 1, 18, 17, 15]]
theorem checkedRing1542_2461 : ReverseStar.ringCheck adjRow1542 orders1542_2461 = true := by decide +kernel
noncomputable def orders1543_2462 : Rules.Star.Rows := [[6, 7, 8, 17, 25], [8, 9, 19, 25, 16], [4, 5, 6, 25, 23, 20, 21], [9, 10, 11, 26, 25, 17], [18, 23, 24, 22, 21], [2, 3, 4, 18, 20, 22], [1, 2, 21, 20, 24, 27], [12, 13, 24, 20, 18, 25, 26], [13, 14, 15, 27, 22, 20, 23], [6, 16, 17, 19, 26, 23, 18], [11, 12, 23, 25, 19], [0, 1, 22, 24, 15]]
theorem checkedRing1543_2462 : ReverseStar.ringCheck adjRow1543 orders1543_2462 = true := by decide +kernel
noncomputable def orders1544_2463 : Rules.Star.Rows := [[17, 19, 20, 18, 26], [4, 22, 19, 16, 26, 6, 5], [8, 26, 16, 20, 10, 9], [2, 27, 21, 20, 16, 17, 22], [10, 18, 16, 19, 21, 12, 11], [12, 20, 19, 27, 25, 24, 23], [2, 19, 17, 4, 3], [12, 21, 24, 14, 13], [14, 23, 21, 25, 15], [0, 15, 24, 21, 27, 1], [6, 17, 16, 18, 8, 7], [1, 25, 21, 19, 2]]
theorem checkedRing1544_2463 : ReverseStar.ringCheck adjRow1544 orders1544_2463 = true := by decide +kernel
noncomputable def orders1545_2464 : Rules.Star.Rows := [[10, 11, 12, 19, 17, 26], [16, 19, 20, 25, 18, 22, 26], [6, 7, 22, 17, 25], [12, 13, 21, 20, 17, 16], [2, 24, 25, 17, 19, 21, 23], [13, 14, 15, 27, 23, 20, 19], [7, 8, 26, 17, 18], [1, 2, 20, 21, 27], [2, 3, 4, 25, 20], [4, 5, 6, 18, 17, 20, 24], [8, 9, 10, 16, 17, 22], [0, 1, 23, 21, 15]]
theorem checkedRing1545_2464 : ReverseStar.ringCheck adjRow1545 orders1545_2464 = true := by decide +kernel
noncomputable def orders1546_2465 : Rules.Star.Rows := [[11, 12, 22, 26, 25], [4, 5, 6, 18, 26, 23, 27], [6, 7, 8, 19, 26, 17], [8, 9, 25, 26, 18], [1, 2, 23, 24, 21], [0, 1, 20, 24, 15], [12, 13, 24, 23, 26, 16], [2, 27, 17, 26, 22, 24, 20], [13, 14, 15, 21, 20, 23, 22], [9, 10, 11, 16, 26, 19], [16, 22, 23, 17, 18, 19, 25], [2, 3, 4, 17, 23]]
theorem checkedRing1546_2465 : ReverseStar.ringCheck adjRow1546 orders1546_2465 = true := by decide +kernel
noncomputable def orders1547_2466 : Rules.Star.Rows := [[9, 10, 18, 19, 26], [12, 23, 17, 25, 18], [1, 2, 24, 25, 16, 23, 22], [10, 11, 12, 16, 25, 19, 15], [15, 18, 25, 20, 26], [7, 8, 26, 19, 25, 21], [6, 7, 20, 25, 24, 27], [0, 1, 17, 23, 14], [12, 13, 14, 22, 17, 16], [2, 3, 4, 27, 21, 25, 17], [16, 17, 24, 21, 20, 19, 18], [8, 9, 15, 19, 20], [4, 5, 6, 21, 24]]
theorem checkedRing1547_2466 : ReverseStar.ringCheck adjRow1547 orders1547_2466 = true := by decide +kernel
noncomputable def orders1548_2467 : Rules.Star.Rows := [[8, 9, 10, 20, 22], [13, 14, 15, 18, 24, 25], [0, 1, 28, 24, 17, 15], [10, 11, 25, 24, 23, 26, 20], [10, 19, 26, 22, 16], [4, 5, 6, 22, 26], [6, 7, 8, 16, 20, 26, 21], [3, 26, 19, 24, 27], [17, 18, 28, 27, 23, 19, 25], [11, 12, 13, 17, 24, 19], [3, 4, 21, 22, 20, 19, 23], [2, 3, 23, 24, 28], [1, 2, 27, 24, 18]]
theorem checkedRing1548_2467 : ReverseStar.ringCheck adjRow1548 orders1548_2467 = true := by decide +kernel
noncomputable def orders1549_2468 : Rules.Star.Rows := [[12, 13, 21, 17, 18], [7, 8, 19, 18, 16, 21, 20], [10, 11, 12, 16, 17, 19], [8, 9, 10, 18, 17], [6, 7, 17, 21, 22, 24, 23], [13, 14, 25, 22, 20, 17, 16], [20, 21, 25, 26, 24], [4, 5, 6, 20, 24], [3, 4, 23, 20, 22, 26], [14, 15, 28, 27, 26, 22, 21], [2, 3, 24, 22, 25, 27], [1, 2, 26, 25, 28], [0, 1, 27, 25, 15]]
theorem checkedRing1549_2468 : ReverseStar.ringCheck adjRow1549 orders1549_2468 = true := by decide +kernel
noncomputable def orders1550_2469 : Rules.Star.Rows := [[18, 21, 27, 22, 23], [8, 25, 24, 20, 10, 9], [4, 21, 16, 23, 19, 6, 5], [6, 18, 23, 24, 25], [10, 17, 24, 12, 11], [3, 27, 16, 18, 4], [14, 23, 16, 27, 26, 28, 15], [13, 24, 19, 18, 16, 22, 14], [12, 20, 17, 25, 19, 23, 13], [6, 19, 24, 17, 8, 7], [1, 28, 22, 27, 3, 2], [3, 26, 22, 16, 21], [0, 15, 22, 26, 1]]
theorem checkedRing1550_2469 : ReverseStar.ringCheck adjRow1550 orders1550_2469 = true := by decide +kernel
noncomputable def orders1551_2470 : Rules.Star.Rows := [[1, 2, 24, 17, 18, 19, 28], [12, 18, 16, 24, 23], [12, 13, 19, 16, 17], [13, 14, 15, 28, 16, 18], [8, 9, 10, 23, 22, 26], [3, 4, 25, 27, 26, 22, 24], [20, 23, 24, 21, 26], [10, 11, 12, 17, 24, 22, 20], [2, 3, 21, 22, 23, 17, 16], [4, 5, 6, 27, 21], [8, 20, 22, 21, 27], [6, 7, 8, 26, 21, 25], [0, 1, 16, 19, 15]]
theorem checkedRing1551_2470 : ReverseStar.ringCheck adjRow1551 orders1551_2470 = true := by decide +kernel
noncomputable def orders1552_2471 : Rules.Star.Rows := [[11, 12, 27, 26, 22], [4, 5, 6, 25, 20], [13, 14, 15, 28, 24, 27], [9, 22, 21, 20, 23], [3, 4, 17, 25, 23, 19, 21], [2, 3, 20, 19, 22, 26, 24], [9, 10, 11, 16, 26, 21, 19], [8, 9, 19, 20, 25], [1, 2, 21, 26, 27, 18, 28], [6, 7, 8, 23, 20, 17], [16, 27, 24, 21, 22], [12, 13, 18, 24, 26, 16], [0, 1, 24, 18, 15]]
theorem checkedRing1552_2471 : ReverseStar.ringCheck adjRow1552 orders1552_2471 = true := by decide +kernel
noncomputable def orders1553_2472 : Rules.Star.Rows := [[7, 8, 28, 27, 19, 17], [6, 7, 16, 19, 18, 24], [2, 3, 4, 24, 17, 19, 25], [16, 27, 26, 20, 25, 18, 17], [12, 13, 23, 25, 19, 26], [9, 10, 26, 27, 28], [0, 1, 25, 23, 15], [13, 14, 15, 22, 25, 20], [4, 5, 6, 17, 18], [1, 2, 18, 19, 20, 23, 22], [10, 11, 12, 20, 19, 27, 21], [16, 28, 21, 26, 19], [8, 9, 21, 27, 16]]
theorem checkedRing1553_2472 : ReverseStar.ringCheck adjRow1553 orders1553_2472 = true := by decide +kernel
noncomputable def orders1554_2473 : Rules.Star.Rows := [[4, 5, 6, 22, 20, 17, 23], [16, 20, 19, 18, 25, 24, 23], [17, 19, 28, 26, 25], [9, 10, 28, 18, 17, 20], [8, 9, 19, 17, 16, 22], [1, 2, 3, 23, 24, 27], [6, 7, 8, 20, 16], [3, 4, 16, 17, 24, 21], [14, 15, 27, 21, 23, 17, 25], [12, 13, 14, 24, 17, 18, 26], [11, 12, 25, 18, 28], [0, 1, 21, 24, 15], [10, 11, 26, 18, 19]]
theorem checkedRing1554_2473 : ReverseStar.ringCheck adjRow1554 orders1554_2473 = true := by decide +kernel
noncomputable def orders1555_2474 : Rules.Star.Rows := [[1, 22, 19, 18, 15, 24, 25], [14, 18, 23, 16, 24], [8, 9, 10, 17, 24, 15, 23], [10, 11, 12, 24, 16], [14, 19, 20, 23, 15], [3, 4, 21, 20, 18, 14, 22], [6, 7, 8, 23, 18, 19, 21], [4, 5, 6, 20, 19], [1, 2, 3, 19, 14], [8, 16, 15, 18, 20], [12, 13, 25, 14, 15, 16, 17], [0, 1, 14, 24, 13]]
theorem checkedRing1555_2474 : ReverseStar.ringCheck adjRow1555 orders1555_2474 = true := by decide +kernel
noncomputable def orders1556_2475 : Rules.Star.Rows := [[4, 5, 22, 23, 25, 24, 21], [0, 1, 24, 17, 14], [12, 13, 14, 16, 24, 25, 20], [7, 8, 9, 19, 22], [9, 10, 23, 22, 18], [12, 17, 25, 23, 26], [2, 3, 4, 15, 24], [5, 6, 7, 18, 19, 23, 15], [10, 26, 20, 25, 15, 22, 19], [1, 2, 21, 15, 25, 17, 16], [15, 23, 20, 17, 24], [10, 11, 12, 20, 23]]
theorem checkedRing1556_2475 : ReverseStar.ringCheck adjRow1556 orders1556_2475 = true := by decide +kernel
noncomputable def orders1557_2476 : Rules.Star.Rows := [[0, 1, 22, 18, 14], [8, 9, 10, 26, 20, 19, 23], [5, 6, 7, 23, 21, 25, 24], [12, 13, 14, 15, 22, 19, 20], [16, 20, 18, 22, 23], [12, 18, 19, 16, 26], [2, 25, 17, 23, 22], [1, 2, 21, 23, 19, 18, 15], [7, 8, 16, 19, 22, 21, 17], [3, 4, 5, 17, 25], [2, 3, 24, 17, 21], [10, 11, 12, 20, 16]]
theorem checkedRing1557_2476 : ReverseStar.ringCheck adjRow1557 orders1557_2476 = true := by decide +kernel
noncomputable def orders1558_2477 : Rules.Star.Rows := [[10, 11, 12, 16, 25], [12, 21, 18, 25, 15], [0, 1, 19, 21, 14], [16, 21, 19, 20, 25], [1, 2, 22, 20, 18, 21, 17], [8, 25, 18, 19, 22, 23, 24], [12, 13, 14, 17, 19, 18, 16], [2, 3, 23, 20, 19], [3, 4, 5, 26, 24, 20, 22], [7, 8, 20, 23, 26], [8, 9, 10, 15, 16, 18, 20], [5, 6, 7, 24, 23]]
theorem checkedRing1558_2477 : ReverseStar.ringCheck adjRow1558 orders1558_2477 = true := by decide +kernel
noncomputable def orders1559_2478 : Rules.Star.Rows := [[2, 3, 4, 25, 26], [8, 9, 19, 18, 23, 26, 22], [14, 15, 27, 23, 17, 19, 20], [9, 10, 11, 24, 20, 18, 17], [13, 14, 18, 19, 24], [6, 7, 8, 22, 25], [8, 17, 26, 25, 21], [1, 26, 17, 18, 27], [11, 12, 13, 20, 19], [4, 5, 6, 21, 22, 26, 16], [1, 2, 16, 25, 22, 17, 23], [0, 1, 23, 18, 15]]
theorem checkedRing1559_2478 : ReverseStar.ringCheck adjRow1559 orders1559_2478 = true := by decide +kernel
noncomputable def orders1560_2479 : Rules.Star.Rows := [[7, 8, 25, 16, 22, 21], [10, 11, 12, 17, 22, 15, 25], [12, 13, 14, 23, 18, 22, 16], [1, 19, 22, 17, 23], [1, 2, 3, 24, 20, 22, 18], [19, 24, 26, 21, 22], [5, 6, 7, 15, 22, 20, 26], [15, 16, 17, 18, 19, 20, 21], [0, 1, 18, 17, 14], [3, 4, 26, 20, 19], [8, 9, 10, 16, 15], [4, 5, 21, 20, 24]]
theorem checkedRing1560_2479 : ReverseStar.ringCheck adjRow1560 orders1560_2479 = true := by decide +kernel
noncomputable def orders1561_2480 : Rules.Star.Rows := [[0, 1, 27, 17, 15], [14, 15, 16, 27, 19], [5, 6, 7, 21, 26], [12, 13, 14, 17, 27, 22], [7, 8, 9, 28, 23, 24, 21], [7, 20, 24, 26, 18], [12, 19, 27, 25, 23], [11, 12, 22, 25, 24, 20, 28], [20, 23, 25, 26, 21], [2, 3, 26, 24, 23, 22, 27], [3, 4, 5, 18, 21, 24, 25], [1, 2, 25, 22, 19, 17, 16], [9, 10, 11, 23, 20]]
theorem checkedRing1561_2480 : ReverseStar.ringCheck adjRow1561 orders1561_2480 = true := by decide +kernel
noncomputable def orders1562_2481 : Rules.Star.Rows := [[9, 10, 11, 17, 18, 23, 24], [11, 12, 13, 20, 18, 16], [16, 17, 20, 19, 21, 25, 23], [1, 2, 22, 21, 18, 20, 27], [13, 14, 15, 27, 19, 18, 17], [4, 25, 18, 19, 22], [2, 3, 4, 21, 19], [16, 18, 25, 26, 24], [8, 9, 16, 23, 26], [4, 5, 6, 26, 23, 18, 21], [6, 7, 8, 24, 23, 25], [0, 1, 19, 20, 15]]
theorem checkedRing1562_2481 : ReverseStar.ringCheck adjRow1562 orders1562_2481 = true := by decide +kernel
noncomputable def orders1563_2482 : Rules.Star.Rows := [[6, 7, 8, 23, 24, 22, 21], [4, 5, 21, 22, 26], [9, 10, 11, 19, 23], [11, 12, 13, 20, 24, 23, 18], [13, 14, 15, 27, 25, 24, 19], [5, 6, 16, 22, 17], [16, 24, 26, 17, 21], [8, 9, 18, 19, 24, 16], [16, 23, 19, 20, 25, 26, 22], [1, 2, 26, 24, 20, 27], [2, 3, 4, 17, 22, 24, 25], [0, 1, 25, 20, 15]]
theorem checkedRing1563_2482 : ReverseStar.ringCheck adjRow1563 orders1563_2482 = true := by decide +kernel
noncomputable def orders1564_2483 : Rules.Star.Rows := [[10, 11, 12, 27, 19, 17, 23], [16, 19, 18, 24, 23], [6, 7, 8, 24, 17, 19, 25], [16, 27, 26, 20, 25, 18, 17], [2, 3, 4, 28, 25, 19, 26], [0, 1, 26, 22, 15], [13, 14, 15, 21, 26, 27], [9, 10, 16, 17, 24], [8, 9, 23, 17, 18], [6, 18, 19, 20, 28], [1, 2, 20, 19, 27, 22, 21], [12, 13, 22, 26, 19, 16], [4, 5, 6, 25, 20]]
theorem checkedRing1564_2483 : ReverseStar.ringCheck adjRow1564 orders1564_2483 = true := by decide +kernel
noncomputable def orders1565_2484 : Rules.Star.Rows := [[3, 4, 5, 10, 11], [5, 6, 13, 11, 9], [1, 2, 3, 9, 10, 13, 12, 14], [7, 8, 14, 11, 13], [6, 7, 12, 11, 10], [0, 1, 11, 12, 8]]
theorem checkedRing1565_2484 : ReverseStar.ringCheck adjRow1565 orders1565_2484 = true := by decide +kernel
noncomputable def orders1567_2485 : Rules.Star.Rows := [[1, 2, 17, 15, 16], [8, 9, 12, 16, 13], [0, 1, 16, 11, 9], [7, 8, 11, 16, 14], [5, 6, 7, 13, 16], [4, 5, 16, 10, 17], [1, 10, 15, 5, 14, 13, 11, 12], [2, 3, 4, 15, 10]]
theorem checkedRing1567_2485 : ReverseStar.ringCheck adjRow1567 orders1567_2485 = true := by decide +kernel
noncomputable def orders1570_2486 : Rules.Star.Rows := [[5, 6, 7, 11, 13], [7, 15, 12, 13, 10], [1, 2, 3, 13, 11, 15, 14, 16], [3, 4, 5, 10, 11, 12], [8, 9, 16, 12, 15], [7, 8, 14, 12, 11], [0, 1, 12, 14, 9]]
theorem checkedRing1570_2486 : ReverseStar.ringCheck adjRow1570 orders1570_2486 = true := by decide +kernel
noncomputable def orders1573_2487 : Rules.Star.Rows := [[1, 2, 13, 15, 14, 12, 11, 16], [7, 8, 9, 16, 10, 12], [6, 7, 11, 10, 14], [2, 3, 4, 15, 10], [5, 6, 12, 10, 15], [4, 5, 14, 10, 13], [0, 1, 10, 11, 9]]
theorem checkedRing1573_2487 : ReverseStar.ringCheck adjRow1573 orders1573_2487 = true := by decide +kernel
noncomputable def orders1576_2488 : Rules.Star.Rows := [[9, 10, 15, 12, 13], [5, 6, 7, 13, 11, 15], [7, 8, 9, 11, 12], [3, 4, 5, 15, 16], [5, 12, 11, 10, 18, 17, 16, 14], [2, 3, 14, 15, 17], [1, 2, 16, 15, 18], [0, 1, 17, 15, 10]]
theorem checkedRing1576_2488 : ReverseStar.ringCheck adjRow1576 orders1576_2488 = true := by decide +kernel
noncomputable def orders1579_2489 : Rules.Star.Rows := [[8, 9, 12, 15, 14], [9, 10, 16, 15, 11], [3, 18, 17, 7, 14, 15], [7, 8, 11, 15, 13], [1, 2, 3, 13, 14, 11, 12, 16], [0, 1, 15, 12, 10], [6, 7, 13, 18, 19], [3, 4, 19, 17, 13], [4, 5, 6, 17, 18]]
theorem checkedRing1579_2489 : ReverseStar.ringCheck adjRow1579 orders1579_2489 = true := by decide +kernel
noncomputable def orders1566_2490 : Rules.Star.Rows := [[4, 5, 6, 12, 11], [3, 4, 10, 12, 13], [1, 13, 11, 10, 6, 15, 14, 16], [1, 2, 3, 11, 12], [8, 9, 16, 12, 15], [6, 7, 8, 14, 12], [0, 1, 12, 14, 9]]
theorem checkedRing1566_2490 : ReverseStar.ringCheck adjRow1566 orders1566_2490 = true := by decide +kernel
noncomputable def orders1568_2491 : Rules.Star.Rows := [[5, 11, 13, 12, 15], [5, 6, 7, 13, 10], [1, 2, 3, 15, 10, 13, 16, 14], [7, 8, 16, 12, 10, 11], [0, 1, 12, 16, 9], [3, 4, 5, 10, 12], [8, 9, 14, 12, 13]]
theorem checkedRing1568_2491 : ReverseStar.ringCheck adjRow1568 orders1568_2491 = true := by decide +kernel
noncomputable def orders1569_2492 : Rules.Star.Rows := [[7, 8, 9, 16, 13, 12, 15, 11], [5, 6, 7, 10, 15], [4, 15, 10, 13, 14], [1, 2, 14, 12, 10, 16], [2, 3, 4, 12, 13], [4, 5, 11, 10, 12], [0, 1, 13, 10, 9]]
theorem checkedRing1569_2492 : ReverseStar.ringCheck adjRow1569 orders1569_2492 = true := by decide +kernel
noncomputable def orders1571_2493 : Rules.Star.Rows := [[1, 2, 3, 14, 13, 12, 11, 16], [8, 9, 16, 10, 12], [6, 7, 8, 11, 10, 13], [6, 12, 10, 14, 15], [3, 4, 15, 13, 10], [4, 5, 6, 13, 14], [0, 1, 10, 11, 9]]
theorem checkedRing1571_2493 : ReverseStar.ringCheck adjRow1571 orders1571_2493 = true := by decide +kernel
noncomputable def orders1572_2494 : Rules.Star.Rows := [[4, 5, 6, 14, 15], [7, 8, 9, 16, 13, 12, 15, 14], [2, 3, 15, 11, 13], [1, 2, 12, 11, 16], [6, 7, 11, 15, 10], [3, 4, 10, 14, 11, 12], [0, 1, 13, 11, 9]]
theorem checkedRing1572_2494 : ReverseStar.ringCheck adjRow1572 orders1572_2494 = true := by decide +kernel
noncomputable def orders1574_2495 : Rules.Star.Rows := [[7, 8, 16, 12, 11], [5, 6, 7, 10, 12], [4, 5, 11, 10, 16, 15, 13, 14], [1, 2, 14, 12, 15], [2, 3, 4, 12, 13], [0, 1, 13, 12, 16, 9], [8, 9, 15, 12, 10]]
theorem checkedRing1574_2495 : ReverseStar.ringCheck adjRow1574 orders1574_2495 = true := by decide +kernel
noncomputable def orders1575_2496 : Rules.Star.Rows := [[9, 10, 12, 14, 13], [4, 16, 14, 11, 10, 18, 17, 15], [7, 8, 9, 11, 14], [6, 7, 13, 11, 12, 16], [2, 3, 4, 12, 17], [4, 5, 6, 14, 12], [1, 2, 15, 12, 18], [0, 1, 17, 12, 10]]
theorem checkedRing1575_2496 : ReverseStar.ringCheck adjRow1575 orders1575_2496 = true := by decide +kernel
noncomputable def orders1577_2497 : Rules.Star.Rows := [[2, 3, 4, 12, 17], [4, 15, 14, 8, 18, 16, 17, 11], [5, 6, 7, 14, 15], [7, 8, 12, 15, 13], [4, 5, 13, 14, 12], [10, 19, 17, 12, 18], [1, 2, 11, 12, 16, 19], [8, 9, 10, 16, 12], [0, 1, 17, 16, 10]]
theorem checkedRing1577_2497 : ReverseStar.ringCheck adjRow1577 orders1577_2497 = true := by decide +kernel
noncomputable def orders1578_2498 : Rules.Star.Rows := [[8, 9, 10, 19, 14, 16], [5, 6, 7, 13, 18], [7, 8, 16, 18, 12], [1, 17, 16, 11, 19], [2, 3, 4, 16, 17], [4, 18, 13, 8, 11, 14, 17, 15], [1, 2, 15, 16, 14], [4, 5, 12, 13, 16], [0, 1, 14, 11, 10]]
theorem checkedRing1578_2498 : ReverseStar.ringCheck adjRow1578 orders1578_2498 = true := by decide +kernel
noncomputable def orders1580_2499 : Rules.Star.Rows := [[6, 7, 12, 13, 14], [7, 8, 9, 13, 11], [9, 10, 14, 11, 12], [6, 11, 13, 10, 19, 18, 17, 16], [3, 4, 5, 16, 17], [5, 6, 14, 17, 15], [2, 3, 15, 16, 14, 18], [1, 2, 17, 14, 19], [0, 1, 18, 14, 10]]
theorem checkedRing1580_2499 : ReverseStar.ringCheck adjRow1580 orders1580_2499 = true := by decide +kernel
noncomputable def orders1581_2500 : Rules.Star.Rows := [[7, 12, 13, 16, 14], [5, 13, 11, 7, 6], [3, 16, 11, 12, 5, 4], [7, 11, 16, 15, 9, 8], [9, 14, 16, 17, 10], [1, 17, 15, 14, 11, 13, 3, 2], [0, 10, 15, 16, 1]]
theorem checkedRing1581_2500 : ReverseStar.ringCheck adjRow1581 orders1581_2500 = true := by decide +kernel
noncomputable def orders1582_2501 : Rules.Star.Rows := [[6, 7, 8, 13, 14, 12], [4, 5, 6, 11, 14], [8, 9, 10, 17, 16, 15, 14, 11], [3, 4, 12, 11, 13, 15], [2, 3, 14, 13, 16], [1, 2, 15, 13, 17], [0, 1, 16, 13, 10]]
theorem checkedRing1582_2501 : ReverseStar.ringCheck adjRow1582 orders1582_2501 = true := by decide +kernel
noncomputable def orders1583_2502 : Rules.Star.Rows := [[6, 7, 8, 12, 14], [8, 9, 17, 14, 11], [3, 4, 5, 14, 16], [5, 6, 11, 12, 17, 15, 16, 13], [0, 1, 16, 14, 17, 10], [1, 2, 3, 13, 14, 15], [9, 10, 15, 14, 12]]
theorem checkedRing1583_2502 : ReverseStar.ringCheck adjRow1583 orders1583_2502 = true := by decide +kernel
noncomputable def orders1584_2503 : Rules.Star.Rows := [[7, 8, 9, 12, 14], [9, 10, 17, 13, 14, 11], [1, 2, 3, 15, 16, 14, 12, 17], [6, 7, 11, 12, 13, 16], [3, 4, 5, 16, 13], [5, 6, 14, 13, 15], [0, 1, 13, 12, 10]]
theorem checkedRing1584_2503 : ReverseStar.ringCheck adjRow1584 orders1584_2503 = true := by decide +kernel
noncomputable def orders1585_2504 : Rules.Star.Rows := [[7, 8, 9, 17, 12, 14, 16, 15], [2, 3, 4, 16, 14, 13], [1, 13, 14, 10, 17], [1, 2, 11, 14, 12], [10, 12, 13, 11, 16], [5, 6, 7, 10, 16], [4, 5, 15, 10, 14, 11], [0, 1, 12, 10, 9]]
theorem checkedRing1585_2504 : ReverseStar.ringCheck adjRow1585 orders1585_2504 = true := by decide +kernel
noncomputable def orders1586_2505 : Rules.Star.Rows := [[0, 1, 17, 16, 9], [3, 4, 5, 15, 14, 13], [2, 13, 14, 16, 17], [2, 3, 11, 14, 12], [11, 15, 16, 12, 13], [5, 6, 7, 16, 14, 11], [7, 8, 9, 10, 17, 12, 14, 15], [1, 2, 12, 16, 10]]
theorem checkedRing1586_2505 : ReverseStar.ringCheck adjRow1586 orders1586_2505 = true := by decide +kernel
noncomputable def orders1587_2506 : Rules.Star.Rows := [[7, 8, 9, 17, 15, 14, 16, 12], [2, 3, 13, 14, 15], [5, 6, 7, 10, 16], [3, 4, 16, 14, 11], [10, 15, 11, 13, 16], [1, 2, 11, 14, 10, 17], [4, 5, 12, 10, 14, 13], [0, 1, 15, 10, 9]]
theorem checkedRing1587_2506 : ReverseStar.ringCheck adjRow1587 orders1587_2506 = true := by decide +kernel
noncomputable def orders1588_2507 : Rules.Star.Rows := [[4, 15, 13, 16, 17], [7, 16, 13, 14, 9, 8], [1, 18, 14, 12, 16, 11, 15, 2], [9, 12, 13, 18, 10], [2, 13, 11, 4, 3], [6, 17, 11, 13, 12, 7], [4, 11, 16, 6, 5], [0, 10, 14, 13, 1]]
theorem checkedRing1588_2507 : ReverseStar.ringCheck adjRow1588 orders1588_2507 = true := by decide +kernel
noncomputable def orders1589_2508 : Rules.Star.Rows := [[4, 5, 6, 14, 13], [1, 15, 13, 14, 17], [3, 4, 11, 14, 12, 15], [6, 7, 8, 16, 17, 12, 13, 11], [1, 2, 3, 13, 12], [8, 9, 10, 18, 17, 14], [1, 12, 14, 16, 18], [0, 1, 17, 16, 10]]
theorem checkedRing1589_2508 : ReverseStar.ringCheck adjRow1589 orders1589_2508 = true := by decide +kernel
noncomputable def orders1590_2509 : Rules.Star.Rows := [[1, 2, 12, 16, 14, 13, 15, 18], [2, 3, 4, 17, 16, 11], [7, 8, 15, 11, 14], [6, 7, 13, 11, 16], [8, 9, 10, 18, 11, 13], [6, 14, 11, 12, 17], [4, 5, 6, 16, 12], [0, 1, 11, 15, 10]]
theorem checkedRing1590_2509 : ReverseStar.ringCheck adjRow1590 orders1590_2509 = true := by decide +kernel
noncomputable def orders1591_2510 : Rules.Star.Rows := [[6, 7, 8, 12, 14], [8, 16, 13, 14, 11], [2, 3, 4, 14, 12, 16, 15, 17], [4, 5, 6, 11, 12, 13], [9, 10, 18, 17, 13, 16], [8, 9, 15, 13, 12], [1, 2, 13, 15, 18], [0, 1, 17, 15, 10]]
theorem checkedRing1591_2510 : ReverseStar.ringCheck adjRow1591 orders1591_2510 = true := by decide +kernel
noncomputable def orders1592_2511 : Rules.Star.Rows := [[2, 3, 4, 15, 16, 13], [7, 8, 9, 14, 13, 17], [1, 2, 11, 16, 17, 12, 14, 18], [9, 10, 18, 13, 12], [4, 5, 6, 16, 11], [6, 17, 13, 11, 15], [6, 7, 12, 13, 16], [0, 1, 13, 14, 10]]
theorem checkedRing1592_2511 : ReverseStar.ringCheck adjRow1592 orders1592_2511 = true := by decide +kernel
noncomputable def orders1593_2512 : Rules.Star.Rows := [[4, 5, 12, 17, 14, 13], [5, 6, 7, 17, 11], [4, 11, 14, 16, 15], [8, 9, 10, 18, 16, 13, 11, 17], [2, 3, 4, 13, 16], [1, 2, 15, 13, 14, 18], [7, 8, 14, 11, 12], [0, 1, 16, 14, 10]]
theorem checkedRing1593_2512 : ReverseStar.ringCheck adjRow1593 orders1593_2512 = true := by decide +kernel
noncomputable def orders1594_2513 : Rules.Star.Rows := [[2, 3, 4, 15, 12], [1, 2, 11, 15, 13], [1, 12, 15, 14, 16, 18], [8, 16, 13, 15, 17], [4, 5, 6, 17, 14, 13, 12, 11], [8, 9, 10, 18, 13, 14], [6, 7, 8, 14, 15], [0, 1, 13, 16, 10]]
theorem checkedRing1594_2513 : ReverseStar.ringCheck adjRow1594 orders1594_2513 = true := by decide +kernel
noncomputable def orders1595_2514 : Rules.Star.Rows := [[4, 5, 6, 12, 14], [6, 7, 13, 14, 11], [7, 8, 18, 16, 14, 12], [3, 4, 11, 12, 13, 16, 17, 15], [1, 2, 3, 14, 17], [10, 17, 14, 13, 18], [0, 1, 15, 14, 16, 10], [8, 9, 10, 16, 13]]
theorem checkedRing1595_2514 : ReverseStar.ringCheck adjRow1595 orders1595_2514 = true := by decide +kernel
noncomputable def orders1596_2515 : Rules.Star.Rows := [[5, 6, 17, 16, 15], [8, 9, 10, 18, 13, 14], [1, 16, 14, 12, 18], [7, 8, 12, 13, 16, 17], [3, 4, 5, 11, 16], [1, 2, 3, 15, 11, 17, 14, 13], [6, 7, 14, 16, 11], [0, 1, 13, 12, 10]]
theorem checkedRing1596_2515 : ReverseStar.ringCheck adjRow1596 orders1596_2515 = true := by decide +kernel
noncomputable def orders1597_2516 : Rules.Star.Rows := [[7, 8, 9, 12, 16], [9, 10, 18, 16, 11], [3, 4, 5, 14, 15], [5, 16, 17, 15, 13], [2, 3, 13, 14, 17], [5, 6, 7, 11, 12, 18, 17, 14], [1, 2, 15, 14, 16, 18], [0, 1, 17, 16, 12, 10]]
theorem checkedRing1597_2516 : ReverseStar.ringCheck adjRow1597 orders1597_2516 = true := by decide +kernel
noncomputable def orders1598_2517 : Rules.Star.Rows := [[7, 8, 9, 13, 12], [6, 7, 11, 13, 14, 18, 15, 17], [9, 10, 14, 12, 11], [0, 1, 18, 12, 13, 10], [2, 3, 16, 17, 12, 18], [3, 4, 5, 17, 15], [5, 6, 12, 15, 16], [1, 2, 15, 12, 14]]
theorem checkedRing1598_2517 : ReverseStar.ringCheck adjRow1598 orders1598_2517 = true := by decide +kernel
noncomputable def orders1599_2518 : Rules.Star.Rows := [[6, 12, 13, 14, 15], [5, 17, 13, 11, 6], [1, 16, 14, 11, 12, 17, 3, 2], [10, 18, 15, 11, 13, 16], [6, 11, 14, 18, 8, 7], [0, 10, 14, 13, 1], [3, 13, 12, 5, 4], [8, 15, 14, 10, 9]]
theorem checkedRing1599_2518 : ReverseStar.ringCheck adjRow1599 orders1599_2518 = true := by decide +kernel
end DFlat.Cartwheel.Cover
