import ReverseStar
import AdjProbeRows40
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders2562_3603 : Rules.Star.Rows := [[8, 15, 16, 18, 21], [8, 9, 10, 16, 14], [10, 19, 20, 17, 18, 14, 15], [16, 20, 22, 23, 18], [4, 5, 6, 21, 14, 16, 17, 23], [10, 11, 12, 20, 16], [12, 13, 24, 22, 17, 16, 19], [6, 7, 8, 14, 18], [1, 2, 3, 23, 17, 20, 24], [3, 4, 18, 17, 22], [0, 1, 22, 20, 13]]
theorem checkedRing2562_3603 : ReverseStar.ringCheck adjRow2562 orders2562_3603 = true := by decide +kernel
noncomputable def orders2565_3604 : Rules.Star.Rows := [[17, 21, 23, 18, 22], [2, 17, 22, 4, 3], [5, 22, 18, 7, 6], [1, 24, 21, 14, 22, 15, 2], [7, 16, 22, 14, 23, 20, 19, 8], [8, 18, 20, 10, 9], [10, 19, 18, 23, 11], [11, 23, 14, 17, 24, 13, 12], [4, 15, 17, 14, 18, 16, 5], [11, 20, 18, 14, 21], [0, 13, 21, 17, 1]]
theorem checkedRing2565_3604 : ReverseStar.ringCheck adjRow2565 orders2565_3604 = true := by decide +kernel
noncomputable def orders2566_3605 : Rules.Star.Rows := [[12, 13, 24, 23, 20, 19, 17], [7, 8, 16, 21, 18], [8, 9, 19, 21, 15], [10, 11, 12, 14, 19], [5, 6, 7, 15, 21], [9, 10, 17, 14, 20, 21, 16], [14, 23, 22, 21, 19], [4, 5, 18, 15, 16, 19, 20, 22], [3, 4, 21, 20, 23], [1, 2, 3, 22, 20, 14, 24], [0, 1, 23, 14, 13]]
theorem checkedRing2566_3605 : ReverseStar.ringCheck adjRow2566 orders2566_3605 = true := by decide +kernel
noncomputable def orders2569_3606 : Rules.Star.Rows := [[3, 4, 24, 16, 21], [6, 7, 20, 23, 21, 15, 24], [12, 13, 14, 25, 18, 23, 19, 22], [1, 21, 23, 17, 25], [9, 10, 22, 17, 23], [7, 8, 9, 23, 16], [1, 2, 3, 15, 16, 23, 18], [10, 11, 12, 17, 19], [9, 19, 17, 18, 21, 16, 20], [4, 5, 6, 16, 15], [0, 1, 18, 17, 14]]
theorem checkedRing2569_3606 : ReverseStar.ringCheck adjRow2569 orders2569_3606 = true := by decide +kernel
noncomputable def orders2570_3607 : Rules.Star.Rows := [[12, 13, 25, 15, 16], [1, 2, 3, 23, 20, 16, 14, 25], [12, 14, 15, 20, 18, 19, 17], [11, 12, 16, 19, 22], [5, 6, 24, 21, 19, 16, 20], [16, 18, 21, 22, 17], [5, 18, 16, 15, 23], [8, 9, 10, 22, 19, 18, 24], [10, 11, 17, 19, 21], [3, 4, 5, 20, 15], [6, 7, 8, 21, 18], [0, 1, 15, 14, 13]]
theorem checkedRing2570_3607 : ReverseStar.ringCheck adjRow2570 orders2570_3607 = true := by decide +kernel
noncomputable def orders2571_3608 : Rules.Star.Rows := [[15, 17, 20, 21, 24], [9, 23, 19, 17, 14, 24, 11, 10], [3, 22, 18, 5, 4], [5, 18, 20, 14, 15, 19, 6], [5, 16, 22, 20, 17], [6, 17, 15, 23, 7], [13, 21, 14, 17, 18, 22, 25], [12, 24, 14, 20, 13], [1, 25, 20, 18, 16, 3, 2], [7, 19, 15, 9, 8], [11, 15, 14, 21, 12], [0, 13, 20, 22, 1]]
theorem checkedRing2571_3608 : ReverseStar.ringCheck adjRow2571 orders2571_3608 = true := by decide +kernel
noncomputable def orders2577_3609 : Rules.Star.Rows := [[5, 19, 16, 22, 23], [14, 25, 22, 15, 19, 17, 24], [16, 19, 18, 26, 24], [9, 10, 11, 26, 17, 19, 20, 21], [5, 6, 20, 18, 17, 16, 15], [6, 7, 21, 18, 19], [7, 8, 9, 18, 20], [1, 2, 3, 23, 15, 16, 25], [3, 4, 5, 15, 22], [12, 13, 14, 16, 17, 26], [0, 1, 22, 16, 14], [11, 12, 24, 17, 18]]
theorem checkedRing2577_3609 : ReverseStar.ringCheck adjRow2577 orders2577_3609 = true := by decide +kernel
noncomputable def orders2581_3610 : Rules.Star.Rows := [[8, 9, 16, 17, 21, 23], [9, 10, 19, 17, 15], [15, 16, 19, 22, 21], [19, 24, 25, 20, 22], [10, 11, 12, 24, 18, 22, 17, 16], [1, 2, 3, 22, 18, 25, 26], [4, 5, 6, 23, 15, 17, 22], [3, 4, 21, 17, 19, 18, 20], [6, 7, 8, 15, 21], [12, 13, 25, 18, 19], [13, 14, 26, 20, 18, 24], [0, 1, 20, 25, 14]]
theorem checkedRing2581_3610 : ReverseStar.ringCheck adjRow2581 orders2581_3610 = true := by decide +kernel
noncomputable def orders2586_3611 : Rules.Star.Rows := [[0, 1, 17, 20, 25, 14], [5, 6, 7, 23, 22, 18], [1, 27, 19, 20, 15], [5, 16, 22, 24, 28], [17, 27, 21, 26, 20], [11, 12, 25, 15, 17, 19, 26], [2, 3, 4, 28, 24, 26, 19, 27], [9, 10, 26, 24, 18, 16, 23], [7, 8, 9, 22, 16], [18, 22, 26, 21, 28], [12, 13, 14, 15, 20], [10, 11, 20, 19, 21, 24, 22], [1, 2, 21, 19, 17], [4, 5, 18, 24, 21]]
theorem checkedRing2586_3611 : ReverseStar.ringCheck adjRow2586 orders2586_3611 = true := by decide +kernel
noncomputable def orders2617_3612 : Rules.Star.Rows := [[1, 2, 3, 16, 15, 18, 20, 19], [9, 10, 11, 18, 14, 16, 17], [3, 4, 23, 21, 22, 17, 15, 14], [8, 9, 15, 16, 22], [11, 12, 20, 14, 15], [0, 1, 14, 20, 13], [12, 13, 19, 14, 18], [6, 7, 22, 16, 23], [7, 8, 17, 16, 21], [4, 5, 6, 21, 16]]
theorem checkedRing2617_3612 : ReverseStar.ringCheck adjRow2617 orders2617_3612 = true := by decide +kernel
noncomputable def orders2560_3613 : Rules.Star.Rows := [[1, 2, 3, 17, 26, 19, 27], [3, 4, 5, 23, 26, 16], [13, 14, 19, 26, 24, 21], [14, 15, 27, 16, 26, 18], [10, 11, 12, 21, 24], [12, 13, 18, 24, 20], [7, 8, 25, 26, 23], [5, 6, 7, 22, 26, 17], [9, 10, 20, 21, 18, 26, 25], [8, 9, 24, 26, 22], [16, 17, 23, 22, 25, 24, 18, 19], [0, 1, 16, 19, 15]]
theorem checkedRing2560_3613 : ReverseStar.ringCheck adjRow2560 orders2560_3613 = true := by decide +kernel
noncomputable def orders2561_3614 : Rules.Star.Rows := [[3, 18, 23, 21, 26], [11, 12, 13, 21, 23, 17], [9, 10, 11, 16, 23, 22, 25], [3, 4, 5, 19, 23, 15], [5, 6, 24, 23, 18], [7, 8, 25, 22, 24], [13, 14, 27, 26, 15, 23, 16], [17, 23, 24, 20, 25], [15, 18, 19, 24, 22, 17, 16, 21], [6, 7, 20, 22, 23, 19], [8, 9, 17, 22, 20], [1, 2, 3, 15, 21, 27], [0, 1, 26, 21, 14]]
theorem checkedRing2561_3614 : ReverseStar.ringCheck adjRow2561 orders2561_3614 = true := by decide +kernel
noncomputable def orders2563_3615 : Rules.Star.Rows := [[9, 17, 15, 16, 21], [14, 17, 19, 18, 16], [5, 6, 7, 21, 14, 15, 18], [9, 10, 19, 15, 14], [3, 4, 5, 16, 15, 19, 20, 23], [10, 11, 12, 20, 18, 15, 17], [12, 22, 23, 18, 19], [7, 8, 9, 14, 16], [12, 13, 24, 23, 20], [1, 2, 3, 18, 20, 22, 24], [0, 1, 23, 22, 13]]
theorem checkedRing2563_3615 : ReverseStar.ringCheck adjRow2563 orders2563_3615 = true := by decide +kernel
noncomputable def orders2564_3616 : Rules.Star.Rows := [[9, 10, 11, 22, 20, 15, 17], [7, 17, 14, 20, 21, 18, 19, 16], [5, 6, 7, 15, 19], [7, 8, 9, 14, 15], [15, 21, 23, 24, 19], [3, 4, 5, 16, 15, 18, 24], [13, 21, 15, 14, 22], [0, 1, 23, 18, 15, 20, 13], [11, 12, 13, 20, 14], [1, 2, 24, 18, 21], [2, 3, 19, 18, 23]]
theorem checkedRing2564_3616 : ReverseStar.ringCheck adjRow2564 orders2564_3616 = true := by decide +kernel
noncomputable def orders2567_3617 : Rules.Star.Rows := [[0, 1, 23, 24, 14], [4, 25, 17, 20, 18], [6, 7, 8, 22, 20, 16, 25], [2, 3, 4, 16, 20], [10, 11, 12, 24, 20, 22, 21], [2, 18, 16, 17, 22, 19, 24, 23], [8, 9, 10, 19, 22], [8, 21, 19, 20, 17], [1, 2, 20, 24, 15], [12, 13, 14, 15, 23, 20, 19], [4, 5, 6, 17, 16]]
theorem checkedRing2567_3617 : ReverseStar.ringCheck adjRow2567 orders2567_3617 = true := by decide +kernel
noncomputable def orders2568_3618 : Rules.Star.Rows := [[5, 6, 18, 19, 23], [6, 7, 8, 17, 18], [8, 9, 10, 20, 21, 18, 16], [6, 16, 17, 21, 22, 24, 19, 15], [1, 2, 3, 23, 15, 18, 24], [10, 11, 12, 21, 17], [12, 22, 18, 17, 20], [12, 13, 14, 25, 24, 18, 21], [3, 4, 5, 15, 19], [1, 19, 18, 22, 25], [0, 1, 24, 22, 14]]
theorem checkedRing2568_3618 : ReverseStar.ringCheck adjRow2568 orders2568_3618 = true := by decide +kernel
noncomputable def orders2572_3619 : Rules.Star.Rows := [[3, 4, 5, 22, 21], [11, 12, 24, 18, 17], [10, 11, 16, 18, 23, 25, 19], [2, 21, 22, 23, 17, 16, 24, 20], [8, 9, 10, 17, 25], [1, 2, 18, 24, 26], [2, 3, 15, 22, 18], [5, 23, 18, 21, 15], [5, 6, 7, 25, 17, 18, 22], [12, 13, 14, 26, 20, 18, 16], [7, 8, 19, 17, 23], [0, 1, 20, 24, 14]]
theorem checkedRing2572_3619 : ReverseStar.ringCheck adjRow2572 orders2572_3619 = true := by decide +kernel
noncomputable def orders2573_3620 : Rules.Star.Rows := [[7, 8, 20, 23, 25], [8, 9, 22, 18, 20], [11, 12, 13, 19, 20, 17, 22], [13, 14, 15, 26, 24, 20, 18], [8, 17, 18, 19, 24, 21, 23, 16], [1, 2, 3, 23, 20, 24], [9, 10, 11, 18, 17], [3, 4, 5, 25, 16, 20, 21], [1, 21, 20, 19, 26], [5, 6, 7, 16, 23], [0, 1, 24, 19, 15]]
theorem checkedRing2573_3620 : ReverseStar.ringCheck adjRow2573 orders2573_3620 = true := by decide +kernel
noncomputable def orders2574_3621 : Rules.Star.Rows := [[6, 7, 8, 26, 17, 24, 25], [10, 11, 24, 16, 26], [4, 5, 6, 25, 23], [0, 1, 22, 20, 15], [14, 15, 19, 22, 21], [12, 13, 14, 20, 22, 24], [1, 2, 23, 24, 21, 20, 19], [2, 3, 4, 18, 25, 24, 22], [11, 12, 21, 22, 23, 25, 16, 17], [6, 16, 24, 23, 18], [8, 9, 10, 17, 16]]
theorem checkedRing2574_3621 : ReverseStar.ringCheck adjRow2574 orders2574_3621 = true := by decide +kernel
noncomputable def orders2575_3622 : Rules.Star.Rows := [[10, 11, 12, 26, 21, 19, 22], [4, 5, 6, 19, 18, 25, 24], [14, 15, 23, 25, 17, 19, 21], [6, 7, 20, 22, 16, 21, 18, 17], [7, 8, 9, 22, 19], [14, 18, 19, 16, 26], [9, 10, 16, 19, 20], [0, 1, 25, 18, 15], [2, 3, 4, 17, 25], [1, 2, 24, 17, 18, 23], [12, 13, 14, 21, 16]]
theorem checkedRing2575_3622 : ReverseStar.ringCheck adjRow2575 orders2575_3622 = true := by decide +kernel
noncomputable def orders2576_3623 : Rules.Star.Rows := [[8, 9, 10, 24, 23], [12, 13, 14, 26, 19, 22, 24], [5, 6, 25, 20, 18], [3, 4, 5, 17, 20, 21], [1, 21, 22, 16, 26], [17, 25, 22, 21, 18], [1, 2, 3, 18, 20, 22, 19], [7, 23, 24, 16, 19, 21, 20, 25], [7, 8, 15, 24, 22], [10, 11, 12, 16, 22, 23, 15], [6, 7, 22, 20, 17], [0, 1, 19, 16, 14]]
theorem checkedRing2576_3623 : ReverseStar.ringCheck adjRow2576 orders2576_3623 = true := by decide +kernel
noncomputable def orders2578_3624 : Rules.Star.Rows := [[10, 11, 23, 16, 25], [15, 23, 22, 17, 25], [7, 8, 9, 25, 16, 22, 18], [6, 7, 17, 22, 19], [4, 5, 6, 18, 22], [3, 4, 22, 21, 24], [13, 14, 26, 24, 20, 22, 23], [4, 19, 18, 17, 16, 23, 21, 20], [11, 12, 13, 21, 22, 16, 15], [1, 2, 3, 20, 21, 26], [9, 10, 15, 16, 17], [0, 1, 24, 21, 14]]
theorem checkedRing2578_3624 : ReverseStar.ringCheck adjRow2578 orders2578_3624 = true := by decide +kernel
noncomputable def orders2579_3625 : Rules.Star.Rows := [[13, 14, 15, 21, 17, 19], [1, 26, 22, 18, 19, 16, 21], [8, 25, 20, 19, 17, 22, 23, 24], [11, 12, 13, 16, 17, 18, 20], [10, 11, 19, 18, 25], [0, 1, 17, 16, 15], [3, 23, 18, 17, 26], [3, 4, 5, 27, 24, 18, 22], [7, 8, 18, 23, 27], [8, 9, 10, 20, 18], [1, 2, 3, 22, 17], [5, 6, 7, 24, 23]]
theorem checkedRing2579_3625 : ReverseStar.ringCheck adjRow2579 orders2579_3625 = true := by decide +kernel
noncomputable def orders2580_3626 : Rules.Star.Rows := [[11, 25, 18, 17, 22, 27], [14, 22, 16, 18, 19, 20, 24, 21], [7, 19, 17, 16, 25, 9, 8], [7, 23, 20, 17, 18], [3, 24, 17, 19, 23, 5, 4], [14, 17, 24, 26, 15], [13, 27, 16, 17, 14], [5, 20, 19, 7, 6], [1, 26, 21, 17, 20, 3, 2], [9, 18, 16, 11, 10], [0, 15, 21, 24, 1], [11, 16, 22, 13, 12]]
theorem checkedRing2580_3626 : ReverseStar.ringCheck adjRow2580 orders2580_3626 = true := by decide +kernel
noncomputable def orders2582_3627 : Rules.Star.Rows := [[9, 18, 17, 23, 25], [16, 18, 20, 19, 22, 21, 24, 23], [9, 10, 20, 17, 16], [11, 12, 13, 22, 17, 20], [10, 11, 19, 17, 18], [14, 15, 27, 26, 24, 17, 22], [13, 14, 21, 17, 19], [5, 6, 7, 25, 16, 17, 24], [3, 4, 5, 23, 17, 21, 26], [7, 8, 9, 16, 23], [1, 2, 3, 24, 21, 27], [0, 1, 26, 21, 15]]
theorem checkedRing2582_3627 : ReverseStar.ringCheck adjRow2582 orders2582_3627 = true := by decide +kernel
noncomputable def orders2583_3628 : Rules.Star.Rows := [[17, 18, 19, 24, 23, 22, 21, 20], [4, 5, 6, 26, 18, 16, 20], [8, 19, 16, 17, 26], [8, 9, 10, 24, 16, 18], [3, 4, 17, 16, 21], [1, 2, 3, 20, 16, 22, 25], [15, 25, 21, 16, 23], [13, 14, 15, 22, 16, 24, 27], [10, 11, 27, 23, 16, 19], [0, 1, 21, 22, 15], [6, 7, 8, 18, 17], [11, 12, 13, 23, 24]]
theorem checkedRing2583_3628 : ReverseStar.ringCheck adjRow2583 orders2583_3628 = true := by decide +kernel
noncomputable def orders2584_3629 : Rules.Star.Rows := [[4, 5, 6, 17, 26], [6, 7, 19, 26, 16], [2, 3, 4, 26, 25], [7, 8, 9, 24, 20, 26, 17], [19, 24, 27, 21, 26], [12, 13, 23, 25, 26, 20, 27], [0, 1, 25, 23, 15], [13, 14, 15, 22, 25, 21], [9, 10, 11, 27, 20, 19], [1, 2, 18, 26, 21, 23, 22], [4, 16, 17, 19, 20, 21, 25, 18], [11, 12, 21, 20, 24]]
theorem checkedRing2584_3629 : ReverseStar.ringCheck adjRow2584 orders2584_3629 = true := by decide +kernel
noncomputable def orders2585_3630 : Rules.Star.Rows := [[12, 13, 24, 18, 20, 23, 21, 22], [1, 2, 27, 18, 24, 26], [4, 19, 20, 16, 24, 17, 27], [4, 5, 25, 20, 18], [16, 18, 19, 25, 23], [8, 9, 28, 22, 16, 23], [11, 12, 16, 21, 28], [6, 7, 8, 21, 16, 20, 25], [13, 14, 15, 26, 17, 18, 16], [5, 6, 23, 20, 19], [0, 1, 17, 24, 15], [2, 3, 4, 18, 17], [9, 10, 11, 22, 21]]
theorem checkedRing2585_3630 : ReverseStar.ringCheck adjRow2585 orders2585_3630 = true := by decide +kernel
noncomputable def orders2587_3631 : Rules.Star.Rows := [[13, 20, 19, 18, 24, 17, 22, 21], [7, 8, 9, 23, 22, 16, 24], [4, 5, 6, 24, 16, 19, 25], [16, 20, 27, 25, 18], [13, 14, 15, 28, 27, 19, 16], [12, 13, 16, 22, 26], [16, 17, 23, 26, 21], [9, 10, 11, 26, 22, 17], [6, 7, 17, 16, 18], [2, 3, 4, 18, 19, 27], [11, 12, 21, 22, 23], [1, 2, 25, 19, 20, 28], [0, 1, 27, 20, 15]]
theorem checkedRing2587_3631 : ReverseStar.ringCheck adjRow2587 orders2587_3631 = true := by decide +kernel
noncomputable def orders2588_3632 : Rules.Star.Rows := [[5, 6, 7, 17, 18], [9, 10, 11, 19, 16, 15, 18, 14], [8, 9, 13, 18, 17], [2, 3, 18, 13, 16], [1, 2, 15, 13, 19], [7, 8, 14, 18, 12], [3, 4, 5, 12, 17, 14, 13, 15], [0, 1, 16, 13, 11]]
theorem checkedRing2588_3632 : ReverseStar.ringCheck adjRow2588 orders2588_3632 = true := by decide +kernel
noncomputable def orders2589_3633 : Rules.Star.Rows := [[1, 15, 16, 13, 20], [9, 10, 11, 20, 12, 16, 14, 18], [7, 18, 13, 16, 17], [1, 2, 19, 16, 12], [4, 5, 17, 14, 13, 12, 15, 19], [5, 6, 7, 14, 16], [7, 8, 9, 13, 14], [2, 3, 4, 16, 15], [0, 1, 12, 13, 11]]
theorem checkedRing2589_3633 : ReverseStar.ringCheck adjRow2589 orders2589_3633 = true := by decide +kernel
noncomputable def orders2590_3634 : Rules.Star.Rows := [[2, 3, 4, 15, 13], [1, 2, 12, 15, 19], [6, 16, 18, 17, 15], [4, 5, 6, 14, 17, 19, 13, 12], [6, 7, 8, 18, 14], [9, 10, 11, 20, 19, 15, 14, 18], [8, 9, 17, 14, 16], [1, 13, 15, 17, 20], [0, 1, 19, 17, 11]]
theorem checkedRing2590_3634 : ReverseStar.ringCheck adjRow2590 orders2590_3634 = true := by decide +kernel
noncomputable def orders2591_3635 : Rules.Star.Rows := [[7, 8, 9, 16, 13], [6, 7, 12, 16, 14], [5, 6, 13, 16, 19, 18, 17, 20], [0, 1, 19, 16, 11], [9, 10, 11, 15, 19, 14, 13, 12], [2, 3, 20, 14, 18], [1, 2, 17, 14, 19], [1, 18, 14, 16, 15], [3, 4, 5, 14, 17]]
theorem checkedRing2591_3635 : ReverseStar.ringCheck adjRow2591 orders2591_3635 = true := by decide +kernel
noncomputable def orders2592_3636 : Rules.Star.Rows := [[7, 8, 9, 15, 18, 13], [6, 7, 12, 18, 19], [0, 1, 17, 15, 11], [9, 10, 11, 14, 17, 16, 18, 12], [3, 4, 5, 19, 18, 15, 17, 20], [1, 20, 16, 15, 14], [12, 15, 16, 19, 13], [5, 6, 13, 18, 16], [1, 2, 3, 16, 17]]
theorem checkedRing2592_3636 : ReverseStar.ringCheck adjRow2592 orders2592_3636 = true := by decide +kernel
noncomputable def orders2593_3637 : Rules.Star.Rows := [[6, 7, 8, 19, 18], [14, 17, 16, 15, 18], [9, 10, 11, 20, 17, 13, 18, 19], [3, 4, 18, 13, 16], [2, 3, 15, 13, 17], [1, 2, 16, 13, 14, 20], [4, 5, 6, 12, 19, 14, 13, 15], [8, 9, 14, 18, 12], [0, 1, 17, 14, 11]]
theorem checkedRing2593_3637 : ReverseStar.ringCheck adjRow2593 orders2593_3637 = true := by decide +kernel
noncomputable def orders2594_3638 : Rules.Star.Rows := [[6, 7, 15, 19, 20], [8, 9, 10, 17, 18, 16, 19, 15], [7, 8, 14, 19, 13], [1, 2, 19, 14, 18], [10, 11, 12, 21, 18, 14], [1, 16, 14, 17, 21], [2, 3, 4, 20, 13, 15, 14, 16], [4, 5, 6, 13, 19], [0, 1, 18, 17, 12]]
theorem checkedRing2594_3638 : ReverseStar.ringCheck adjRow2594 orders2594_3638 = true := by decide +kernel
noncomputable def orders2595_3639 : Rules.Star.Rows := [[4, 5, 6, 20, 14], [3, 4, 13, 20, 15], [1, 2, 3, 14, 20, 16], [1, 15, 20, 18, 21], [8, 9, 10, 18, 19], [10, 11, 12, 21, 16, 20, 19, 17], [7, 8, 17, 18, 20], [6, 7, 19, 18, 16, 15, 14, 13], [0, 1, 16, 18, 12]]
theorem checkedRing2595_3639 : ReverseStar.ringCheck adjRow2595 orders2595_3639 = true := by decide +kernel
noncomputable def orders2597_3640 : Rules.Star.Rows := [[10, 11, 15, 16, 18], [1, 2, 3, 19, 20, 16, 15, 21], [11, 12, 21, 14, 16, 13], [6, 7, 17, 18, 13, 15, 14, 20], [7, 8, 9, 18, 16], [9, 10, 13, 16, 17], [3, 4, 5, 20, 14], [5, 6, 16, 14, 19], [0, 1, 14, 15, 12]]
theorem checkedRing2597_3640 : ReverseStar.ringCheck adjRow2597 orders2597_3640 = true := by decide +kernel
noncomputable def orders2598_3641 : Rules.Star.Rows := [[11, 12, 21, 15, 17], [6, 7, 8, 16, 18], [1, 2, 3, 19, 18, 17, 13, 21], [8, 9, 20, 18, 14], [10, 11, 13, 15, 18, 20], [5, 6, 14, 16, 20, 17, 15, 19], [3, 4, 5, 18, 15], [9, 10, 17, 18, 16], [0, 1, 15, 13, 12]]
theorem checkedRing2598_3641 : ReverseStar.ringCheck adjRow2598 orders2598_3641 = true := by decide +kernel
noncomputable def orders2599_3642 : Rules.Star.Rows := [[6, 7, 14, 19, 17], [7, 8, 15, 16, 18, 21, 19, 13], [8, 9, 10, 16, 14], [10, 11, 18, 14, 15], [5, 6, 13, 19, 20], [11, 12, 21, 14, 16], [1, 2, 3, 20, 17, 13, 14, 21], [3, 4, 5, 17, 19], [0, 1, 19, 14, 18, 12]]
theorem checkedRing2599_3642 : ReverseStar.ringCheck adjRow2599 orders2599_3642 = true := by decide +kernel
noncomputable def orders2600_3643 : Rules.Star.Rows := [[6, 7, 8, 16, 17, 20, 19, 18], [0, 1, 19, 20, 12], [4, 5, 18, 19, 21], [8, 9, 10, 17, 13], [10, 11, 20, 13, 16], [5, 6, 13, 19, 15], [1, 2, 21, 15, 18, 13, 20, 14], [11, 12, 14, 19, 13, 17], [2, 3, 4, 15, 19]]
theorem checkedRing2600_3643 : ReverseStar.ringCheck adjRow2600 orders2600_3643 = true := by decide +kernel
noncomputable def orders2601_3644 : Rules.Star.Rows := [[3, 4, 5, 18, 14, 17], [1, 17, 13, 18, 20], [10, 11, 12, 22, 20, 18, 16, 19], [8, 19, 15, 18, 21], [1, 2, 3, 13, 14], [5, 6, 21, 16, 15, 20, 14, 13], [8, 9, 10, 15, 16], [1, 14, 18, 15, 22], [6, 7, 8, 16, 18], [0, 1, 20, 15, 12]]
theorem checkedRing2601_3644 : ReverseStar.ringCheck adjRow2601 orders2601_3644 = true := by decide +kernel
noncomputable def orders2602_3645 : Rules.Star.Rows := [[1, 16, 18, 14, 20], [10, 11, 12, 20, 13, 18, 15, 21], [8, 21, 14, 18, 19], [1, 2, 22, 17, 18, 13], [4, 5, 18, 16, 22], [5, 6, 19, 15, 14, 13, 16, 17], [6, 7, 8, 15, 18], [0, 1, 13, 14, 12], [8, 9, 10, 14, 15], [2, 3, 4, 17, 16]]
theorem checkedRing2602_3645 : ReverseStar.ringCheck adjRow2602 orders2602_3645 = true := by decide +kernel
noncomputable def orders2603_3646 : Rules.Star.Rows := [[7, 15, 14, 11, 18, 17, 19, 20], [10, 11, 13, 15, 16], [7, 8, 16, 14, 13], [8, 9, 10, 14, 15], [1, 2, 3, 22, 19, 13, 18, 23], [11, 12, 23, 17, 13], [13, 17, 22, 21, 20], [5, 6, 7, 13, 19, 21], [4, 5, 20, 19, 22], [3, 4, 21, 19, 17], [0, 1, 17, 18, 12]]
theorem checkedRing2603_3646 : ReverseStar.ringCheck adjRow2603 orders2603_3646 = true := by decide +kernel
noncomputable def orders2604_3647 : Rules.Star.Rows := [[14, 15, 17, 19, 16], [6, 7, 15, 13, 16, 18], [7, 8, 17, 13, 14], [2, 3, 4, 18, 14, 13, 19, 20], [8, 9, 10, 19, 13, 15], [4, 5, 6, 14, 16], [10, 11, 12, 21, 20, 16, 13, 17], [1, 2, 16, 19, 21], [0, 1, 20, 19, 12]]
theorem checkedRing2604_3647 : ReverseStar.ringCheck adjRow2604 orders2604_3647 = true := by decide +kernel
noncomputable def orders2605_3648 : Rules.Star.Rows := [[6, 7, 17, 15, 16], [14, 17, 19, 21, 20], [1, 2, 3, 18, 15, 17, 13, 20], [12, 17, 14, 18, 16], [5, 6, 12, 15, 18], [7, 8, 9, 19, 13, 14, 15, 12], [3, 4, 5, 16, 15, 14], [9, 10, 21, 13, 17], [0, 1, 14, 13, 21, 11], [10, 11, 20, 13, 19]]
theorem checkedRing2605_3648 : ReverseStar.ringCheck adjRow2605 orders2605_3648 = true := by decide +kernel
noncomputable def orders2606_3649 : Rules.Star.Rows := [[14, 17, 15, 21, 18], [10, 17, 13, 18, 19, 22, 12, 11], [7, 21, 13, 17, 8], [5, 18, 21, 7, 6], [8, 15, 13, 14, 10, 9], [4, 20, 19, 14, 13, 21, 16, 5], [1, 22, 14, 18, 20, 2], [2, 19, 18, 4, 3], [7, 16, 18, 13, 15], [0, 12, 14, 19, 1]]
theorem checkedRing2606_3649 : ReverseStar.ringCheck adjRow2606 orders2606_3649 = true := by decide +kernel
noncomputable def orders2607_3650 : Rules.Star.Rows := [[2, 3, 4, 17, 15], [17, 21, 22, 20, 19], [1, 2, 13, 17, 16], [1, 15, 17, 19, 18], [4, 5, 21, 14, 19, 16, 15, 13], [0, 1, 16, 19, 12], [10, 11, 12, 18, 16, 17, 14, 20], [9, 10, 19, 14, 22], [5, 6, 7, 22, 14, 17], [7, 8, 9, 20, 14, 21]]
theorem checkedRing2607_3650 : ReverseStar.ringCheck adjRow2607 orders2607_3650 = true := by decide +kernel
noncomputable def orders2608_3651 : Rules.Star.Rows := [[9, 10, 15, 16, 14], [8, 9, 13, 16, 18], [10, 11, 12, 20, 19, 17, 16, 13], [4, 5, 6, 18, 14, 13, 15, 17], [3, 4, 16, 15, 19, 21], [6, 7, 8, 14, 16], [15, 20, 22, 21, 17], [0, 1, 22, 19, 15, 12], [2, 3, 17, 19, 22], [1, 2, 21, 19, 20]]
theorem checkedRing2608_3651 : ReverseStar.ringCheck adjRow2608 orders2608_3651 = true := by decide +kernel
noncomputable def orders2609_3652 : Rules.Star.Rows := [[8, 9, 18, 15, 16, 22], [11, 12, 17, 19, 20, 16, 14, 18], [5, 6, 22, 14, 15, 20], [12, 13, 23, 19, 15], [9, 10, 11, 15, 14], [1, 2, 3, 21, 20, 15, 17, 23], [5, 16, 15, 19, 21], [3, 4, 5, 20, 19], [6, 7, 8, 14, 16], [0, 1, 19, 17, 13]]
theorem checkedRing2609_3652 : ReverseStar.ringCheck adjRow2609 orders2609_3652 = true := by decide +kernel
noncomputable def orders2610_3653 : Rules.Star.Rows := [[7, 8, 16, 15, 17], [10, 11, 12, 19, 18, 17, 14, 16], [8, 9, 10, 15, 14], [5, 6, 7, 14, 15, 18], [4, 5, 17, 15, 19, 20], [12, 13, 21, 22, 23, 20, 18, 15], [3, 4, 18, 19, 23], [0, 1, 22, 19, 13], [1, 2, 23, 19, 21], [2, 3, 20, 19, 22]]
theorem checkedRing2610_3653 : ReverseStar.ringCheck adjRow2610 orders2610_3653 = true := by decide +kernel
noncomputable def orders2611_3654 : Rules.Star.Rows := [[14, 20, 15, 16, 22], [10, 11, 12, 23, 17, 20, 13, 22], [6, 7, 8, 16, 13, 20], [8, 9, 22, 13, 15], [1, 18, 20, 14, 23], [1, 2, 21, 19, 20, 17], [4, 5, 20, 18, 21], [5, 6, 15, 13, 14, 17, 18, 19], [2, 3, 4, 19, 18], [9, 10, 14, 13, 16], [0, 1, 17, 14, 12]]
theorem checkedRing2611_3654 : ReverseStar.ringCheck adjRow2611 orders2611_3654 = true := by decide +kernel
noncomputable def orders2612_3655 : Rules.Star.Rows := [[10, 11, 14, 18, 17, 16, 15, 19], [11, 12, 20, 18, 13], [6, 7, 22, 19, 13, 16], [5, 6, 15, 13, 17, 21], [13, 18, 23, 21, 16], [1, 2, 3, 23, 17, 13, 14, 20], [9, 10, 13, 15, 22], [0, 1, 18, 14, 12], [4, 5, 16, 17, 23], [7, 8, 9, 19, 15], [3, 4, 21, 17, 18]]
theorem checkedRing2612_3655 : ReverseStar.ringCheck adjRow2612 orders2612_3655 = true := by decide +kernel
noncomputable def orders2613_3656 : Rules.Star.Rows := [[6, 7, 23, 15, 21], [14, 23, 20, 16, 21], [4, 5, 21, 15, 20, 18], [0, 1, 24, 19, 13], [3, 4, 16, 20, 19, 22], [11, 12, 13, 17, 24, 22, 18, 20], [9, 10, 11, 19, 18, 16, 15, 23], [5, 6, 14, 15, 16], [2, 3, 18, 19, 24], [7, 8, 9, 20, 15, 14], [1, 2, 22, 19, 17]]
theorem checkedRing2613_3656 : ReverseStar.ringCheck adjRow2613 orders2613_3656 = true := by decide +kernel
noncomputable def orders2614_3657 : Rules.Star.Rows := [[10, 11, 12, 19, 20, 18, 14, 22], [13, 18, 15, 21, 22], [6, 7, 8, 21, 14, 18, 16], [5, 6, 15, 18, 17], [3, 4, 5, 16, 18], [2, 3, 17, 16, 15, 14, 13, 20], [0, 1, 20, 13, 12], [1, 2, 18, 13, 19], [8, 9, 22, 14, 15], [9, 10, 13, 14, 21]]
theorem checkedRing2614_3657 : ReverseStar.ringCheck adjRow2614 orders2614_3657 = true := by decide +kernel
noncomputable def orders2615_3658 : Rules.Star.Rows := [[11, 12, 13, 23, 22, 20, 19, 15], [9, 10, 11, 14, 19], [5, 21, 18, 20, 17], [3, 4, 5, 16, 20], [7, 8, 9, 19, 20, 16, 21], [9, 15, 14, 20, 18], [2, 3, 17, 16, 18, 19, 14, 22], [5, 6, 7, 18, 16], [1, 2, 20, 14, 23], [0, 1, 22, 14, 13]]
theorem checkedRing2615_3658 : ReverseStar.ringCheck adjRow2615 orders2615_3658 = true := by decide +kernel
noncomputable def orders2616_3659 : Rules.Star.Rows := [[13, 20, 15, 16, 23], [10, 19, 18, 17, 16, 14, 20, 11], [1, 23, 14, 15, 17, 21, 3, 2], [5, 21, 16, 15, 18], [5, 17, 15, 19, 22, 7, 6], [9, 22, 18, 15, 10], [11, 15, 14, 13, 12], [3, 16, 17, 5, 4], [7, 18, 19, 9, 8], [0, 13, 14, 16, 1]]
theorem checkedRing2616_3659 : ReverseStar.ringCheck adjRow2616 orders2616_3659 = true := by decide +kernel
noncomputable def orders2618_3660 : Rules.Star.Rows := [[12, 13, 24, 21, 22, 19, 20, 17], [7, 8, 9, 20, 18], [2, 3, 4, 19, 22, 23], [10, 11, 12, 14, 20], [6, 7, 15, 20, 19], [4, 5, 6, 18, 20, 14, 22, 16], [9, 10, 17, 14, 19, 18, 15], [1, 23, 22, 14, 24], [14, 21, 23, 16, 19], [1, 2, 16, 22, 21], [0, 1, 21, 14, 13]]
theorem checkedRing2618_3660 : ReverseStar.ringCheck adjRow2618 orders2618_3660 = true := by decide +kernel
noncomputable def orders2620_3661 : Rules.Star.Rows := [[11, 12, 13, 15, 17, 20, 22, 24], [0, 1, 17, 14, 13], [3, 4, 5, 18, 19], [1, 19, 20, 14, 15], [5, 6, 20, 19, 16], [1, 2, 3, 16, 18, 20, 17], [6, 7, 23, 22, 14, 17, 19, 18], [9, 10, 24, 22, 23], [14, 20, 23, 21, 24], [7, 8, 9, 21, 22, 20], [10, 11, 14, 22, 21]]
theorem checkedRing2620_3661 : ReverseStar.ringCheck adjRow2620 orders2620_3661 = true := by decide +kernel
noncomputable def orders2621_3662 : Rules.Star.Rows := [[5, 6, 7, 22, 19, 16, 21], [1, 2, 3, 20, 21, 16, 17, 23], [11, 12, 17, 15, 21, 14, 19, 18], [12, 13, 23, 15, 16], [9, 10, 11, 16, 19, 24], [14, 22, 24, 18, 16], [3, 4, 5, 21, 15], [5, 14, 16, 15, 20], [7, 8, 24, 19, 14], [0, 1, 15, 17, 13], [8, 9, 18, 19, 22]]
theorem checkedRing2621_3662 : ReverseStar.ringCheck adjRow2621 orders2621_3662 = true := by decide +kernel
noncomputable def orders2622_3663 : Rules.Star.Rows := [[8, 9, 10, 25, 18, 21, 16], [7, 8, 15, 21, 20], [12, 13, 14, 19, 21, 18], [12, 17, 21, 15, 25], [0, 1, 21, 17, 14], [5, 6, 7, 16, 21, 24, 23, 22], [1, 24, 20, 16, 15, 18, 17, 19], [3, 4, 5, 20, 23], [2, 3, 22, 20, 24], [1, 2, 23, 20, 21], [10, 11, 12, 18, 15]]
theorem checkedRing2622_3663 : ReverseStar.ringCheck adjRow2622 orders2622_3663 = true := by decide +kernel
noncomputable def orders2623_3664 : Rules.Star.Rows := [[12, 13, 16, 21, 20], [7, 21, 15, 13, 18, 17, 23, 22], [1, 2, 3, 24, 23, 16, 18, 25], [13, 14, 25, 17, 16], [4, 5, 22, 23, 24], [11, 12, 15, 21, 26], [7, 8, 9, 26, 20, 15, 16], [5, 6, 7, 16, 23, 19], [16, 17, 24, 19, 22], [3, 4, 19, 23, 17], [0, 1, 17, 18, 14], [9, 10, 11, 20, 21]]
theorem checkedRing2623_3664 : ReverseStar.ringCheck adjRow2623 orders2623_3664 = true := by decide +kernel
end DFlat.Cartwheel.Cover
