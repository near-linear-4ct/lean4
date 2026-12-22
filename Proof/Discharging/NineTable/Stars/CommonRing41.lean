import ReverseStar
import AdjProbeRows41
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders2624_3665 : Rules.Star.Rows := [[9, 10, 11, 21, 18, 19, 23, 24], [0, 1, 18, 17, 14], [12, 13, 14, 16, 18, 21], [1, 22, 19, 15, 21, 17, 16], [15, 18, 22, 25, 23], [6, 7, 8, 24, 23], [11, 12, 17, 18, 15], [1, 2, 25, 19, 18], [4, 5, 6, 20, 24, 15, 19, 25], [8, 9, 15, 23, 20], [2, 3, 4, 23, 19, 22]]
theorem checkedRing2624_3665 : ReverseStar.ringCheck adjRow2624 orders2624_3665 = true := by decide +kernel
noncomputable def orders2625_3666 : Rules.Star.Rows := [[4, 5, 12, 16, 15], [7, 8, 9, 16, 13], [5, 6, 13, 16, 10], [6, 7, 11, 16, 12], [1, 2, 3, 15, 16], [3, 4, 10, 16, 14], [0, 1, 14, 15, 10, 12, 13, 11, 9]]
theorem checkedRing2625_3666 : ReverseStar.ringCheck adjRow2625 orders2625_3666 = true := by decide +kernel
noncomputable def orders2626_3667 : Rules.Star.Rows := [[5, 6, 7, 14, 12], [5, 11, 14, 17, 10, 18, 16, 15, 13], [3, 4, 5, 12, 15], [7, 8, 17, 12, 11], [2, 3, 13, 12, 16], [1, 2, 15, 12, 18], [8, 9, 10, 12, 14], [0, 1, 16, 12, 10]]
theorem checkedRing2626_3667 : ReverseStar.ringCheck adjRow2626 orders2626_3667 = true := by decide +kernel
noncomputable def orders2627_3668 : Rules.Star.Rows := [[0, 1, 12, 14, 10], [1, 2, 17, 14, 11], [3, 4, 5, 16, 14, 17], [8, 9, 10, 11, 12, 17, 13, 16, 15], [6, 7, 8, 14, 16], [5, 6, 15, 14, 13], [2, 3, 13, 14, 12]]
theorem checkedRing2627_3668 : ReverseStar.ringCheck adjRow2627 orders2627_3668 = true := by decide +kernel
noncomputable def orders2628_3669 : Rules.Star.Rows := [[2, 3, 12, 14, 17], [3, 4, 13, 14, 11], [4, 5, 6, 14, 12], [6, 7, 8, 15, 16, 17, 11, 12, 13], [8, 9, 10, 18, 16, 14], [1, 17, 14, 15, 18], [1, 2, 11, 14, 16], [0, 1, 16, 15, 10]]
theorem checkedRing2628_3669 : ReverseStar.ringCheck adjRow2628 orders2628_3669 = true := by decide +kernel
noncomputable def orders2629_3670 : Rules.Star.Rows := [[2, 3, 4, 12, 14, 13, 16, 15, 17], [4, 5, 6, 14, 11], [7, 8, 16, 11, 14], [6, 7, 13, 11, 12], [9, 10, 18, 17, 11, 16], [8, 9, 15, 11, 13], [1, 2, 11, 15, 18], [0, 1, 17, 15, 10]]
theorem checkedRing2629_3670 : ReverseStar.ringCheck adjRow2629 orders2629_3670 = true := by decide +kernel
noncomputable def orders2630_3671 : Rules.Star.Rows := [[5, 6, 17, 14, 12], [4, 5, 11, 14, 13], [2, 3, 4, 12, 14], [1, 2, 13, 12, 11, 17, 16, 15, 18], [8, 9, 10, 18, 14, 16], [7, 8, 15, 14, 17], [6, 7, 16, 14, 11], [0, 1, 14, 15, 10]]
theorem checkedRing2630_3671 : ReverseStar.ringCheck adjRow2630 orders2630_3671 = true := by decide +kernel
noncomputable def orders2631_3672 : Rules.Star.Rows := [[7, 8, 9, 13, 14], [2, 17, 16, 15, 14, 12, 9, 19, 18], [6, 7, 12, 13, 15], [5, 6, 14, 13, 16], [4, 5, 15, 13, 17], [2, 3, 4, 16, 13], [1, 2, 13, 19, 20], [9, 10, 11, 20, 18, 13], [0, 1, 18, 19, 11]]
theorem checkedRing2631_3672 : ReverseStar.ringCheck adjRow2631 orders2631_3672 = true := by decide +kernel
noncomputable def orders2632_3673 : Rules.Star.Rows := [[1, 2, 17, 14, 16], [5, 6, 7, 14, 18], [7, 8, 9, 15, 16, 12, 17, 18, 13], [9, 10, 11, 19, 16, 14], [1, 12, 14, 15, 19], [2, 3, 4, 18, 14, 12], [4, 5, 13, 14, 17], [0, 1, 16, 15, 11]]
theorem checkedRing2632_3673 : ReverseStar.ringCheck adjRow2632 orders2632_3673 = true := by decide +kernel
noncomputable def orders2633_3674 : Rules.Star.Rows := [[8, 9, 10, 15, 18, 13], [8, 12, 18, 16, 19], [0, 1, 18, 15, 11], [10, 11, 14, 18, 12], [5, 6, 19, 13, 18, 17], [3, 4, 5, 16, 18], [1, 2, 3, 17, 16, 13, 12, 15, 14], [6, 7, 8, 13, 16]]
theorem checkedRing2633_3674 : ReverseStar.ringCheck adjRow2633 orders2633_3674 = true := by decide +kernel
noncomputable def orders2634_3675 : Rules.Star.Rows := [[1, 18, 14, 15, 19], [5, 6, 7, 14, 17], [7, 8, 9, 15, 12, 18, 16, 17, 13], [9, 10, 11, 19, 12, 14], [3, 4, 17, 14, 18], [4, 5, 13, 14, 16], [1, 2, 3, 16, 14, 12], [0, 1, 12, 15, 11]]
theorem checkedRing2634_3675 : ReverseStar.ringCheck adjRow2634 orders2634_3675 = true := by decide +kernel
noncomputable def orders2635_3676 : Rules.Star.Rows := [[3, 4, 5, 17, 18, 15, 16, 13, 14], [10, 11, 19, 14, 12, 16], [1, 2, 3, 12, 13, 19], [8, 9, 16, 12, 18], [9, 10, 13, 12, 15], [5, 6, 7, 18, 12], [7, 8, 15, 12, 17], [0, 1, 14, 13, 11]]
theorem checkedRing2635_3676 : ReverseStar.ringCheck adjRow2635 orders2635_3676 = true := by decide +kernel
noncomputable def orders2636_3677 : Rules.Star.Rows := [[7, 8, 9, 17, 18, 13], [6, 7, 12, 18, 14], [5, 6, 13, 18, 16], [2, 3, 4, 16, 18], [4, 5, 14, 18, 15], [9, 10, 11, 19, 18, 12], [1, 2, 15, 16, 14, 13, 12, 17, 19], [0, 1, 18, 17, 11]]
theorem checkedRing2636_3677 : ReverseStar.ringCheck adjRow2636 orders2636_3677 = true := by decide +kernel
noncomputable def orders2637_3678 : Rules.Star.Rows := [[1, 2, 13, 18, 15, 19], [2, 3, 4, 18, 12], [9, 10, 15, 18, 16], [10, 11, 19, 12, 18, 14], [8, 9, 14, 18, 17], [6, 7, 8, 16, 18], [4, 5, 6, 17, 16, 14, 15, 12, 13], [0, 1, 12, 15, 11]]
theorem checkedRing2637_3678 : ReverseStar.ringCheck adjRow2637 orders2637_3678 = true := by decide +kernel
noncomputable def orders2638_3679 : Rules.Star.Rows := [[10, 11, 17, 18, 19, 14, 13, 16, 15], [5, 6, 7, 16, 12, 14], [3, 4, 5, 13, 12, 19], [8, 9, 10, 12, 16], [7, 8, 15, 12, 13], [0, 1, 18, 12, 11], [1, 2, 19, 12, 17], [2, 3, 14, 12, 18]]
theorem checkedRing2638_3679 : ReverseStar.ringCheck adjRow2638 orders2638_3679 = true := by decide +kernel
noncomputable def orders2639_3680 : Rules.Star.Rows := [[9, 10, 18, 14, 12, 17], [11, 14, 13, 19, 17], [6, 19, 12, 14, 16], [1, 2, 3, 15, 16, 13, 12, 11, 18], [3, 4, 5, 16, 14], [5, 6, 13, 14, 15], [7, 8, 9, 11, 12, 19], [0, 1, 14, 11, 10], [6, 7, 17, 12, 13]]
theorem checkedRing2639_3680 : ReverseStar.ringCheck adjRow2639 orders2639_3680 = true := by decide +kernel
noncomputable def orders2640_3681 : Rules.Star.Rows := [[5, 6, 7, 14, 12], [3, 4, 5, 11, 14, 13, 16, 15, 18], [8, 9, 16, 12, 14], [7, 8, 13, 12, 11], [12, 16, 19, 17, 18], [9, 19, 15, 12, 13], [0, 1, 18, 15, 19, 10], [1, 2, 3, 12, 15, 17], [9, 10, 17, 15, 16]]
theorem checkedRing2640_3681 : ReverseStar.ringCheck adjRow2640 orders2640_3681 = true := by decide +kernel
noncomputable def orders2641_3682 : Rules.Star.Rows := [[1, 2, 15, 13, 19], [8, 9, 18, 19, 12, 15, 16, 17, 14], [6, 7, 8, 13, 17], [2, 3, 16, 13, 12], [3, 4, 17, 13, 15], [4, 5, 6, 14, 13, 16], [9, 10, 11, 20, 19, 13], [1, 12, 13, 18, 20], [0, 1, 19, 18, 11]]
theorem checkedRing2641_3682 : ReverseStar.ringCheck adjRow2641 orders2641_3682 = true := by decide +kernel
noncomputable def orders2642_3683 : Rules.Star.Rows := [[3, 4, 5, 19, 13, 16], [7, 8, 17, 18, 14, 15, 16, 12, 19], [1, 15, 13, 18, 20], [1, 2, 16, 13, 14], [2, 3, 12, 13, 15], [8, 9, 10, 18, 13], [10, 11, 20, 14, 13, 17], [5, 6, 7, 13, 12], [0, 1, 14, 18, 11]]
theorem checkedRing2642_3683 : ReverseStar.ringCheck adjRow2642 orders2642_3683 = true := by decide +kernel
noncomputable def orders2643_3684 : Rules.Star.Rows := [[4, 5, 6, 14, 13], [2, 3, 4, 12, 14, 16, 15, 18, 17], [6, 7, 16, 13, 12], [10, 18, 13, 16, 19], [7, 8, 19, 15, 13, 14], [1, 2, 13, 18, 20], [10, 11, 20, 17, 13, 15], [8, 9, 10, 15, 16], [0, 1, 17, 18, 11]]
theorem checkedRing2643_3684 : ReverseStar.ringCheck adjRow2643 orders2643_3684 = true := by decide +kernel
noncomputable def orders2644_3685 : Rules.Star.Rows := [[8, 9, 19, 16, 13], [6, 7, 8, 12, 16, 14], [5, 6, 13, 16, 15], [3, 4, 5, 14, 16], [1, 2, 3, 15, 14, 13, 12, 19, 18], [0, 1, 18, 20, 11], [1, 16, 19, 20, 17], [9, 10, 20, 18, 16, 12], [10, 11, 17, 18, 19]]
theorem checkedRing2644_3685 : ReverseStar.ringCheck adjRow2644 orders2644_3685 = true := by decide +kernel
noncomputable def orders2645_3686 : Rules.Star.Rows := [[8, 9, 18, 16, 13], [6, 7, 8, 12, 16, 14], [5, 6, 13, 16, 15], [3, 4, 5, 14, 16], [2, 3, 15, 14, 13, 12, 18, 17, 19], [10, 11, 20, 19, 16, 18], [9, 10, 17, 16, 12], [1, 2, 16, 17, 20], [0, 1, 19, 17, 11]]
theorem checkedRing2645_3686 : ReverseStar.ringCheck adjRow2645 orders2645_3686 = true := by decide +kernel
noncomputable def orders2646_3687 : Rules.Star.Rows := [[9, 13, 19, 18, 17], [9, 10, 11, 20, 19, 12], [4, 5, 6, 15, 18], [6, 7, 16, 18, 14], [7, 8, 17, 18, 15], [8, 9, 12, 18, 16], [2, 3, 4, 14, 15, 16, 17, 12, 19], [1, 2, 18, 12, 13, 20], [0, 1, 19, 13, 11]]
theorem checkedRing2646_3687 : ReverseStar.ringCheck adjRow2646 orders2646_3687 = true := by decide +kernel
noncomputable def orders2647_3688 : Rules.Star.Rows := [[2, 3, 20, 13, 14], [9, 10, 15, 14, 12, 20, 18, 17, 16], [1, 2, 12, 13, 15, 21], [10, 11, 21, 14, 13], [8, 9, 13, 17, 19], [5, 6, 19, 16, 13, 18], [4, 5, 17, 13, 20], [6, 7, 8, 16, 17], [3, 4, 18, 13, 12], [0, 1, 14, 15, 11]]
theorem checkedRing2647_3688 : ReverseStar.ringCheck adjRow2647 orders2647_3688 = true := by decide +kernel
noncomputable def orders2648_3689 : Rules.Star.Rows := [[0, 1, 18, 13, 11], [10, 11, 12, 18, 14], [9, 10, 13, 18, 15], [7, 8, 9, 14, 18], [5, 6, 7, 18, 20, 21], [1, 2, 3, 19, 20, 18], [1, 17, 20, 16, 7, 15, 14, 13, 12], [3, 4, 21, 20, 17], [16, 18, 17, 19, 21], [4, 5, 16, 20, 19]]
theorem checkedRing2648_3689 : ReverseStar.ringCheck adjRow2648 orders2648_3689 = true := by decide +kernel
noncomputable def orders2649_3690 : Rules.Star.Rows := [[11, 12, 22, 21, 16], [1, 2, 23, 15, 20], [4, 5, 20, 14, 23], [10, 11, 13, 21, 20, 17], [8, 9, 10, 16, 20, 18], [7, 8, 17, 20, 19], [5, 6, 7, 18, 20], [1, 14, 15, 5, 19, 18, 17, 16, 21], [1, 20, 16, 13, 22], [0, 1, 21, 13, 12], [2, 3, 4, 15, 14]]
theorem checkedRing2649_3690 : ReverseStar.ringCheck adjRow2649 orders2649_3690 = true := by decide +kernel
noncomputable def orders2650_3691 : Rules.Star.Rows := [[1, 2, 3, 13, 15, 18], [3, 4, 5, 19, 16, 17, 14, 15, 12], [9, 10, 20, 15, 13, 17], [12, 13, 14, 20, 18], [7, 8, 17, 13, 19], [8, 9, 14, 13, 16], [0, 1, 12, 15, 20, 11], [5, 6, 7, 16, 13], [10, 11, 18, 15, 14]]
theorem checkedRing2650_3691 : ReverseStar.ringCheck adjRow2650 orders2650_3691 = true := by decide +kernel
noncomputable def orders2651_3692 : Rules.Star.Rows := [[3, 4, 5, 19, 16, 17, 14, 15, 13], [1, 2, 3, 12, 15, 18], [10, 20, 15, 12, 17], [12, 14, 20, 18, 13], [7, 8, 17, 12, 19], [8, 9, 10, 14, 12, 16], [0, 1, 13, 15, 20, 11], [5, 6, 7, 16, 12], [10, 11, 18, 15, 14]]
theorem checkedRing2651_3692 : ReverseStar.ringCheck adjRow2651 orders2651_3692 = true := by decide +kernel
noncomputable def orders2652_3693 : Rules.Star.Rows := [[8, 9, 10, 19, 16], [4, 5, 6, 16, 14, 20], [13, 16, 15, 17, 20], [1, 2, 17, 14, 16, 18], [6, 7, 8, 12, 19, 18, 15, 14, 13], [2, 3, 20, 14, 15], [0, 1, 15, 16, 19, 11], [10, 11, 18, 16, 12], [3, 4, 13, 14, 17]]
theorem checkedRing2652_3693 : ReverseStar.ringCheck adjRow2652 orders2652_3693 = true := by decide +kernel
noncomputable def orders2653_3694 : Rules.Star.Rows := [[7, 8, 19, 18, 17], [14, 16, 20, 15, 18], [10, 11, 16, 13, 18, 19], [2, 3, 18, 13, 20], [0, 1, 20, 13, 14, 11], [5, 6, 7, 12, 18], [3, 4, 5, 17, 12, 19, 14, 13, 15], [8, 9, 10, 14, 18, 12], [1, 2, 15, 13, 16]]
theorem checkedRing2653_3694 : ReverseStar.ringCheck adjRow2653 orders2653_3694 = true := by decide +kernel
noncomputable def orders2654_3695 : Rules.Star.Rows := [[4, 14, 16, 15, 21], [2, 16, 13, 4, 3], [6, 21, 13, 16, 17, 7], [1, 18, 19, 20, 17, 15, 13, 14, 2], [7, 15, 16, 20, 9, 8], [0, 12, 19, 16, 1], [11, 20, 16, 18, 12], [9, 17, 16, 19, 11, 10], [4, 13, 15, 6, 5]]
theorem checkedRing2654_3695 : ReverseStar.ringCheck adjRow2654 orders2654_3695 = true := by decide +kernel
noncomputable def orders2655_3696 : Rules.Star.Rows := [[1, 19, 16, 14, 21], [10, 11, 12, 21, 13, 16], [6, 7, 8, 16, 18, 17], [8, 9, 10, 14, 13, 19, 20, 18, 15], [4, 5, 6, 15, 18], [4, 17, 15, 16, 20], [1, 2, 20, 16, 13], [2, 3, 4, 18, 16, 19], [0, 1, 13, 14, 12]]
theorem checkedRing2655_3696 : ReverseStar.ringCheck adjRow2655 orders2655_3696 = true := by decide +kernel
noncomputable def orders2656_3697 : Rules.Star.Rows := [[11, 12, 21, 18, 16, 20], [4, 5, 15, 16, 19, 17], [5, 6, 7, 16, 14], [7, 8, 9, 20, 13, 18, 19, 14, 15], [2, 3, 4, 14, 19], [1, 19, 16, 13, 21], [1, 2, 17, 14, 16, 18], [9, 10, 11, 13, 16], [0, 1, 18, 13, 12]]
theorem checkedRing2656_3697 : ReverseStar.ringCheck adjRow2656 orders2656_3697 = true := by decide +kernel
noncomputable def orders2657_3698 : Rules.Star.Rows := [[11, 12, 19, 16, 14, 20], [3, 4, 5, 15, 18, 17, 20, 13, 16], [5, 6, 7, 18, 14], [1, 2, 3, 14, 13, 19], [8, 9, 21, 20, 14, 18], [7, 8, 17, 14, 15], [0, 1, 16, 13, 12], [11, 13, 14, 17, 21], [9, 10, 11, 20, 17]]
theorem checkedRing2657_3698 : ReverseStar.ringCheck adjRow2657 orders2657_3698 = true := by decide +kernel
noncomputable def orders2658_3699 : Rules.Star.Rows := [[1, 15, 16, 20, 17], [6, 7, 8, 16, 18], [1, 2, 3, 19, 16, 13], [8, 9, 10, 20, 13, 15, 19, 18, 14], [0, 1, 13, 20, 12], [5, 6, 14, 16, 19, 21], [3, 21, 18, 16, 15], [10, 11, 12, 17, 13, 16], [3, 4, 5, 18, 19]]
theorem checkedRing2658_3699 : ReverseStar.ringCheck adjRow2658 orders2658_3699 = true := by decide +kernel
noncomputable def orders2659_3700 : Rules.Star.Rows := [[7, 8, 9, 20, 16, 14], [7, 13, 16, 15, 21], [4, 5, 21, 14, 16, 17], [1, 2, 17, 15, 14, 13, 20, 19, 18], [2, 3, 4, 15, 16], [0, 1, 16, 19, 12], [11, 12, 18, 16, 20], [9, 10, 11, 19, 16, 13], [5, 6, 7, 14, 15]]
theorem checkedRing2659_3700 : ReverseStar.ringCheck adjRow2659 orders2659_3700 = true := by decide +kernel
noncomputable def orders2660_3701 : Rules.Star.Rows := [[11, 12, 20, 16, 14], [9, 10, 11, 13, 16, 19], [1, 2, 21, 18, 16, 20], [5, 6, 17, 19, 14, 13, 20, 15, 18], [6, 7, 8, 19, 16], [4, 5, 16, 15, 21], [8, 9, 14, 16, 17], [0, 1, 15, 16, 13, 12], [2, 3, 4, 18, 15]]
theorem checkedRing2660_3701 : ReverseStar.ringCheck adjRow2660 orders2660_3701 = true := by decide +kernel
noncomputable def orders2661_3702 : Rules.Star.Rows := [[4, 5, 6, 18, 14], [3, 4, 13, 18, 17, 16, 15, 20, 19], [9, 10, 11, 20, 14, 16], [8, 9, 15, 14, 17], [7, 8, 16, 14, 18], [6, 7, 17, 14, 13], [1, 2, 3, 14, 20, 21], [11, 12, 21, 19, 14, 15], [0, 1, 19, 20, 12]]
theorem checkedRing2661_3702 : ReverseStar.ringCheck adjRow2661 orders2661_3702 = true := by decide +kernel
noncomputable def orders2662_3703 : Rules.Star.Rows := [[1, 2, 3, 14, 16, 19], [3, 4, 5, 20, 17, 18, 15, 16, 13], [9, 10, 21, 16, 14, 18], [12, 19, 13, 14, 15, 21], [7, 8, 18, 14, 20], [8, 9, 15, 14, 17], [0, 1, 13, 16, 12], [5, 6, 7, 17, 14], [10, 11, 12, 16, 15]]
theorem checkedRing2662_3703 : ReverseStar.ringCheck adjRow2662 orders2662_3703 = true := by decide +kernel
noncomputable def orders2663_3704 : Rules.Star.Rows := [[10, 11, 20, 16, 18], [3, 4, 5, 16, 15], [1, 2, 3, 14, 16, 21], [5, 17, 19, 18, 13, 20, 21, 15, 14], [5, 6, 7, 19, 16], [8, 9, 10, 13, 16, 19], [7, 8, 18, 16, 17], [11, 12, 21, 16, 13], [0, 1, 15, 16, 20, 12]]
theorem checkedRing2663_3704 : ReverseStar.ringCheck adjRow2663 orders2663_3704 = true := by decide +kernel
noncomputable def orders2664_3705 : Rules.Star.Rows := [[5, 6, 20, 16, 14], [3, 4, 5, 13, 16, 15], [1, 2, 3, 14, 16], [1, 15, 14, 13, 20, 19, 18, 17, 21], [10, 11, 12, 21, 16, 18], [8, 9, 10, 17, 16, 19], [7, 8, 18, 16, 20], [6, 7, 19, 16, 13], [0, 1, 16, 17, 12]]
theorem checkedRing2664_3705 : ReverseStar.ringCheck adjRow2664 orders2664_3705 = true := by decide +kernel
noncomputable def orders2665_3706 : Rules.Star.Rows := [[4, 5, 6, 15, 13], [2, 3, 4, 12, 15, 14, 17, 16, 19], [13, 15, 18, 20, 17], [6, 7, 18, 14, 13, 12], [10, 11, 21, 19, 13, 17], [9, 10, 16, 13, 14, 20], [7, 8, 20, 14, 15], [1, 2, 13, 16, 21], [8, 9, 17, 14, 18], [0, 1, 19, 16, 11]]
theorem checkedRing2665_3706 : ReverseStar.ringCheck adjRow2665 orders2665_3706 = true := by decide +kernel
noncomputable def orders2666_3707 : Rules.Star.Rows := [[8, 9, 13, 18, 19], [9, 10, 11, 17, 16, 14, 15, 18, 12], [3, 4, 15, 13, 16, 21], [4, 5, 18, 13, 14], [13, 17, 20, 21, 14], [0, 1, 20, 16, 13, 11], [5, 6, 19, 12, 13, 15], [6, 7, 8, 12, 18], [1, 2, 21, 16, 17], [2, 3, 14, 16, 20]]
theorem checkedRing2666_3707 : ReverseStar.ringCheck adjRow2666 orders2666_3707 = true := by decide +kernel
noncomputable def orders2667_3708 : Rules.Star.Rows := [[3, 4, 21, 20, 18, 16], [1, 2, 14, 15, 19], [2, 16, 18, 15, 13], [13, 14, 18, 17, 19], [2, 3, 12, 18, 14], [9, 10, 11, 19, 15, 18], [7, 8, 9, 17, 15, 14, 16, 12, 20], [0, 1, 13, 15, 17, 11], [6, 7, 18, 12, 21], [4, 5, 6, 20, 12]]
theorem checkedRing2667_3708 : ReverseStar.ringCheck adjRow2667 orders2667_3708 = true := by decide +kernel
noncomputable def orders2668_3709 : Rules.Star.Rows := [[7, 8, 13, 18, 20], [8, 9, 19, 14, 18, 12], [13, 19, 21, 15, 18], [0, 1, 18, 14, 21, 11], [2, 3, 4, 17, 18], [4, 5, 6, 20, 18, 16], [1, 2, 16, 17, 20, 12, 13, 14, 15], [9, 10, 21, 14, 13], [6, 7, 12, 18, 17], [10, 11, 15, 14, 19]]
theorem checkedRing2668_3709 : ReverseStar.ringCheck adjRow2668 orders2668_3709 = true := by decide +kernel
noncomputable def orders2669_3710 : Rules.Star.Rows := [[6, 7, 8, 16, 15, 14, 21, 20, 19], [11, 12, 22, 21, 13, 15], [10, 11, 14, 13, 16], [8, 9, 10, 15, 13], [3, 4, 18, 19, 20], [4, 5, 6, 19, 17], [6, 13, 20, 17, 18], [2, 3, 17, 19, 13, 21], [1, 2, 20, 13, 14, 22], [0, 1, 21, 14, 12]]
theorem checkedRing2669_3710 : ReverseStar.ringCheck adjRow2669 orders2669_3710 = true := by decide +kernel
noncomputable def orders2670_3711 : Rules.Star.Rows := [[10, 11, 12, 22, 15, 14], [9, 10, 13, 15, 21, 20], [1, 21, 14, 13, 22], [7, 8, 20, 21, 17], [5, 6, 7, 16, 21, 18], [4, 5, 17, 21, 19], [2, 3, 4, 18, 21], [8, 9, 14, 21, 16], [1, 2, 19, 18, 17, 16, 20, 14, 15], [0, 1, 15, 13, 12]]
theorem checkedRing2670_3711 : ReverseStar.ringCheck adjRow2670 orders2670_3711 = true := by decide +kernel
noncomputable def orders2671_3712 : Rules.Star.Rows := [[10, 11, 12, 22, 20, 14], [10, 13, 20, 15, 16], [2, 3, 21, 19, 18, 17, 16, 14, 20], [8, 9, 10, 14, 15, 17], [7, 8, 16, 15, 18], [6, 7, 17, 15, 19], [5, 6, 18, 15, 21], [1, 2, 15, 14, 13, 22], [3, 4, 5, 19, 15], [0, 1, 20, 13, 12]]
theorem checkedRing2671_3712 : ReverseStar.ringCheck adjRow2671 orders2671_3712 = true := by decide +kernel
noncomputable def orders2672_3713 : Rules.Star.Rows := [[9, 10, 17, 16, 20], [1, 2, 3, 16, 22, 21], [3, 18, 19, 20, 14, 17, 12, 22, 15], [10, 11, 12, 16, 14], [3, 4, 5, 23, 19, 16], [7, 20, 16, 18, 23], [7, 8, 9, 14, 16, 19], [0, 1, 15, 22, 13], [12, 13, 21, 15, 16], [5, 6, 7, 19, 18]]
theorem checkedRing2672_3713 : ReverseStar.ringCheck adjRow2672 orders2672_3713 = true := by decide +kernel
noncomputable def orders2673_3714 : Rules.Star.Rows := [[0, 1, 19, 15, 13], [12, 13, 14, 19, 16], [10, 11, 12, 15, 19, 21], [5, 6, 19, 18, 20], [1, 2, 3, 20, 17, 19], [1, 18, 17, 6, 22, 21, 16, 15, 14], [3, 4, 5, 17, 18], [10, 16, 19, 22, 23], [6, 7, 8, 23, 21, 19], [8, 9, 10, 21, 22]]
theorem checkedRing2673_3714 : ReverseStar.ringCheck adjRow2673 orders2673_3714 = true := by decide +kernel
noncomputable def orders2674_3715 : Rules.Star.Rows := [[4, 5, 6, 13, 15, 14, 17, 16, 20], [6, 7, 8, 15, 12], [12, 15, 21, 19, 17], [8, 9, 21, 14, 12, 13], [1, 2, 20, 12, 17, 18], [12, 14, 19, 18, 16], [0, 1, 16, 17, 19, 11], [11, 18, 17, 14, 21], [2, 3, 4, 12, 16], [9, 10, 11, 19, 14, 15]]
theorem checkedRing2674_3715 : ReverseStar.ringCheck adjRow2674 orders2674_3715 = true := by decide +kernel
noncomputable def orders2675_3716 : Rules.Star.Rows := [[14, 16, 22, 19, 20, 21], [10, 11, 12, 16, 13, 21], [8, 9, 21, 20, 17], [0, 1, 22, 13, 14, 12], [7, 8, 15, 20, 18], [5, 6, 7, 17, 20], [2, 3, 20, 13, 22], [3, 4, 5, 18, 17, 15, 21, 13, 19], [9, 10, 14, 13, 20, 15], [1, 2, 19, 13, 16]]
theorem checkedRing2675_3716 : ReverseStar.ringCheck adjRow2675 orders2675_3716 = true := by decide +kernel
noncomputable def orders2676_3717 : Rules.Star.Rows := [[11, 14, 15, 17, 21], [10, 20, 18, 15, 13, 11], [3, 16, 17, 13, 14, 18, 19, 5, 4], [1, 22, 17, 15, 3, 2], [13, 15, 16, 22, 21], [7, 19, 15, 14, 20, 8], [5, 15, 18, 7, 6], [8, 18, 14, 10, 9], [11, 13, 17, 22, 12], [0, 12, 21, 17, 16, 1]]
theorem checkedRing2676_3717 : ReverseStar.ringCheck adjRow2676 orders2676_3717 = true := by decide +kernel
noncomputable def orders2677_3718 : Rules.Star.Rows := [[1, 2, 21, 17, 18, 20], [7, 8, 9, 18, 16, 22], [5, 22, 15, 18, 17], [4, 5, 16, 18, 14, 21], [9, 10, 11, 19, 20, 14, 17, 16, 15], [11, 12, 13, 23, 20, 18], [1, 14, 18, 19, 23], [2, 3, 4, 17, 14], [5, 6, 7, 15, 16], [0, 1, 20, 19, 13]]
theorem checkedRing2677_3718 : ReverseStar.ringCheck adjRow2677 orders2677_3718 = true := by decide +kernel
noncomputable def orders2678_3719 : Rules.Star.Rows := [[10, 15, 16, 18, 22], [10, 11, 23, 19, 16, 14], [3, 4, 5, 17, 18, 14, 15, 19, 20], [5, 6, 7, 18, 16], [7, 8, 22, 14, 16, 17], [13, 21, 20, 16, 15, 23], [1, 2, 3, 16, 19, 21], [0, 1, 20, 19, 13], [8, 9, 10, 14, 18], [11, 12, 13, 19, 15]]
theorem checkedRing2678_3719 : ReverseStar.ringCheck adjRow2678 orders2678_3719 = true := by decide +kernel
noncomputable def orders2679_3720 : Rules.Star.Rows := [[3, 4, 5, 18, 15, 16, 19, 20, 17], [7, 8, 16, 14, 18], [8, 9, 23, 19, 14, 15], [1, 2, 3, 14, 20, 21], [5, 6, 7, 15, 14], [11, 22, 20, 14, 16, 23], [13, 21, 17, 14, 19, 22], [0, 1, 17, 20, 13], [11, 12, 13, 20, 19], [9, 10, 11, 19, 16]]
theorem checkedRing2679_3720 : ReverseStar.ringCheck adjRow2679 orders2679_3720 = true := by decide +kernel
noncomputable def orders2680_3721 : Rules.Star.Rows := [[5, 6, 7, 18, 15, 13], [3, 4, 5, 12, 15, 14, 17, 16, 19], [10, 17, 13, 15, 21], [12, 18, 21, 14, 13], [13, 17, 20, 22, 19], [10, 20, 16, 13, 14], [7, 8, 9, 21, 15, 12], [1, 2, 3, 13, 16, 22], [10, 11, 22, 16, 17], [9, 10, 14, 15, 18], [0, 1, 19, 16, 20, 11]]
theorem checkedRing2680_3721 : ReverseStar.ringCheck adjRow2680 orders2680_3721 = true := by decide +kernel
noncomputable def orders2681_3722 : Rules.Star.Rows := [[7, 8, 16, 18, 24], [3, 4, 5, 24, 18, 15], [3, 14, 18, 16, 9, 19, 20, 21, 17], [8, 9, 15, 18, 13], [1, 2, 3, 15, 21, 22], [13, 16, 15, 14, 24], [9, 10, 11, 20, 15], [11, 23, 21, 15, 19], [15, 20, 23, 22, 17], [0, 1, 17, 21, 23, 12], [11, 12, 22, 21, 20], [5, 6, 7, 13, 18, 14]]
theorem checkedRing2681_3722 : ReverseStar.ringCheck adjRow2681 orders2681_3722 = true := by decide +kernel
noncomputable def orders2682_3723 : Rules.Star.Rows := [[9, 10, 15, 16, 22, 17, 18, 19, 20], [10, 11, 12, 16, 14], [12, 13, 22, 14, 15], [1, 2, 3, 18, 14, 22], [3, 4, 23, 19, 14, 17], [14, 18, 23, 21, 20], [7, 8, 9, 14, 19, 21], [5, 6, 7, 20, 19, 23], [0, 1, 17, 14, 16, 13], [4, 5, 21, 19, 18]]
theorem checkedRing2682_3723 : ReverseStar.ringCheck adjRow2682 orders2682_3723 = true := by decide +kernel
noncomputable def orders2683_3724 : Rules.Star.Rows := [[6, 7, 8, 15, 16, 17, 18, 19, 20], [1, 2, 3, 19, 18, 23], [8, 9, 10, 16, 13], [10, 11, 21, 17, 13, 15], [13, 16, 21, 22, 18], [13, 17, 22, 23, 14, 19], [3, 4, 20, 13, 18, 14], [4, 5, 6, 13, 19], [11, 12, 22, 17, 16], [12, 23, 18, 17, 21], [0, 1, 14, 18, 22, 12]]
theorem checkedRing2683_3724 : ReverseStar.ringCheck adjRow2683 orders2683_3724 = true := by decide +kernel
noncomputable def orders2684_3725 : Rules.Star.Rows := [[0, 1, 20, 21, 22, 14], [11, 18, 21, 17, 25], [7, 8, 9, 25, 16, 21], [11, 12, 13, 22, 21, 16], [3, 24, 23, 21, 20], [1, 2, 3, 19, 21, 15], [7, 17, 16, 18, 22, 15, 20, 19, 23], [13, 14, 15, 21, 18], [5, 6, 7, 21, 19, 24], [3, 4, 5, 23, 19], [9, 10, 11, 16, 17]]
theorem checkedRing2684_3725 : ReverseStar.ringCheck adjRow2684 orders2684_3725 = true := by decide +kernel
noncomputable def orders2685_3726 : Rules.Star.Rows := [[4, 5, 21, 18, 16], [3, 4, 15, 18, 17], [1, 2, 3, 16, 18, 24], [15, 21, 20, 19, 23, 22, 24, 17, 16], [8, 9, 10, 23, 18, 20], [7, 8, 19, 18, 21], [5, 6, 7, 20, 18, 15], [12, 13, 14, 24, 18, 23], [10, 11, 12, 22, 18, 19], [0, 1, 17, 18, 22, 14]]
theorem checkedRing2685_3726 : ReverseStar.ringCheck adjRow2685 orders2685_3726 = true := by decide +kernel
noncomputable def orders2686_3727 : Rules.Star.Rows := [[11, 12, 13, 16, 22, 17], [13, 14, 25, 20, 22, 15], [11, 15, 22, 19, 18], [9, 10, 11, 17, 19], [7, 8, 9, 18, 17, 22], [16, 25, 23, 24, 21, 22], [4, 5, 22, 20, 24], [5, 6, 7, 19, 17, 15, 16, 20, 21], [1, 2, 3, 24, 20, 25], [3, 4, 21, 20, 23], [0, 1, 23, 20, 16, 14]]
theorem checkedRing2686_3727 : ReverseStar.ringCheck adjRow2686 orders2686_3727 = true := by decide +kernel
noncomputable def orders2687_3728 : Rules.Star.Rows := [[7, 8, 9, 14, 13, 16, 15], [1, 2, 3, 17, 16, 12, 14, 18, 19], [9, 10, 18, 13, 12], [5, 6, 7, 12, 16], [5, 15, 12, 13, 17], [3, 4, 5, 16, 13], [10, 11, 19, 13, 14], [0, 1, 13, 18, 11]]
theorem checkedRing2687_3728 : ReverseStar.ringCheck adjRow2687 orders2687_3728 = true := by decide +kernel
end DFlat.Cartwheel.Cover
