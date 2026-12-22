import ReverseStar
import AdjProbeRows42
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders2688_3729 : Rules.Star.Rows := [[8, 9, 10, 14, 13], [6, 7, 8, 12, 14, 16, 15], [10, 18, 16, 13, 12], [5, 6, 13, 16, 17], [1, 2, 3, 17, 15, 13, 14, 18, 19], [3, 4, 5, 15, 16], [10, 11, 19, 16, 14], [0, 1, 16, 18, 11]]
theorem checkedRing2688_3729 : ReverseStar.ringCheck adjRow2688 orders2688_3729 = true := by decide +kernel
noncomputable def orders2689_3730 : Rules.Star.Rows := [[7, 8, 15, 18, 13], [6, 7, 12, 18, 17], [9, 10, 11, 19, 16, 18, 15], [8, 9, 14, 18, 12], [1, 2, 18, 14, 19], [4, 5, 6, 13, 18], [2, 3, 4, 17, 13, 12, 15, 14, 16], [0, 1, 16, 14, 11]]
theorem checkedRing2689_3730 : ReverseStar.ringCheck adjRow2689 orders2689_3730 = true := by decide +kernel
noncomputable def orders2690_3731 : Rules.Star.Rows := [[3, 4, 14, 16, 19], [1, 2, 18, 17, 20], [4, 5, 15, 16, 12], [5, 6, 7, 16, 14], [7, 8, 9, 17, 18, 19, 12, 14, 15], [9, 10, 11, 20, 13, 18, 16], [2, 19, 16, 17, 13], [2, 3, 12, 16, 18], [0, 1, 13, 17, 11]]
theorem checkedRing2690_3731 : ReverseStar.ringCheck adjRow2690 orders2690_3731 = true := by decide +kernel
noncomputable def orders2691_3732 : Rules.Star.Rows := [[7, 8, 9, 20, 16], [5, 6, 7, 16, 15], [4, 5, 14, 16, 17], [2, 17, 15, 14, 7, 13, 20, 18, 19], [2, 3, 4, 15, 16], [10, 11, 12, 21, 19, 16, 20], [1, 2, 16, 18, 21], [9, 10, 18, 16, 13], [0, 1, 19, 18, 12]]
theorem checkedRing2691_3732 : ReverseStar.ringCheck adjRow2691 orders2691_3732 = true := by decide +kernel
noncomputable def orders2692_3733 : Rules.Star.Rows := [[8, 9, 20, 16, 15], [5, 6, 16, 17, 21], [6, 7, 8, 13, 16], [2, 17, 14, 6, 15, 13, 20, 19, 18], [2, 3, 21, 14, 16], [1, 2, 16, 19, 22], [10, 11, 12, 22, 18, 16, 20], [9, 10, 19, 16, 13], [3, 4, 5, 14, 17], [0, 1, 18, 19, 12]]
theorem checkedRing2692_3733 : ReverseStar.ringCheck adjRow2692 orders2692_3733 = true := by decide +kernel
noncomputable def orders2693_3734 : Rules.Star.Rows := [[5, 6, 23, 16, 14], [5, 13, 16, 9, 18, 15, 17, 21, 22], [11, 20, 17, 14, 18], [8, 9, 14, 13, 23], [1, 2, 21, 14, 15, 20, 19], [9, 10, 11, 15, 14], [0, 1, 17, 20, 12], [11, 12, 19, 17, 15], [2, 3, 22, 14, 17], [3, 4, 5, 14, 21], [6, 7, 8, 16, 13]]
theorem checkedRing2693_3734 : ReverseStar.ringCheck adjRow2693 orders2693_3734 = true := by decide +kernel
noncomputable def orders2694_3735 : Rules.Star.Rows := [[6, 7, 15, 19, 16], [2, 3, 4, 16, 14, 18], [13, 16, 19, 17, 18], [7, 8, 9, 19, 12], [4, 5, 6, 12, 19, 14, 13], [1, 18, 14, 19, 20], [1, 2, 13, 14, 17], [9, 10, 11, 20, 17, 14, 16, 12, 15], [0, 1, 17, 19, 11]]
theorem checkedRing2694_3735 : ReverseStar.ringCheck adjRow2694 orders2694_3735 = true := by decide +kernel
noncomputable def orders2695_3736 : Rules.Star.Rows := [[6, 7, 15, 18, 19], [2, 3, 16, 17, 14], [1, 2, 13, 17, 20], [7, 8, 9, 17, 18, 12], [3, 4, 5, 19, 18, 17, 13], [9, 10, 11, 20, 14, 13, 16, 18, 15], [12, 15, 17, 16, 19], [5, 6, 12, 18, 16], [0, 1, 14, 17, 11]]
theorem checkedRing2695_3736 : ReverseStar.ringCheck adjRow2695 orders2695_3736 = true := by decide +kernel
noncomputable def orders2696_3737 : Rules.Star.Rows := [[2, 3, 16, 13, 18], [9, 10, 11, 20, 18, 12, 16, 14, 19], [13, 16, 15, 17, 19], [5, 6, 7, 17, 14, 16], [3, 4, 5, 15, 14, 13, 12], [7, 8, 19, 14, 15], [1, 2, 12, 13, 20], [8, 9, 13, 14, 17], [0, 1, 18, 13, 11]]
theorem checkedRing2696_3737 : ReverseStar.ringCheck adjRow2696 orders2696_3737 = true := by decide +kernel
noncomputable def orders2697_3738 : Rules.Star.Rows := [[6, 7, 8, 17, 13, 14, 15], [12, 17, 16, 19, 14], [1, 2, 3, 18, 15, 12, 13, 19, 20], [5, 6, 12, 14, 18], [9, 10, 19, 13, 17], [8, 9, 16, 13, 12], [3, 4, 5, 15, 14], [10, 11, 20, 14, 13, 16], [0, 1, 14, 19, 11]]
theorem checkedRing2697_3738 : ReverseStar.ringCheck adjRow2697 orders2697_3738 = true := by decide +kernel
noncomputable def orders2698_3739 : Rules.Star.Rows := [[4, 5, 6, 17, 14, 15, 18, 19, 16], [8, 20, 15, 13, 17], [10, 11, 12, 18, 13, 14, 20], [2, 3, 4, 13, 19], [6, 7, 8, 14, 13], [12, 21, 19, 13, 15], [1, 2, 16, 13, 18, 21], [8, 9, 10, 15, 14], [0, 1, 19, 18, 12]]
theorem checkedRing2698_3739 : ReverseStar.ringCheck adjRow2698 orders2698_3739 = true := by decide +kernel
noncomputable def orders2699_3740 : Rules.Star.Rows := [[7, 8, 16, 18, 17], [12, 19, 20, 18, 15], [12, 14, 18, 16, 21], [8, 9, 10, 21, 15, 18, 13], [5, 6, 7, 13, 18], [3, 4, 5, 17, 13, 16, 15, 14, 20], [0, 1, 20, 14, 12], [1, 2, 3, 18, 14, 19], [10, 11, 12, 15, 16]]
theorem checkedRing2699_3740 : ReverseStar.ringCheck adjRow2699 orders2699_3740 = true := by decide +kernel
noncomputable def orders2700_3741 : Rules.Star.Rows := [[8, 9, 10, 16, 17, 18, 14, 15, 20], [5, 15, 13, 18, 21], [5, 6, 20, 13, 14], [10, 11, 12, 19, 17, 13], [1, 18, 13, 16, 19], [1, 2, 3, 21, 14, 13, 17], [0, 1, 17, 16, 12], [6, 7, 8, 13, 15], [3, 4, 5, 14, 18]]
theorem checkedRing2700_3741 : ReverseStar.ringCheck adjRow2700 orders2700_3741 = true := by decide +kernel
noncomputable def orders2701_3742 : Rules.Star.Rows := [[4, 14, 16, 15, 20], [4, 5, 17, 16, 13], [1, 2, 20, 13, 16, 19, 21], [8, 9, 10, 19, 15, 13, 14, 17, 18], [5, 6, 18, 16, 14], [6, 7, 8, 16, 17], [10, 11, 12, 21, 15, 16], [2, 3, 4, 13, 15], [0, 1, 15, 19, 12]]
theorem checkedRing2701_3742 : ReverseStar.ringCheck adjRow2701 orders2701_3742 = true := by decide +kernel
noncomputable def orders2702_3743 : Rules.Star.Rows := [[8, 9, 10, 15, 19, 16, 17, 18, 20], [0, 1, 19, 15, 12], [10, 11, 12, 14, 19, 13], [1, 2, 17, 13, 19], [2, 3, 18, 13, 16], [3, 4, 5, 21, 20, 13, 17], [1, 16, 13, 15, 14], [7, 8, 13, 18, 21], [5, 6, 7, 20, 18]]
theorem checkedRing2702_3743 : ReverseStar.ringCheck adjRow2702 orders2702_3743 = true := by decide +kernel
noncomputable def orders2703_3744 : Rules.Star.Rows := [[5, 6, 16, 15, 17], [10, 11, 19, 16, 20], [1, 2, 3, 17, 13, 16, 18], [6, 7, 8, 20, 14, 19, 18, 15, 13], [3, 4, 5, 13, 15], [1, 15, 16, 19, 21], [11, 12, 21, 18, 16, 14], [8, 9, 10, 14, 16], [0, 1, 18, 19, 12]]
theorem checkedRing2703_3744 : ReverseStar.ringCheck adjRow2703 orders2703_3744 = true := by decide +kernel
noncomputable def orders2704_3745 : Rules.Star.Rows := [[1, 16, 18, 19, 20], [5, 21, 20, 17, 6], [7, 17, 20, 19, 8], [0, 12, 18, 13, 1], [6, 14, 20, 15, 7], [10, 19, 13, 16, 12, 11], [8, 15, 20, 13, 18, 10, 9], [1, 13, 19, 15, 17, 14, 21, 3, 2], [3, 20, 14, 5, 4]]
theorem checkedRing2704_3745 : ReverseStar.ringCheck adjRow2704 orders2704_3745 = true := by decide +kernel
noncomputable def orders2705_3746 : Rules.Star.Rows := [[8, 9, 16, 20, 14], [6, 7, 8, 13, 20], [10, 11, 12, 19, 17, 20, 16], [9, 10, 15, 20, 13], [1, 21, 18, 20, 15, 19], [3, 4, 20, 17, 21], [0, 1, 17, 15, 12], [4, 5, 6, 14, 13, 16, 15, 17, 18], [1, 2, 3, 18, 17]]
theorem checkedRing2705_3746 : ReverseStar.ringCheck adjRow2705 orders2705_3746 = true := by decide +kernel
noncomputable def orders2706_3747 : Rules.Star.Rows := [[2, 3, 20, 16, 14], [2, 13, 16, 15, 21], [10, 11, 12, 19, 21, 14, 16], [8, 9, 10, 15, 14, 13, 20, 18, 17], [6, 7, 8, 16, 18], [5, 6, 17, 16, 20], [0, 1, 21, 15, 12], [3, 4, 5, 18, 16, 13], [1, 2, 14, 15, 19]]
theorem checkedRing2706_3747 : ReverseStar.ringCheck adjRow2706 orders2706_3747 = true := by decide +kernel
noncomputable def orders2707_3748 : Rules.Star.Rows := [[2, 3, 4, 19, 16, 14], [2, 13, 16, 17, 18], [6, 7, 8, 16, 20], [8, 9, 10, 17, 14, 13, 19, 20, 15], [10, 11, 12, 21, 18, 14, 16], [1, 2, 14, 17, 21], [4, 5, 20, 16, 13], [5, 6, 15, 16, 19], [0, 1, 18, 17, 12]]
theorem checkedRing2707_3748 : ReverseStar.ringCheck adjRow2707 orders2707_3748 = true := by decide +kernel
noncomputable def orders2708_3749 : Rules.Star.Rows := [[7, 8, 20, 18, 19], [11, 12, 21, 17, 16, 18, 15], [9, 10, 11, 14, 18, 20], [2, 3, 18, 14, 17], [1, 2, 16, 14, 21], [3, 4, 5, 19, 13, 20, 15, 14, 16], [5, 6, 7, 13, 18], [8, 9, 15, 18, 13], [0, 1, 17, 14, 12]]
theorem checkedRing2708_3749 : ReverseStar.ringCheck adjRow2708 orders2708_3749 = true := by decide +kernel
noncomputable def orders2709_3750 : Rules.Star.Rows := [[10, 11, 12, 18, 19, 16, 14, 15, 17], [4, 5, 15, 13, 16], [5, 6, 21, 20, 17, 13, 14], [2, 3, 4, 14, 13, 19], [9, 10, 13, 15, 20], [0, 1, 19, 13, 12], [1, 2, 16, 13, 18], [8, 9, 17, 15, 21], [6, 7, 8, 20, 15]]
theorem checkedRing2709_3750 : ReverseStar.ringCheck adjRow2709 orders2709_3750 = true := by decide +kernel
noncomputable def orders2710_3751 : Rules.Star.Rows := [[2, 3, 17, 18, 16, 15, 14, 20, 19], [8, 9, 10, 20, 13, 15], [7, 8, 14, 13, 16], [6, 7, 15, 13, 18], [3, 4, 5, 18, 13], [5, 6, 16, 13, 17], [1, 2, 13, 20, 21], [10, 11, 12, 21, 19, 13, 14], [0, 1, 19, 20, 12]]
theorem checkedRing2710_3751 : ReverseStar.ringCheck adjRow2710 orders2710_3751 = true := by decide +kernel
noncomputable def orders2711_3752 : Rules.Star.Rows := [[4, 5, 6, 18, 16], [1, 2, 19, 15, 21], [15, 19, 20, 16, 18], [9, 10, 11, 21, 13, 19, 14, 18, 17], [3, 4, 12, 18, 14, 20], [7, 8, 9, 15, 18], [6, 7, 17, 15, 14, 16, 12], [2, 20, 14, 15, 13], [2, 3, 16, 14, 19], [0, 1, 13, 15, 11]]
theorem checkedRing2711_3752 : ReverseStar.ringCheck adjRow2711 orders2711_3752 = true := by decide +kernel
noncomputable def orders2712_3753 : Rules.Star.Rows := [[7, 8, 16, 13, 14], [3, 4, 5, 14, 12, 16, 15, 18, 17], [5, 6, 7, 12, 13], [9, 19, 18, 13, 16], [8, 9, 15, 13, 12], [1, 2, 3, 13, 18, 20, 21], [13, 15, 19, 20, 17], [9, 10, 20, 18, 15], [10, 11, 21, 17, 18, 19], [0, 1, 17, 20, 11]]
theorem checkedRing2712_3753 : ReverseStar.ringCheck adjRow2712 orders2712_3753 = true := by decide +kernel
noncomputable def orders2713_3754 : Rules.Star.Rows := [[6, 7, 8, 15, 13, 19, 20], [10, 11, 14, 16, 17, 18, 19, 12, 15], [0, 1, 16, 13, 11], [8, 9, 10, 13, 12], [1, 2, 17, 13, 14], [2, 3, 18, 13, 16], [3, 4, 21, 19, 13, 17], [12, 13, 18, 21, 20], [5, 6, 12, 19, 21], [4, 5, 20, 19, 18]]
theorem checkedRing2713_3754 : ReverseStar.ringCheck adjRow2713 orders2713_3754 = true := by decide +kernel
noncomputable def orders2714_3755 : Rules.Star.Rows := [[6, 7, 8, 14, 15], [8, 9, 10, 21, 20, 15, 13], [5, 6, 13, 14, 20, 18, 19, 17, 16], [3, 4, 5, 15, 17], [2, 3, 16, 15, 19], [12, 22, 19, 15, 20], [1, 2, 17, 15, 18, 22], [12, 18, 15, 14, 21], [10, 11, 12, 20, 14], [0, 1, 19, 18, 12]]
theorem checkedRing2714_3755 : ReverseStar.ringCheck adjRow2714 orders2714_3755 = true := by decide +kernel
noncomputable def orders2715_3756 : Rules.Star.Rows := [[3, 16, 18, 14, 21], [5, 21, 13, 18, 7, 6], [1, 17, 18, 16, 2], [2, 15, 18, 13, 3], [1, 22, 19, 18, 15], [7, 14, 13, 16, 15, 17, 19, 20, 8], [10, 20, 18, 17, 22, 12, 11], [8, 18, 19, 10, 9], [3, 13, 14, 5, 4], [0, 12, 19, 17, 1]]
theorem checkedRing2715_3756 : ReverseStar.ringCheck adjRow2715 orders2715_3756 = true := by decide +kernel
noncomputable def orders2716_3757 : Rules.Star.Rows := [[9, 10, 21, 18, 15], [6, 7, 8, 15, 17], [8, 9, 13, 18, 16, 17, 14], [4, 17, 15, 18, 20], [4, 5, 6, 14, 15, 16], [1, 2, 20, 16, 15, 13, 21, 19, 22], [11, 12, 22, 18, 21], [2, 3, 4, 16, 18], [10, 11, 19, 18, 13], [0, 1, 18, 19, 12]]
theorem checkedRing2716_3757 : ReverseStar.ringCheck adjRow2716 orders2716_3757 = true := by decide +kernel
noncomputable def orders2717_3758 : Rules.Star.Rows := [[8, 9, 10, 16, 14], [6, 7, 8, 13, 16, 15, 17, 21, 20], [11, 19, 17, 14, 16], [10, 11, 15, 14, 13], [1, 2, 21, 14, 15, 19, 22], [3, 4, 5, 20, 21], [11, 12, 22, 17, 15], [5, 6, 14, 21, 18], [2, 3, 18, 20, 14, 17], [0, 1, 17, 19, 12]]
theorem checkedRing2717_3758 : ReverseStar.ringCheck adjRow2717 orders2717_3758 = true := by decide +kernel
noncomputable def orders2718_3759 : Rules.Star.Rows := [[2, 3, 21, 20, 14], [1, 2, 13, 20, 16, 15, 22], [10, 11, 12, 22, 14, 16], [10, 15, 14, 20, 17], [9, 10, 16, 20, 18], [7, 8, 9, 17, 20], [4, 5, 6, 20, 21], [6, 7, 18, 17, 16, 14, 13, 21, 19], [3, 4, 19, 20, 13], [0, 1, 14, 15, 12]]
theorem checkedRing2718_3759 : ReverseStar.ringCheck adjRow2718 orders2718_3759 = true := by decide +kernel
noncomputable def orders2719_3760 : Rules.Star.Rows := [[7, 8, 16, 20, 21], [10, 17, 19, 20, 15], [9, 10, 14, 20, 16], [8, 9, 15, 20, 13], [10, 11, 12, 22, 19, 14], [2, 3, 4, 20, 19], [1, 2, 18, 20, 14, 17, 22], [4, 5, 21, 13, 16, 15, 14, 19, 18], [5, 6, 7, 13, 20], [0, 1, 19, 17, 12]]
theorem checkedRing2719_3760 : ReverseStar.ringCheck adjRow2719 orders2719_3760 = true := by decide +kernel
noncomputable def orders2720_3761 : Rules.Star.Rows := [[12, 13, 23, 22, 19], [11, 12, 19, 16, 21], [8, 9, 21, 15, 19, 20], [4, 5, 6, 19, 18], [3, 4, 17, 19, 22], [6, 20, 16, 15, 12, 14, 22, 18, 17], [6, 7, 8, 16, 19], [9, 10, 11, 15, 16], [1, 2, 3, 18, 19, 14, 23], [0, 1, 22, 14, 13]]
theorem checkedRing2720_3761 : ReverseStar.ringCheck adjRow2720 orders2720_3761 = true := by decide +kernel
noncomputable def orders2721_3762 : Rules.Star.Rows := [[1, 2, 3, 22, 15, 16, 21], [7, 17, 18, 12, 16, 14, 22, 20, 19], [12, 13, 21, 14, 15], [7, 8, 9, 23, 18, 15], [11, 12, 15, 17, 23], [5, 6, 7, 15, 20], [4, 5, 19, 15, 22], [0, 1, 14, 16, 13], [3, 4, 20, 15, 14], [9, 10, 11, 18, 17]]
theorem checkedRing2721_3762 : ReverseStar.ringCheck adjRow2721 orders2721_3762 = true := by decide +kernel
noncomputable def orders2722_3763 : Rules.Star.Rows := [[5, 6, 7, 20, 14], [4, 5, 13, 20, 15], [3, 4, 14, 20, 19], [11, 12, 23, 21, 19, 20, 17], [11, 16, 20, 18, 22], [8, 9, 22, 17, 20], [3, 15, 20, 16, 21], [7, 8, 18, 17, 16, 19, 15, 14, 13], [1, 2, 3, 19, 16, 23], [9, 10, 11, 17, 18], [0, 1, 21, 16, 12]]
theorem checkedRing2722_3763 : ReverseStar.ringCheck adjRow2722 orders2722_3763 = true := by decide +kernel
noncomputable def orders2723_3764 : Rules.Star.Rows := [[2, 3, 4, 15, 14], [1, 2, 13, 15, 20], [4, 5, 20, 14, 13], [17, 23, 21, 22, 20], [8, 9, 10, 23, 16, 20, 18], [7, 8, 17, 20, 19], [5, 6, 7, 18, 20], [1, 14, 15, 5, 19, 18, 17, 16, 22], [11, 12, 22, 16, 23], [0, 1, 20, 16, 21, 12], [10, 11, 21, 16, 17]]
theorem checkedRing2723_3764 : ReverseStar.ringCheck adjRow2723 orders2723_3764 = true := by decide +kernel
noncomputable def orders2724_3765 : Rules.Star.Rows := [[10, 11, 12, 20, 19, 16, 14], [9, 10, 13, 16, 15], [7, 8, 9, 14, 16], [5, 6, 7, 15, 14, 13, 19, 18, 17], [3, 4, 5, 16, 18], [2, 3, 17, 16, 19, 21], [13, 20, 21, 18, 16], [0, 1, 21, 19, 13, 12], [1, 2, 18, 19, 20]]
theorem checkedRing2724_3765 : ReverseStar.ringCheck adjRow2724 orders2724_3765 = true := by decide +kernel
noncomputable def orders2725_3766 : Rules.Star.Rows := [[3, 4, 5, 18, 19, 16, 17, 14, 15], [13, 17, 20, 21, 15], [1, 2, 3, 13, 14, 21], [9, 10, 11, 17, 13, 19, 22], [11, 20, 14, 13, 16], [5, 6, 7, 19, 13], [7, 22, 16, 13, 18], [11, 12, 21, 14, 17], [0, 1, 15, 14, 20, 12], [7, 8, 9, 16, 19]]
theorem checkedRing2725_3766 : ReverseStar.ringCheck adjRow2725 orders2725_3766 = true := by decide +kernel
noncomputable def orders2726_3767 : Rules.Star.Rows := [[11, 12, 21, 14, 18, 20], [1, 15, 18, 13, 21], [1, 2, 3, 19, 16, 18, 14], [15, 19, 22, 17, 18], [5, 6, 7, 18, 16, 22], [7, 8, 9, 20, 13, 14, 15, 16, 17], [3, 4, 22, 16, 15], [9, 10, 11, 13, 18], [0, 1, 14, 13, 12], [4, 5, 17, 16, 19]]
theorem checkedRing2726_3767 : ReverseStar.ringCheck adjRow2726 orders2726_3767 = true := by decide +kernel
noncomputable def orders2727_3768 : Rules.Star.Rows := [[6, 7, 22, 19, 14, 21], [2, 3, 4, 21, 13, 19, 18, 17, 16], [8, 9, 18, 19, 22], [1, 2, 14, 17, 20], [10, 11, 12, 20, 16, 14, 18], [9, 10, 17, 14, 19, 15], [13, 22, 15, 18, 14], [0, 1, 16, 17, 12], [4, 5, 6, 13, 14], [7, 8, 15, 19, 13]]
theorem checkedRing2727_3768 : ReverseStar.ringCheck adjRow2727 orders2727_3768 = true := by decide +kernel
noncomputable def orders2728_3769 : Rules.Star.Rows := [[14, 20, 21, 19, 22], [8, 9, 16, 20, 13, 22], [10, 11, 12, 17, 18, 20, 16], [9, 10, 15, 20, 14], [0, 1, 18, 15, 12], [1, 2, 20, 15, 17], [6, 7, 22, 13, 21], [2, 3, 4, 21, 13, 14, 16, 15, 18], [4, 5, 6, 19, 13, 20], [7, 8, 14, 13, 19]]
theorem checkedRing2728_3769 : ReverseStar.ringCheck adjRow2728 orders2728_3769 = true := by decide +kernel
noncomputable def orders2729_3770 : Rules.Star.Rows := [[5, 6, 7, 18, 19, 22], [10, 11, 15, 18, 21], [11, 12, 17, 18, 14], [3, 4, 22, 19, 20], [0, 1, 20, 18, 15, 12], [7, 8, 21, 14, 15, 17, 20, 19, 13], [13, 18, 20, 16, 22], [1, 2, 3, 16, 19, 18, 17], [8, 9, 10, 14, 18], [4, 5, 13, 19, 16]]
theorem checkedRing2729_3770 : ReverseStar.ringCheck adjRow2729 orders2729_3770 = true := by decide +kernel
noncomputable def orders2730_3771 : Rules.Star.Rows := [[11, 12, 20, 19, 18, 16, 17, 14, 15], [7, 8, 9, 15, 13, 17], [9, 10, 11, 13, 14], [13, 18, 22, 21, 17], [5, 6, 7, 14, 13, 16, 21], [2, 3, 22, 16, 13, 19], [1, 2, 18, 13, 20], [0, 1, 19, 13, 12], [4, 5, 17, 16, 22], [3, 4, 21, 16, 18]]
theorem checkedRing2730_3771 : ReverseStar.ringCheck adjRow2730 orders2730_3771 = true := by decide +kernel
noncomputable def orders2731_3772 : Rules.Star.Rows := [[1, 2, 3, 14, 15, 21, 22], [3, 4, 5, 18, 19, 16, 17, 15, 13], [13, 14, 17, 20, 21], [8, 9, 10, 17, 14, 19], [10, 20, 15, 14, 16], [5, 6, 7, 19, 14], [7, 8, 16, 14, 18], [10, 11, 21, 15, 17], [11, 12, 22, 13, 15, 20], [0, 1, 13, 21, 12]]
theorem checkedRing2731_3772 : ReverseStar.ringCheck adjRow2731 orders2731_3772 = true := by decide +kernel
noncomputable def orders2732_3773 : Rules.Star.Rows := [[1, 2, 21, 19, 22], [9, 10, 20, 18, 15], [7, 8, 9, 14, 18, 16], [6, 7, 15, 18, 17], [4, 5, 6, 16, 18], [3, 4, 17, 16, 15, 14, 20, 19, 21], [13, 21, 18, 20, 22], [10, 11, 12, 22, 19, 18, 14], [2, 3, 18, 19, 13], [0, 1, 13, 19, 20, 12]]
theorem checkedRing2732_3773 : ReverseStar.ringCheck adjRow2732 orders2732_3773 = true := by decide +kernel
noncomputable def orders2733_3774 : Rules.Star.Rows := [[0, 1, 17, 19, 22, 12], [3, 4, 5, 15, 17], [5, 6, 16, 17, 14], [6, 7, 8, 21, 18, 17, 15], [1, 2, 3, 14, 15, 16, 18, 19, 13], [10, 20, 19, 17, 16, 21], [13, 17, 18, 20, 22], [10, 11, 22, 19, 18], [8, 9, 10, 18, 16], [11, 12, 13, 19, 20]]
theorem checkedRing2733_3774 : ReverseStar.ringCheck adjRow2733 orders2733_3774 = true := by decide +kernel
noncomputable def orders2734_3775 : Rules.Star.Rows := [[3, 4, 5, 17, 15, 14, 18, 19, 16], [8, 9, 10, 20, 18, 13, 15], [7, 8, 14, 13, 17], [2, 3, 13, 19, 21], [5, 6, 7, 15, 13], [12, 22, 19, 13, 14, 20], [13, 18, 22, 21, 16], [10, 11, 12, 18, 14], [1, 2, 16, 19, 22], [0, 1, 21, 19, 18, 12]]
theorem checkedRing2734_3775 : ReverseStar.ringCheck adjRow2734 orders2734_3775 = true := by decide +kernel
noncomputable def orders2735_3776 : Rules.Star.Rows := [[5, 6, 7, 22, 15, 19, 23], [1, 21, 19, 14, 22, 17, 16, 18, 20], [9, 10, 11, 18, 15, 17], [8, 9, 16, 15, 22], [11, 12, 13, 20, 15, 16], [3, 23, 14, 15, 21], [0, 1, 15, 18, 13], [1, 2, 3, 19, 15], [7, 8, 17, 15, 14], [3, 4, 5, 14, 19]]
theorem checkedRing2735_3776 : ReverseStar.ringCheck adjRow2735 orders2735_3776 = true := by decide +kernel
noncomputable def orders2736_3777 : Rules.Star.Rows := [[4, 5, 22, 18, 15], [2, 3, 4, 14, 18, 16], [1, 2, 15, 18, 19], [11, 12, 13, 23, 19, 18, 20], [7, 21, 20, 17, 19, 16, 15, 14, 22], [1, 16, 18, 17, 23], [9, 10, 11, 17, 18, 21], [7, 8, 9, 20, 18], [5, 6, 7, 18, 14], [0, 1, 19, 17, 13]]
theorem checkedRing2736_3777 : ReverseStar.ringCheck adjRow2736 orders2736_3777 = true := by decide +kernel
noncomputable def orders2737_3778 : Rules.Star.Rows := [[5, 6, 7, 18, 15], [4, 5, 14, 18, 16, 23], [1, 2, 23, 15, 18, 21], [8, 9, 10, 20, 18], [7, 8, 17, 20, 22, 21, 16, 15, 14], [0, 1, 21, 22, 13], [10, 11, 22, 18, 17], [1, 16, 18, 22, 19], [11, 12, 13, 19, 21, 18, 20], [2, 3, 4, 15, 16]]
theorem checkedRing2737_3778 : ReverseStar.ringCheck adjRow2737 orders2737_3778 = true := by decide +kernel
noncomputable def orders2738_3779 : Rules.Star.Rows := [[1, 2, 20, 16, 18, 21], [7, 8, 18, 16, 19], [4, 5, 19, 15, 18, 14, 20], [10, 11, 12, 22, 18], [8, 9, 10, 17, 22, 21, 14, 16, 15], [5, 6, 7, 15, 16], [2, 3, 4, 16, 14], [1, 14, 18, 22, 23], [12, 13, 23, 21, 18, 17], [0, 1, 21, 22, 13]]
theorem checkedRing2738_3779 : ReverseStar.ringCheck adjRow2738 orders2738_3779 = true := by decide +kernel
noncomputable def orders2739_3780 : Rules.Star.Rows := [[8, 9, 10, 15, 16], [10, 11, 18, 19, 20, 21, 17, 16, 14], [7, 8, 14, 15, 17], [5, 6, 7, 16, 15, 21], [11, 12, 13, 23, 19, 15], [1, 20, 15, 18, 23], [1, 2, 3, 22, 21, 15, 19], [5, 17, 15, 20, 22], [3, 4, 5, 21, 20], [0, 1, 19, 18, 13]]
theorem checkedRing2739_3780 : ReverseStar.ringCheck adjRow2739 orders2739_3780 = true := by decide +kernel
noncomputable def orders2740_3781 : Rules.Star.Rows := [[3, 4, 15, 19, 16], [4, 5, 21, 19, 14], [1, 2, 3, 14, 19, 17], [1, 16, 19, 18, 23], [11, 12, 13, 23, 17, 19, 20], [9, 20, 18, 17, 16, 14, 15, 21, 22], [9, 10, 11, 18, 19], [5, 6, 7, 22, 19, 15], [7, 8, 9, 19, 21], [0, 1, 17, 18, 13]]
theorem checkedRing2740_3781 : ReverseStar.ringCheck adjRow2740 orders2740_3781 = true := by decide +kernel
noncomputable def orders2741_3782 : Rules.Star.Rows := [[10, 11, 21, 18, 15], [9, 10, 14, 18, 16], [7, 8, 9, 15, 18, 19], [3, 4, 5, 22, 19, 18], [2, 3, 17, 19, 16, 15, 14, 21, 20], [7, 16, 18, 17, 22], [1, 2, 18, 21, 23], [11, 12, 13, 23, 20, 18, 14], [5, 6, 7, 19, 17], [0, 1, 20, 21, 13]]
theorem checkedRing2741_3782 : ReverseStar.ringCheck adjRow2741 orders2741_3782 = true := by decide +kernel
noncomputable def orders2742_3783 : Rules.Star.Rows := [[10, 11, 12, 19, 15], [8, 9, 10, 14, 19, 18, 17, 16, 21], [5, 6, 21, 15, 17], [4, 5, 16, 15, 18, 20], [13, 23, 22, 20, 17, 15, 19], [12, 13, 18, 15, 14], [2, 3, 4, 17, 18, 22], [6, 7, 8, 15, 16], [1, 2, 20, 18, 23], [0, 1, 22, 18, 13]]
theorem checkedRing2742_3783 : ReverseStar.ringCheck adjRow2742 orders2742_3783 = true := by decide +kernel
noncomputable def orders2743_3784 : Rules.Star.Rows := [[13, 21, 19, 20, 17, 18, 16, 15, 22], [8, 9, 10, 23, 22, 14, 16], [7, 8, 15, 14, 18], [3, 4, 5, 18, 14, 20], [5, 6, 7, 16, 14, 17], [1, 2, 20, 14, 21], [2, 3, 17, 14, 19], [0, 1, 19, 14, 13], [12, 13, 14, 15, 23], [10, 11, 12, 22, 15]]
theorem checkedRing2743_3784 : ReverseStar.ringCheck adjRow2743 orders2743_3784 = true := by decide +kernel
noncomputable def orders2744_3785 : Rules.Star.Rows := [[7, 8, 9, 22, 18, 15], [5, 6, 7, 14, 18, 16], [4, 5, 15, 18, 17], [2, 3, 4, 16, 18], [2, 17, 16, 15, 14, 22, 21, 19, 20], [11, 12, 13, 23, 20, 18, 21], [1, 2, 18, 19, 23], [10, 11, 19, 18, 22], [9, 10, 21, 18, 14], [0, 1, 20, 19, 13]]
theorem checkedRing2744_3785 : ReverseStar.ringCheck adjRow2744 orders2744_3785 = true := by decide +kernel
noncomputable def orders2745_3786 : Rules.Star.Rows := [[3, 4, 20, 18, 15], [1, 2, 3, 14, 18, 22], [6, 7, 8, 17, 18, 19], [8, 9, 10, 23, 21, 18, 16], [13, 22, 15, 14, 20, 19, 16, 17, 21], [5, 6, 16, 18, 20], [4, 5, 19, 18, 14], [12, 13, 18, 17, 23], [0, 1, 15, 18, 13], [10, 11, 12, 21, 17]]
theorem checkedRing2745_3786 : ReverseStar.ringCheck adjRow2745 orders2745_3786 = true := by decide +kernel
noncomputable def orders2746_3787 : Rules.Star.Rows := [[9, 10, 11, 19, 21, 15], [9, 14, 21, 20, 16], [8, 9, 15, 20, 17], [7, 8, 16, 20, 18], [5, 6, 7, 17, 20], [11, 12, 13, 23, 21, 14], [3, 4, 5, 18, 17, 16, 15, 21, 22], [1, 22, 20, 15, 14, 19, 23], [1, 2, 3, 20, 21], [0, 1, 21, 19, 13]]
theorem checkedRing2746_3787 : ReverseStar.ringCheck adjRow2746 orders2746_3787 = true := by decide +kernel
noncomputable def orders2747_3788 : Rules.Star.Rows := [[8, 9, 19, 18, 15], [7, 8, 14, 18, 16], [6, 7, 15, 18, 21], [11, 12, 13, 23, 22, 18, 19], [4, 21, 16, 15, 14, 19, 17, 22, 20], [9, 10, 11, 17, 18, 14], [2, 3, 4, 18, 22], [4, 5, 6, 16, 18], [1, 2, 20, 18, 17, 23], [0, 1, 22, 17, 13]]
theorem checkedRing2747_3788 : ReverseStar.ringCheck adjRow2747 orders2747_3788 = true := by decide +kernel
noncomputable def orders2748_3789 : Rules.Star.Rows := [[8, 9, 10, 20, 14, 15, 16, 17, 19], [13, 20, 22, 18, 15], [1, 2, 3, 16, 13, 14, 18], [3, 4, 17, 13, 15], [4, 5, 21, 19, 13, 16], [0, 1, 15, 14, 22, 12], [8, 13, 17, 21, 23], [10, 11, 22, 14, 13], [5, 6, 23, 19, 17], [11, 12, 18, 14, 20], [6, 7, 8, 19, 21]]
theorem checkedRing2748_3789 : ReverseStar.ringCheck adjRow2748 orders2748_3789 = true := by decide +kernel
noncomputable def orders2749_3790 : Rules.Star.Rows := [[9, 10, 19, 21, 23], [0, 1, 18, 19, 12], [2, 3, 4, 17, 18], [5, 6, 22, 20, 17], [4, 5, 16, 20, 18, 15], [1, 2, 15, 17, 20, 19, 14], [10, 11, 12, 14, 18, 20, 22, 21, 13], [16, 22, 19, 18, 17], [6, 7, 23, 13, 19, 22], [6, 21, 19, 20, 16], [7, 8, 9, 13, 21]]
theorem checkedRing2749_3790 : ReverseStar.ringCheck adjRow2749 orders2749_3790 = true := by decide +kernel
noncomputable def orders2750_3791 : Rules.Star.Rows := [[11, 12, 22, 19, 14, 21], [13, 19, 20, 17, 21], [6, 7, 20, 16, 23], [3, 4, 23, 15, 20, 18], [9, 10, 21, 14, 20], [2, 3, 16, 20, 19], [1, 2, 18, 20, 14, 13, 22], [7, 8, 9, 17, 14, 19, 18, 16, 15], [10, 11, 13, 14, 17], [0, 1, 19, 13, 12], [4, 5, 6, 15, 16]]
theorem checkedRing2750_3791 : ReverseStar.ringCheck adjRow2750 orders2750_3791 = true := by decide +kernel
noncomputable def orders2751_3792 : Rules.Star.Rows := [[3, 4, 5, 16, 15, 14, 18, 17, 20], [11, 18, 13, 15, 23], [7, 8, 21, 23, 14, 13, 16], [5, 6, 7, 15, 13], [13, 18, 19, 22, 20], [11, 19, 17, 13, 14], [11, 12, 22, 17, 18], [1, 2, 3, 13, 17, 22], [8, 9, 10, 23, 15], [0, 1, 20, 17, 19, 12], [10, 11, 14, 15, 21]]
theorem checkedRing2751_3792 : ReverseStar.ringCheck adjRow2751 orders2751_3792 = true := by decide +kernel
end DFlat.Cartwheel.Cover
