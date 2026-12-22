import ReverseStar
import AdjProbeRows43
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders2795_3793 : Rules.Star.Rows := [[5, 6, 15, 13, 12], [3, 4, 5, 11, 13], [1, 2, 3, 12, 11, 15, 14, 17, 16, 18], [7, 8, 17, 13, 15], [6, 7, 14, 13, 11], [9, 10, 18, 13, 17], [8, 9, 16, 13, 14], [0, 1, 13, 16, 10]]
theorem checkedRing2795_3793 : ReverseStar.ringCheck adjRow2795 orders2795_3793 = true := by decide +kernel
noncomputable def orders2796_3794 : Rules.Star.Rows := [[7, 8, 9, 19, 16], [5, 6, 7, 16, 14], [4, 5, 13, 16, 15], [3, 4, 14, 16, 17], [1, 17, 15, 14, 13, 7, 12, 19, 18, 20], [1, 2, 3, 15, 16], [10, 11, 20, 16, 19], [9, 10, 18, 16, 12], [0, 1, 16, 18, 11]]
theorem checkedRing2796_3794 : ReverseStar.ringCheck adjRow2796 orders2796_3794 = true := by decide +kernel
noncomputable def orders2797_3795 : Rules.Star.Rows := [[1, 2, 21, 20, 18], [10, 11, 14, 18, 19], [0, 1, 18, 13, 11], [8, 9, 19, 18, 16], [7, 8, 15, 18, 17], [5, 6, 7, 16, 18], [1, 12, 20, 5, 17, 16, 15, 19, 13, 14], [9, 10, 13, 18, 15], [4, 5, 18, 12, 21], [2, 3, 4, 20, 12]]
theorem checkedRing2797_3795 : ReverseStar.ringCheck adjRow2797 orders2797_3795 = true := by decide +kernel
noncomputable def orders2798_3796 : Rules.Star.Rows := [[7, 8, 15, 17, 13], [6, 7, 12, 17, 18], [10, 11, 19, 17, 15], [8, 9, 10, 14, 17, 12], [3, 4, 5, 18, 17], [1, 2, 3, 16, 18, 13, 12, 15, 14, 19], [5, 6, 13, 17, 16], [0, 1, 17, 14, 11]]
theorem checkedRing2798_3796 : ReverseStar.ringCheck adjRow2798 orders2798_3796 = true := by decide +kernel
noncomputable def orders2799_3797 : Rules.Star.Rows := [[6, 7, 16, 14, 13], [4, 5, 6, 12, 14], [2, 3, 4, 13, 12, 16, 15, 18, 17, 19], [8, 9, 18, 14, 16], [7, 8, 15, 14, 12], [10, 11, 20, 19, 14, 18], [9, 10, 17, 14, 15], [1, 2, 14, 17, 20], [0, 1, 19, 17, 11]]
theorem checkedRing2799_3797 : ReverseStar.ringCheck adjRow2799 orders2799_3797 = true := by decide +kernel
noncomputable def orders2800_3798 : Rules.Star.Rows := [[4, 5, 22, 14, 18], [7, 8, 18, 13, 22], [0, 1, 17, 18, 16, 12], [11, 12, 15, 18, 20], [1, 2, 19, 18, 15], [4, 13, 14, 8, 21, 20, 16, 15, 17, 19], [2, 3, 4, 18, 17], [10, 11, 16, 18, 21], [8, 9, 10, 20, 18], [5, 6, 7, 14, 13]]
theorem checkedRing2800_3798 : ReverseStar.ringCheck adjRow2800 orders2800_3798 = true := by decide +kernel
noncomputable def orders2801_3799 : Rules.Star.Rows := [[3, 4, 5, 20, 18], [9, 10, 11, 17, 18, 15], [8, 9, 14, 18, 19], [0, 1, 18, 17, 12], [11, 12, 16, 18, 14], [1, 2, 3, 13, 20, 19, 15, 14, 17, 16], [8, 15, 18, 20, 21], [5, 6, 21, 19, 18, 13], [6, 7, 8, 19, 20]]
theorem checkedRing2801_3799 : ReverseStar.ringCheck adjRow2801 orders2801_3799 = true := by decide +kernel
noncomputable def orders2802_3800 : Rules.Star.Rows := [[9, 10, 21, 20, 14, 16], [5, 6, 7, 16, 13, 20, 19, 17, 18, 15], [3, 4, 5, 14, 18], [7, 8, 9, 13, 14], [1, 2, 18, 14, 19], [2, 3, 15, 14, 17], [0, 1, 17, 14, 20, 12], [12, 19, 14, 13, 21], [10, 11, 12, 20, 13]]
theorem checkedRing2802_3800 : ReverseStar.ringCheck adjRow2802 orders2802_3800 = true := by decide +kernel
noncomputable def orders2803_3801 : Rules.Star.Rows := [[5, 6, 20, 16, 14], [4, 5, 13, 16, 15], [2, 3, 4, 14, 16], [1, 2, 15, 14, 13, 20, 19, 18, 17, 21], [10, 11, 12, 21, 16, 18], [8, 9, 10, 17, 16, 19], [7, 8, 18, 16, 20], [6, 7, 19, 16, 13], [0, 1, 16, 17, 12]]
theorem checkedRing2803_3801 : ReverseStar.ringCheck adjRow2803 orders2803_3801 = true := by decide +kernel
noncomputable def orders2804_3802 : Rules.Star.Rows := [[4, 5, 6, 19, 16, 17, 14, 15, 20, 18], [10, 11, 15, 13, 17], [11, 12, 21, 20, 13, 14], [8, 9, 17, 13, 19], [9, 10, 14, 13, 16], [2, 3, 4, 13, 20], [6, 7, 8, 16, 13], [1, 2, 18, 13, 15, 21], [0, 1, 20, 15, 12]]
theorem checkedRing2804_3802 : ReverseStar.ringCheck adjRow2804 orders2804_3802 = true := by decide +kernel
noncomputable def orders2805_3803 : Rules.Star.Rows := [[11, 12, 21, 20, 19, 18, 16, 17, 14, 15], [8, 9, 15, 13, 17], [9, 10, 11, 13, 14], [4, 5, 6, 17, 13, 18], [6, 7, 8, 14, 13, 16], [3, 4, 16, 13, 19], [2, 3, 18, 13, 20], [1, 2, 19, 13, 21], [0, 1, 20, 13, 12]]
theorem checkedRing2805_3803 : ReverseStar.ringCheck adjRow2805 orders2805_3803 = true := by decide +kernel
noncomputable def orders2806_3804 : Rules.Star.Rows := [[0, 1, 15, 20, 14, 12], [11, 12, 13, 20, 18], [1, 2, 16, 20, 13], [2, 3, 17, 20, 15], [3, 4, 19, 20, 16], [9, 10, 11, 14, 20], [4, 5, 22, 21, 20, 17], [8, 9, 18, 14, 13, 15, 16, 17, 19, 21], [7, 8, 20, 19, 22], [5, 6, 7, 21, 19]]
theorem checkedRing2806_3804 : ReverseStar.ringCheck adjRow2806 orders2806_3804 = true := by decide +kernel
noncomputable def orders2807_3805 : Rules.Star.Rows := [[11, 12, 19, 18, 21], [1, 2, 23, 16, 18, 20], [4, 5, 17, 18, 15, 23], [5, 6, 7, 18, 16], [7, 8, 9, 21, 14, 19, 20, 15, 16, 17], [12, 13, 22, 20, 18, 14], [1, 15, 18, 19, 22], [9, 10, 11, 14, 18], [0, 1, 20, 19, 13], [2, 3, 4, 16, 15]]
theorem checkedRing2807_3805 : ReverseStar.ringCheck adjRow2807 orders2807_3805 = true := by decide +kernel
noncomputable def orders2808_3806 : Rules.Star.Rows := [[11, 12, 13, 18, 21, 16], [11, 15, 21, 17, 25], [7, 8, 9, 25, 16, 21], [13, 14, 23, 21, 15], [4, 5, 24, 21, 20, 22], [1, 2, 22, 19, 21], [1, 20, 19, 24, 7, 17, 16, 15, 18, 23], [2, 3, 4, 19, 20], [0, 1, 21, 18, 14], [5, 6, 7, 21, 19], [9, 10, 11, 16, 17]]
theorem checkedRing2808_3806 : ReverseStar.ringCheck adjRow2808 orders2808_3806 = true := by decide +kernel
noncomputable def orders2809_3807 : Rules.Star.Rows := [[9, 18, 19, 16, 17, 24, 22, 23, 20, 21], [12, 13, 17, 15, 19], [13, 14, 24, 15, 16], [9, 10, 11, 19, 15], [11, 12, 16, 15, 18], [5, 6, 7, 21, 15, 23], [7, 8, 9, 15, 20], [1, 2, 3, 23, 15, 24], [3, 4, 5, 20, 15, 22], [0, 1, 22, 15, 17, 14]]
theorem checkedRing2809_3807 : ReverseStar.ringCheck adjRow2809 orders2809_3807 = true := by decide +kernel
noncomputable def orders2810_3808 : Rules.Star.Rows := [[4, 5, 6, 20, 19], [8, 9, 17, 19, 15], [7, 8, 14, 19, 20], [10, 11, 12, 21, 18, 19, 17], [9, 10, 16, 19, 14], [1, 2, 19, 16, 21], [2, 3, 4, 13, 20, 15, 14, 17, 16, 18], [6, 7, 15, 19, 13], [0, 1, 18, 16, 12]]
theorem checkedRing2810_3808 : ReverseStar.ringCheck adjRow2810 orders2810_3808 = true := by decide +kernel
noncomputable def orders2811_3809 : Rules.Star.Rows := [[8, 9, 10, 16, 14], [6, 7, 8, 13, 16, 15, 19, 18, 17, 21], [11, 22, 19, 14, 16], [10, 11, 15, 14, 13], [3, 4, 21, 14, 18], [1, 2, 3, 17, 14, 19, 20], [14, 15, 22, 20, 18], [0, 1, 18, 19, 22, 12], [4, 5, 6, 14, 17], [11, 12, 20, 19, 15]]
theorem checkedRing2811_3809 : ReverseStar.ringCheck adjRow2811 orders2811_3809 = true := by decide +kernel
noncomputable def orders2812_3810 : Rules.Star.Rows := [[9, 10, 15, 14, 17], [3, 4, 5, 19, 16, 17, 13, 15, 20, 18], [10, 11, 12, 21, 20, 14, 13], [7, 8, 17, 14, 19], [8, 9, 13, 14, 16], [2, 3, 14, 20, 22], [5, 6, 7, 16, 14], [14, 15, 21, 22, 18], [0, 1, 22, 20, 15, 12], [1, 2, 18, 20, 21]]
theorem checkedRing2812_3810 : ReverseStar.ringCheck adjRow2812 orders2812_3810 = true := by decide +kernel
noncomputable def orders2813_3811 : Rules.Star.Rows := [[9, 10, 11, 22, 20, 15, 17], [4, 5, 6, 16, 17, 14, 20, 21, 18, 19], [6, 7, 8, 17, 15], [8, 9, 14, 15, 16], [1, 2, 19, 15, 21, 23], [2, 3, 4, 15, 18], [13, 21, 15, 14, 22], [13, 23, 18, 15, 20], [11, 12, 13, 20, 14], [0, 1, 18, 21, 13]]
theorem checkedRing2813_3811 : ReverseStar.ringCheck adjRow2813 orders2813_3811 = true := by decide +kernel
noncomputable def orders2814_3812 : Rules.Star.Rows := [[2, 3, 4, 21, 18, 19, 15, 16, 17, 20], [9, 10, 16, 14, 19], [10, 11, 17, 14, 15], [11, 12, 13, 22, 20, 14, 16], [6, 7, 23, 19, 14, 21], [9, 15, 14, 18, 23], [1, 2, 14, 17, 22], [4, 5, 6, 18, 14], [0, 1, 20, 17, 13], [7, 8, 9, 19, 18]]
theorem checkedRing2814_3812 : ReverseStar.ringCheck adjRow2814 orders2814_3812 = true := by decide +kernel
noncomputable def orders2815_3813 : Rules.Star.Rows := [[5, 6, 18, 15, 16, 22, 21, 19, 20, 17], [8, 9, 16, 14, 18], [9, 10, 11, 23, 22, 14, 15], [3, 4, 5, 14, 20], [6, 7, 8, 15, 14], [1, 2, 20, 14, 21], [2, 3, 17, 14, 19], [0, 1, 19, 14, 22, 13], [13, 21, 14, 16, 23], [11, 12, 13, 22, 16]]
theorem checkedRing2815_3813 : ReverseStar.ringCheck adjRow2815 orders2815_3813 = true := by decide +kernel
noncomputable def orders2789_3814 : Rules.Star.Rows := [[5, 6, 7, 19, 20, 23], [10, 11, 12, 24, 22, 21], [4, 23, 20, 22, 18], [2, 3, 4, 17, 22], [7, 8, 9, 21, 22, 20, 15], [15, 19, 22, 17, 23], [9, 10, 16, 22, 19], [2, 18, 17, 20, 19, 21, 16, 24, 25], [4, 5, 15, 20, 17], [12, 13, 14, 26, 25, 22, 16], [1, 2, 22, 24, 26], [0, 1, 25, 24, 14]]
theorem checkedRing2789_3814 : ReverseStar.ringCheck adjRow2789 orders2789_3814 = true := by decide +kernel
noncomputable def orders2790_3815 : Rules.Star.Rows := [[11, 12, 18, 16, 21, 23, 20], [1, 2, 17, 21, 15, 18, 26], [2, 3, 4, 21, 16], [12, 13, 14, 26, 16, 15], [8, 9, 20, 23, 25], [9, 10, 11, 15, 23, 19], [4, 5, 24, 22, 25, 23, 15, 16, 17], [7, 8, 25, 21, 24], [15, 21, 25, 19, 20], [5, 6, 7, 22, 21], [8, 19, 23, 21, 22], [0, 1, 16, 18, 14]]
theorem checkedRing2790_3815 : ReverseStar.ringCheck adjRow2790 orders2790_3815 = true := by decide +kernel
noncomputable def orders2791_3816 : Rules.Star.Rows := [[11, 12, 13, 26, 22, 17, 24], [16, 22, 18, 25, 24], [7, 8, 9, 25, 17, 22], [3, 4, 5, 23, 22, 20], [1, 2, 3, 19, 22, 21], [1, 20, 22, 26, 27], [7, 18, 17, 16, 26, 21, 20, 19, 23], [5, 6, 7, 22, 19], [10, 11, 16, 17, 25], [9, 10, 24, 17, 18], [13, 14, 15, 27, 21, 22, 16], [0, 1, 21, 26, 15]]
theorem checkedRing2791_3816 : ReverseStar.ringCheck adjRow2791 orders2791_3816 = true := by decide +kernel
noncomputable def orders2792_3817 : Rules.Star.Rows := [[1, 2, 20, 19, 22], [8, 9, 10, 19, 17, 21], [5, 6, 7, 16, 18], [7, 21, 17, 18, 15], [14, 19, 18, 16, 21], [3, 4, 5, 15, 16, 17, 19, 20], [10, 11, 12, 22, 13, 20, 18, 17, 14], [2, 3, 18, 19, 13], [7, 8, 14, 17, 16], [0, 1, 13, 19, 12]]
theorem checkedRing2792_3817 : ReverseStar.ringCheck adjRow2792 orders2792_3817 = true := by decide +kernel
noncomputable def orders2793_3818 : Rules.Star.Rows := [[2, 3, 4, 17, 18, 16, 14, 15, 20], [13, 16, 22, 21, 15], [10, 11, 12, 19, 20, 13, 14, 21], [7, 8, 22, 14, 13, 18], [4, 5, 6, 18, 13], [6, 7, 16, 13, 17], [0, 1, 20, 15, 12], [1, 2, 13, 15, 19], [9, 10, 15, 14, 22], [8, 9, 21, 14, 16]]
theorem checkedRing2793_3818 : ReverseStar.ringCheck adjRow2793 orders2793_3818 = true := by decide +kernel
noncomputable def orders2794_3819 : Rules.Star.Rows := [[0, 1, 22, 17, 14], [11, 12, 18, 19, 25], [12, 13, 14, 15, 22, 23, 18], [12, 17, 23, 19, 16], [7, 8, 24, 25, 16, 18, 23, 20], [6, 7, 19, 23, 21], [4, 5, 6, 20, 23], [1, 2, 23, 17, 15], [2, 3, 4, 21, 20, 19, 18, 17, 22], [8, 9, 10, 25, 19], [10, 11, 16, 19, 24]]
theorem checkedRing2794_3819 : ReverseStar.ringCheck adjRow2794 orders2794_3819 = true := by decide +kernel
noncomputable def orders2752_3820 : Rules.Star.Rows := [[3, 4, 20, 14, 15, 16, 19, 17, 18], [6, 7, 23, 21, 15, 13, 20], [13, 14, 21, 22, 16], [11, 19, 13, 15, 22], [0, 1, 18, 13, 19, 12], [1, 2, 3, 13, 17], [11, 12, 17, 13, 16], [4, 5, 6, 14, 13], [9, 10, 22, 15, 14, 23], [10, 11, 16, 15, 21], [7, 8, 9, 21, 14]]
theorem checkedRing2752_3820 : ReverseStar.ringCheck adjRow2752 orders2752_3820 = true := by decide +kernel
noncomputable def orders2753_3821 : Rules.Star.Rows := [[11, 12, 16, 17, 20, 15, 14, 19, 18], [5, 6, 21, 22, 19, 13, 15], [4, 5, 14, 13, 20], [0, 1, 17, 13, 12], [1, 2, 3, 20, 13, 16], [10, 11, 13, 19, 23], [13, 14, 22, 23, 18], [3, 4, 15, 13, 17], [6, 7, 8, 22, 14], [8, 9, 23, 19, 14, 21], [9, 10, 18, 19, 22]]
theorem checkedRing2753_3821 : ReverseStar.ringCheck adjRow2753 orders2753_3821 = true := by decide +kernel
noncomputable def orders2754_3822 : Rules.Star.Rows := [[8, 9, 10, 22, 23], [11, 12, 13, 24, 20, 21], [6, 7, 8, 23, 17], [4, 5, 6, 16, 23, 18], [3, 4, 17, 23, 19], [2, 3, 18, 23, 20], [1, 2, 19, 23, 21, 15, 24], [11, 15, 20, 23, 22], [10, 11, 21, 23, 14], [8, 14, 22, 21, 20, 19, 18, 17, 16], [0, 1, 20, 15, 13]]
theorem checkedRing2754_3822 : ReverseStar.ringCheck adjRow2754 orders2754_3822 = true := by decide +kernel
noncomputable def orders2755_3823 : Rules.Star.Rows := [[5, 6, 7, 23, 17, 16], [1, 2, 3, 19, 17, 23, 20], [4, 5, 14, 17, 19], [14, 23, 15, 19, 16], [0, 1, 20, 21, 13], [3, 4, 16, 17, 15], [1, 15, 23, 21, 18], [11, 12, 13, 18, 20, 23], [10, 11, 23, 24, 25], [7, 24, 22, 11, 21, 20, 15, 17, 14], [7, 8, 25, 22, 23], [8, 9, 10, 22, 24]]
theorem checkedRing2755_3823 : ReverseStar.ringCheck adjRow2755 orders2755_3823 = true := by decide +kernel
noncomputable def orders2756_3824 : Rules.Star.Rows := [[3, 4, 5, 18, 19, 16, 17, 15, 14], [1, 2, 3, 13, 15, 21], [13, 17, 20, 21, 14], [8, 9, 10, 22, 17, 13, 19], [13, 16, 22, 20, 15], [5, 6, 7, 19, 13], [7, 8, 16, 13, 18], [12, 21, 15, 17, 22], [0, 1, 14, 15, 20, 12], [10, 11, 12, 20, 17, 16]]
theorem checkedRing2756_3824 : ReverseStar.ringCheck adjRow2756 orders2756_3824 = true := by decide +kernel
noncomputable def orders2757_3825 : Rules.Star.Rows := [[8, 9, 18, 19, 17], [16, 22, 20, 21, 19], [12, 13, 22, 15, 19, 18, 23], [6, 7, 8, 14, 19], [9, 10, 23, 16, 19, 14], [4, 5, 6, 17, 14, 18, 16, 15, 21], [1, 2, 21, 15, 22], [2, 3, 4, 19, 15, 20], [0, 1, 20, 15, 16, 13], [10, 11, 12, 16, 18]]
theorem checkedRing2757_3825 : ReverseStar.ringCheck adjRow2757 orders2757_3825 = true := by decide +kernel
noncomputable def orders2758_3826 : Rules.Star.Rows := [[9, 10, 11, 16, 19], [11, 12, 18, 19, 15], [3, 4, 5, 22, 20], [12, 13, 14, 24, 23, 19, 16], [8, 9, 15, 16, 18, 23, 20, 22, 21], [2, 3, 17, 22, 19, 23], [6, 7, 8, 19, 22], [5, 6, 21, 19, 20, 17], [1, 2, 20, 19, 18, 24], [0, 1, 23, 18, 14]]
theorem checkedRing2758_3826 : ReverseStar.ringCheck adjRow2758 orders2758_3826 = true := by decide +kernel
noncomputable def orders2759_3827 : Rules.Star.Rows := [[14, 19, 20, 16, 22], [1, 2, 3, 19, 13, 22, 21, 17, 23], [9, 10, 18, 17, 21], [5, 6, 7, 22, 13, 20], [14, 21, 15, 18, 23], [10, 11, 12, 23, 17, 15], [3, 4, 20, 13, 14], [4, 5, 16, 13, 19], [9, 15, 17, 14, 22], [7, 8, 9, 21, 14, 13, 16], [0, 1, 14, 17, 18, 12]]
theorem checkedRing2759_3827 : ReverseStar.ringCheck adjRow2759 orders2759_3827 = true := by decide +kernel
noncomputable def orders2760_3828 : Rules.Star.Rows := [[14, 18, 15, 22, 21], [1, 23, 20, 17, 18, 13, 21, 3, 2], [6, 22, 13, 18, 7], [9, 17, 20, 19, 10], [9, 18, 14, 20, 16], [7, 15, 13, 14, 17, 9, 8], [10, 16, 20, 23, 12, 11], [14, 23, 19, 16, 17], [3, 14, 13, 22, 5, 4], [5, 21, 13, 15, 6], [0, 12, 19, 20, 14, 1]]
theorem checkedRing2760_3828 : ReverseStar.ringCheck adjRow2760 orders2760_3828 = true := by decide +kernel
noncomputable def orders2761_3829 : Rules.Star.Rows := [[6, 7, 23, 15, 16], [9, 10, 18, 19, 15, 23], [13, 23, 14, 19, 16], [5, 6, 13, 15, 19], [2, 3, 19, 20, 21], [10, 11, 12, 22, 20, 19, 14], [3, 4, 5, 16, 15, 14, 18, 20, 17], [17, 19, 18, 22, 21], [1, 2, 17, 20, 22], [0, 1, 21, 20, 18, 12], [7, 8, 9, 14, 15, 13]]
theorem checkedRing2761_3829 : ReverseStar.ringCheck adjRow2761 orders2761_3829 = true := by decide +kernel
noncomputable def orders2762_3830 : Rules.Star.Rows := [[0, 1, 15, 19, 21, 13], [1, 2, 18, 19, 14], [6, 7, 24, 23, 20, 17], [4, 5, 6, 16, 20], [2, 3, 20, 19, 15], [14, 15, 18, 20, 21], [3, 4, 17, 16, 23, 22, 21, 19, 18], [11, 12, 13, 14, 19, 20, 22], [9, 10, 11, 21, 20, 23], [9, 22, 20, 16, 24], [7, 8, 9, 23, 16]]
theorem checkedRing2762_3830 : ReverseStar.ringCheck adjRow2762 orders2762_3830 = true := by decide +kernel
noncomputable def orders2763_3831 : Rules.Star.Rows := [[9, 10, 11, 21, 23, 20, 15], [8, 9, 14, 20, 16], [6, 7, 8, 15, 20, 17], [4, 5, 6, 16, 20, 18], [3, 4, 17, 20, 19], [1, 2, 3, 18, 20], [1, 19, 18, 17, 16, 15, 14, 23, 22], [11, 12, 24, 23, 14], [0, 1, 20, 23, 24, 13], [14, 21, 24, 22, 20], [12, 13, 22, 23, 21]]
theorem checkedRing2763_3831 : ReverseStar.ringCheck adjRow2763 orders2763_3831 = true := by decide +kernel
noncomputable def orders2764_3832 : Rules.Star.Rows := [[17, 20, 19, 21, 23], [1, 24, 16, 20, 17, 2], [11, 20, 15, 24, 13, 12], [2, 15, 20, 14, 23], [7, 19, 20, 9, 8], [6, 22, 21, 14, 20, 18, 7], [9, 18, 19, 14, 17, 15, 16, 11, 10], [3, 23, 14, 19, 22, 4], [4, 21, 19, 6, 5], [2, 17, 14, 21, 3], [0, 13, 16, 15, 1]]
theorem checkedRing2764_3832 : ReverseStar.ringCheck adjRow2764 orders2764_3832 = true := by decide +kernel
noncomputable def orders2765_3833 : Rules.Star.Rows := [[9, 10, 11, 19, 16, 21], [1, 2, 3, 23, 16, 18, 22], [5, 20, 21, 14, 19, 17, 18, 15, 23], [12, 24, 18, 16, 19], [15, 16, 17, 24, 22], [11, 12, 17, 16, 14], [5, 6, 7, 21, 16], [7, 8, 9, 14, 16, 20], [0, 1, 15, 18, 24, 13], [3, 4, 5, 16, 15], [12, 13, 22, 18, 17]]
theorem checkedRing2765_3833 : ReverseStar.ringCheck adjRow2765 orders2765_3833 = true := by decide +kernel
noncomputable def orders2766_3834 : Rules.Star.Rows := [[8, 9, 10, 18, 19], [1, 21, 22, 17, 24, 23, 25], [10, 11, 24, 16, 22, 18], [10, 17, 22, 19, 15], [6, 7, 8, 15, 18, 22], [2, 3, 4, 22, 21], [1, 2, 20, 22, 16], [4, 5, 6, 19, 18, 17, 16, 21, 20], [13, 14, 25, 16, 24], [11, 12, 13, 23, 16, 17], [0, 1, 16, 23, 14]]
theorem checkedRing2766_3834 : ReverseStar.ringCheck adjRow2766 orders2766_3834 = true := by decide +kernel
noncomputable def orders2767_3835 : Rules.Star.Rows := [[12, 16, 23, 24, 17], [10, 23, 15, 12, 11], [12, 15, 24, 25, 14, 13], [8, 19, 23, 10, 9], [6, 20, 23, 18, 8, 7], [4, 21, 23, 19, 6, 5], [3, 22, 23, 20, 4], [2, 24, 23, 21, 3], [10, 18, 19, 20, 21, 22, 24, 15, 16], [1, 25, 17, 15, 23, 22, 2], [0, 14, 17, 24, 1]]
theorem checkedRing2767_3835 : ReverseStar.ringCheck adjRow2767 orders2767_3835 = true := by decide +kernel
noncomputable def orders2768_3836 : Rules.Star.Rows := [[3, 16, 21, 18, 23], [1, 20, 21, 15, 3, 2], [8, 21, 19, 22, 10, 9], [5, 23, 15, 21, 7, 6], [12, 22, 17, 21, 24], [1, 25, 24, 21, 16], [7, 18, 15, 16, 20, 24, 19, 17, 8], [10, 17, 19, 12, 11], [3, 15, 18, 5, 4], [12, 19, 21, 20, 25, 14, 13], [0, 14, 24, 20, 1]]
theorem checkedRing2768_3836 : ReverseStar.ringCheck adjRow2768 orders2768_3836 = true := by decide +kernel
noncomputable def orders2769_3837 : Rules.Star.Rows := [[8, 9, 22, 21, 19, 20, 16, 17, 18], [3, 4, 5, 17, 16, 23], [14, 20, 23, 15, 17], [5, 6, 18, 14, 16, 15], [6, 7, 8, 14, 17], [1, 2, 20, 14, 21, 24, 25], [2, 23, 16, 14, 19], [11, 24, 19, 14, 22], [9, 10, 11, 21, 14], [2, 3, 15, 16, 20], [11, 12, 13, 25, 19, 21], [0, 1, 19, 24, 13]]
theorem checkedRing2769_3837 : ReverseStar.ringCheck adjRow2769 orders2769_3837 = true := by decide +kernel
noncomputable def orders2770_3838 : Rules.Star.Rows := [[4, 5, 16, 24, 23], [5, 6, 7, 25, 24, 15], [7, 8, 9, 26, 18, 25], [11, 12, 25, 17, 26], [1, 20, 25, 21, 22], [1, 2, 3, 23, 24, 25, 19], [12, 13, 14, 22, 19, 25], [0, 1, 19, 21, 14], [3, 4, 15, 24, 20], [15, 16, 25, 20, 23], [7, 17, 18, 12, 21, 19, 20, 24, 16], [9, 10, 11, 18, 17]]
theorem checkedRing2770_3838 : ReverseStar.ringCheck adjRow2770 orders2770_3838 = true := by decide +kernel
noncomputable def orders2771_3839 : Rules.Star.Rows := [[3, 4, 5, 26, 16, 18], [7, 8, 18, 15, 26], [8, 9, 19, 20, 18], [3, 15, 16, 8, 17, 20, 21, 22, 23], [9, 10, 11, 20, 17], [11, 12, 13, 21, 18, 17, 19], [13, 25, 22, 18, 20], [18, 21, 25, 24, 23], [1, 2, 3, 18, 22, 24], [0, 1, 23, 22, 25, 14], [13, 14, 24, 22, 21], [5, 6, 7, 16, 15]]
theorem checkedRing2771_3839 : ReverseStar.ringCheck adjRow2771 orders2771_3839 = true := by decide +kernel
noncomputable def orders2772_3840 : Rules.Star.Rows := [[8, 9, 10, 16, 17, 22, 20, 18, 19], [10, 11, 12, 17, 15], [12, 13, 22, 15, 16], [5, 6, 19, 15, 20, 21], [6, 7, 8, 15, 18], [15, 22, 23, 25, 24, 21, 18], [3, 4, 5, 18, 20, 24], [13, 14, 23, 20, 15, 17], [0, 1, 25, 20, 22, 14], [2, 3, 21, 20, 25], [1, 2, 24, 20, 23]]
theorem checkedRing2772_3840 : ReverseStar.ringCheck adjRow2772 orders2772_3840 = true := by decide +kernel
noncomputable def orders2773_3841 : Rules.Star.Rows := [[6, 7, 24, 22, 16], [4, 5, 6, 15, 22, 17], [3, 4, 16, 22, 18], [2, 3, 17, 22, 19], [1, 2, 18, 22, 20], [0, 1, 19, 22, 21, 14], [12, 13, 14, 20, 22, 23], [15, 24, 23, 21, 20, 19, 18, 17, 16], [11, 12, 21, 22, 24, 25], [7, 8, 9, 25, 23, 22, 15], [9, 10, 11, 23, 24]]
theorem checkedRing2773_3841 : ReverseStar.ringCheck adjRow2773 orders2773_3841 = true := by decide +kernel
noncomputable def orders2774_3842 : Rules.Star.Rows := [[8, 9, 10, 25, 20, 23], [6, 23, 20, 18, 22], [2, 3, 4, 22, 17, 20], [1, 2, 20, 21, 26], [2, 18, 17, 23, 16, 25, 24, 21, 19], [13, 14, 15, 26, 19, 20, 24], [4, 5, 6, 17, 18], [6, 7, 8, 16, 20, 17], [12, 13, 21, 20, 25], [10, 11, 12, 24, 20, 16], [0, 1, 19, 21, 15]]
theorem checkedRing2774_3842 : ReverseStar.ringCheck adjRow2774 orders2774_3842 = true := by decide +kernel
noncomputable def orders2775_3843 : Rules.Star.Rows := [[5, 6, 25, 20, 17], [3, 4, 5, 16, 20, 18], [1, 2, 3, 17, 20, 19], [1, 18, 20, 21, 26], [16, 25, 24, 23, 22, 21, 19, 18, 17], [13, 14, 15, 26, 19, 20, 22], [11, 12, 13, 21, 20, 23], [10, 11, 22, 20, 24], [8, 9, 10, 23, 20, 25], [6, 7, 8, 24, 20, 16], [0, 1, 19, 21, 15]]
theorem checkedRing2775_3843 : ReverseStar.ringCheck adjRow2775 orders2775_3843 = true := by decide +kernel
noncomputable def orders2776_3844 : Rules.Star.Rows := [[11, 12, 13, 25, 20, 21], [8, 9, 10, 22, 23], [2, 3, 4, 24, 19], [1, 2, 18, 24, 20, 26], [16, 25, 27, 26, 19, 24, 21], [10, 11, 16, 20, 24, 22], [10, 21, 24, 23, 17], [6, 7, 8, 17, 22, 24], [4, 5, 6, 23, 22, 21, 20, 19, 18], [13, 14, 27, 20, 16], [0, 1, 19, 20, 27, 15], [14, 15, 26, 20, 25]]
theorem checkedRing2776_3844 : ReverseStar.ringCheck adjRow2776 orders2776_3844 = true := by decide +kernel
noncomputable def orders2777_3845 : Rules.Star.Rows := [[1, 2, 15, 16, 23], [2, 3, 21, 17, 19, 18, 20, 16, 14], [11, 12, 13, 23, 14, 15, 20], [5, 22, 19, 15, 21], [9, 10, 20, 15, 19], [7, 8, 9, 18, 15, 17, 22], [10, 11, 16, 15, 18], [3, 4, 5, 17, 15], [5, 6, 7, 19, 17], [0, 1, 14, 16, 13]]
theorem checkedRing2777_3845 : ReverseStar.ringCheck adjRow2777 orders2777_3845 = true := by decide +kernel
noncomputable def orders2778_3846 : Rules.Star.Rows := [[7, 8, 9, 18, 15], [6, 7, 14, 18, 16], [6, 15, 18, 20, 23], [11, 12, 13, 22, 19, 21, 18], [9, 10, 11, 17, 21, 20, 16, 15, 14], [1, 2, 21, 17, 22], [2, 3, 4, 23, 16, 18, 21], [2, 20, 18, 17, 19], [0, 1, 19, 17, 13], [4, 5, 6, 16, 20]]
theorem checkedRing2778_3846 : ReverseStar.ringCheck adjRow2778 orders2778_3846 = true := by decide +kernel
noncomputable def orders2779_3847 : Rules.Star.Rows := [[11, 15, 17, 16, 22], [11, 12, 13, 20, 21, 17, 14], [7, 8, 23, 22, 14, 17, 19], [2, 3, 4, 18, 19, 16, 14, 15, 21], [4, 5, 6, 19, 17], [6, 7, 16, 17, 18], [0, 1, 21, 15, 13], [1, 2, 17, 15, 20], [10, 11, 14, 16, 23], [8, 9, 10, 22, 16]]
theorem checkedRing2779_3847 : ReverseStar.ringCheck adjRow2779 orders2779_3847 = true := by decide +kernel
noncomputable def orders2780_3848 : Rules.Star.Rows := [[1, 15, 17, 22, 23], [1, 2, 3, 24, 16, 17, 14], [5, 6, 17, 15, 24], [6, 7, 8, 20, 21, 22, 14, 15, 16], [10, 11, 12, 22, 21, 19], [9, 10, 18, 21, 20], [8, 9, 19, 21, 17], [17, 20, 19, 18, 22], [12, 13, 23, 14, 17, 21, 18], [0, 1, 14, 22, 13], [3, 4, 5, 16, 15]]
theorem checkedRing2780_3848 : ReverseStar.ringCheck adjRow2780 orders2780_3848 = true := by decide +kernel
noncomputable def orders2781_3849 : Rules.Star.Rows := [[15, 17, 16, 18, 22], [8, 9, 17, 14, 22], [3, 4, 5, 18, 14, 17, 21], [9, 10, 11, 19, 20, 21, 16, 14, 15], [5, 6, 7, 22, 14, 16], [11, 12, 13, 24, 23, 20, 17], [2, 21, 17, 19, 23], [2, 3, 16, 17, 20], [7, 8, 15, 14, 18], [1, 2, 20, 19, 24], [0, 1, 23, 19, 13]]
theorem checkedRing2781_3849 : ReverseStar.ringCheck adjRow2781 orders2781_3849 = true := by decide +kernel
noncomputable def orders2782_3850 : Rules.Star.Rows := [[3, 4, 5, 15, 19, 16, 24], [5, 6, 17, 19, 14], [14, 19, 21, 23, 24], [6, 7, 18, 19, 15], [7, 8, 9, 22, 20, 19, 17], [12, 13, 21, 16, 14, 15, 17, 18, 20], [11, 12, 19, 18, 22], [0, 1, 23, 16, 19, 13], [9, 10, 11, 20, 18], [1, 2, 24, 16, 21], [2, 3, 14, 16, 23]]
theorem checkedRing2782_3850 : ReverseStar.ringCheck adjRow2782 orders2782_3850 = true := by decide +kernel
noncomputable def orders2783_3851 : Rules.Star.Rows := [[10, 11, 12, 23, 20, 16, 22], [7, 8, 22, 15, 20], [5, 6, 7, 20, 18], [4, 5, 17, 20, 21], [1, 24, 20, 23, 25], [7, 16, 15, 23, 19, 24, 21, 18, 17], [2, 3, 4, 18, 20, 24], [8, 9, 10, 15, 16], [12, 13, 14, 25, 19, 20, 15], [1, 2, 21, 20, 19], [0, 1, 19, 23, 14]]
theorem checkedRing2783_3851 : ReverseStar.ringCheck adjRow2783 orders2783_3851 = true := by decide +kernel
noncomputable def orders2784_3852 : Rules.Star.Rows := [[12, 13, 14, 25, 24, 21, 16], [12, 15, 21, 22, 23], [1, 2, 3, 20, 21, 24], [6, 7, 8, 22, 21], [4, 5, 6, 21, 20], [3, 4, 19, 21, 17], [6, 18, 22, 16, 15, 24, 17, 20, 19], [8, 9, 10, 23, 16, 21, 18], [10, 11, 12, 16, 22], [1, 17, 21, 15, 25], [0, 1, 24, 15, 14]]
theorem checkedRing2784_3852 : ReverseStar.ringCheck adjRow2784 orders2784_3852 = true := by decide +kernel
noncomputable def orders2785_3853 : Rules.Star.Rows := [[5, 6, 7, 20, 23], [3, 17, 23, 22, 25], [3, 4, 5, 23, 16], [8, 9, 10, 26, 19, 23, 20], [12, 21, 23, 18, 26], [7, 8, 18, 23, 15], [12, 13, 22, 23, 19], [13, 14, 24, 25, 16, 23, 21], [5, 15, 20, 18, 19, 21, 22, 16, 17], [0, 1, 25, 22, 14], [1, 2, 3, 16, 22, 24], [10, 11, 12, 19, 18]]
theorem checkedRing2785_3853 : ReverseStar.ringCheck adjRow2785 orders2785_3853 = true := by decide +kernel
noncomputable def orders2786_3854 : Rules.Star.Rows := [[12, 13, 21, 23, 17], [10, 11, 12, 16, 23], [1, 2, 3, 24, 21, 20, 25], [13, 14, 15, 20, 21], [15, 25, 18, 21, 19], [8, 23, 16, 13, 19, 20, 18, 24, 22], [6, 7, 8, 21, 24, 26, 27], [8, 9, 10, 17, 16, 21], [3, 26, 22, 21, 18], [0, 1, 18, 20, 15], [3, 4, 27, 22, 24], [4, 5, 6, 22, 26]]
theorem checkedRing2786_3854 : ReverseStar.ringCheck adjRow2786 orders2786_3854 = true := by decide +kernel
noncomputable def orders2787_3855 : Rules.Star.Rows := [[15, 16, 17, 23, 20], [1, 2, 3, 16, 14, 20, 22], [3, 4, 5, 21, 18, 19, 17, 14, 15], [14, 16, 19, 24, 23], [7, 8, 19, 16, 21], [8, 9, 10, 24, 17, 16, 18], [12, 13, 22, 15, 14, 23], [5, 6, 7, 18, 16], [0, 1, 15, 20, 13], [12, 20, 14, 17, 24], [10, 11, 12, 23, 17, 19]]
theorem checkedRing2787_3855 : ReverseStar.ringCheck adjRow2787 orders2787_3855 = true := by decide +kernel
noncomputable def orders2788_3856 : Rules.Star.Rows := [[1, 2, 24, 20, 19, 25], [5, 6, 7, 23, 18, 21], [3, 21, 22, 20, 24], [8, 9, 22, 18, 23], [15, 23, 17, 22, 21], [11, 12, 13, 25, 14, 20, 22], [14, 24, 16, 22, 19], [3, 4, 5, 15, 18, 22, 16], [9, 10, 11, 19, 20, 16, 21, 18, 17], [7, 8, 17, 18, 15], [2, 3, 16, 20, 14], [0, 1, 14, 19, 13]]
theorem checkedRing2788_3856 : ReverseStar.ringCheck adjRow2788 orders2788_3856 = true := by decide +kernel
end DFlat.Cartwheel.Cover
