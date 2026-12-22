import ReverseStar
import AdjProbeRows44
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders2816_3857 : Rules.Star.Rows := [[1, 2, 23, 21, 24], [10, 11, 22, 20, 16], [9, 10, 15, 20, 17], [7, 8, 9, 16, 20, 18], [6, 7, 17, 20, 19], [4, 5, 6, 18, 20], [3, 4, 19, 18, 17, 16, 15, 22, 21, 23], [14, 23, 20, 22, 24], [11, 12, 13, 24, 21, 20, 15], [2, 3, 20, 21, 14], [0, 1, 14, 21, 22, 13]]
theorem checkedRing2816_3857 : ReverseStar.ringCheck adjRow2816 orders2816_3857 = true := by decide +kernel
noncomputable def orders2817_3858 : Rules.Star.Rows := [[12, 24, 21, 16, 25], [8, 9, 10, 25, 15, 21, 22], [5, 6, 7, 22, 21], [3, 4, 5, 21, 19], [2, 3, 18, 21, 20], [1, 2, 19, 21, 23], [5, 17, 22, 16, 15, 24, 23, 20, 19, 18], [7, 8, 16, 21, 17], [0, 1, 20, 21, 24, 14], [12, 13, 14, 23, 21, 15], [10, 11, 12, 15, 16]]
theorem checkedRing2817_3858 : ReverseStar.ringCheck adjRow2817 orders2817_3858 = true := by decide +kernel
noncomputable def orders2819_3859 : Rules.Star.Rows := [[9, 10, 11, 24, 20], [6, 7, 8, 20, 22], [1, 19, 20, 18, 25], [12, 13, 14, 25, 17, 20, 24], [1, 21, 23, 20, 17], [8, 9, 15, 24, 18, 17, 19, 23, 22, 16], [1, 2, 3, 23, 19], [5, 6, 16, 20, 23], [3, 4, 5, 22, 20, 19, 21], [11, 12, 18, 20, 15], [0, 1, 17, 18, 14]]
theorem checkedRing2819_3859 : ReverseStar.ringCheck adjRow2819 orders2819_3859 = true := by decide +kernel
noncomputable def orders2820_3860 : Rules.Star.Rows := [[9, 10, 11, 24, 21, 19, 17], [9, 16, 19, 18, 25], [5, 6, 7, 25, 17, 19], [3, 4, 5, 18, 17, 16, 21, 20, 23, 22], [13, 27, 23, 19, 21], [13, 20, 19, 16, 24], [1, 2, 3, 19, 23, 26, 28], [19, 20, 27, 26, 22], [11, 12, 13, 21, 16], [7, 8, 9, 17, 18], [14, 15, 28, 22, 23, 27], [13, 14, 26, 23, 20], [0, 1, 22, 26, 15]]
theorem checkedRing2820_3860 : ReverseStar.ringCheck adjRow2820 orders2820_3860 = true := by decide +kernel
noncomputable def orders2822_3861 : Rules.Star.Rows := [[1, 2, 3, 11, 14], [3, 12, 15, 14, 10], [3, 13, 16, 7, 15, 11], [3, 4, 17, 16, 12], [0, 1, 10, 11, 15, 9], [7, 8, 9, 14, 11, 12], [6, 7, 12, 13, 17], [4, 5, 6, 16, 13]]
theorem checkedRing2822_3861 : ReverseStar.ringCheck adjRow2822 orders2822_3861 = true := by decide +kernel
noncomputable def orders2823_3862 : Rules.Star.Rows := [[1, 2, 3, 12, 15], [3, 13, 16, 15, 11], [3, 14, 17, 8, 16, 12], [3, 4, 18, 17, 13], [0, 1, 11, 12, 16, 10], [8, 9, 10, 15, 12, 13], [6, 7, 8, 13, 14, 18], [4, 5, 6, 17, 14]]
theorem checkedRing2823_3862 : ReverseStar.ringCheck adjRow2823 orders2823_3862 = true := by decide +kernel
noncomputable def orders2824_3863 : Rules.Star.Rows := [[2, 3, 4, 16, 13], [2, 12, 16, 17, 14], [2, 13, 17, 8, 18, 15], [1, 2, 14, 18, 20, 19], [4, 5, 6, 17, 13, 12], [6, 7, 8, 14, 13, 16], [8, 9, 20, 15, 14], [0, 1, 15, 20, 11], [9, 10, 11, 19, 15, 18]]
theorem checkedRing2824_3863 : ReverseStar.ringCheck adjRow2824 orders2824_3863 = true := by decide +kernel
noncomputable def orders2825_3864 : Rules.Star.Rows := [[3, 4, 5, 19, 16, 13], [3, 12, 16, 8, 17, 14], [3, 13, 17, 20, 18, 15], [1, 2, 3, 14, 18], [7, 8, 13, 12, 19], [8, 9, 10, 20, 14, 13], [0, 1, 15, 14, 20, 11], [5, 6, 7, 16, 12], [10, 11, 18, 14, 17]]
theorem checkedRing2825_3864 : ReverseStar.ringCheck adjRow2825 orders2825_3864 = true := by decide +kernel
noncomputable def orders2826_3865 : Rules.Star.Rows := [[2, 3, 15, 19, 16, 13], [2, 12, 16, 8, 17, 14], [1, 2, 13, 17, 20, 18], [3, 4, 5, 19, 12], [6, 7, 8, 13, 12, 19], [8, 9, 10, 20, 14, 13], [0, 1, 14, 20, 11], [5, 6, 16, 12, 15], [10, 11, 18, 14, 17]]
theorem checkedRing2826_3865 : ReverseStar.ringCheck adjRow2826 orders2826_3865 = true := by decide +kernel
noncomputable def orders2828_3866 : Rules.Star.Rows := [[0, 15, 14, 8, 16, 17], [8, 13, 15, 21, 10, 9], [0, 12, 21, 14, 13], [6, 18, 17, 13, 8, 7], [0, 13, 16, 18, 20, 19], [4, 20, 17, 16, 6, 5], [0, 17, 20, 2, 1], [2, 19, 17, 18, 4, 3], [10, 14, 15, 12, 11]]
theorem checkedRing2828_3866 : ReverseStar.ringCheck adjRow2828 orders2828_3866 = true := by decide +kernel
noncomputable def orders2829_3867 : Rules.Star.Rows := [[3, 4, 5, 14, 17], [5, 15, 18, 20, 17, 13], [5, 16, 19, 10, 18, 14], [5, 6, 7, 21, 19, 15], [1, 2, 3, 13, 14, 20], [10, 11, 12, 20, 14, 15], [9, 10, 15, 16, 21], [0, 1, 17, 14, 18, 12], [7, 8, 9, 19, 16]]
theorem checkedRing2829_3867 : ReverseStar.ringCheck adjRow2829 orders2829_3867 = true := by decide +kernel
noncomputable def orders2831_3868 : Rules.Star.Rows := [[1, 2, 3, 17, 21], [3, 4, 18, 22, 19, 16], [3, 15, 19, 9, 20, 17], [3, 16, 20, 23, 21, 14], [4, 5, 6, 22, 15], [8, 9, 16, 15, 22], [9, 10, 11, 23, 17, 16], [0, 1, 14, 17, 23, 13], [6, 7, 8, 19, 15, 18], [11, 12, 13, 21, 17, 20]]
theorem checkedRing2831_3868 : ReverseStar.ringCheck adjRow2831 orders2831_3868 = true := by decide +kernel
noncomputable def orders2833_3869 : Rules.Star.Rows := [[0, 18, 16, 8, 20, 21], [8, 15, 18, 17, 10, 9], [10, 16, 18, 19, 12, 11], [0, 14, 19, 17, 16, 15], [12, 17, 18, 14, 13], [6, 22, 21, 15, 8, 7], [0, 15, 20, 22, 23, 24], [4, 23, 21, 20, 6, 5], [2, 24, 21, 22, 4, 3], [0, 21, 23, 2, 1]]
theorem checkedRing2833_3869 : ReverseStar.ringCheck adjRow2833 orders2833_3869 = true := by decide +kernel
noncomputable def orders2835_3870 : Rules.Star.Rows := [[3, 12, 17, 9, 14, 18], [2, 13, 17, 11, 3], [0, 17, 12, 2, 1], [7, 16, 15, 18, 11, 9, 8], [4, 18, 14, 16, 5], [5, 15, 14, 7, 6], [0, 10, 9, 11, 12, 13], [3, 11, 14, 15, 4]]
theorem checkedRing2835_3870 : ReverseStar.ringCheck adjRow2835 orders2835_3870 = true := by decide +kernel
noncomputable def orders2836_3871 : Rules.Star.Rows := [[2, 14, 13, 12, 7, 17, 16], [7, 11, 13, 15, 9, 8], [0, 15, 12, 11, 14], [0, 13, 11, 2, 1], [0, 10, 9, 12, 13], [2, 11, 17, 18, 3], [5, 18, 16, 11, 7, 6], [3, 16, 17, 5, 4]]
theorem checkedRing2836_3871 : ReverseStar.ringCheck adjRow2836 orders2836_3871 = true := by decide +kernel
noncomputable def orders2837_3872 : Rules.Star.Rows := [[3, 4, 12, 15, 18, 14], [4, 13, 16, 8, 19, 15, 11], [4, 5, 17, 16, 12], [1, 2, 3, 11, 18], [10, 18, 11, 12, 19], [7, 8, 12, 13, 17], [5, 6, 7, 16, 13], [0, 1, 14, 11, 15, 10], [8, 9, 10, 15, 12]]
theorem checkedRing2837_3872 : ReverseStar.ringCheck adjRow2837 orders2837_3872 = true := by decide +kernel
noncomputable def orders2838_3873 : Rules.Star.Rows := [[2, 12, 13, 6, 14, 15, 16], [2, 3, 17, 13, 11], [5, 6, 11, 12, 17], [6, 7, 8, 15, 11], [8, 19, 18, 16, 11, 14], [1, 2, 11, 15, 18], [3, 4, 5, 13, 12], [0, 1, 16, 15, 19, 10], [8, 9, 10, 18, 15]]
theorem checkedRing2838_3873 : ReverseStar.ringCheck adjRow2838 orders2838_3873 = true := by decide +kernel
noncomputable def orders2839_3874 : Rules.Star.Rows := [[0, 1, 2, 14, 15, 11], [0, 10, 15, 12, 16, 8, 9], [6, 16, 11, 15, 13], [4, 5, 6, 12, 15, 14], [2, 3, 4, 13, 15, 10], [10, 14, 13, 12, 11], [6, 7, 8, 11, 12]]
theorem checkedRing2839_3874 : ReverseStar.ringCheck adjRow2839 orders2839_3874 = true := by decide +kernel
noncomputable def orders2840_3875 : Rules.Star.Rows := [[0, 10, 9, 18, 12], [0, 11, 18, 13, 2, 1], [2, 12, 18, 17, 14], [2, 13, 17, 16, 15], [2, 14, 16, 4, 3], [4, 15, 14, 17, 6, 5], [6, 16, 14, 13, 18, 8, 7], [8, 17, 13, 12, 11, 9]]
theorem checkedRing2840_3875 : ReverseStar.ringCheck adjRow2840 orders2840_3875 = true := by decide +kernel
noncomputable def orders2841_3876 : Rules.Star.Rows := [[0, 1, 12, 18, 10], [1, 13, 17, 18, 11], [1, 2, 3, 14, 17, 12], [3, 15, 16, 17, 13], [3, 4, 5, 16, 14], [5, 6, 7, 17, 14, 15], [7, 8, 18, 12, 13, 14, 16], [8, 9, 10, 11, 12, 17]]
theorem checkedRing2841_3876 : ReverseStar.ringCheck adjRow2841 orders2841_3876 = true := by decide +kernel
noncomputable def orders2842_3877 : Rules.Star.Rows := [[0, 16, 13, 15, 5, 17, 18], [2, 3, 15, 12, 16], [9, 10, 11, 18, 19], [3, 4, 5, 12, 13], [0, 1, 2, 13, 12], [5, 6, 7, 19, 18, 12], [0, 12, 17, 19, 14, 11], [7, 8, 9, 14, 18, 17]]
theorem checkedRing2842_3877 : ReverseStar.ringCheck adjRow2842 orders2842_3877 = true := by decide +kernel
noncomputable def orders2843_3878 : Rules.Star.Rows := [[2, 15, 13, 14, 7, 16, 17], [0, 11, 19, 14, 12, 15], [7, 12, 13, 19, 9, 8], [0, 13, 12, 2, 1], [5, 18, 17, 12, 7, 6], [2, 12, 16, 18, 3], [3, 17, 16, 5, 4], [9, 14, 13, 11, 10]]
theorem checkedRing2843_3878 : ReverseStar.ringCheck adjRow2843 orders2843_3878 = true := by decide +kernel
noncomputable def orders2844_3879 : Rules.Star.Rows := [[2, 13, 17, 18, 7, 14, 15], [0, 17, 12, 2, 1], [6, 16, 15, 12, 7], [2, 12, 14, 16, 4, 3], [4, 15, 14, 6, 5], [0, 11, 19, 18, 12, 13], [7, 12, 17, 19, 9, 8], [9, 18, 17, 11, 10]]
theorem checkedRing2844_3879 : ReverseStar.ringCheck adjRow2844 orders2844_3879 = true := by decide +kernel
noncomputable def orders2845_3880 : Rules.Star.Rows := [[5, 14, 13, 12, 9, 16, 15], [9, 11, 13, 17, 10], [11, 14, 18, 17, 12], [3, 18, 13, 11, 5, 4], [5, 11, 16, 19, 6], [8, 19, 15, 11, 9], [0, 10, 12, 13, 18, 1], [1, 17, 13, 14, 3, 2], [6, 15, 16, 8, 7]]
theorem checkedRing2845_3880 : ReverseStar.ringCheck adjRow2845 orders2845_3880 = true := by decide +kernel
noncomputable def orders2846_3881 : Rules.Star.Rows := [[3, 12, 13, 17, 10, 15, 14], [3, 4, 5, 19, 13, 11], [11, 12, 19, 18, 17], [2, 3, 11, 15, 16], [0, 16, 14, 11, 10], [0, 1, 2, 14, 15], [8, 9, 10, 11, 13, 18], [7, 8, 17, 13, 19], [5, 6, 7, 18, 13, 12]]
theorem checkedRing2846_3881 : ReverseStar.ringCheck adjRow2846 orders2846_3881 = true := by decide +kernel
noncomputable def orders2847_3882 : Rules.Star.Rows := [[0, 12, 13, 14, 6, 15, 16], [0, 1, 17, 13, 11], [11, 12, 17, 18, 14], [4, 5, 6, 11, 13, 18], [6, 7, 8, 19, 16, 11], [0, 11, 15, 19, 10], [1, 2, 18, 13, 12], [2, 3, 4, 14, 13, 17], [8, 9, 10, 16, 15]]
theorem checkedRing2847_3882 : ReverseStar.ringCheck adjRow2847 orders2847_3882 = true := by decide +kernel
noncomputable def orders2848_3883 : Rules.Star.Rows := [[0, 13, 16, 15, 6, 17, 18], [0, 11, 14, 16, 12], [9, 16, 13, 11, 10], [6, 12, 16, 8, 7], [8, 15, 12, 13, 14, 9], [5, 19, 20, 18, 12, 6], [0, 12, 17, 20, 2, 1], [3, 20, 17, 5, 4], [2, 18, 17, 19, 3]]
theorem checkedRing2848_3883 : ReverseStar.ringCheck adjRow2848 orders2848_3883 = true := by decide +kernel
noncomputable def orders2849_3884 : Rules.Star.Rows := [[2, 14, 16, 9, 17, 20], [6, 15, 17, 8, 7], [0, 19, 16, 12, 2, 1], [5, 18, 17, 13, 6], [9, 12, 14, 19, 10], [8, 13, 15, 18, 20, 12, 9], [4, 20, 17, 15, 5], [0, 11, 10, 16, 14], [2, 12, 17, 18, 4, 3]]
theorem checkedRing2849_3884 : ReverseStar.ringCheck adjRow2849 orders2849_3884 = true := by decide +kernel
noncomputable def orders2850_3885 : Rules.Star.Rows := [[0, 14, 16, 5, 20, 17], [9, 10, 11, 17, 15], [0, 1, 2, 19, 16, 12], [8, 9, 13, 17, 18], [4, 5, 12, 14, 19], [0, 12, 20, 18, 15, 13, 11], [7, 8, 15, 17, 20], [2, 3, 4, 16, 14], [5, 6, 7, 18, 17, 12]]
theorem checkedRing2850_3885 : ReverseStar.ringCheck adjRow2850 orders2850_3885 = true := by decide +kernel
noncomputable def orders2851_3886 : Rules.Star.Rows := [[0, 13, 19, 15, 6, 17, 16], [0, 1, 2, 19, 12], [3, 4, 5, 15, 19], [5, 6, 12, 19, 14], [0, 12, 17, 20, 18, 11], [6, 7, 20, 16, 12], [9, 10, 11, 16, 20], [2, 3, 14, 15, 12, 13], [7, 8, 9, 18, 16, 17]]
theorem checkedRing2851_3886 : ReverseStar.ringCheck adjRow2851 orders2851_3886 = true := by decide +kernel
noncomputable def orders2852_3887 : Rules.Star.Rows := [[0, 13, 18, 6, 16, 15, 14], [0, 20, 19, 18, 12], [0, 12, 15, 17, 2, 1], [4, 17, 14, 12, 16], [4, 15, 12, 6, 5], [2, 14, 15, 4, 3], [6, 12, 13, 19, 8, 7], [8, 18, 13, 20, 10, 9], [0, 11, 10, 19, 13]]
theorem checkedRing2852_3887 : ReverseStar.ringCheck adjRow2852 orders2852_3887 = true := by decide +kernel
noncomputable def orders2853_3888 : Rules.Star.Rows := [[2, 14, 20, 8, 18, 19], [5, 16, 19, 18, 6], [0, 15, 17, 20, 12, 2, 1], [0, 11, 10, 17, 14], [3, 19, 13, 5, 4], [9, 20, 14, 15, 10], [6, 13, 19, 12, 8, 7], [2, 12, 18, 13, 16, 3], [8, 12, 14, 17, 9]]
theorem checkedRing2853_3888 : ReverseStar.ringCheck adjRow2853 orders2853_3888 = true := by decide +kernel
noncomputable def orders2854_3889 : Rules.Star.Rows := [[4, 14, 13, 15, 11, 19, 18], [6, 7, 17, 15, 12, 14], [4, 5, 6, 13, 12], [11, 12, 13, 17, 16], [9, 10, 11, 15, 17], [7, 8, 9, 16, 15, 13], [2, 3, 4, 12, 19, 20], [0, 20, 18, 12, 11], [0, 1, 2, 18, 19]]
theorem checkedRing2854_3889 : ReverseStar.ringCheck adjRow2854 orders2854_3889 = true := by decide +kernel
noncomputable def orders2855_3890 : Rules.Star.Rows := [[3, 4, 13, 16, 18, 15], [4, 14, 17, 10, 16, 12], [4, 5, 6, 20, 19, 17, 13], [1, 2, 3, 12, 18], [10, 11, 18, 12, 13], [9, 10, 13, 14, 19], [0, 1, 15, 12, 16, 11], [8, 9, 17, 14, 20], [6, 7, 8, 19, 14]]
theorem checkedRing2855_3890 : ReverseStar.ringCheck adjRow2855 orders2855_3890 = true := by decide +kernel
noncomputable def orders2856_3891 : Rules.Star.Rows := [[2, 14, 16, 9, 17, 19], [6, 15, 17, 8, 7], [0, 18, 16, 12, 2, 1], [5, 20, 17, 13, 6], [9, 12, 14, 18, 10], [8, 13, 15, 20, 19, 12, 9], [0, 11, 10, 16, 14], [2, 12, 17, 20, 3], [3, 19, 17, 15, 5, 4]]
theorem checkedRing2856_3891 : ReverseStar.ringCheck adjRow2856 orders2856_3891 = true := by decide +kernel
noncomputable def orders2859_3892 : Rules.Star.Rows := [[0, 1, 13, 14, 21, 11], [1, 2, 3, 14, 12], [3, 4, 15, 21, 12, 13], [4, 16, 19, 9, 20, 21, 14], [4, 17, 18, 19, 15], [4, 5, 6, 18, 16], [6, 7, 19, 16, 17], [7, 8, 9, 15, 16, 18], [9, 10, 11, 21, 15], [11, 12, 14, 15, 20]]
theorem checkedRing2859_3892 : ReverseStar.ringCheck adjRow2859 orders2859_3892 = true := by decide +kernel
noncomputable def orders2861_3893 : Rules.Star.Rows := [[0, 11, 10, 21, 20, 13], [0, 12, 20, 15, 14, 1], [1, 13, 15, 3, 2], [3, 14, 13, 20, 8, 19, 16], [3, 15, 19, 18, 17], [3, 16, 18, 5, 4], [5, 17, 16, 19, 6], [6, 18, 16, 15, 8, 7], [8, 15, 13, 12, 21], [8, 20, 12, 10, 9]]
theorem checkedRing2861_3893 : ReverseStar.ringCheck adjRow2861 orders2861_3893 = true := by decide +kernel
noncomputable def orders2862_3894 : Rules.Star.Rows := [[0, 1, 13, 21, 11], [1, 14, 15, 20, 21, 12], [1, 2, 3, 15, 13], [3, 16, 19, 8, 20, 13, 14], [3, 17, 18, 19, 15], [3, 4, 5, 18, 16], [5, 6, 19, 16, 17], [6, 7, 8, 15, 16, 18], [8, 9, 21, 13, 15], [9, 10, 11, 12, 13, 20]]
theorem checkedRing2862_3894 : ReverseStar.ringCheck adjRow2862 orders2862_3894 = true := by decide +kernel
noncomputable def orders2863_3895 : Rules.Star.Rows := [[0, 1, 13, 14, 15, 16, 17], [1, 2, 3, 14, 12], [3, 4, 5, 15, 12, 13], [5, 6, 7, 16, 12, 14], [7, 8, 18, 17, 12, 15], [0, 12, 16, 18, 19], [8, 9, 10, 19, 17, 16], [0, 17, 18, 10, 11]]
theorem checkedRing2863_3895 : ReverseStar.ringCheck adjRow2863 orders2863_3895 = true := by decide +kernel
noncomputable def orders2864_3896 : Rules.Star.Rows := [[0, 1, 13, 18, 19, 11], [1, 2, 3, 14, 18, 12], [3, 4, 5, 15, 18, 13], [5, 16, 17, 18, 14], [5, 6, 7, 17, 15], [7, 8, 9, 18, 15, 16], [9, 19, 12, 13, 14, 15, 17], [9, 10, 11, 12, 18]]
theorem checkedRing2864_3896 : ReverseStar.ringCheck adjRow2864 orders2864_3896 = true := by decide +kernel
noncomputable def orders2865_3897 : Rules.Star.Rows := [[6, 7, 17, 16, 15, 14, 13], [4, 5, 6, 12, 14], [2, 3, 4, 13, 12, 15], [1, 2, 14, 12, 16, 18], [9, 19, 18, 15, 12, 17], [7, 8, 9, 16, 12], [0, 1, 15, 16, 19, 11], [9, 10, 11, 18, 16]]
theorem checkedRing2865_3897 : ReverseStar.ringCheck adjRow2865 orders2865_3897 = true := by decide +kernel
noncomputable def orders2867_3898 : Rules.Star.Rows := [[8, 9, 17, 13, 14, 15, 16], [2, 14, 12, 17, 19], [2, 3, 4, 15, 12, 13], [4, 18, 16, 12, 14], [6, 7, 8, 12, 15, 18], [9, 10, 20, 19, 13, 12], [4, 5, 6, 16, 15], [0, 1, 2, 13, 17, 20], [0, 19, 17, 10, 11]]
theorem checkedRing2867_3898 : ReverseStar.ringCheck adjRow2867 orders2867_3898 = true := by decide +kernel
noncomputable def orders2868_3899 : Rules.Star.Rows := [[2, 3, 4, 13, 14, 15, 16], [4, 5, 17, 14, 12], [9, 15, 12, 13, 17, 19], [9, 20, 18, 16, 12, 14], [1, 2, 12, 15, 18], [5, 6, 7, 19, 14, 13], [0, 1, 16, 15, 20, 11], [7, 8, 9, 14, 17], [9, 10, 11, 18, 15]]
theorem checkedRing2868_3899 : ReverseStar.ringCheck adjRow2868 orders2868_3899 = true := by decide +kernel
noncomputable def orders2869_3900 : Rules.Star.Rows := [[8, 9, 13, 14, 15, 16, 17], [9, 20, 18, 14, 12], [1, 2, 15, 12, 13, 18], [2, 3, 16, 12, 14], [3, 4, 19, 17, 12, 15], [6, 7, 8, 12, 16, 19], [0, 1, 14, 13, 20, 11], [4, 5, 6, 17, 16], [9, 10, 11, 18, 13]]
theorem checkedRing2869_3900 : ReverseStar.ringCheck adjRow2869 orders2869_3900 = true := by decide +kernel
noncomputable def orders2870_3901 : Rules.Star.Rows := [[1, 13, 14, 15, 16, 17, 18], [1, 2, 3, 14, 12], [3, 4, 15, 12, 13], [4, 5, 6, 16, 12, 14], [6, 7, 8, 17, 12, 15], [8, 20, 19, 18, 12, 16], [0, 1, 12, 17, 19, 11], [10, 11, 18, 17, 20], [8, 9, 10, 19, 17]]
theorem checkedRing2870_3901 : ReverseStar.ringCheck adjRow2870 orders2870_3901 = true := by decide +kernel
noncomputable def orders2871_3902 : Rules.Star.Rows := [[1, 13, 17, 14, 6, 20, 15], [0, 18, 17, 12, 1], [6, 12, 17, 19, 8, 7], [1, 12, 20, 16, 3, 2], [3, 15, 20, 5, 4], [12, 13, 18, 19, 14], [0, 11, 10, 19, 17, 13], [8, 14, 17, 18, 10, 9], [5, 16, 15, 12, 6]]
theorem checkedRing2871_3902 : ReverseStar.ringCheck adjRow2871 orders2871_3902 = true := by decide +kernel
noncomputable def orders2872_3903 : Rules.Star.Rows := [[1, 13, 17, 14, 6, 15, 20], [0, 18, 17, 12, 1], [6, 12, 17, 19, 8, 7], [4, 16, 20, 12, 6, 5], [2, 20, 15, 4, 3], [12, 13, 18, 19, 14], [0, 11, 10, 19, 17, 13], [8, 14, 17, 18, 10, 9], [1, 12, 15, 16, 2]]
theorem checkedRing2872_3903 : ReverseStar.ringCheck adjRow2872 orders2872_3903 = true := by decide +kernel
noncomputable def orders2873_3904 : Rules.Star.Rows := [[0, 11, 10, 20, 13], [0, 12, 20, 14, 1], [1, 13, 20, 19, 15, 2], [2, 14, 19, 18, 16, 3], [3, 15, 18, 17, 5, 4], [5, 16, 18, 7, 6], [7, 17, 16, 15, 19, 8], [8, 18, 15, 14, 20, 10, 9], [10, 19, 14, 13, 12]]
theorem checkedRing2873_3904 : ReverseStar.ringCheck adjRow2873 orders2873_3904 = true := by decide +kernel
noncomputable def orders2874_3905 : Rules.Star.Rows := [[0, 1, 13, 19, 20, 11], [1, 14, 18, 19, 12], [1, 2, 15, 18, 13], [2, 3, 16, 17, 18, 14], [3, 4, 5, 17, 15], [5, 6, 7, 18, 15, 16], [7, 8, 19, 13, 14, 15, 17], [8, 9, 20, 12, 13, 18], [9, 10, 11, 12, 19]]
theorem checkedRing2874_3905 : ReverseStar.ringCheck adjRow2874 orders2874_3905 = true := by decide +kernel
noncomputable def orders2875_3906 : Rules.Star.Rows := [[0, 11, 20, 19, 13], [0, 12, 19, 14, 2, 1], [2, 13, 19, 15, 3], [3, 14, 19, 18, 17, 16], [3, 15, 17, 5, 4], [5, 16, 15, 18, 7, 6], [7, 17, 15, 19, 9, 8], [9, 18, 15, 14, 13, 12, 20], [9, 19, 12, 11, 10]]
theorem checkedRing2875_3906 : ReverseStar.ringCheck adjRow2875 orders2875_3906 = true := by decide +kernel
noncomputable def orders2876_3907 : Rules.Star.Rows := [[2, 13, 17, 15, 9, 18, 14], [2, 3, 4, 20, 17, 12], [0, 1, 2, 12, 18, 19], [7, 8, 9, 12, 17, 16], [6, 7, 15, 17, 20], [12, 13, 20, 16, 15], [9, 10, 19, 14, 12], [0, 14, 18, 10, 11], [4, 5, 6, 16, 17, 13]]
theorem checkedRing2876_3907 : ReverseStar.ringCheck adjRow2876 orders2876_3907 = true := by decide +kernel
noncomputable def orders2877_3908 : Rules.Star.Rows := [[0, 1, 13, 20, 11], [1, 2, 14, 19, 20, 12], [2, 3, 15, 19, 13], [3, 4, 16, 18, 19, 14], [4, 5, 6, 17, 18, 15], [6, 7, 8, 18, 16], [8, 9, 19, 15, 16, 17], [9, 10, 20, 13, 14, 15, 18], [10, 11, 12, 13, 19]]
theorem checkedRing2877_3908 : ReverseStar.ringCheck adjRow2877 orders2877_3908 = true := by decide +kernel
noncomputable def orders2878_3909 : Rules.Star.Rows := [[2, 14, 18, 7, 13, 17, 15], [7, 8, 9, 19, 17, 12], [2, 3, 4, 20, 18, 12], [0, 1, 2, 12, 17, 16], [0, 15, 17, 19, 11], [12, 13, 19, 16, 15], [6, 7, 12, 14, 20], [9, 10, 11, 16, 17, 13], [4, 5, 6, 18, 14]]
theorem checkedRing2878_3909 : ReverseStar.ringCheck adjRow2878 orders2878_3909 = true := by decide +kernel
noncomputable def orders2879_3910 : Rules.Star.Rows := [[0, 11, 10, 20, 13], [0, 12, 20, 14, 2, 1], [2, 13, 20, 19, 15], [2, 14, 19, 18, 16], [2, 15, 18, 17, 4, 3], [4, 16, 18, 6, 5], [6, 17, 16, 15, 19, 7], [7, 18, 15, 14, 20, 9, 8], [9, 19, 14, 13, 12, 10]]
theorem checkedRing2879_3910 : ReverseStar.ringCheck adjRow2879 orders2879_3910 = true := by decide +kernel
noncomputable def orders2832_3911 : Rules.Star.Rows := [[0, 17, 15, 7, 19, 20], [7, 14, 17, 16, 9, 8], [9, 15, 17, 18, 11, 10], [0, 13, 18, 16, 15, 14], [11, 16, 17, 13, 12], [5, 21, 20, 14, 7, 6], [0, 14, 19, 21, 23, 22], [3, 23, 20, 19, 5, 4], [0, 20, 23, 2, 1], [2, 22, 20, 21, 3]]
theorem checkedRing2832_3911 : ReverseStar.ringCheck adjRow2832 orders2832_3911 = true := by decide +kernel
noncomputable def orders2857_3912 : Rules.Star.Rows := [[0, 14, 16, 5, 19, 17], [9, 10, 11, 17, 15], [0, 1, 2, 18, 16, 12], [8, 9, 13, 17, 20], [4, 5, 12, 14, 18], [0, 12, 19, 20, 15, 13, 11], [2, 3, 4, 16, 14], [5, 6, 20, 17, 12], [6, 7, 8, 15, 17, 19]]
theorem checkedRing2857_3912 : ReverseStar.ringCheck adjRow2857 orders2857_3912 = true := by decide +kernel
noncomputable def orders2860_3913 : Rules.Star.Rows := [[2, 3, 4, 13, 16], [4, 14, 17, 21, 20, 16, 12], [4, 15, 18, 8, 17, 13], [4, 5, 19, 18, 14], [1, 2, 12, 13, 20], [8, 9, 10, 21, 13, 14], [7, 8, 14, 15, 19], [5, 6, 7, 18, 15], [0, 1, 16, 13, 21, 11], [10, 11, 20, 13, 17]]
theorem checkedRing2860_3913 : ReverseStar.ringCheck adjRow2860 orders2860_3913 = true := by decide +kernel
end DFlat.Cartwheel.Cover
