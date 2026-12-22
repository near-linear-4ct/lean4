import ReverseStar
import AdjProbeRows45
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders2911_3914 : Rules.Star.Rows := [[4, 16, 15, 11, 19, 20], [6, 7, 17, 15, 16], [11, 13, 16, 14, 17, 18], [4, 5, 6, 14, 15, 13], [7, 8, 9, 18, 15, 14], [9, 10, 11, 15, 17], [0, 22, 21, 20, 13, 11, 12], [3, 4, 13, 19, 21], [2, 3, 20, 19, 22], [0, 1, 2, 21, 19]]
theorem checkedRing2911_3914 : ReverseStar.ringCheck adjRow2911 orders2911_3914 = true := by decide +kernel
noncomputable def orders2913_3915 : Rules.Star.Rows := [[3, 4, 20, 17, 14], [3, 13, 17, 21, 9, 18, 15], [3, 14, 18, 22, 19, 16], [1, 2, 3, 15, 19], [6, 7, 21, 14, 13, 20], [9, 10, 11, 22, 15, 14], [0, 1, 16, 15, 22, 12], [4, 5, 6, 17, 13], [7, 8, 9, 14, 17], [11, 12, 19, 15, 18]]
theorem checkedRing2913_3915 : ReverseStar.ringCheck adjRow2913 orders2913_3915 = true := by decide +kernel
noncomputable def orders2880_3916 : Rules.Star.Rows := [[0, 1, 13, 20, 11], [1, 2, 14, 19, 20, 12], [2, 3, 15, 18, 19, 13], [3, 4, 16, 18, 14], [4, 5, 6, 17, 18, 15], [6, 7, 8, 18, 16], [8, 19, 14, 15, 16, 17], [8, 9, 10, 20, 13, 14, 18], [10, 11, 12, 13, 19]]
theorem checkedRing2880_3916 : ReverseStar.ringCheck adjRow2880 orders2880_3916 = true := by decide +kernel
noncomputable def orders2881_3917 : Rules.Star.Rows := [[2, 3, 4, 13, 14, 15, 16], [4, 19, 17, 14, 12], [8, 9, 15, 12, 13, 17], [9, 20, 18, 16, 12, 14], [1, 2, 12, 15, 18], [6, 7, 8, 14, 13, 19], [0, 1, 16, 15, 20, 11], [4, 5, 6, 17, 13], [9, 10, 11, 18, 15]]
theorem checkedRing2881_3917 : ReverseStar.ringCheck adjRow2881 orders2881_3917 = true := by decide +kernel
noncomputable def orders2882_3918 : Rules.Star.Rows := [[6, 7, 8, 16, 13, 14, 15], [1, 14, 12, 16, 18], [1, 2, 17, 15, 12, 13], [5, 6, 12, 14, 17, 19], [8, 9, 20, 18, 13, 12], [2, 3, 19, 15, 14], [0, 1, 13, 16, 20, 11], [3, 4, 5, 15, 17], [9, 10, 11, 18, 16]]
theorem checkedRing2882_3918 : ReverseStar.ringCheck adjRow2882 orders2882_3918 = true := by decide +kernel
noncomputable def orders2884_3919 : Rules.Star.Rows := [[0, 11, 20, 19, 13], [0, 12, 19, 14, 2, 1], [2, 13, 19, 15, 3], [3, 14, 19, 18, 16, 4], [4, 15, 18, 17, 6, 5], [6, 16, 18, 8, 7], [8, 17, 16, 15, 19, 9], [9, 18, 15, 14, 13, 12, 20], [9, 19, 12, 11, 10]]
theorem checkedRing2884_3919 : ReverseStar.ringCheck adjRow2884 orders2884_3919 = true := by decide +kernel
noncomputable def orders2885_3920 : Rules.Star.Rows := [[1, 17, 16, 15, 14, 13, 18], [9, 20, 18, 12, 14], [8, 9, 13, 12, 15], [6, 7, 8, 14, 12, 16], [5, 6, 15, 12, 17, 19], [1, 2, 3, 19, 16, 12], [0, 1, 12, 13, 20, 11], [3, 4, 5, 16, 17], [9, 10, 11, 18, 13]]
theorem checkedRing2885_3920 : ReverseStar.ringCheck adjRow2885 orders2885_3920 = true := by decide +kernel
noncomputable def orders2886_3921 : Rules.Star.Rows := [[0, 14, 15, 5, 21, 20, 19], [0, 18, 17, 16, 15, 13], [5, 13, 14, 16, 7, 6], [7, 15, 14, 17, 9, 8], [9, 16, 14, 18, 11, 10], [0, 12, 11, 17, 14], [0, 13, 20, 2, 1], [2, 19, 13, 21, 3], [3, 20, 13, 5, 4]]
theorem checkedRing2886_3921 : ReverseStar.ringCheck adjRow2886 orders2886_3921 = true := by decide +kernel
noncomputable def orders2887_3922 : Rules.Star.Rows := [[4, 14, 15, 16, 10, 17, 18], [2, 15, 13, 4, 3], [1, 19, 16, 13, 14, 2], [10, 13, 15, 19, 12, 11], [8, 20, 18, 13, 10, 9], [4, 13, 17, 20, 21, 5], [0, 12, 16, 15, 1], [7, 21, 18, 17, 8], [5, 18, 20, 7, 6]]
theorem checkedRing2887_3922 : ReverseStar.ringCheck adjRow2887 orders2887_3922 = true := by decide +kernel
noncomputable def orders2888_3923 : Rules.Star.Rows := [[2, 14, 15, 16, 9, 17, 18], [2, 3, 4, 15, 13], [4, 5, 19, 16, 13, 14], [7, 8, 9, 13, 15, 19], [9, 10, 21, 20, 18, 13], [1, 2, 13, 17, 20], [5, 6, 7, 16, 15], [0, 1, 18, 17, 21, 12], [10, 11, 12, 20, 17]]
theorem checkedRing2888_3923 : ReverseStar.ringCheck adjRow2888 orders2888_3923 = true := by decide +kernel
noncomputable def orders2889_3924 : Rules.Star.Rows := [[0, 15, 14, 19, 7, 17, 16], [2, 3, 20, 19, 13, 15], [0, 1, 2, 14, 13], [0, 13, 17, 18, 11, 12], [7, 8, 21, 18, 16, 13], [10, 11, 16, 17, 21], [5, 6, 7, 13, 14, 20], [3, 4, 5, 19, 14], [8, 9, 10, 18, 17]]
theorem checkedRing2889_3924 : ReverseStar.ringCheck adjRow2889 orders2889_3924 = true := by decide +kernel
noncomputable def orders2890_3925 : Rules.Star.Rows := [[2, 16, 14, 15, 7, 18, 17], [0, 12, 20, 15, 13, 16], [7, 13, 14, 20, 21, 8], [0, 14, 13, 2, 1], [2, 13, 18, 19, 4, 3], [6, 19, 17, 13, 7], [4, 17, 18, 6, 5], [10, 21, 15, 14, 12, 11], [8, 15, 20, 10, 9]]
theorem checkedRing2890_3925 : ReverseStar.ringCheck adjRow2890 orders2890_3925 = true := by decide +kernel
noncomputable def orders2891_3926 : Rules.Star.Rows := [[2, 15, 14, 16, 8, 20, 17], [10, 16, 13, 15, 18, 11], [0, 18, 14, 13, 2, 1], [8, 13, 14, 10, 9], [2, 13, 20, 19, 4, 3], [0, 12, 11, 14, 15], [4, 17, 20, 21, 6, 5], [8, 21, 19, 17, 13], [6, 19, 20, 8, 7]]
theorem checkedRing2891_3926 : ReverseStar.ringCheck adjRow2891 orders2891_3926 = true := by decide +kernel
noncomputable def orders2892_3927 : Rules.Star.Rows := [[0, 14, 15, 16, 6, 17, 18], [0, 1, 2, 15, 13], [2, 3, 19, 16, 13, 14], [5, 6, 13, 15, 19], [6, 7, 8, 20, 18, 13], [0, 13, 17, 20, 21, 12], [3, 4, 5, 16, 15], [8, 9, 10, 21, 18, 17], [10, 11, 12, 18, 20]]
theorem checkedRing2892_3927 : ReverseStar.ringCheck adjRow2892 orders2892_3927 = true := by decide +kernel
noncomputable def orders2893_3928 : Rules.Star.Rows := [[0, 15, 14, 17, 7, 20, 16], [2, 3, 18, 17, 13, 15], [0, 1, 2, 14, 13], [0, 13, 20, 21, 11, 12], [5, 6, 7, 13, 14, 18], [3, 4, 5, 17, 14], [7, 8, 9, 21, 20], [7, 19, 21, 16, 13], [9, 10, 11, 16, 20, 19]]
theorem checkedRing2893_3928 : ReverseStar.ringCheck adjRow2893 orders2893_3928 = true := by decide +kernel
noncomputable def orders2894_3929 : Rules.Star.Rows := [[2, 16, 14, 15, 7, 17, 18], [0, 12, 21, 15, 13, 16], [7, 13, 14, 21, 20, 8], [0, 14, 13, 2, 1], [5, 19, 18, 13, 7, 6], [2, 13, 17, 19, 3], [3, 18, 17, 5, 4], [8, 15, 21, 10, 9], [10, 20, 15, 14, 12, 11]]
theorem checkedRing2894_3929 : ReverseStar.ringCheck adjRow2894 orders2894_3929 = true := by decide +kernel
noncomputable def orders2895_3930 : Rules.Star.Rows := [[0, 14, 15, 6, 16, 17], [0, 1, 18, 15, 13], [4, 5, 6, 13, 14, 18, 20], [6, 7, 21, 19, 17, 13], [0, 13, 16, 19, 11, 12], [1, 2, 20, 15, 14], [9, 10, 11, 17, 16, 21], [2, 3, 4, 15, 18], [7, 8, 9, 19, 16]]
theorem checkedRing2895_3930 : ReverseStar.ringCheck adjRow2895 orders2895_3930 = true := by decide +kernel
noncomputable def orders2896_3931 : Rules.Star.Rows := [[0, 13, 14, 4, 15, 16, 17], [0, 1, 18, 14, 12], [3, 4, 12, 13, 18], [4, 5, 19, 16, 12], [12, 15, 19, 21, 20, 17], [0, 12, 16, 20, 10, 11], [1, 2, 3, 14, 13], [5, 6, 21, 16, 15], [8, 9, 10, 17, 16, 21], [6, 7, 8, 20, 16, 19]]
theorem checkedRing2896_3931 : ReverseStar.ringCheck adjRow2896 orders2896_3931 = true := by decide +kernel
noncomputable def orders2897_3932 : Rules.Star.Rows := [[2, 13, 18, 15, 8, 19, 14], [2, 3, 4, 17, 18, 12], [0, 1, 2, 12, 19, 20], [6, 7, 8, 12, 18, 16], [5, 6, 15, 18, 17], [4, 5, 16, 18, 13], [12, 13, 17, 16, 15], [8, 21, 20, 14, 12], [0, 14, 19, 21, 10, 11], [8, 9, 10, 20, 19]]
theorem checkedRing2897_3932 : ReverseStar.ringCheck adjRow2897 orders2897_3932 = true := by decide +kernel
noncomputable def orders2898_3933 : Rules.Star.Rows := [[3, 13, 14, 7, 15, 16, 17], [3, 4, 18, 14, 12], [6, 7, 12, 13, 18], [7, 8, 21, 19, 16, 12], [12, 15, 19, 20, 17], [1, 2, 3, 12, 16, 20], [4, 5, 6, 14, 13], [10, 11, 20, 16, 15, 21], [0, 1, 17, 16, 19, 11], [8, 9, 10, 19, 15]]
theorem checkedRing2898_3933 : ReverseStar.ringCheck adjRow2898 orders2898_3933 = true := by decide +kernel
noncomputable def orders2899_3934 : Rules.Star.Rows := [[0, 15, 13, 14, 6, 18, 20], [12, 15, 16, 17, 14], [6, 12, 13, 17, 7], [0, 11, 10, 16, 13, 12], [8, 17, 13, 15, 10, 9], [7, 14, 13, 16, 8], [5, 19, 20, 12, 6], [3, 21, 20, 18, 5, 4], [0, 12, 18, 19, 21, 1], [1, 20, 19, 3, 2]]
theorem checkedRing2899_3934 : ReverseStar.ringCheck adjRow2899 orders2899_3934 = true := by decide +kernel
noncomputable def orders2900_3935 : Rules.Star.Rows := [[0, 14, 20, 6, 16, 13, 17], [12, 16, 19, 18, 17], [0, 1, 21, 15, 20, 12], [3, 4, 5, 20, 14, 21], [6, 7, 8, 19, 13, 12], [0, 12, 13, 18, 10, 11], [9, 10, 17, 13, 19], [8, 9, 18, 13, 16], [5, 6, 12, 14, 15], [1, 2, 3, 15, 14]]
theorem checkedRing2900_3935 : ReverseStar.ringCheck adjRow2900 orders2900_3935 = true := by decide +kernel
noncomputable def orders2901_3936 : Rules.Star.Rows := [[0, 13, 14, 4, 15, 16, 17], [0, 1, 18, 14, 12], [3, 4, 12, 13, 18], [4, 5, 6, 19, 16, 12], [12, 15, 19, 21, 20, 17], [0, 12, 16, 20, 10, 11], [1, 2, 3, 14, 13], [6, 7, 21, 16, 15], [8, 9, 10, 17, 16, 21], [7, 8, 20, 16, 19]]
theorem checkedRing2901_3936 : ReverseStar.ringCheck adjRow2901 orders2901_3936 = true := by decide +kernel
noncomputable def orders2902_3937 : Rules.Star.Rows := [[2, 3, 16, 20, 17, 14], [2, 13, 17, 8, 21, 18, 15], [1, 2, 14, 18, 22, 19], [3, 4, 5, 20, 13], [7, 8, 14, 13, 20], [10, 22, 15, 14, 21], [0, 1, 15, 22, 12], [5, 6, 7, 17, 13, 16], [8, 9, 10, 18, 14], [10, 11, 12, 19, 15, 18]]
theorem checkedRing2902_3937 : ReverseStar.ringCheck adjRow2902 orders2902_3937 = true := by decide +kernel
noncomputable def orders2904_3938 : Rules.Star.Rows := [[0, 14, 15, 7, 18, 17], [0, 12, 16, 22, 15, 13], [7, 13, 14, 22, 9, 8], [10, 22, 14, 12, 11], [0, 13, 18, 21, 19, 20, 1], [5, 21, 17, 13, 7, 6], [3, 20, 17, 21, 4], [1, 17, 19, 3, 2], [4, 19, 17, 18, 5], [9, 15, 14, 16, 10]]
theorem checkedRing2904_3938 : ReverseStar.ringCheck adjRow2904 orders2904_3938 = true := by decide +kernel
noncomputable def orders2906_3939 : Rules.Star.Rows := [[0, 16, 14, 15, 7, 18, 17], [5, 15, 13, 16, 21], [5, 6, 7, 13, 14], [0, 1, 19, 21, 14, 13], [0, 13, 18, 20, 11, 12], [7, 8, 22, 20, 17, 13], [1, 2, 3, 21, 16], [10, 11, 17, 18, 22], [3, 4, 5, 14, 16, 19], [8, 9, 10, 20, 18]]
theorem checkedRing2906_3939 : ReverseStar.ringCheck adjRow2906 orders2906_3939 = true := by decide +kernel
noncomputable def orders2907_3940 : Rules.Star.Rows := [[0, 12, 11, 14, 16], [11, 22, 18, 20, 16, 13], [0, 16, 17, 19, 21, 1], [0, 13, 14, 20, 6, 17, 15], [4, 19, 15, 16, 6, 5], [7, 20, 14, 22, 9, 8], [3, 21, 15, 17, 4], [6, 16, 14, 18, 7], [1, 15, 19, 3, 2], [9, 18, 14, 11, 10]]
theorem checkedRing2907_3940 : ReverseStar.ringCheck adjRow2907 orders2907_3940 = true := by decide +kernel
noncomputable def orders2909_3941 : Rules.Star.Rows := [[0, 16, 14, 15, 7, 19, 18], [5, 15, 13, 16, 21], [5, 6, 7, 13, 14], [0, 1, 20, 21, 14, 13], [10, 11, 12, 18, 19, 22], [0, 13, 19, 17, 12], [7, 8, 22, 17, 18, 13], [1, 2, 3, 21, 16], [3, 4, 5, 14, 16, 20], [8, 9, 10, 17, 19]]
theorem checkedRing2909_3941 : ReverseStar.ringCheck adjRow2909 orders2909_3941 = true := by decide +kernel
noncomputable def orders2912_3942 : Rules.Star.Rows := [[0, 15, 17, 20, 6, 19, 18], [8, 20, 17, 10, 9], [0, 12, 16, 17, 13], [10, 17, 15, 12, 11], [10, 14, 20, 13, 15, 16], [0, 13, 19, 21, 22, 1], [5, 21, 18, 13, 6], [6, 13, 17, 14, 8, 7], [3, 22, 18, 19, 5, 4], [1, 18, 21, 3, 2]]
theorem checkedRing2912_3942 : ReverseStar.ringCheck adjRow2912 orders2912_3942 = true := by decide +kernel
noncomputable def orders2915_3943 : Rules.Star.Rows := [[6, 7, 8, 14, 16], [8, 22, 18, 20, 16, 13], [0, 1, 21, 19, 17, 16], [0, 15, 17, 6, 13, 14, 20], [4, 5, 6, 16, 15, 19], [10, 11, 12, 20, 14, 22], [3, 4, 17, 15, 21], [0, 16, 14, 18, 12], [1, 2, 3, 19, 15], [8, 9, 10, 18, 14]]
theorem checkedRing2915_3943 : ReverseStar.ringCheck adjRow2915 orders2915_3943 = true := by decide +kernel
noncomputable def orders2916_3944 : Rules.Star.Rows := [[0, 16, 14, 15, 7, 17, 18], [5, 15, 13, 16, 21], [5, 6, 7, 13, 14], [0, 1, 19, 21, 14, 13], [7, 8, 9, 20, 18, 13], [0, 13, 17, 20, 22, 12], [1, 2, 3, 21, 16], [9, 10, 22, 18, 17], [3, 4, 5, 14, 16, 19], [10, 11, 12, 18, 20]]
theorem checkedRing2916_3944 : ReverseStar.ringCheck adjRow2916 orders2916_3944 = true := by decide +kernel
noncomputable def orders2917_3945 : Rules.Star.Rows := [[0, 16, 17, 14, 7, 18, 19], [7, 13, 17, 15, 8], [8, 14, 17, 10, 9], [0, 12, 11, 17, 13], [10, 15, 14, 13, 16, 11], [7, 20, 21, 22, 19, 13], [0, 13, 18, 22, 2, 1], [5, 21, 18, 7, 6], [4, 22, 18, 20, 5], [2, 19, 18, 21, 4, 3]]
theorem checkedRing2917_3945 : ReverseStar.ringCheck adjRow2917 orders2917_3945 = true := by decide +kernel
noncomputable def orders2918_3946 : Rules.Star.Rows := [[2, 15, 17, 14, 6, 16, 21], [6, 13, 17, 18, 19, 20], [0, 17, 13, 2, 1], [5, 22, 21, 13, 6], [0, 12, 18, 14, 13, 15], [10, 19, 14, 17, 12, 11], [8, 20, 14, 18, 10, 9], [6, 14, 19, 8, 7], [2, 13, 16, 22, 3], [3, 21, 16, 5, 4]]
theorem checkedRing2918_3946 : ReverseStar.ringCheck adjRow2918 orders2918_3946 = true := by decide +kernel
noncomputable def orders2922_3947 : Rules.Star.Rows := [[5, 14, 22, 12, 18, 19], [5, 6, 17, 16, 15, 22, 13], [9, 10, 22, 14, 16], [8, 9, 15, 14, 17], [6, 7, 8, 16, 14], [0, 20, 19, 13, 12], [4, 5, 13, 18, 20, 21], [0, 1, 2, 21, 19, 18], [2, 3, 4, 19, 20], [10, 11, 12, 13, 14, 15]]
theorem checkedRing2922_3947 : ReverseStar.ringCheck adjRow2922 orders2922_3947 = true := by decide +kernel
noncomputable def orders2923_3948 : Rules.Star.Rows := [[0, 12, 11, 22, 14], [0, 13, 22, 15, 2, 1], [2, 14, 22, 16, 4, 3], [4, 15, 22, 21, 9, 20, 17], [4, 16, 20, 19, 18], [4, 17, 19, 6, 5], [6, 18, 17, 20, 7], [7, 19, 17, 16, 9, 8], [9, 16, 22, 11, 10], [11, 21, 16, 15, 14, 13]]
theorem checkedRing2923_3948 : ReverseStar.ringCheck adjRow2923 orders2923_3948 = true := by decide +kernel
noncomputable def orders2926_3949 : Rules.Star.Rows := [[3, 4, 5, 15, 12, 13, 14], [11, 15, 18, 16, 13], [11, 12, 16, 17, 14], [1, 2, 3, 11, 13, 17], [5, 6, 7, 18, 12, 11], [9, 10, 17, 13, 12, 18], [0, 1, 14, 13, 16, 10], [7, 8, 9, 16, 12, 15]]
theorem checkedRing2926_3949 : ReverseStar.ringCheck adjRow2926 orders2926_3949 = true := by decide +kernel
noncomputable def orders2927_3950 : Rules.Star.Rows := [[3, 4, 5, 13, 14, 15, 16], [5, 6, 7, 14, 12], [7, 8, 17, 15, 12, 13], [12, 14, 17, 19, 18, 16], [1, 2, 3, 12, 15, 18], [8, 9, 10, 19, 15, 14], [0, 1, 16, 15, 19, 11], [10, 11, 18, 15, 17]]
theorem checkedRing2927_3950 : ReverseStar.ringCheck adjRow2927 orders2927_3950 = true := by decide +kernel
noncomputable def orders2928_3951 : Rules.Star.Rows := [[0, 11, 10, 20, 19, 13], [0, 12, 19, 14, 1], [1, 13, 19, 18, 17, 15], [1, 14, 17, 16, 3, 2], [3, 15, 17, 5, 4], [5, 16, 15, 14, 18, 6], [6, 17, 14, 19, 20, 8, 7], [12, 20, 18, 14, 13], [8, 18, 19, 12, 10, 9]]
theorem checkedRing2928_3951 : ReverseStar.ringCheck adjRow2928 orders2928_3951 = true := by decide +kernel
noncomputable def orders2929_3952 : Rules.Star.Rows := [[6, 7, 13, 16, 17, 14, 18], [7, 8, 15, 16, 12], [12, 17, 19, 20, 18], [8, 9, 10, 16, 13], [10, 11, 17, 12, 13, 15], [0, 19, 14, 12, 16, 11], [4, 5, 6, 12, 14, 20], [0, 1, 2, 20, 14, 17], [2, 3, 4, 18, 14, 19]]
theorem checkedRing2929_3952 : ReverseStar.ringCheck adjRow2929 orders2929_3952 = true := by decide +kernel
noncomputable def orders2930_3953 : Rules.Star.Rows := [[0, 1, 13, 19, 20, 11], [1, 2, 14, 17, 19, 12], [2, 3, 15, 17, 13], [3, 4, 16, 17, 14], [4, 5, 6, 18, 17, 15], [13, 14, 15, 16, 18, 19], [6, 7, 8, 19, 17, 16], [8, 9, 20, 12, 13, 17, 18], [9, 10, 11, 12, 19]]
theorem checkedRing2930_3953 : ReverseStar.ringCheck adjRow2930 orders2930_3953 = true := by decide +kernel
noncomputable def orders2931_3954 : Rules.Star.Rows := [[0, 11, 10, 20, 19, 13], [0, 12, 19, 14, 2, 1], [2, 13, 19, 18, 15], [2, 14, 18, 17, 16, 3], [3, 15, 17, 5, 4], [5, 16, 15, 18, 7, 6], [7, 17, 15, 14, 19, 20, 8], [12, 20, 18, 14, 13], [8, 18, 19, 12, 10, 9]]
theorem checkedRing2931_3954 : ReverseStar.ringCheck adjRow2931 orders2931_3954 = true := by decide +kernel
noncomputable def orders2932_3955 : Rules.Star.Rows := [[7, 8, 9, 17, 16, 15, 14], [5, 6, 7, 13, 15, 18], [3, 18, 14, 13, 16, 19], [1, 19, 15, 13, 17, 20], [9, 10, 21, 20, 16, 13], [3, 4, 5, 14, 15], [1, 2, 3, 15, 16], [0, 1, 16, 17, 21, 12], [10, 11, 12, 20, 17]]
theorem checkedRing2932_3955 : ReverseStar.ringCheck adjRow2932 orders2932_3955 = true := by decide +kernel
noncomputable def orders2933_3956 : Rules.Star.Rows := [[0, 12, 21, 20, 15, 14], [0, 13, 15, 2, 1], [2, 14, 13, 20, 16, 3], [3, 15, 20, 17, 5, 4], [5, 16, 20, 19, 18, 6], [6, 17, 19, 8, 7], [8, 18, 17, 20, 10, 9], [10, 19, 17, 16, 15, 13, 21], [10, 20, 13, 12, 11]]
theorem checkedRing2933_3956 : ReverseStar.ringCheck adjRow2933 orders2933_3956 = true := by decide +kernel
noncomputable def orders2934_3957 : Rules.Star.Rows := [[0, 1, 14, 21, 12], [1, 15, 20, 21, 13], [1, 2, 3, 16, 20, 14], [3, 4, 5, 17, 20, 15], [5, 6, 18, 19, 20, 16], [6, 7, 8, 19, 17], [8, 9, 10, 20, 17, 18], [10, 21, 14, 15, 16, 17, 19], [10, 11, 12, 13, 14, 20]]
theorem checkedRing2934_3957 : ReverseStar.ringCheck adjRow2934 orders2934_3957 = true := by decide +kernel
noncomputable def orders2935_3958 : Rules.Star.Rows := [[5, 6, 14, 15, 16, 17, 18], [6, 7, 8, 15, 13], [8, 9, 10, 16, 13, 14], [10, 21, 19, 17, 13, 15], [1, 20, 18, 13, 16, 19], [3, 4, 5, 13, 17, 20], [0, 1, 17, 16, 21, 12], [1, 2, 3, 18, 17], [10, 11, 12, 19, 16]]
theorem checkedRing2935_3958 : ReverseStar.ringCheck adjRow2935 orders2935_3958 = true := by decide +kernel
noncomputable def orders2936_3959 : Rules.Star.Rows := [[0, 1, 14, 20, 21, 12], [1, 2, 15, 20, 13], [2, 3, 4, 16, 20, 14], [4, 5, 17, 19, 20, 15], [5, 6, 7, 18, 19, 16], [7, 8, 9, 19, 17], [9, 10, 20, 16, 17, 18], [10, 21, 13, 14, 15, 16, 19], [10, 11, 12, 13, 20]]
theorem checkedRing2936_3959 : ReverseStar.ringCheck adjRow2936 orders2936_3959 = true := by decide +kernel
noncomputable def orders2937_3960 : Rules.Star.Rows := [[0, 1, 14, 20, 21, 12], [1, 2, 15, 20, 13], [2, 3, 4, 16, 20, 14], [4, 17, 18, 19, 20, 15], [4, 5, 6, 18, 16], [6, 7, 8, 19, 16, 17], [8, 9, 10, 20, 16, 18], [10, 21, 13, 14, 15, 16, 19], [10, 11, 12, 13, 20]]
theorem checkedRing2937_3960 : ReverseStar.ringCheck adjRow2937 orders2937_3960 = true := by decide +kernel
noncomputable def orders2938_3961 : Rules.Star.Rows := [[4, 5, 6, 18, 15], [3, 4, 15, 17, 19, 16], [4, 13, 18, 21, 20, 17, 14], [1, 2, 3, 14, 19], [11, 12, 19, 14, 15, 20], [6, 7, 8, 21, 15, 13], [0, 1, 16, 14, 17, 12], [10, 11, 17, 15, 21], [8, 9, 10, 20, 15, 18]]
theorem checkedRing2938_3961 : ReverseStar.ringCheck adjRow2938 orders2938_3961 = true := by decide +kernel
noncomputable def orders2939_3962 : Rules.Star.Rows := [[0, 12, 11, 21, 20, 14], [0, 13, 20, 15, 2, 1], [2, 14, 20, 16, 3], [3, 15, 20, 19, 18, 17], [3, 16, 18, 5, 4], [5, 17, 16, 19, 7, 6], [7, 18, 16, 20, 9, 8], [9, 19, 16, 15, 14, 13, 21], [9, 20, 13, 11, 10]]
theorem checkedRing2939_3962 : ReverseStar.ringCheck adjRow2939 orders2939_3962 = true := by decide +kernel
noncomputable def orders2940_3963 : Rules.Star.Rows := [[0, 1, 14, 20, 21, 12], [1, 2, 3, 15, 20, 13], [3, 4, 16, 19, 20, 14], [4, 5, 17, 19, 15], [5, 6, 7, 18, 19, 16], [7, 8, 9, 19, 17], [9, 20, 15, 16, 17, 18], [9, 10, 21, 13, 14, 15, 19], [10, 11, 12, 13, 20]]
theorem checkedRing2940_3963 : ReverseStar.ringCheck adjRow2940 orders2940_3963 = true := by decide +kernel
noncomputable def orders2941_3964 : Rules.Star.Rows := [[3, 4, 14, 15, 16, 17, 18], [4, 5, 6, 15, 13], [6, 7, 19, 16, 13, 14], [9, 10, 17, 13, 15, 19], [10, 21, 20, 18, 13, 16], [1, 2, 3, 13, 17, 20], [7, 8, 9, 16, 15], [0, 1, 18, 17, 21, 12], [10, 11, 12, 20, 17]]
theorem checkedRing2941_3964 : ReverseStar.ringCheck adjRow2941 orders2941_3964 = true := by decide +kernel
noncomputable def orders2942_3965 : Rules.Star.Rows := [[7, 8, 9, 17, 16, 15, 14], [6, 7, 13, 15, 18, 20], [2, 3, 18, 14, 13, 16], [1, 2, 15, 13, 17, 19], [9, 10, 21, 19, 16, 13], [3, 4, 20, 14, 15], [0, 1, 16, 17, 21, 12], [4, 5, 6, 14, 18], [10, 11, 12, 19, 17]]
theorem checkedRing2942_3965 : ReverseStar.ringCheck adjRow2942 orders2942_3965 = true := by decide +kernel
noncomputable def orders2943_3966 : Rules.Star.Rows := [[0, 12, 21, 15, 14], [0, 13, 15, 2, 1], [2, 14, 13, 21, 20, 16], [2, 15, 20, 17, 4, 3], [4, 16, 20, 19, 18, 5], [5, 17, 19, 7, 6], [7, 18, 17, 20, 9, 8], [9, 19, 17, 16, 15, 21, 10], [10, 20, 15, 13, 12, 11]]
theorem checkedRing2943_3966 : ReverseStar.ringCheck adjRow2943 orders2943_3966 = true := by decide +kernel
noncomputable def orders2903_3967 : Rules.Star.Rows := [[7, 8, 9, 19, 16], [5, 6, 7, 15, 17, 20], [2, 17, 14, 7, 16, 18], [7, 13, 19, 22, 21, 18, 15], [2, 3, 20, 14, 15], [1, 2, 15, 16, 21], [9, 10, 11, 22, 16, 13], [3, 4, 5, 14, 17], [0, 1, 18, 16, 22, 12], [11, 12, 21, 16, 19]]
theorem checkedRing2903_3967 : ReverseStar.ringCheck adjRow2903 orders2903_3967 = true := by decide +kernel
noncomputable def orders2905_3968 : Rules.Star.Rows := [[4, 5, 17, 20, 16], [2, 3, 4, 15, 18], [4, 16, 19, 22, 21, 18, 14], [4, 13, 20, 9, 19, 15], [5, 6, 7, 20, 13], [1, 2, 14, 15, 21], [9, 10, 11, 22, 15, 16], [7, 8, 9, 16, 13, 17], [0, 1, 18, 15, 22, 12], [11, 12, 21, 15, 19]]
theorem checkedRing2905_3968 : ReverseStar.ringCheck adjRow2905 orders2905_3968 = true := by decide +kernel
noncomputable def orders2914_3969 : Rules.Star.Rows := [[2, 3, 4, 14, 17], [4, 15, 18, 21, 20, 17, 13], [4, 16, 19, 9, 18, 14], [4, 5, 6, 22, 19, 15], [1, 2, 13, 14, 20], [9, 10, 11, 21, 14, 15], [8, 9, 15, 16, 22], [0, 1, 17, 14, 21, 12], [11, 12, 20, 14, 18], [6, 7, 8, 19, 16]]
theorem checkedRing2914_3969 : ReverseStar.ringCheck adjRow2914 orders2914_3969 = true := by decide +kernel
noncomputable def orders2919_3970 : Rules.Star.Rows := [[7, 8, 9, 20, 16], [6, 7, 15, 18, 17], [2, 18, 14, 7, 16, 19], [7, 13, 20, 22, 21, 19, 15], [4, 5, 6, 14, 18], [2, 3, 4, 17, 14, 15], [1, 2, 15, 16, 21], [9, 10, 11, 22, 16, 13], [0, 1, 19, 16, 22, 12], [11, 12, 21, 16, 20]]
theorem checkedRing2919_3970 : ReverseStar.ringCheck adjRow2919 orders2919_3970 = true := by decide +kernel
noncomputable def orders2921_3971 : Rules.Star.Rows := [[4, 14, 15, 11, 18, 17], [3, 22, 21, 15, 13, 4], [0, 12, 11, 13, 14, 21], [8, 19, 17, 18, 10, 9], [4, 13, 18, 16, 19, 20, 5], [10, 16, 17, 13, 11], [7, 20, 17, 16, 8], [5, 17, 19, 7, 6], [0, 15, 14, 22, 1], [1, 21, 14, 3, 2]]
theorem checkedRing2921_3971 : ReverseStar.ringCheck adjRow2921 orders2921_3971 = true := by decide +kernel
noncomputable def orders2924_3972 : Rules.Star.Rows := [[2, 3, 4, 20, 16], [1, 2, 15, 18, 17], [2, 16, 19, 10, 18, 14], [2, 13, 20, 22, 21, 19, 15], [0, 1, 14, 18, 12], [10, 11, 12, 17, 14, 15], [8, 9, 10, 15, 16, 21], [4, 5, 6, 22, 16, 13], [7, 8, 19, 16, 22], [6, 7, 21, 16, 20]]
theorem checkedRing2924_3972 : ReverseStar.ringCheck adjRow2924 orders2924_3972 = true := by decide +kernel
noncomputable def orders2925_3973 : Rules.Star.Rows := [[3, 4, 5, 19, 16], [1, 2, 3, 15, 17, 20], [3, 16, 18, 11, 17, 14], [3, 13, 19, 22, 21, 18, 15], [11, 12, 20, 14, 15], [9, 10, 11, 15, 16, 21], [5, 6, 7, 22, 16, 13], [0, 1, 14, 17, 12], [8, 9, 18, 16, 22], [7, 8, 21, 16, 19]]
theorem checkedRing2925_3973 : ReverseStar.ringCheck adjRow2925 orders2925_3973 = true := by decide +kernel
end DFlat.Cartwheel.Cover
