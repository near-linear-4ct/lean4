import ReverseStar
import AdjProbeRows46
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders2944_3974 : Rules.Star.Rows := [[0, 1, 14, 20, 21, 12], [1, 2, 3, 15, 20, 13], [3, 4, 5, 16, 20, 14], [5, 6, 17, 19, 20, 15], [6, 7, 18, 19, 16], [7, 8, 9, 19, 17], [9, 10, 20, 16, 17, 18], [10, 21, 13, 14, 15, 16, 19], [10, 11, 12, 13, 20]]
theorem checkedRing2944_3974 : ReverseStar.ringCheck adjRow2944 orders2944_3974 = true := by decide +kernel
noncomputable def orders2945_3975 : Rules.Star.Rows := [[3, 4, 5, 14, 15, 16, 17], [5, 6, 20, 18, 15, 13], [9, 10, 16, 13, 14, 18], [10, 21, 19, 17, 13, 15], [1, 2, 3, 13, 16, 19], [8, 9, 15, 14, 20], [0, 1, 17, 16, 21, 12], [6, 7, 8, 18, 14], [10, 11, 12, 19, 16]]
theorem checkedRing2945_3975 : ReverseStar.ringCheck adjRow2945 orders2945_3975 = true := by decide +kernel
noncomputable def orders2946_3976 : Rules.Star.Rows := [[0, 12, 11, 14, 15], [10, 21, 15, 13, 11], [0, 13, 14, 21, 16, 1], [1, 15, 21, 17, 3, 2], [3, 16, 21, 18, 5, 4], [5, 17, 21, 20, 19, 6], [6, 18, 20, 8, 7], [8, 19, 18, 21, 10, 9], [10, 20, 18, 17, 16, 15, 14]]
theorem checkedRing2946_3976 : ReverseStar.ringCheck adjRow2946 orders2946_3976 = true := by decide +kernel
noncomputable def orders2947_3977 : Rules.Star.Rows := [[3, 4, 5, 14, 15, 16, 17], [5, 6, 18, 15, 13], [10, 16, 13, 14, 18, 20], [10, 21, 19, 17, 13, 15], [1, 2, 3, 13, 16, 19], [6, 7, 8, 20, 15, 14], [0, 1, 17, 16, 21, 12], [8, 9, 10, 15, 18], [10, 11, 12, 19, 16]]
theorem checkedRing2947_3977 : ReverseStar.ringCheck adjRow2947 orders2947_3977 = true := by decide +kernel
noncomputable def orders2948_3978 : Rules.Star.Rows := [[1, 2, 3, 17, 16, 15, 14], [1, 13, 15, 18, 21, 20], [8, 9, 18, 14, 13, 16], [7, 8, 15, 13, 17, 19], [3, 4, 5, 19, 16, 13], [9, 10, 21, 14, 15], [5, 6, 7, 16, 17], [0, 1, 14, 21, 12], [10, 11, 12, 20, 14, 18]]
theorem checkedRing2948_3978 : ReverseStar.ringCheck adjRow2948 orders2948_3978 = true := by decide +kernel
noncomputable def orders2949_3979 : Rules.Star.Rows := [[0, 1, 14, 20, 21, 12], [1, 2, 3, 15, 20, 13], [3, 4, 5, 16, 20, 14], [5, 17, 18, 19, 20, 15], [5, 6, 7, 18, 16], [7, 8, 19, 16, 17], [8, 9, 10, 20, 16, 18], [10, 21, 13, 14, 15, 16, 19], [10, 11, 12, 13, 20]]
theorem checkedRing2949_3979 : ReverseStar.ringCheck adjRow2949 orders2949_3979 = true := by decide +kernel
noncomputable def orders2950_3980 : Rules.Star.Rows := [[4, 5, 18, 17, 16, 15, 14], [2, 3, 4, 13, 15], [1, 2, 14, 13, 16, 19], [10, 21, 19, 15, 13, 17], [9, 10, 16, 13, 18, 20], [5, 6, 7, 20, 17, 13], [0, 1, 15, 16, 21, 12], [7, 8, 9, 17, 18], [10, 11, 12, 19, 16]]
theorem checkedRing2950_3980 : ReverseStar.ringCheck adjRow2950 orders2950_3980 = true := by decide +kernel
noncomputable def orders2951_3981 : Rules.Star.Rows := [[0, 1, 16, 15, 17, 18], [3, 19, 20, 10, 17, 14, 16], [1, 2, 3, 15, 14], [10, 11, 12, 18, 14, 15], [0, 14, 17, 12, 13], [3, 4, 5, 22, 20, 15], [9, 10, 15, 19, 22, 21], [7, 8, 9, 20, 22], [5, 6, 7, 21, 20, 19]]
theorem checkedRing2951_3981 : ReverseStar.ringCheck adjRow2951 orders2951_3981 = true := by decide +kernel
noncomputable def orders2952_3982 : Rules.Star.Rows := [[0, 15, 20, 6, 18, 14, 17], [13, 18, 21, 19, 17], [0, 1, 22, 16, 20, 13], [3, 4, 5, 20, 15, 22], [0, 13, 14, 19, 11, 12], [6, 7, 8, 21, 14, 13], [10, 11, 17, 14, 21], [5, 6, 13, 15, 16], [8, 9, 10, 19, 14, 18], [1, 2, 3, 16, 15]]
theorem checkedRing2952_3982 : ReverseStar.ringCheck adjRow2952 orders2952_3982 = true := by decide +kernel
noncomputable def orders2953_3983 : Rules.Star.Rows := [[0, 16, 14, 15, 7, 20, 21], [13, 16, 17, 19, 15], [6, 7, 13, 14, 19], [0, 1, 2, 17, 14, 13], [2, 3, 4, 19, 14, 16], [8, 9, 10, 22, 21, 20], [4, 5, 6, 15, 14, 17], [7, 8, 18, 21, 13], [0, 13, 20, 18, 22, 12], [10, 11, 12, 21, 18]]
theorem checkedRing2953_3983 : ReverseStar.ringCheck adjRow2953 orders2953_3983 = true := by decide +kernel
noncomputable def orders2954_3984 : Rules.Star.Rows := [[0, 16, 14, 15, 7, 18, 17], [13, 16, 22, 20, 15], [6, 7, 13, 14, 20], [0, 1, 2, 22, 14, 13], [0, 13, 18, 19, 21, 12], [7, 8, 9, 19, 17, 13], [9, 10, 21, 17, 18], [4, 5, 6, 15, 14, 22], [10, 11, 12, 17, 19], [2, 3, 4, 20, 14, 16]]
theorem checkedRing2954_3984 : ReverseStar.ringCheck adjRow2954 orders2954_3984 = true := by decide +kernel
noncomputable def orders2955_3985 : Rules.Star.Rows := [[0, 14, 19, 15, 7, 21, 16], [0, 1, 2, 17, 19, 13], [5, 6, 7, 13, 19, 20], [0, 13, 21, 22, 18, 12], [2, 3, 20, 19, 14], [10, 11, 12, 16, 22], [13, 14, 17, 20, 15], [3, 4, 5, 15, 19, 17], [7, 8, 9, 22, 16, 13], [9, 10, 18, 16, 21]]
theorem checkedRing2955_3985 : ReverseStar.ringCheck adjRow2955 orders2955_3985 = true := by decide +kernel
noncomputable def orders2956_3986 : Rules.Star.Rows := [[0, 1, 19, 18, 15, 14, 16], [8, 9, 20, 16, 13, 15], [7, 8, 14, 13, 18], [0, 13, 14, 20, 17], [0, 16, 20, 11, 12], [7, 15, 13, 19, 21, 22], [1, 2, 3, 21, 18, 13], [9, 10, 11, 17, 16, 14], [3, 4, 5, 22, 18, 19], [5, 6, 7, 18, 21]]
theorem checkedRing2956_3986 : ReverseStar.ringCheck adjRow2956 orders2956_3986 = true := by decide +kernel
noncomputable def orders2957_3987 : Rules.Star.Rows := [[0, 1, 14, 22, 12], [1, 15, 21, 22, 13], [1, 2, 3, 16, 21, 14], [3, 4, 5, 17, 21, 15], [5, 18, 19, 20, 21, 16], [5, 6, 7, 19, 17], [7, 8, 9, 20, 17, 18], [9, 10, 11, 21, 17, 19], [11, 22, 14, 15, 16, 17, 20], [11, 12, 13, 14, 21]]
theorem checkedRing2957_3987 : ReverseStar.ringCheck adjRow2957 orders2957_3987 = true := by decide +kernel
noncomputable def orders2958_3988 : Rules.Star.Rows := [[2, 16, 15, 14, 7, 18, 17], [7, 13, 15, 20, 9, 8], [13, 16, 22, 21, 20, 14], [0, 22, 15, 13, 2, 1], [2, 13, 18, 19, 4, 3], [6, 19, 17, 13, 7], [4, 17, 18, 6, 5], [9, 14, 15, 21, 10], [10, 20, 15, 22, 11], [0, 12, 11, 21, 15, 16]]
theorem checkedRing2958_3988 : ReverseStar.ringCheck adjRow2958 orders2958_3988 = true := by decide +kernel
noncomputable def orders2959_3989 : Rules.Star.Rows := [[7, 8, 9, 17, 14, 15, 16], [1, 15, 13, 17, 20], [1, 2, 18, 16, 13, 14], [7, 13, 15, 18, 21, 19], [9, 10, 22, 20, 14, 13], [2, 3, 21, 16, 15], [5, 6, 7, 16, 21], [0, 1, 14, 17, 22, 12], [3, 4, 5, 19, 16, 18], [10, 11, 12, 20, 17]]
theorem checkedRing2959_3989 : ReverseStar.ringCheck adjRow2959 orders2959_3989 = true := by decide +kernel
noncomputable def orders2960_3990 : Rules.Star.Rows := [[0, 1, 14, 22, 12], [1, 15, 20, 21, 22, 13], [1, 2, 16, 20, 14], [2, 3, 17, 19, 20, 15], [3, 4, 5, 18, 19, 16], [5, 6, 7, 19, 17], [7, 8, 20, 16, 17, 18], [8, 9, 21, 14, 15, 16, 19], [9, 10, 22, 14, 20], [10, 11, 12, 13, 14, 21]]
theorem checkedRing2960_3990 : ReverseStar.ringCheck adjRow2960 orders2960_3990 = true := by decide +kernel
noncomputable def orders2961_3991 : Rules.Star.Rows := [[2, 14, 18, 16, 9, 19, 15], [2, 3, 4, 21, 18, 13], [0, 1, 2, 13, 19, 22], [7, 8, 9, 13, 18, 17], [6, 7, 16, 18, 21], [13, 14, 21, 17, 16], [9, 20, 22, 15, 13], [9, 10, 11, 22, 19], [4, 5, 6, 17, 18, 14], [0, 15, 19, 20, 11, 12]]
theorem checkedRing2961_3991 : ReverseStar.ringCheck adjRow2961 orders2961_3991 = true := by decide +kernel
noncomputable def orders2962_3992 : Rules.Star.Rows := [[2, 15, 19, 8, 14, 18, 16], [8, 9, 10, 20, 18, 13], [2, 3, 4, 22, 19, 13], [0, 1, 2, 13, 18, 17], [0, 16, 18, 20, 12], [13, 14, 20, 17, 16], [8, 13, 15, 22, 21], [10, 11, 12, 17, 18, 14], [6, 7, 8, 19, 22], [4, 5, 6, 21, 19, 15]]
theorem checkedRing2962_3992 : ReverseStar.ringCheck adjRow2962 orders2962_3992 = true := by decide +kernel
noncomputable def orders2963_3993 : Rules.Star.Rows := [[1, 2, 18, 17, 14, 16, 15], [7, 8, 16, 13, 17], [0, 1, 13, 16, 19, 20], [8, 9, 19, 15, 13, 14], [7, 14, 13, 18, 22, 21], [2, 3, 4, 22, 17, 13], [9, 10, 11, 20, 15, 16], [0, 15, 19, 11, 12], [5, 6, 7, 17, 22], [4, 5, 21, 17, 18]]
theorem checkedRing2963_3993 : ReverseStar.ringCheck adjRow2963 orders2963_3993 = true := by decide +kernel
noncomputable def orders2964_3994 : Rules.Star.Rows := [[8, 9, 17, 18, 14, 15, 16], [2, 19, 15, 13, 18], [6, 16, 13, 14, 19, 21], [6, 7, 8, 13, 15], [9, 10, 22, 20, 18, 13], [1, 2, 14, 13, 17, 20], [2, 3, 4, 21, 15, 14], [0, 1, 18, 17, 22, 12], [4, 5, 6, 15, 19], [10, 11, 12, 20, 17]]
theorem checkedRing2964_3994 : ReverseStar.ringCheck adjRow2964 orders2964_3994 = true := by decide +kernel
noncomputable def orders2965_3995 : Rules.Star.Rows := [[0, 14, 19, 15, 7, 16, 21], [0, 1, 2, 17, 19, 13], [5, 6, 7, 13, 19, 20], [7, 8, 18, 22, 21, 13], [2, 3, 20, 19, 14], [8, 9, 10, 22, 16], [13, 14, 17, 20, 15], [3, 4, 5, 15, 19, 17], [0, 13, 16, 22, 11, 12], [10, 11, 21, 16, 18]]
theorem checkedRing2965_3995 : ReverseStar.ringCheck adjRow2965 orders2965_3995 = true := by decide +kernel
noncomputable def orders2966_3996 : Rules.Star.Rows := [[0, 12, 11, 22, 15, 14], [0, 13, 15, 2, 1], [2, 14, 13, 22, 21, 16], [2, 15, 21, 17, 3], [3, 16, 21, 20, 19, 18], [3, 17, 19, 5, 4], [5, 18, 17, 20, 7, 6], [7, 19, 17, 21, 8], [8, 20, 17, 16, 15, 22, 9], [9, 21, 15, 13, 11, 10]]
theorem checkedRing2966_3996 : ReverseStar.ringCheck adjRow2966 orders2966_3996 = true := by decide +kernel
noncomputable def orders2967_3997 : Rules.Star.Rows := [[0, 16, 14, 15, 7, 17, 18], [13, 16, 22, 20, 15], [6, 7, 13, 14, 20], [0, 1, 2, 22, 14, 13], [7, 8, 21, 19, 18, 13], [0, 13, 17, 19, 11, 12], [10, 11, 18, 17, 21], [4, 5, 6, 15, 14, 22], [8, 9, 10, 19, 17], [2, 3, 4, 20, 14, 16]]
theorem checkedRing2967_3997 : ReverseStar.ringCheck adjRow2967 orders2967_3997 = true := by decide +kernel
noncomputable def orders2968_3998 : Rules.Star.Rows := [[3, 4, 16, 15, 14, 18, 17], [10, 18, 13, 15, 19], [6, 21, 19, 14, 13, 16], [4, 5, 6, 15, 13], [1, 2, 3, 13, 18, 20], [10, 22, 20, 17, 13, 14], [8, 9, 10, 14, 15, 21], [0, 1, 17, 18, 22, 12], [6, 7, 8, 19, 15], [10, 11, 12, 20, 18]]
theorem checkedRing2968_3998 : ReverseStar.ringCheck adjRow2968 orders2968_3998 = true := by decide +kernel
noncomputable def orders2969_3999 : Rules.Star.Rows := [[0, 15, 20, 6, 17, 14, 18], [13, 17, 19, 21, 18], [0, 1, 22, 16, 20, 13], [3, 4, 5, 20, 15, 22], [6, 7, 8, 19, 14, 13], [0, 13, 14, 21, 11, 12], [8, 9, 21, 14, 17], [5, 6, 13, 15, 16], [9, 10, 11, 18, 14, 19], [1, 2, 3, 16, 15]]
theorem checkedRing2969_3999 : ReverseStar.ringCheck adjRow2969 orders2969_3999 = true := by decide +kernel
noncomputable def orders2970_4000 : Rules.Star.Rows := [[0, 16, 14, 15, 7, 21, 20], [13, 16, 17, 19, 15], [6, 7, 13, 14, 19], [0, 1, 2, 17, 14, 13], [2, 3, 4, 19, 14, 16], [10, 11, 12, 20, 21, 22], [4, 5, 6, 15, 14, 17], [0, 13, 21, 18, 12], [7, 8, 22, 18, 20, 13], [8, 9, 10, 18, 21]]
theorem checkedRing2970_4000 : ReverseStar.ringCheck adjRow2970 orders2970_4000 = true := by decide +kernel
noncomputable def orders2971_4001 : Rules.Star.Rows := [[3, 17, 15, 16, 11, 19, 20], [0, 18, 16, 14, 17, 1], [11, 14, 15, 18, 12], [1, 15, 14, 3, 2], [0, 13, 12, 16, 15], [9, 21, 20, 14, 11, 10], [3, 14, 19, 21, 22, 23], [7, 22, 20, 19, 9, 8], [5, 23, 20, 21, 7, 6], [3, 20, 22, 5, 4]]
theorem checkedRing2971_4001 : ReverseStar.ringCheck adjRow2971 orders2971_4001 = true := by decide +kernel
noncomputable def orders2973_4002 : Rules.Star.Rows := [[2, 16, 15, 17, 9, 21, 20], [4, 5, 19, 17, 14, 16], [2, 3, 4, 15, 14], [9, 14, 15, 19, 18], [7, 8, 9, 17, 19], [5, 6, 7, 18, 17, 15], [0, 1, 2, 14, 21, 22], [9, 10, 23, 22, 20, 14], [0, 20, 21, 23, 12, 13], [10, 11, 12, 22, 21]]
theorem checkedRing2973_4002 : ReverseStar.ringCheck adjRow2973 orders2973_4002 = true := by decide +kernel
noncomputable def orders2979_4003 : Rules.Star.Rows := [[2, 17, 15, 16, 7, 18, 19], [0, 13, 22, 16, 14, 17], [7, 14, 15, 22, 23, 21], [0, 15, 14, 2, 1], [5, 20, 19, 14, 7, 6], [2, 14, 18, 20, 3], [3, 19, 18, 5, 4], [7, 16, 23, 9, 8], [11, 23, 16, 15, 13, 12], [9, 21, 16, 22, 11, 10]]
theorem checkedRing2979_4003 : ReverseStar.ringCheck adjRow2979 orders2979_4003 = true := by decide +kernel
noncomputable def orders2980_4004 : Rules.Star.Rows := [[2, 17, 15, 16, 7, 19, 18], [0, 13, 21, 16, 14, 17], [7, 14, 15, 21, 23, 22], [0, 15, 14, 2, 1], [2, 14, 19, 20, 4, 3], [6, 20, 18, 14, 7], [4, 18, 19, 6, 5], [11, 23, 16, 15, 13, 12], [7, 16, 23, 9, 8], [9, 22, 16, 21, 11, 10]]
theorem checkedRing2980_4004 : ReverseStar.ringCheck adjRow2980 orders2980_4004 = true := by decide +kernel
noncomputable def orders2983_4005 : Rules.Star.Rows := [[0, 15, 16, 7, 19, 18], [0, 13, 17, 22, 16, 14], [7, 14, 15, 22, 9, 8], [11, 22, 15, 13, 12], [0, 14, 19, 23, 20, 21, 1], [5, 23, 18, 14, 7, 6], [3, 21, 18, 23, 4], [1, 18, 20, 3, 2], [9, 16, 15, 17, 11, 10], [4, 20, 18, 19, 5]]
theorem checkedRing2983_4005 : ReverseStar.ringCheck adjRow2983 orders2983_4005 = true := by decide +kernel
noncomputable def orders2984_4006 : Rules.Star.Rows := [[0, 16, 14, 15, 6, 17, 18], [13, 16, 19, 20, 15], [5, 6, 13, 14, 20], [0, 1, 2, 19, 14, 13], [6, 7, 8, 21, 18, 13], [0, 13, 17, 21, 22, 23], [2, 3, 4, 20, 14, 16], [4, 5, 15, 14, 19], [8, 9, 22, 18, 17], [9, 10, 11, 23, 18, 21], [0, 18, 22, 11, 12]]
theorem checkedRing2984_4006 : ReverseStar.ringCheck adjRow2984 orders2984_4006 = true := by decide +kernel
noncomputable def orders2985_4007 : Rules.Star.Rows := [[0, 12, 23, 22, 14], [0, 13, 22, 15, 1], [1, 14, 22, 16, 3, 2], [3, 15, 22, 21, 8, 20, 17], [3, 16, 20, 18, 5, 4], [5, 17, 20, 19, 6], [6, 18, 20, 8, 7], [8, 19, 18, 17, 16], [8, 16, 22, 23, 10, 9], [13, 23, 21, 16, 15, 14], [10, 21, 22, 13, 12, 11]]
theorem checkedRing2985_4007 : ReverseStar.ringCheck adjRow2985 orders2985_4007 = true := by decide +kernel
noncomputable def orders2987_4008 : Rules.Star.Rows := [[6, 7, 24, 17, 15], [4, 5, 6, 14, 17], [2, 3, 4, 17, 18], [4, 15, 14, 24, 18, 16], [0, 1, 2, 16, 17, 24], [0, 24, 20, 22, 21, 23], [7, 8, 9, 22, 19, 24], [10, 11, 12, 23, 19, 22], [9, 10, 21, 19, 20], [0, 19, 21, 12, 13], [0, 18, 17, 14, 7, 20, 19]]
theorem checkedRing2987_4008 : ReverseStar.ringCheck adjRow2987 orders2987_4008 = true := by decide +kernel
noncomputable def orders2988_4009 : Rules.Star.Rows := [[0, 13, 12, 24, 15], [0, 14, 24, 19, 18, 16], [0, 15, 18, 17, 2, 1], [2, 16, 18, 4, 3], [4, 17, 16, 15, 19, 5], [5, 18, 15, 24, 10, 23, 20], [5, 19, 23, 22, 21], [5, 20, 22, 7, 6], [7, 21, 20, 23, 8], [8, 22, 20, 19, 10, 9], [10, 19, 15, 14, 12, 11]]
theorem checkedRing2988_4009 : ReverseStar.ringCheck adjRow2988 orders2988_4009 = true := by decide +kernel
noncomputable def orders2992_4010 : Rules.Star.Rows := [[0, 16, 15, 8, 21, 17, 18], [8, 14, 16, 19, 20, 9], [0, 13, 12, 19, 15, 14], [5, 24, 18, 14, 21, 22], [0, 14, 17, 24, 23, 1], [11, 20, 15, 16, 12], [9, 15, 19, 11, 10], [7, 22, 17, 14, 8], [5, 17, 21, 7, 6], [1, 18, 24, 3, 2], [3, 23, 18, 17, 5, 4]]
theorem checkedRing2992_4010 : ReverseStar.ringCheck adjRow2992 orders2992_4010 = true := by decide +kernel
noncomputable def orders2994_4011 : Rules.Star.Rows := [[0, 13, 12, 15, 17], [12, 23, 19, 21, 17, 14], [0, 17, 18, 24, 20, 22], [0, 14, 15, 21, 7, 18, 16], [5, 24, 16, 17, 7, 6], [8, 21, 15, 23, 10, 9], [2, 22, 16, 24, 3], [7, 17, 15, 19, 8], [0, 16, 20, 2, 1], [10, 19, 15, 12, 11], [3, 20, 16, 18, 5, 4]]
theorem checkedRing2994_4011 : ReverseStar.ringCheck adjRow2994 orders2994_4011 = true := by decide +kernel
noncomputable def orders2997_4012 : Rules.Star.Rows := [[7, 8, 9, 15, 17], [9, 23, 19, 21, 17, 14], [0, 22, 20, 24, 18, 17], [0, 16, 18, 7, 14, 15, 21], [5, 6, 7, 17, 16, 24], [11, 12, 13, 21, 15, 23], [2, 3, 24, 16, 22], [0, 17, 15, 19, 13], [0, 1, 2, 20, 16], [9, 10, 11, 19, 15], [3, 4, 5, 18, 16, 20]]
theorem checkedRing2997_4012 : ReverseStar.ringCheck adjRow2997 orders2997_4012 = true := by decide +kernel
noncomputable def orders2998_4013 : Rules.Star.Rows := [[5, 17, 15, 16, 12, 20, 21], [2, 19, 16, 14, 17, 18], [0, 13, 12, 14, 15, 19], [4, 18, 15, 14, 5], [2, 15, 17, 4, 3], [0, 16, 15, 2, 1], [10, 22, 21, 14, 12, 11], [5, 14, 20, 22, 23, 24], [9, 23, 21, 20, 10], [7, 24, 21, 22, 9, 8], [5, 21, 23, 7, 6]]
theorem checkedRing2998_4013 : ReverseStar.ringCheck adjRow2998 orders2998_4013 = true := by decide +kernel
noncomputable def orders2999_4014 : Rules.Star.Rows := [[0, 17, 15, 16, 7, 19, 18], [5, 16, 14, 17, 22], [5, 6, 7, 14, 15], [0, 1, 20, 22, 15, 14], [0, 14, 19, 21, 12, 13], [7, 24, 23, 21, 18, 14], [1, 2, 3, 22, 17], [11, 12, 18, 19, 23], [3, 4, 5, 15, 17, 20], [9, 10, 11, 21, 19, 24], [7, 8, 9, 23, 19]]
theorem checkedRing2999_4014 : ReverseStar.ringCheck adjRow2999 orders2999_4014 = true := by decide +kernel
noncomputable def orders3003_4015 : Rules.Star.Rows := [[0, 15, 16, 8, 21, 17, 18], [0, 13, 20, 19, 16, 14], [8, 14, 15, 19, 10, 9], [5, 24, 18, 14, 21, 22], [0, 14, 17, 24, 23, 1], [10, 16, 15, 20, 11], [11, 19, 15, 13, 12], [7, 22, 17, 14, 8], [5, 17, 21, 7, 6], [1, 18, 24, 3, 2], [3, 23, 18, 17, 5, 4]]
theorem checkedRing3003_4015 : ReverseStar.ringCheck adjRow3003 orders3003_4015 = true := by decide +kernel
noncomputable def orders3004_4016 : Rules.Star.Rows := [[0, 13, 12, 24, 15], [0, 14, 24, 19, 18, 16], [0, 15, 18, 17, 2, 1], [2, 16, 18, 4, 3], [4, 17, 16, 15, 19, 5], [5, 18, 15, 24, 10, 23, 20], [5, 19, 23, 21, 7, 6], [7, 20, 23, 22, 8], [8, 21, 23, 10, 9], [10, 22, 21, 20, 19], [10, 19, 15, 14, 12, 11]]
theorem checkedRing3004_4016 : ReverseStar.ringCheck adjRow3004 orders3004_4016 = true := by decide +kernel
noncomputable def orders3005_4017 : Rules.Star.Rows := [[6, 7, 22, 17, 15], [4, 5, 6, 14, 17], [2, 3, 4, 17, 18], [4, 15, 14, 22, 18, 16], [0, 1, 2, 16, 17, 22], [7, 21, 24, 23, 20, 22], [0, 22, 19, 23, 12, 13], [7, 8, 9, 24, 19], [0, 18, 17, 14, 7, 19, 20], [10, 11, 12, 20, 19, 24], [9, 10, 23, 19, 21]]
theorem checkedRing3005_4017 : ReverseStar.ringCheck adjRow3005 orders3005_4017 = true := by decide +kernel
noncomputable def orders3006_4018 : Rules.Star.Rows := [[0, 15, 17, 20, 8, 19, 16], [0, 1, 21, 17, 14], [0, 14, 19, 25, 13], [3, 24, 20, 14, 15, 21], [9, 10, 11, 25, 19], [8, 9, 18, 25, 16, 14], [8, 14, 17, 24, 23, 22], [1, 2, 3, 17, 15], [6, 7, 8, 20, 23], [5, 6, 22, 20, 24], [3, 4, 5, 23, 20, 17], [11, 12, 13, 16, 19, 18]]
theorem checkedRing3006_4018 : ReverseStar.ringCheck adjRow3006 orders3006_4018 = true := by decide +kernel
noncomputable def orders2972_4019 : Rules.Star.Rows := [[8, 9, 15, 18, 21, 17], [2, 18, 14, 9, 16, 19], [9, 10, 20, 23, 22, 19, 15], [6, 7, 8, 14, 21], [2, 3, 4, 21, 14, 15], [1, 2, 15, 16, 22], [10, 11, 12, 23, 16], [4, 5, 6, 17, 14, 18], [0, 1, 19, 16, 23, 13], [12, 13, 22, 16, 20]]
theorem checkedRing2972_4019 : ReverseStar.ringCheck adjRow2972 orders2972_4019 = true := by decide +kernel
noncomputable def orders2975_4020 : Rules.Star.Rows := [[3, 4, 5, 20, 17], [1, 2, 3, 16, 18, 21], [3, 17, 19, 12, 18, 15], [3, 14, 20, 23, 22, 19, 16], [12, 13, 21, 15, 16], [10, 11, 12, 16, 17, 22], [5, 6, 7, 23, 17, 14], [0, 1, 15, 18, 13], [9, 10, 19, 17, 23], [7, 8, 9, 22, 17, 20]]
theorem checkedRing2975_4020 : ReverseStar.ringCheck adjRow2975 orders2975_4020 = true := by decide +kernel
noncomputable def orders2976_4021 : Rules.Star.Rows := [[5, 6, 18, 21, 17], [3, 4, 5, 16, 19], [5, 17, 20, 23, 22, 19, 15], [5, 14, 21, 10, 20, 16], [6, 7, 8, 21, 14], [1, 2, 3, 15, 16, 22], [10, 11, 12, 23, 16, 17], [8, 9, 10, 17, 14, 18], [0, 1, 19, 16, 23, 13], [12, 13, 22, 16, 20]]
theorem checkedRing2976_4021 : ReverseStar.ringCheck adjRow2976 orders2976_4021 = true := by decide +kernel
noncomputable def orders2977_4022 : Rules.Star.Rows := [[4, 16, 15, 12, 20, 21], [12, 14, 16, 17, 18, 19], [4, 5, 6, 17, 15, 14], [6, 7, 8, 18, 15, 16], [8, 9, 10, 19, 15, 17], [10, 11, 12, 15, 18], [0, 23, 22, 21, 14, 12, 13], [3, 4, 14, 20, 22], [2, 3, 21, 20, 23], [0, 1, 2, 22, 20]]
theorem checkedRing2977_4022 : ReverseStar.ringCheck adjRow2977 orders2977_4022 = true := by decide +kernel
noncomputable def orders2978_4023 : Rules.Star.Rows := [[0, 15, 16, 8, 19, 18], [0, 13, 17, 23, 16, 14], [8, 14, 15, 23, 10, 9], [11, 23, 15, 13, 12], [0, 14, 19, 20, 21, 22, 1], [6, 20, 18, 14, 8, 7], [4, 21, 18, 19, 6, 5], [3, 22, 18, 20, 4], [1, 18, 21, 3, 2], [10, 16, 15, 17, 11]]
theorem checkedRing2978_4023 : ReverseStar.ringCheck adjRow2978 orders2978_4023 = true := by decide +kernel
noncomputable def orders2981_4024 : Rules.Star.Rows := [[2, 3, 17, 21, 22, 18, 15], [2, 14, 18, 10, 19, 16], [1, 2, 15, 19, 23, 20], [3, 4, 5, 21, 14], [8, 9, 10, 15, 14, 22], [10, 11, 23, 16, 15], [0, 1, 16, 23, 13], [5, 6, 22, 14, 17], [6, 7, 8, 18, 14, 21], [11, 12, 13, 20, 16, 19]]
theorem checkedRing2981_4024 : ReverseStar.ringCheck adjRow2981 orders2981_4024 = true := by decide +kernel
noncomputable def orders2991_4025 : Rules.Star.Rows := [[4, 5, 6, 21, 17], [3, 4, 16, 19, 22, 18], [4, 17, 20, 12, 19, 15], [4, 14, 21, 24, 23, 20, 16], [1, 2, 3, 15, 22], [12, 13, 22, 15, 16], [10, 11, 12, 16, 17, 23], [6, 7, 24, 17, 14], [0, 1, 18, 15, 19, 13], [9, 10, 20, 17, 24], [7, 8, 9, 23, 17, 21]]
theorem checkedRing2991_4025 : ReverseStar.ringCheck adjRow2991 orders2991_4025 = true := by decide +kernel
noncomputable def orders2993_4026 : Rules.Star.Rows := [[8, 9, 10, 21, 17], [7, 8, 16, 19, 22, 18], [2, 19, 15, 8, 17, 20], [8, 14, 21, 24, 23, 20, 16], [5, 6, 7, 15, 22], [2, 3, 22, 15, 16], [1, 2, 16, 17, 23], [10, 11, 12, 24, 17, 14], [3, 4, 5, 18, 15, 19], [0, 1, 20, 17, 24, 13], [12, 13, 23, 17, 21]]
theorem checkedRing2993_4026 : ReverseStar.ringCheck adjRow2993 orders2993_4026 = true := by decide +kernel
noncomputable def orders2995_4027 : Rules.Star.Rows := [[6, 22, 15, 13, 18, 24], [13, 14, 22, 16, 23, 17], [8, 9, 23, 15, 22], [11, 12, 13, 15, 23], [0, 21, 20, 19, 24, 14, 13], [3, 4, 24, 18, 20], [2, 3, 19, 18, 21], [0, 1, 2, 20, 18], [6, 7, 8, 16, 15, 14], [9, 10, 11, 17, 15, 16], [4, 5, 6, 14, 18, 19]]
theorem checkedRing2995_4027 : ReverseStar.ringCheck adjRow2995 orders2995_4027 = true := by decide +kernel
noncomputable def orders3000_4028 : Rules.Star.Rows := [[2, 3, 4, 18, 15], [2, 14, 18, 22, 23, 19, 16], [2, 15, 19, 10, 20, 17], [1, 2, 16, 20, 24, 21], [4, 5, 22, 15, 14], [8, 9, 10, 16, 15, 23], [10, 11, 12, 24, 17, 16], [0, 1, 17, 24, 13], [5, 6, 7, 23, 15, 18], [7, 8, 19, 15, 22], [12, 13, 21, 17, 20]]
theorem checkedRing3000_4028 : ReverseStar.ringCheck adjRow3000 orders3000_4028 = true := by decide +kernel
noncomputable def orders2996_4029 : Rules.Star.Rows := [[4, 16, 15, 11, 20, 21], [11, 14, 16, 17, 18, 19], [4, 5, 6, 17, 15, 14], [6, 7, 18, 15, 16], [7, 8, 9, 19, 15, 17], [9, 10, 11, 15, 18], [11, 12, 24, 23, 22, 21, 14], [3, 4, 14, 20, 22], [1, 2, 3, 21, 20, 23], [0, 1, 22, 20, 24], [0, 23, 20, 12, 13]]
theorem checkedRing2996_4029 : ReverseStar.ringCheck adjRow2996 orders2996_4029 = true := by decide +kernel
end DFlat.Cartwheel.Cover
