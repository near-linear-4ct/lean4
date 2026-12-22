import ReverseStar
import AdjProbeRows48
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders3072_4090 : Rules.Star.Rows := [[3, 4, 5, 14, 15, 16, 17], [5, 6, 7, 18, 15, 13], [13, 14, 18, 21, 19, 16], [13, 15, 19, 22, 20, 17], [1, 2, 3, 13, 16, 20], [7, 8, 9, 21, 15, 14], [10, 22, 16, 15, 21], [0, 1, 17, 16, 22, 12], [9, 10, 19, 15, 18], [10, 11, 12, 20, 16, 19]]
theorem checkedRing3072_4090 : ReverseStar.ringCheck adjRow3072 orders3072_4090 = true := by decide +kernel
noncomputable def orders3073_4091 : Rules.Star.Rows := [[5, 6, 7, 19, 18, 16, 15], [4, 5, 14, 16, 17, 23], [0, 17, 15, 14, 18, 22], [0, 1, 2, 23, 15, 16], [14, 19, 20, 21, 22, 16], [7, 8, 20, 18, 14], [8, 9, 10, 21, 18, 19], [10, 11, 12, 22, 18, 20], [0, 16, 18, 21, 12, 13], [2, 3, 4, 15, 17]]
theorem checkedRing3073_4091 : ReverseStar.ringCheck adjRow3073 orders3073_4091 = true := by decide +kernel
noncomputable def orders3074_4092 : Rules.Star.Rows := [[0, 1, 2, 15, 21, 23], [2, 3, 16, 20, 21, 14], [3, 4, 17, 20, 15], [4, 5, 6, 18, 20, 16], [6, 7, 8, 19, 20, 17], [8, 9, 10, 21, 20, 18], [15, 16, 17, 18, 19, 21], [10, 22, 23, 14, 15, 20, 19], [10, 11, 12, 23, 21], [0, 14, 21, 22, 12, 13]]
theorem checkedRing3074_4092 : ReverseStar.ringCheck adjRow3074 orders3074_4092 = true := by decide +kernel
noncomputable def orders3075_4093 : Rules.Star.Rows := [[3, 4, 15, 16, 17, 18, 19], [4, 5, 6, 20, 16, 14], [8, 9, 17, 14, 15, 20], [9, 10, 21, 18, 14, 16], [14, 17, 21, 23, 22, 19], [1, 2, 3, 14, 18, 22], [6, 7, 8, 16, 15], [10, 11, 23, 18, 17], [0, 1, 19, 18, 23, 13], [11, 12, 13, 22, 18, 21]]
theorem checkedRing3075_4093 : ReverseStar.ringCheck adjRow3075 orders3075_4093 = true := by decide +kernel
noncomputable def orders3076_4094 : Rules.Star.Rows := [[1, 2, 3, 20, 19, 18, 15], [0, 1, 14, 18, 17, 16], [0, 15, 17, 12, 13], [10, 11, 12, 16, 15, 18], [10, 17, 15, 14, 19, 21], [14, 20, 23, 22, 21, 18], [3, 4, 5, 23, 19, 14], [8, 9, 10, 18, 19, 22], [6, 7, 8, 21, 19, 23], [5, 6, 22, 19, 20]]
theorem checkedRing3076_4094 : ReverseStar.ringCheck adjRow3076 orders3076_4094 = true := by decide +kernel
noncomputable def orders3077_4095 : Rules.Star.Rows := [[0, 16, 17, 22, 23, 19, 18], [0, 1, 2, 17, 15], [2, 3, 4, 22, 15, 16], [0, 15, 19, 20, 24, 21], [8, 9, 20, 18, 15, 23], [9, 10, 11, 24, 18, 19], [0, 18, 24, 13, 14], [4, 5, 6, 23, 15, 17], [6, 7, 8, 19, 15, 22], [11, 12, 13, 21, 18, 20]]
theorem checkedRing3077_4095 : ReverseStar.ringCheck adjRow3077 orders3077_4095 = true := by decide +kernel
noncomputable def orders3078_4096 : Rules.Star.Rows := [[0, 16, 17, 18, 19, 20, 21], [0, 1, 23, 24, 17, 15], [4, 5, 18, 15, 16, 24], [5, 6, 7, 19, 15, 17], [7, 8, 9, 20, 15, 18], [9, 22, 25, 21, 15, 19], [0, 15, 20, 25, 13, 14], [9, 10, 11, 25, 20], [1, 2, 3, 24, 16], [3, 4, 17, 16, 23], [11, 12, 13, 21, 20, 22]]
theorem checkedRing3078_4096 : ReverseStar.ringCheck adjRow3078 orders3078_4096 = true := by decide +kernel
noncomputable def orders3079_4097 : Rules.Star.Rows := [[0, 16, 17, 18, 19, 20, 21], [0, 1, 23, 24, 17, 15], [5, 6, 18, 15, 16, 24], [6, 7, 19, 15, 17], [7, 8, 9, 20, 15, 18], [9, 22, 25, 21, 15, 19], [0, 15, 20, 25, 13, 14], [9, 10, 11, 25, 20], [1, 2, 3, 24, 16], [3, 4, 5, 17, 16, 23], [11, 12, 13, 21, 20, 22]]
theorem checkedRing3079_4097 : ReverseStar.ringCheck adjRow3079 orders3079_4097 = true := by decide +kernel
noncomputable def orders3080_4098 : Rules.Star.Rows := [[0, 16, 17, 18, 19, 20, 21], [0, 1, 23, 24, 17, 15], [5, 6, 18, 15, 16, 24], [6, 7, 8, 19, 15, 17], [8, 9, 10, 20, 15, 18], [10, 22, 25, 21, 15, 19], [0, 15, 20, 25, 13, 14], [10, 11, 12, 25, 20], [1, 2, 3, 24, 16], [3, 4, 5, 17, 16, 23], [12, 13, 21, 20, 22]]
theorem checkedRing3080_4098 : ReverseStar.ringCheck adjRow3080 orders3080_4098 = true := by decide +kernel
noncomputable def orders3081_4099 : Rules.Star.Rows := [[0, 1, 16, 24, 25, 14], [1, 2, 17, 23, 24, 15], [2, 3, 4, 18, 23, 16], [4, 5, 19, 23, 17], [5, 20, 21, 22, 23, 18], [5, 6, 7, 21, 19], [7, 8, 9, 22, 19, 20], [9, 10, 11, 23, 19, 21], [11, 24, 16, 17, 18, 19, 22], [11, 12, 25, 15, 16, 23], [12, 13, 14, 15, 24]]
theorem checkedRing3081_4099 : ReverseStar.ringCheck adjRow3081 orders3081_4099 = true := by decide +kernel
noncomputable def orders3082_4100 : Rules.Star.Rows := [[3, 17, 18, 19, 11, 20, 21], [3, 4, 5, 22, 18, 16], [7, 23, 19, 16, 17, 22], [9, 10, 11, 16, 18, 23], [11, 24, 26, 25, 21, 16], [1, 2, 3, 16, 20, 25], [5, 6, 7, 18, 17], [7, 8, 9, 19, 18], [11, 12, 13, 26, 20], [0, 1, 21, 20, 26, 15], [13, 14, 15, 25, 20, 24]]
theorem checkedRing3082_4100 : ReverseStar.ringCheck adjRow3082 orders3082_4100 = true := by decide +kernel
noncomputable def orders3083_4101 : Rules.Star.Rows := [[2, 3, 4, 20, 17], [2, 16, 20, 24, 25, 21, 18], [2, 17, 21, 11, 22, 19], [1, 2, 18, 22, 26, 23], [4, 5, 6, 24, 17, 16], [9, 10, 11, 18, 17, 25], [11, 12, 13, 26, 19, 18], [0, 1, 19, 26, 15], [6, 7, 8, 25, 17, 20], [8, 9, 21, 17, 24], [13, 14, 15, 23, 19, 22]]
theorem checkedRing3083_4101 : ReverseStar.ringCheck adjRow3083 orders3083_4101 = true := by decide +kernel
noncomputable def orders3084_4102 : Rules.Star.Rows := [[5, 19, 18, 17, 13, 21, 20], [13, 16, 18, 15, 14], [15, 17, 16, 19, 22, 25], [3, 22, 18, 16, 5, 4], [5, 16, 21, 23, 7, 6], [13, 24, 26, 23, 20, 16], [1, 25, 18, 19, 3, 2], [7, 20, 21, 26, 9, 8], [11, 26, 21, 13, 12], [0, 15, 18, 22, 1], [9, 23, 21, 24, 11, 10]]
theorem checkedRing3084_4102 : ReverseStar.ringCheck adjRow3084 orders3084_4102 = true := by decide +kernel
noncomputable def orders3085_4103 : Rules.Star.Rows := [[1, 18, 16, 17, 8, 22, 23], [15, 18, 19, 20, 21, 17], [8, 15, 16, 21, 10, 9], [0, 19, 16, 15, 1], [0, 14, 20, 16, 18], [12, 21, 16, 19, 14, 13], [10, 17, 16, 20, 12, 11], [6, 24, 23, 15, 8, 7], [1, 15, 22, 24, 25, 26], [4, 25, 23, 22, 6, 5], [3, 26, 23, 24, 4], [1, 23, 25, 3, 2]]
theorem checkedRing3085_4103 : ReverseStar.ringCheck adjRow3085 orders3085_4103 = true := by decide +kernel
noncomputable def orders3086_4104 : Rules.Star.Rows := [[0, 1, 16, 24, 25, 14], [1, 2, 17, 23, 24, 15], [2, 3, 18, 23, 16], [3, 4, 5, 19, 23, 17], [5, 20, 21, 22, 23, 18], [5, 6, 7, 21, 19], [7, 8, 22, 19, 20], [8, 9, 10, 23, 19, 21], [10, 24, 16, 17, 18, 19, 22], [10, 26, 25, 15, 16, 23], [12, 13, 14, 15, 24, 26], [10, 11, 12, 25, 24]]
theorem checkedRing3086_4104 : ReverseStar.ringCheck adjRow3086 orders3086_4104 = true := by decide +kernel
noncomputable def orders3087_4105 : Rules.Star.Rows := [[3, 18, 17, 16, 10, 20, 19], [10, 15, 17, 21, 12, 11], [15, 18, 22, 25, 21, 16], [1, 22, 17, 15, 3, 2], [3, 15, 20, 24, 26, 23], [8, 24, 19, 15, 10, 9], [12, 16, 17, 25, 13], [0, 14, 25, 17, 18, 1], [3, 19, 26, 5, 4], [7, 26, 19, 20, 8], [13, 21, 17, 22, 14], [5, 23, 19, 24, 7, 6]]
theorem checkedRing3087_4105 : ReverseStar.ringCheck adjRow3087 orders3087_4105 = true := by decide +kernel
noncomputable def orders3088_4106 : Rules.Star.Rows := [[0, 16, 17, 19, 8, 21, 18], [0, 23, 20, 17, 15], [15, 16, 20, 25, 24, 19], [0, 15, 21, 22, 13, 14], [6, 7, 8, 15, 17, 24], [2, 25, 17, 16, 23], [8, 27, 26, 22, 18, 15], [12, 13, 18, 21, 26], [0, 1, 2, 20, 16], [4, 5, 6, 19, 17, 25], [2, 3, 4, 24, 17, 20], [10, 11, 12, 22, 21, 27], [8, 9, 10, 26, 21]]
theorem checkedRing3088_4106 : ReverseStar.ringCheck adjRow3088 orders3088_4106 = true := by decide +kernel
noncomputable def orders3089_4107 : Rules.Star.Rows := [[3, 4, 5, 15, 16, 17, 18], [5, 6, 7, 19, 16, 14], [14, 15, 19, 22, 20, 17], [14, 16, 20, 23, 21, 18], [1, 2, 3, 14, 17, 21], [7, 8, 9, 22, 16, 15], [11, 23, 17, 16, 22], [0, 1, 18, 17, 23, 13], [9, 10, 11, 20, 16, 19], [11, 12, 13, 21, 17, 20]]
theorem checkedRing3089_4107 : ReverseStar.ringCheck adjRow3089 orders3089_4107 = true := by decide +kernel
noncomputable def orders3091_4108 : Rules.Star.Rows := [[0, 17, 18, 19, 20, 21, 22], [0, 1, 24, 25, 18, 16], [5, 6, 19, 16, 17, 25], [6, 7, 8, 20, 16, 18], [8, 9, 10, 21, 16, 19], [10, 23, 26, 22, 16, 20], [0, 16, 21, 26, 14, 15], [10, 11, 12, 26, 21], [1, 2, 3, 25, 17], [3, 4, 5, 18, 17, 24], [12, 13, 14, 22, 21, 23]]
theorem checkedRing3091_4108 : ReverseStar.ringCheck adjRow3091 orders3091_4108 = true := by decide +kernel
noncomputable def orders3093_4109 : Rules.Star.Rows := [[5, 17, 16, 14, 15, 12, 18], [7, 18, 11, 15, 13, 9, 8], [0, 10, 9, 12, 15], [0, 15, 11, 16, 1], [0, 13, 12, 11, 14], [1, 14, 11, 17, 3, 2], [3, 16, 11, 5, 4], [5, 11, 12, 7, 6]]
theorem checkedRing3093_4109 : ReverseStar.ringCheck adjRow3093 orders3093_4109 = true := by decide +kernel
noncomputable def orders3095_4110 : Rules.Star.Rows := [[3, 4, 14, 13, 12, 16, 15], [8, 19, 16, 11, 13], [7, 8, 12, 11, 14, 17], [4, 18, 17, 13, 11], [1, 2, 3, 11, 16], [0, 1, 15, 11, 12, 19, 10], [6, 7, 13, 14, 18], [4, 5, 6, 17, 14], [8, 9, 10, 16, 12]]
theorem checkedRing3095_4110 : ReverseStar.ringCheck adjRow3095 orders3095_4110 = true := by decide +kernel
noncomputable def orders3096_4111 : Rules.Star.Rows := [[2, 16, 15, 9, 14, 13, 17], [7, 19, 17, 12, 14], [7, 13, 12, 9, 8], [9, 12, 16, 18, 11, 10], [1, 18, 15, 12, 2], [2, 12, 13, 19, 20, 4, 3], [0, 11, 15, 16, 1], [6, 20, 17, 13, 7], [4, 17, 19, 6, 5]]
theorem checkedRing3096_4111 : ReverseStar.ringCheck adjRow3096 orders3096_4111 = true := by decide +kernel
noncomputable def orders3097_4112 : Rules.Star.Rows := [[5, 14, 17, 20, 11, 19, 15], [0, 1, 16, 15, 19], [5, 6, 7, 17, 12], [3, 4, 5, 12, 19, 13, 16], [1, 2, 3, 15, 13], [7, 8, 18, 20, 12, 14], [8, 9, 10, 20, 17], [0, 13, 15, 12, 11], [10, 11, 12, 17, 18]]
theorem checkedRing3097_4112 : ReverseStar.ringCheck adjRow3097 orders3097_4112 = true := by decide +kernel
noncomputable def orders3098_4113 : Rules.Star.Rows := [[2, 13, 19, 8, 16, 15, 18], [0, 17, 20, 19, 12, 2, 1], [4, 15, 16, 6, 5], [4, 18, 12, 16, 14], [6, 14, 15, 12, 8, 7], [0, 11, 10, 20, 13], [2, 12, 15, 4, 3], [8, 12, 13, 20, 9], [9, 19, 13, 17, 10]]
theorem checkedRing3098_4113 : ReverseStar.ringCheck adjRow3098 orders3098_4113 = true := by decide +kernel
noncomputable def orders3099_4114 : Rules.Star.Rows := [[0, 13, 14, 4, 16, 15, 17], [0, 1, 20, 14, 12], [3, 4, 12, 13, 20], [6, 7, 19, 18, 17, 12, 16], [4, 5, 6, 15, 12], [0, 12, 15, 18, 10, 11], [9, 10, 17, 15, 19], [7, 8, 9, 18, 15], [1, 2, 3, 14, 13]]
theorem checkedRing3099_4114 : ReverseStar.ringCheck adjRow3099 orders3099_4114 = true := by decide +kernel
noncomputable def orders3100_4115 : Rules.Star.Rows := [[8, 9, 10, 13, 15], [5, 18, 15, 12, 10, 14, 16], [10, 11, 17, 20, 19, 16, 13], [7, 8, 12, 13, 18], [3, 4, 5, 13, 14, 19], [0, 1, 20, 14, 11], [5, 6, 7, 15, 13], [2, 3, 16, 14, 20], [1, 2, 19, 14, 17]]
theorem checkedRing3100_4115 : ReverseStar.ringCheck adjRow3100 orders3100_4115 = true := by decide +kernel
noncomputable def orders3101_4116 : Rules.Star.Rows := [[3, 16, 15, 10, 14, 13, 17], [8, 19, 17, 12, 14], [8, 13, 12, 10, 9], [10, 12, 16, 18, 11], [1, 18, 15, 12, 3, 2], [3, 12, 13, 19, 20, 5, 4], [0, 11, 15, 16, 1], [7, 20, 17, 13, 8], [5, 17, 19, 7, 6]]
theorem checkedRing3101_4116 : ReverseStar.ringCheck adjRow3101 orders3101_4116 = true := by decide +kernel
noncomputable def orders3102_4117 : Rules.Star.Rows := [[8, 9, 10, 14, 17], [10, 11, 15, 18, 19, 16, 14], [5, 20, 17, 12, 10, 13, 16], [0, 1, 18, 13, 11], [4, 5, 14, 13, 19], [7, 8, 12, 14, 20], [1, 2, 3, 19, 13, 15], [3, 4, 16, 13, 18], [5, 6, 7, 17, 14]]
theorem checkedRing3102_4117 : ReverseStar.ringCheck adjRow3102 orders3102_4117 = true := by decide +kernel
noncomputable def orders3103_4118 : Rules.Star.Rows := [[2, 14, 17, 8, 19, 18], [6, 20, 18, 19, 7], [0, 16, 15, 17, 12, 2, 1], [9, 17, 14, 16, 10], [0, 11, 10, 15, 14], [8, 12, 14, 15, 9], [2, 12, 19, 13, 20, 4, 3], [7, 13, 18, 12, 8], [4, 18, 13, 6, 5]]
theorem checkedRing3103_4118 : ReverseStar.ringCheck adjRow3103 orders3103_4118 = true := by decide +kernel
noncomputable def orders3104_4119 : Rules.Star.Rows := [[2, 16, 15, 6, 14, 13, 17], [8, 19, 17, 12, 14], [6, 7, 8, 13, 12], [5, 6, 12, 16, 18], [2, 3, 18, 15, 12], [1, 2, 12, 13, 19, 21, 20], [3, 4, 5, 15, 16], [8, 9, 10, 21, 17, 13], [0, 1, 17, 21, 11], [10, 11, 20, 17, 19]]
theorem checkedRing3104_4119 : ReverseStar.ringCheck adjRow3104 orders3104_4119 = true := by decide +kernel
noncomputable def orders3105_4120 : Rules.Star.Rows := [[4, 15, 14, 13, 11, 18, 17], [0, 11, 12, 14, 16], [2, 16, 13, 12, 15], [2, 14, 12, 4, 3], [0, 13, 14, 2, 1], [4, 12, 18, 20, 21], [9, 19, 20, 17, 12, 11, 10], [7, 20, 18, 9, 8], [6, 21, 17, 18, 19, 7], [4, 17, 20, 6, 5]]
theorem checkedRing3105_4120 : ReverseStar.ringCheck adjRow3105 orders3105_4120 = true := by decide +kernel
noncomputable def orders3106_4121 : Rules.Star.Rows := [[0, 14, 17, 5, 16, 13, 18], [9, 10, 18, 12, 16, 21, 20], [0, 1, 2, 15, 17, 12], [2, 3, 19, 17, 14], [5, 6, 21, 13, 12], [5, 12, 14, 15, 19], [0, 12, 13, 10, 11], [3, 4, 5, 17, 15], [7, 8, 9, 13, 21], [6, 7, 20, 13, 16]]
theorem checkedRing3106_4121 : ReverseStar.ringCheck adjRow3106 orders3106_4121 = true := by decide +kernel
noncomputable def orders3107_4122 : Rules.Star.Rows := [[0, 14, 17, 5, 16, 13, 18], [7, 8, 20, 21, 18, 12, 16], [0, 1, 2, 15, 17, 12], [2, 3, 19, 17, 14], [5, 6, 7, 13, 12], [5, 12, 14, 15, 19], [0, 12, 13, 21, 11], [3, 4, 5, 17, 15], [8, 9, 10, 21, 13], [10, 11, 18, 13, 20]]
theorem checkedRing3107_4122 : ReverseStar.ringCheck adjRow3107 orders3107_4122 = true := by decide +kernel
noncomputable def orders3108_4123 : Rules.Star.Rows := [[2, 14, 13, 6, 17, 16, 15], [5, 6, 12, 14, 18], [2, 3, 18, 13, 12], [1, 2, 12, 16, 19], [11, 19, 15, 12, 17, 20], [6, 7, 8, 21, 20, 16, 12], [3, 4, 5, 13, 14], [0, 1, 15, 16, 11], [10, 11, 16, 17, 21], [8, 9, 10, 20, 17]]
theorem checkedRing3108_4123 : ReverseStar.ringCheck adjRow3108 orders3108_4123 = true := by decide +kernel
noncomputable def orders3109_4124 : Rules.Star.Rows := [[3, 15, 14, 13, 10, 18, 17], [0, 11, 10, 12, 14], [0, 13, 12, 15, 16], [2, 16, 14, 12, 3], [0, 14, 15, 2, 1], [3, 12, 18, 20, 21], [8, 19, 20, 17, 12, 10, 9], [6, 20, 18, 8, 7], [5, 21, 17, 18, 19, 6], [3, 17, 20, 5, 4]]
theorem checkedRing3109_4124 : ReverseStar.ringCheck adjRow3109 orders3109_4124 = true := by decide +kernel
noncomputable def orders3110_4125 : Rules.Star.Rows := [[2, 3, 4, 17, 13, 12, 15], [0, 15, 11, 13, 18], [11, 17, 14, 18, 12], [8, 9, 18, 13, 17, 16], [0, 1, 2, 11, 12], [6, 7, 8, 14, 17], [4, 5, 6, 16, 14, 13, 11], [0, 12, 13, 14, 9, 10]]
theorem checkedRing3110_4125 : ReverseStar.ringCheck adjRow3110 orders3110_4125 = true := by decide +kernel
noncomputable def orders3112_4126 : Rules.Star.Rows := [[0, 1, 14, 13, 16, 15, 11], [3, 4, 16, 12, 14], [1, 2, 3, 13, 12], [10, 11, 12, 16, 17, 18], [4, 5, 6, 17, 15, 12, 13], [6, 7, 19, 18, 15, 16], [9, 10, 15, 17, 19], [7, 8, 9, 18, 17]]
theorem checkedRing3112_4126 : ReverseStar.ringCheck adjRow3112 orders3112_4126 = true := by decide +kernel
noncomputable def orders3113_4127 : Rules.Star.Rows := [[5, 6, 16, 14, 13, 15, 19], [0, 18, 15, 12, 14, 17, 11], [8, 9, 17, 13, 12, 16], [2, 3, 19, 12, 13, 18], [6, 7, 8, 14, 12], [9, 10, 11, 13, 14], [0, 1, 2, 15, 13], [3, 4, 5, 12, 15]]
theorem checkedRing3113_4127 : ReverseStar.ringCheck adjRow3113 orders3113_4127 = true := by decide +kernel
noncomputable def orders3114_4128 : Rules.Star.Rows := [[1, 2, 3, 17, 14, 13, 15], [7, 8, 19, 16, 15, 12, 14], [6, 7, 13, 12, 17, 18], [0, 1, 12, 13, 16], [0, 15, 13, 19, 20], [3, 4, 18, 14, 12], [4, 5, 6, 14, 17], [8, 9, 10, 20, 16, 13], [0, 16, 19, 10, 11]]
theorem checkedRing3114_4128 : ReverseStar.ringCheck adjRow3114 orders3114_4128 = true := by decide +kernel
noncomputable def orders3115_4129 : Rules.Star.Rows := [[0, 11, 14, 13, 16, 17, 19], [6, 18, 16, 12, 14, 15, 7], [9, 15, 13, 12, 11, 10], [7, 13, 14, 9, 8], [4, 17, 12, 13, 18], [4, 20, 19, 12, 16], [4, 16, 13, 6, 5], [0, 12, 17, 20, 2, 1], [2, 19, 17, 4, 3]]
theorem checkedRing3115_4129 : ReverseStar.ringCheck adjRow3115 orders3115_4129 = true := by decide +kernel
noncomputable def orders3116_4130 : Rules.Star.Rows := [[9, 10, 16, 15, 14, 13, 19], [5, 18, 19, 12, 14, 17, 20], [2, 17, 13, 12, 15], [0, 1, 2, 14, 12, 16], [0, 15, 12, 10, 11], [2, 3, 20, 13, 14], [5, 6, 7, 19, 13], [7, 8, 9, 12, 13, 18], [3, 4, 5, 13, 17]]
theorem checkedRing3116_4130 : ReverseStar.ringCheck adjRow3116 orders3116_4130 = true := by decide +kernel
noncomputable def orders3117_4131 : Rules.Star.Rows := [[2, 3, 4, 17, 13, 15, 14], [9, 10, 16, 15, 12, 17, 18], [0, 1, 2, 12, 15], [0, 14, 12, 13, 16], [0, 15, 13, 10, 11], [4, 19, 20, 18, 13, 12], [7, 8, 9, 13, 17, 20], [4, 5, 6, 20, 17], [6, 7, 18, 17, 19]]
theorem checkedRing3117_4131 : ReverseStar.ringCheck adjRow3117 orders3117_4131 = true := by decide +kernel
noncomputable def orders3119_4132 : Rules.Star.Rows := [[5, 6, 15, 14, 13, 17, 16], [11, 19, 17, 12, 14], [10, 11, 13, 12, 15, 18], [6, 7, 20, 18, 14, 12], [3, 4, 5, 12, 17], [1, 2, 3, 16, 12, 13, 19], [9, 10, 14, 15, 20], [0, 1, 17, 13, 11], [7, 8, 9, 18, 15]]
theorem checkedRing3119_4132 : ReverseStar.ringCheck adjRow3119 orders3119_4132 = true := by decide +kernel
noncomputable def orders3120_4133 : Rules.Star.Rows := [[2, 3, 4, 16, 18, 17, 14], [9, 10, 18, 16, 19], [0, 1, 2, 12, 17], [5, 6, 20, 19, 16], [4, 5, 15, 19, 13, 18, 12], [0, 14, 12, 18, 11], [10, 11, 17, 12, 16, 13], [8, 9, 13, 16, 15, 20], [6, 7, 8, 19, 15]]
theorem checkedRing3120_4133 : ReverseStar.ringCheck adjRow3120 orders3120_4133 = true := by decide +kernel
noncomputable def orders3121_4134 : Rules.Star.Rows := [[6, 7, 17, 16, 15, 14, 13], [4, 5, 6, 12, 14], [2, 3, 4, 13, 12, 15], [1, 2, 14, 12, 16, 18], [10, 11, 18, 15, 12, 17, 19], [7, 20, 19, 16, 12], [0, 1, 15, 16, 11], [9, 10, 16, 17, 20], [7, 8, 9, 19, 17]]
theorem checkedRing3121_4134 : ReverseStar.ringCheck adjRow3121 orders3121_4134 = true := by decide +kernel
noncomputable def orders3122_4135 : Rules.Star.Rows := [[7, 8, 17, 16, 15, 14, 13], [5, 6, 7, 12, 14], [3, 4, 5, 13, 12, 15], [2, 3, 14, 12, 16], [1, 2, 15, 12, 17, 18, 19], [8, 9, 20, 18, 16, 12], [11, 19, 16, 17, 20], [0, 1, 16, 18, 11], [9, 10, 11, 18, 17]]
theorem checkedRing3122_4135 : ReverseStar.ringCheck adjRow3122 orders3122_4135 = true := by decide +kernel
noncomputable def orders3123_4136 : Rules.Star.Rows := [[0, 1, 15, 19, 18, 17, 13], [0, 12, 17, 14, 11], [9, 10, 11, 13, 17, 16], [1, 2, 20, 19, 12], [7, 8, 9, 14, 17], [6, 7, 16, 14, 13, 12, 18], [5, 6, 17, 12, 19], [4, 5, 18, 12, 15, 20], [2, 3, 4, 19, 15]]
theorem checkedRing3123_4136 : ReverseStar.ringCheck adjRow3123 orders3123_4136 = true := by decide +kernel
noncomputable def orders3124_4137 : Rules.Star.Rows := [[7, 8, 17, 16, 15, 14, 13], [5, 6, 7, 12, 14], [5, 13, 12, 15, 18], [1, 2, 3, 18, 14, 12, 16], [1, 15, 12, 17, 19], [8, 9, 20, 19, 16, 12], [3, 4, 5, 14, 15], [0, 1, 16, 17, 20, 11], [9, 10, 11, 19, 17]]
theorem checkedRing3124_4137 : ReverseStar.ringCheck adjRow3124 orders3124_4137 = true := by decide +kernel
noncomputable def orders3126_4138 : Rules.Star.Rows := [[0, 11, 10, 13, 15, 17, 18], [8, 14, 16, 15, 12, 10, 9], [7, 19, 20, 16, 13, 8], [3, 17, 12, 13, 16], [3, 15, 13, 14, 20], [2, 18, 12, 15, 3], [0, 12, 17, 2, 1], [5, 20, 14, 7, 6], [3, 16, 14, 19, 5, 4]]
theorem checkedRing3126_4138 : ReverseStar.ringCheck adjRow3126 orders3126_4138 = true := by decide +kernel
noncomputable def orders3127_4139 : Rules.Star.Rows := [[9, 10, 20, 13, 15, 16, 17], [0, 14, 19, 18, 15, 12, 20], [0, 1, 2, 19, 13], [5, 16, 12, 13, 18], [5, 6, 7, 17, 12, 15], [7, 8, 9, 12, 16], [4, 5, 15, 13, 19], [2, 3, 4, 18, 13, 14], [0, 13, 12, 10, 11]]
theorem checkedRing3127_4139 : ReverseStar.ringCheck adjRow3127 orders3127_4139 = true := by decide +kernel
noncomputable def orders3128_4140 : Rules.Star.Rows := [[0, 11, 10, 14, 13, 15, 16], [7, 18, 17, 15, 12, 14, 8], [8, 13, 12, 10, 9], [4, 19, 16, 12, 13, 17], [0, 12, 15, 19, 20], [4, 15, 13, 18, 5], [5, 17, 13, 7, 6], [2, 20, 16, 15, 4, 3], [0, 16, 19, 2, 1]]
theorem checkedRing3128_4140 : ReverseStar.ringCheck adjRow3128 orders3128_4140 = true := by decide +kernel
noncomputable def orders3129_4141 : Rules.Star.Rows := [[2, 3, 14, 13, 16, 17, 18], [8, 9, 16, 12, 14, 15, 19], [3, 4, 15, 13, 12], [4, 20, 19, 13, 14], [9, 10, 17, 12, 13], [0, 18, 12, 16, 10, 11], [0, 1, 2, 12, 17], [6, 7, 8, 13, 15, 20], [4, 5, 6, 19, 15]]
theorem checkedRing3129_4141 : ReverseStar.ringCheck adjRow3129 orders3129_4141 = true := by decide +kernel
noncomputable def orders3130_4142 : Rules.Star.Rows := [[2, 3, 4, 13, 16, 15, 14], [4, 5, 6, 16, 12], [1, 2, 12, 15, 17, 19], [10, 17, 14, 12, 16, 18], [6, 7, 20, 18, 15, 12, 13], [10, 11, 19, 14, 15], [9, 10, 15, 16, 20], [0, 1, 14, 17, 11], [7, 8, 9, 18, 16]]
theorem checkedRing3130_4142 : ReverseStar.ringCheck adjRow3130 orders3130_4142 = true := by decide +kernel
noncomputable def orders3131_4143 : Rules.Star.Rows := [[3, 13, 14, 15, 16, 17, 18], [3, 4, 19, 14, 12], [6, 15, 12, 13, 19], [6, 7, 8, 16, 12, 14], [8, 9, 20, 17, 12, 15], [0, 1, 18, 12, 16, 20, 11], [1, 2, 3, 12, 17], [4, 5, 6, 14, 13], [9, 10, 11, 17, 16]]
theorem checkedRing3131_4143 : ReverseStar.ringCheck adjRow3131 orders3131_4143 = true := by decide +kernel
noncomputable def orders3132_4144 : Rules.Star.Rows := [[0, 1, 13, 16, 17, 15, 18], [1, 2, 3, 20, 14, 16, 12], [7, 16, 13, 20, 19], [9, 10, 18, 12, 17], [7, 17, 12, 13, 14], [7, 8, 9, 15, 12, 16], [0, 12, 15, 10, 11], [5, 6, 7, 14, 20], [3, 4, 5, 19, 14, 13]]
theorem checkedRing3132_4144 : ReverseStar.ringCheck adjRow3132 orders3132_4144 = true := by decide +kernel
noncomputable def orders3133_4145 : Rules.Star.Rows := [[2, 14, 13, 17, 18, 19, 20], [6, 7, 8, 17, 12, 14, 15], [2, 3, 16, 15, 13, 12], [5, 6, 13, 14, 16], [3, 4, 5, 15, 14], [8, 9, 10, 18, 12, 13], [10, 11, 19, 12, 17], [0, 20, 12, 18, 11], [0, 1, 2, 12, 19]]
theorem checkedRing3133_4145 : ReverseStar.ringCheck adjRow3133 orders3133_4145 = true := by decide +kernel
noncomputable def orders3134_4146 : Rules.Star.Rows := [[1, 2, 16, 13, 14, 18, 17], [4, 5, 6, 15, 14, 12, 16], [8, 18, 12, 13, 15], [6, 7, 8, 14, 13], [2, 3, 4, 13, 12], [0, 1, 12, 18, 19], [8, 20, 19, 17, 12, 14], [0, 17, 18, 20, 10, 11], [8, 9, 10, 19, 18]]
theorem checkedRing3134_4146 : ReverseStar.ringCheck adjRow3134 orders3134_4146 = true := by decide +kernel
noncomputable def orders3135_4147 : Rules.Star.Rows := [[2, 14, 17, 18, 16, 13, 19], [6, 20, 19, 12, 16, 15, 7], [0, 17, 12, 2, 1], [7, 13, 16, 9, 8], [9, 15, 13, 12, 18], [0, 11, 18, 12, 14], [9, 16, 12, 17, 11, 10], [2, 12, 13, 20, 4, 3], [4, 19, 13, 6, 5]]
theorem checkedRing3135_4147 : ReverseStar.ringCheck adjRow3135 orders3135_4147 = true := by decide +kernel
end DFlat.Cartwheel.Cover
