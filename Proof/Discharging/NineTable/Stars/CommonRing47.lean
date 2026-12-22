import ReverseStar
import AdjProbeRows47
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders3008_4030 : Rules.Star.Rows := [[0, 15, 17, 20, 8, 16, 19], [0, 1, 21, 17, 14], [8, 9, 25, 19, 14], [3, 24, 20, 14, 15, 21], [11, 12, 13, 19, 25], [0, 14, 16, 25, 18, 13], [8, 14, 17, 24, 23, 22], [1, 2, 3, 17, 15], [6, 7, 8, 20, 23], [5, 6, 22, 20, 24], [3, 4, 5, 23, 20, 17], [9, 10, 11, 18, 19, 16]]
theorem checkedRing3008_4030 : ReverseStar.ringCheck adjRow3008 orders3008_4030 = true := by decide +kernel
noncomputable def orders3009_4031 : Rules.Star.Rows := [[14, 16, 15, 17, 18, 19, 20], [4, 16, 13, 20, 5], [0, 17, 13, 16, 2, 1], [2, 15, 13, 14, 4, 3], [0, 12, 11, 18, 13, 15], [9, 19, 13, 17, 11, 10], [7, 20, 13, 18, 9, 8], [5, 14, 13, 19, 7, 6]]
theorem checkedRing3009_4031 : ReverseStar.ringCheck adjRow3009 orders3009_4031 = true := by decide +kernel
noncomputable def orders3010_4032 : Rules.Star.Rows := [[0, 1, 2, 15, 14, 13, 16], [12, 14, 17, 19, 20, 16], [12, 15, 18, 17, 13], [2, 3, 4, 18, 14, 12], [0, 12, 13, 20, 10, 11], [6, 19, 13, 14, 18], [4, 5, 6, 17, 14, 15], [6, 7, 8, 20, 13, 17], [8, 9, 10, 16, 13, 19]]
theorem checkedRing3010_4032 : ReverseStar.ringCheck adjRow3010 orders3010_4032 = true := by decide +kernel
noncomputable def orders3011_4033 : Rules.Star.Rows := [[14, 15, 16, 17, 18, 19], [0, 1, 15, 13, 19], [1, 2, 3, 16, 13, 14], [3, 4, 5, 17, 13, 15], [5, 21, 20, 18, 13, 16], [9, 10, 11, 19, 13, 17, 20], [0, 14, 13, 18, 11, 12], [7, 8, 9, 18, 17, 21], [5, 6, 7, 20, 17]]
theorem checkedRing3011_4033 : ReverseStar.ringCheck adjRow3011 orders3011_4033 = true := by decide +kernel
noncomputable def orders3012_4034 : Rules.Star.Rows := [[0, 1, 14, 20, 21, 12], [1, 2, 15, 19, 20, 13], [2, 3, 4, 16, 19, 14], [4, 5, 17, 19, 15], [5, 6, 7, 18, 19, 16], [7, 8, 9, 20, 19, 17], [14, 15, 16, 17, 18, 20], [9, 10, 21, 13, 14, 19, 18], [10, 11, 12, 13, 20]]
theorem checkedRing3012_4034 : ReverseStar.ringCheck adjRow3012 orders3012_4034 = true := by decide +kernel
noncomputable def orders3013_4035 : Rules.Star.Rows := [[0, 1, 14, 20, 21, 12], [1, 2, 15, 19, 20, 13], [2, 3, 4, 16, 19, 14], [4, 5, 6, 17, 19, 15], [6, 7, 18, 19, 16], [7, 8, 9, 20, 19, 17], [14, 15, 16, 17, 18, 20], [9, 10, 21, 13, 14, 19, 18], [10, 11, 12, 13, 20]]
theorem checkedRing3013_4035 : ReverseStar.ringCheck adjRow3013 orders3013_4035 = true := by decide +kernel
noncomputable def orders3014_4036 : Rules.Star.Rows := [[1, 2, 3, 18, 17, 16, 15], [1, 14, 16, 19, 22, 21], [8, 9, 19, 15, 14, 17], [7, 8, 16, 14, 18, 20], [3, 4, 5, 20, 17, 14], [9, 10, 11, 22, 15, 16], [5, 6, 7, 17, 18], [0, 1, 15, 22, 13], [11, 12, 13, 21, 15, 19]]
theorem checkedRing3014_4036 : ReverseStar.ringCheck adjRow3014 orders3014_4036 = true := by decide +kernel
noncomputable def orders3015_4037 : Rules.Star.Rows := [[0, 15, 16, 21, 22, 18, 17], [0, 1, 2, 16, 14], [2, 3, 4, 21, 14, 15], [0, 14, 18, 19, 20, 13], [8, 9, 19, 17, 14, 22], [9, 10, 11, 20, 17, 18], [11, 12, 13, 17, 19], [4, 5, 6, 22, 14, 16], [6, 7, 8, 18, 14, 21]]
theorem checkedRing3015_4037 : ReverseStar.ringCheck adjRow3015 orders3015_4037 = true := by decide +kernel
noncomputable def orders3016_4038 : Rules.Star.Rows := [[3, 14, 15, 16, 17, 18, 19], [3, 4, 5, 15, 13], [5, 6, 16, 13, 14], [6, 7, 8, 17, 13, 15], [8, 20, 18, 13, 16], [13, 17, 20, 22, 21, 19], [1, 2, 3, 13, 18, 21], [8, 9, 10, 22, 18, 17], [0, 1, 19, 18, 22, 12], [10, 11, 12, 21, 18, 20]]
theorem checkedRing3016_4038 : ReverseStar.ringCheck adjRow3016 orders3016_4038 = true := by decide +kernel
noncomputable def orders3017_4039 : Rules.Star.Rows := [[3, 4, 5, 14, 15, 16, 17], [5, 6, 7, 21, 15, 13], [13, 14, 21, 20, 22, 16], [11, 18, 17, 13, 15, 22], [2, 3, 13, 16, 18, 19], [0, 19, 17, 16, 11, 12], [0, 1, 2, 17, 18], [8, 9, 22, 15, 21], [7, 8, 20, 15, 14], [9, 10, 11, 16, 15, 20]]
theorem checkedRing3017_4039 : ReverseStar.ringCheck adjRow3017 orders3017_4039 = true := by decide +kernel
noncomputable def orders3018_4040 : Rules.Star.Rows := [[1, 2, 3, 17, 14, 15, 16], [13, 17, 21, 18, 15], [8, 19, 16, 13, 14, 18], [1, 13, 15, 19, 22, 20], [3, 4, 5, 21, 14, 13], [7, 8, 15, 14, 21], [8, 9, 10, 22, 16, 15], [0, 1, 16, 22, 12], [5, 6, 7, 18, 14, 17], [10, 11, 12, 20, 16, 19]]
theorem checkedRing3018_4040 : ReverseStar.ringCheck adjRow3018 orders3018_4040 = true := by decide +kernel
noncomputable def orders3019_4041 : Rules.Star.Rows := [[3, 4, 5, 14, 15, 16, 17], [5, 6, 21, 18, 15, 13], [10, 19, 16, 13, 14, 18], [13, 15, 19, 22, 20, 17], [1, 2, 3, 13, 16, 20], [8, 9, 10, 15, 14, 21], [10, 11, 22, 16, 15], [0, 1, 17, 16, 22, 12], [6, 7, 8, 18, 14], [11, 12, 20, 16, 19]]
theorem checkedRing3019_4041 : ReverseStar.ringCheck adjRow3019 orders3019_4041 = true := by decide +kernel
noncomputable def orders3020_4042 : Rules.Star.Rows := [[0, 19, 18, 15, 16, 17, 21], [5, 6, 7, 16, 14, 18], [7, 8, 23, 17, 14, 15], [10, 22, 21, 14, 16, 23], [4, 5, 15, 14, 19, 20], [0, 1, 2, 20, 18, 14], [2, 3, 4, 18, 19], [0, 14, 17, 22, 12, 13], [10, 11, 12, 21, 17], [8, 9, 10, 17, 16]]
theorem checkedRing3020_4042 : ReverseStar.ringCheck adjRow3020 orders3020_4042 = true := by decide +kernel
noncomputable def orders3021_4043 : Rules.Star.Rows := [[0, 1, 15, 22, 23, 13], [1, 2, 16, 22, 14], [2, 3, 4, 17, 22, 15], [4, 5, 18, 21, 22, 16], [5, 6, 7, 19, 21, 17], [7, 8, 9, 20, 21, 18], [9, 10, 11, 21, 19], [11, 22, 17, 18, 19, 20], [11, 23, 14, 15, 16, 17, 21], [11, 12, 13, 14, 22]]
theorem checkedRing3021_4043 : ReverseStar.ringCheck adjRow3021 orders3021_4043 = true := by decide +kernel
noncomputable def orders3022_4044 : Rules.Star.Rows := [[4, 16, 15, 13, 22, 18, 19], [0, 13, 14, 16, 17], [2, 17, 15, 14, 4, 3], [0, 15, 16, 2, 1], [14, 22, 23, 20, 21, 19], [4, 14, 18, 21, 6, 5], [8, 21, 18, 23, 10, 9], [6, 19, 18, 20, 8, 7], [12, 23, 18, 14, 13], [10, 20, 18, 22, 12, 11]]
theorem checkedRing3022_4044 : ReverseStar.ringCheck adjRow3022 orders3022_4044 = true := by decide +kernel
noncomputable def orders3023_4045 : Rules.Star.Rows := [[1, 15, 21, 16, 6, 20, 17], [0, 23, 21, 14, 1], [6, 14, 21, 19, 8, 7], [1, 14, 20, 18, 3, 2], [3, 17, 20, 5, 4], [8, 16, 21, 22, 10, 9], [5, 18, 17, 14, 6], [14, 15, 23, 22, 19, 16], [10, 19, 21, 23, 12, 11], [0, 13, 12, 22, 21, 15]]
theorem checkedRing3023_4045 : ReverseStar.ringCheck adjRow3023 orders3023_4045 = true := by decide +kernel
noncomputable def orders3024_4046 : Rules.Star.Rows := [[2, 16, 17, 15, 9, 23, 20], [7, 8, 9, 14, 17, 19], [2, 3, 4, 18, 17, 14], [14, 16, 18, 19, 15], [4, 5, 19, 17, 16], [5, 6, 7, 15, 17, 18], [0, 1, 2, 14, 23, 22], [10, 11, 12, 22, 23], [0, 20, 23, 21, 12, 13], [9, 10, 21, 22, 20, 14]]
theorem checkedRing3024_4046 : ReverseStar.ringCheck adjRow3024 orders3024_4046 = true := by decide +kernel
noncomputable def orders3025_4047 : Rules.Star.Rows := [[0, 13, 12, 23, 16, 15], [0, 14, 16, 2, 1], [2, 15, 14, 23, 22, 17], [2, 16, 22, 18, 3], [3, 17, 22, 21, 20, 19], [3, 18, 20, 5, 4], [5, 19, 18, 21, 7, 6], [7, 20, 18, 22, 9, 8], [9, 21, 18, 17, 16, 23, 10], [10, 22, 16, 14, 12, 11]]
theorem checkedRing3025_4047 : ReverseStar.ringCheck adjRow3025 orders3025_4047 = true := by decide +kernel
noncomputable def orders3026_4048 : Rules.Star.Rows := [[7, 8, 18, 17, 15, 16, 19], [0, 1, 16, 14, 17, 22], [1, 21, 20, 19, 14, 15], [12, 22, 15, 14, 18, 23], [8, 9, 10, 23, 17, 14], [5, 6, 7, 14, 16, 20], [3, 4, 5, 19, 16, 21], [1, 2, 3, 20, 16], [0, 15, 17, 12, 13], [10, 11, 12, 17, 18]]
theorem checkedRing3026_4048 : ReverseStar.ringCheck adjRow3026 orders3026_4048 = true := by decide +kernel
noncomputable def orders3027_4049 : Rules.Star.Rows := [[0, 1, 15, 23, 13], [1, 16, 21, 22, 23, 14], [1, 2, 3, 17, 21, 15], [3, 4, 18, 20, 21, 16], [4, 5, 6, 19, 20, 17], [6, 7, 8, 20, 18], [8, 9, 21, 17, 18, 19], [9, 10, 22, 15, 16, 17, 20], [10, 11, 23, 15, 21], [11, 12, 13, 14, 15, 22]]
theorem checkedRing3027_4049 : ReverseStar.ringCheck adjRow3027 orders3027_4049 = true := by decide +kernel
noncomputable def orders3028_4050 : Rules.Star.Rows := [[2, 3, 19, 18, 15, 17, 16], [8, 9, 10, 17, 14, 18], [0, 1, 2, 14, 17, 23], [10, 22, 23, 16, 14, 15], [8, 15, 14, 19, 21, 20], [3, 4, 5, 21, 18, 14], [6, 7, 8, 18, 21], [5, 6, 20, 18, 19], [10, 11, 12, 23, 17], [0, 16, 17, 22, 12, 13]]
theorem checkedRing3028_4050 : ReverseStar.ringCheck adjRow3028 orders3028_4050 = true := by decide +kernel
noncomputable def orders3029_4051 : Rules.Star.Rows := [[0, 1, 15, 23, 13], [1, 2, 16, 22, 23, 14], [2, 3, 4, 17, 22, 15], [4, 5, 18, 22, 16], [5, 19, 20, 21, 22, 17], [5, 6, 7, 20, 18], [7, 8, 9, 21, 18, 19], [9, 10, 11, 22, 18, 20], [11, 23, 15, 16, 17, 18, 21], [11, 12, 13, 14, 15, 22]]
theorem checkedRing3029_4051 : ReverseStar.ringCheck adjRow3029 orders3029_4051 = true := by decide +kernel
noncomputable def orders3030_4052 : Rules.Star.Rows := [[11, 12, 13, 15, 23], [0, 1, 16, 23, 14, 13], [1, 2, 3, 17, 23, 15], [3, 4, 18, 23, 16], [4, 5, 19, 22, 23, 17], [5, 6, 7, 20, 22, 18], [7, 8, 9, 21, 22, 19], [9, 10, 11, 22, 20], [11, 23, 18, 19, 20, 21], [11, 14, 15, 16, 17, 18, 22]]
theorem checkedRing3030_4052 : ReverseStar.ringCheck adjRow3030 orders3030_4052 = true := by decide +kernel
noncomputable def orders3031_4053 : Rules.Star.Rows := [[1, 2, 19, 18, 15, 17, 16], [7, 8, 9, 17, 14, 18], [0, 1, 14, 17, 20, 21], [9, 10, 20, 16, 14, 15], [7, 15, 14, 19, 23, 22], [2, 3, 4, 23, 18, 14], [10, 11, 12, 21, 16, 17], [0, 16, 20, 12, 13], [5, 6, 7, 18, 23], [4, 5, 22, 18, 19]]
theorem checkedRing3031_4053 : ReverseStar.ringCheck adjRow3031 orders3031_4053 = true := by decide +kernel
noncomputable def orders3032_4054 : Rules.Star.Rows := [[0, 1, 15, 22, 23, 13], [1, 2, 16, 21, 22, 14], [2, 3, 17, 21, 15], [3, 4, 5, 18, 21, 16], [5, 6, 19, 20, 21, 17], [6, 7, 8, 20, 18], [8, 9, 10, 21, 18, 19], [10, 22, 15, 16, 17, 18, 20], [10, 11, 23, 14, 15, 21], [11, 12, 13, 14, 22]]
theorem checkedRing3032_4054 : ReverseStar.ringCheck adjRow3032 orders3032_4054 = true := by decide +kernel
noncomputable def orders3033_4055 : Rules.Star.Rows := [[0, 1, 15, 23, 13], [1, 16, 22, 23, 14], [1, 2, 3, 17, 22, 15], [3, 4, 5, 18, 22, 16], [5, 19, 20, 21, 22, 17], [5, 6, 7, 20, 18], [7, 8, 9, 21, 18, 19], [9, 10, 11, 22, 18, 20], [11, 23, 15, 16, 17, 18, 21], [11, 12, 13, 14, 15, 22]]
theorem checkedRing3033_4055 : ReverseStar.ringCheck adjRow3033 orders3033_4055 = true := by decide +kernel
noncomputable def orders3034_4056 : Rules.Star.Rows := [[1, 2, 19, 18, 15, 17, 16], [8, 9, 17, 14, 18, 22], [0, 1, 14, 17, 20, 21], [9, 10, 20, 16, 14, 15], [6, 22, 15, 14, 19, 23], [2, 3, 4, 23, 18, 14], [10, 11, 12, 21, 16, 17], [0, 16, 20, 12, 13], [6, 7, 8, 15, 18], [4, 5, 6, 18, 19]]
theorem checkedRing3034_4056 : ReverseStar.ringCheck adjRow3034 orders3034_4056 = true := by decide +kernel
noncomputable def orders3035_4057 : Rules.Star.Rows := [[0, 15, 16, 17, 18, 19, 20], [0, 1, 23, 22, 16, 14], [4, 5, 17, 14, 15, 22], [5, 6, 7, 18, 14, 16], [7, 8, 9, 19, 14, 17], [9, 10, 21, 20, 14, 18], [0, 14, 19, 21, 12, 13], [10, 11, 12, 20, 19], [3, 4, 16, 15, 23], [1, 2, 3, 22, 15]]
theorem checkedRing3035_4057 : ReverseStar.ringCheck adjRow3035 orders3035_4057 = true := by decide +kernel
noncomputable def orders3036_4058 : Rules.Star.Rows := [[0, 1, 15, 22, 23, 13], [1, 2, 3, 16, 22, 14], [3, 4, 5, 17, 22, 15], [5, 6, 18, 21, 22, 16], [6, 7, 19, 21, 17], [7, 8, 9, 20, 21, 18], [9, 10, 11, 21, 19], [11, 22, 17, 18, 19, 20], [11, 23, 14, 15, 16, 17, 21], [11, 12, 13, 14, 22]]
theorem checkedRing3036_4058 : ReverseStar.ringCheck adjRow3036 orders3036_4058 = true := by decide +kernel
noncomputable def orders3037_4059 : Rules.Star.Rows := [[0, 1, 15, 21, 23, 13], [1, 2, 16, 20, 21, 14], [2, 17, 19, 20, 15], [2, 3, 4, 18, 19, 16], [4, 5, 6, 19, 17], [6, 7, 20, 16, 17, 18], [7, 8, 9, 21, 15, 16, 19], [9, 22, 23, 14, 15, 20], [9, 10, 11, 23, 21], [11, 12, 13, 14, 21, 22]]
theorem checkedRing3037_4059 : ReverseStar.ringCheck adjRow3037 orders3037_4059 = true := by decide +kernel
noncomputable def orders3038_4060 : Rules.Star.Rows := [[3, 4, 15, 16, 17, 18, 19], [4, 5, 6, 16, 14], [6, 22, 20, 17, 14, 15], [10, 11, 18, 14, 16, 20], [11, 23, 21, 19, 14, 17], [1, 2, 3, 14, 18, 21], [8, 9, 10, 17, 16, 22], [0, 1, 19, 18, 23, 13], [6, 7, 8, 20, 16], [11, 12, 13, 21, 18]]
theorem checkedRing3038_4060 : ReverseStar.ringCheck adjRow3038 orders3038_4060 = true := by decide +kernel
noncomputable def orders3039_4061 : Rules.Star.Rows := [[1, 16, 17, 15, 8, 23, 20], [6, 7, 8, 14, 17, 19], [1, 2, 3, 18, 17, 14], [14, 16, 18, 19, 15], [3, 4, 19, 17, 16], [4, 5, 6, 15, 17, 18], [0, 1, 14, 23, 22, 21], [0, 20, 22, 12, 13], [10, 11, 12, 21, 20, 23], [8, 9, 10, 22, 20, 14]]
theorem checkedRing3039_4061 : ReverseStar.ringCheck adjRow3039 orders3039_4061 = true := by decide +kernel
noncomputable def orders3040_4062 : Rules.Star.Rows := [[0, 16, 19, 5, 15, 20, 23], [5, 6, 7, 18, 20, 14], [0, 1, 2, 17, 19, 14], [2, 3, 4, 19, 16], [7, 8, 9, 21, 20, 15], [4, 5, 14, 16, 17], [14, 15, 18, 21, 22, 23], [9, 10, 11, 22, 20, 18], [11, 12, 23, 20, 21], [0, 14, 20, 22, 12, 13]]
theorem checkedRing3040_4062 : ReverseStar.ringCheck adjRow3040 orders3040_4062 = true := by decide +kernel
noncomputable def orders3041_4063 : Rules.Star.Rows := [[1, 2, 3, 15, 16, 17, 18], [3, 4, 5, 16, 14], [5, 22, 19, 17, 14, 15], [9, 20, 18, 14, 16, 19], [1, 14, 17, 20, 23, 21], [7, 8, 9, 17, 16, 22], [9, 10, 11, 23, 18, 17], [0, 1, 18, 23, 13], [5, 6, 7, 19, 16], [11, 12, 13, 21, 18, 20]]
theorem checkedRing3041_4063 : ReverseStar.ringCheck adjRow3041 orders3041_4063 = true := by decide +kernel
noncomputable def orders3042_4064 : Rules.Star.Rows := [[4, 16, 15, 13, 20, 18, 19], [0, 13, 14, 16, 17], [2, 17, 15, 14, 4, 3], [0, 15, 16, 2, 1], [14, 20, 23, 21, 22, 19], [4, 14, 18, 22, 6, 5], [11, 23, 18, 14, 13, 12], [8, 22, 18, 23, 10, 9], [6, 19, 18, 21, 8, 7], [10, 21, 18, 20, 11]]
theorem checkedRing3042_4064 : ReverseStar.ringCheck adjRow3042 orders3042_4064 = true := by decide +kernel
noncomputable def orders3043_4065 : Rules.Star.Rows := [[3, 16, 17, 18, 11, 19, 20], [3, 4, 5, 17, 15], [5, 6, 21, 18, 15, 16], [10, 11, 15, 17, 21, 23], [11, 12, 24, 22, 20, 15], [1, 2, 3, 15, 19, 22], [6, 7, 8, 23, 18, 17], [0, 1, 20, 19, 24, 14], [8, 9, 10, 18, 21], [12, 13, 14, 22, 19]]
theorem checkedRing3043_4065 : ReverseStar.ringCheck adjRow3043 orders3043_4065 = true := by decide +kernel
noncomputable def orders3044_4066 : Rules.Star.Rows := [[3, 18, 17, 16, 11, 20, 19], [9, 10, 11, 15, 17], [9, 16, 15, 18, 21, 23], [3, 4, 5, 21, 17, 15], [1, 2, 3, 15, 20, 22], [11, 12, 24, 22, 19, 15], [5, 6, 7, 23, 17, 18], [0, 1, 19, 20, 24, 14], [7, 8, 9, 17, 21], [12, 13, 14, 22, 20]]
theorem checkedRing3044_4066 : ReverseStar.ringCheck adjRow3044 orders3044_4066 = true := by decide +kernel
noncomputable def orders3045_4067 : Rules.Star.Rows := [[5, 17, 16, 13, 21, 22, 23], [13, 15, 17, 18, 19, 20], [5, 6, 7, 18, 16, 15], [7, 8, 9, 19, 16, 17], [9, 10, 11, 20, 16, 18], [11, 12, 13, 16, 19], [0, 22, 15, 13, 14], [0, 1, 24, 23, 15, 21], [3, 4, 5, 15, 22, 24], [1, 2, 3, 23, 22]]
theorem checkedRing3045_4067 : ReverseStar.ringCheck adjRow3045 orders3045_4067 = true := by decide +kernel
noncomputable def orders3046_4068 : Rules.Star.Rows := [[3, 16, 17, 18, 11, 19, 20], [3, 4, 5, 21, 17, 15], [7, 22, 18, 15, 16, 21], [9, 10, 11, 15, 17, 22], [11, 12, 24, 23, 20, 15], [1, 2, 3, 15, 19, 23], [5, 6, 7, 17, 16], [7, 8, 9, 18, 17], [0, 1, 20, 19, 24, 14], [12, 13, 14, 23, 19]]
theorem checkedRing3046_4068 : ReverseStar.ringCheck adjRow3046 orders3046_4068 = true := by decide +kernel
noncomputable def orders3047_4069 : Rules.Star.Rows := [[0, 16, 17, 8, 21, 20], [0, 14, 19, 18, 17, 15], [8, 15, 16, 18, 10, 9], [10, 17, 16, 19, 12, 11], [12, 18, 16, 14, 13], [0, 15, 21, 22, 23, 24, 1], [6, 22, 20, 15, 8, 7], [4, 23, 20, 21, 6, 5], [3, 24, 20, 22, 4], [1, 20, 23, 3, 2]]
theorem checkedRing3047_4069 : ReverseStar.ringCheck adjRow3047 orders3047_4069 = true := by decide +kernel
noncomputable def orders3048_4070 : Rules.Star.Rows := [[3, 16, 17, 18, 10, 19, 20], [3, 4, 5, 17, 15], [5, 6, 21, 18, 15, 16], [8, 9, 10, 15, 17, 21], [10, 22, 24, 23, 20, 15], [1, 2, 3, 15, 19, 23], [6, 7, 8, 18, 17], [10, 11, 12, 24, 19], [0, 1, 20, 19, 24, 14], [12, 13, 14, 23, 19, 22]]
theorem checkedRing3048_4070 : ReverseStar.ringCheck adjRow3048 orders3048_4070 = true := by decide +kernel
noncomputable def orders3049_4071 : Rules.Star.Rows := [[0, 15, 16, 17, 18, 19, 20], [0, 1, 22, 23, 16, 14], [4, 5, 17, 14, 15, 23], [5, 6, 18, 14, 16], [6, 7, 8, 19, 14, 17], [8, 21, 24, 20, 14, 18], [0, 14, 19, 24, 12, 13], [8, 9, 10, 24, 19], [1, 2, 3, 23, 15], [3, 4, 16, 15, 22], [10, 11, 12, 20, 19, 21]]
theorem checkedRing3049_4071 : ReverseStar.ringCheck adjRow3049 orders3049_4071 = true := by decide +kernel
noncomputable def orders3051_4072 : Rules.Star.Rows := [[0, 17, 15, 16, 7, 19, 18], [14, 17, 24, 21, 16], [6, 7, 14, 15, 21], [0, 1, 2, 24, 15, 14], [0, 14, 19, 20, 23, 22], [7, 8, 9, 20, 18, 14], [9, 10, 23, 18, 19], [4, 5, 6, 16, 15, 24], [0, 18, 23, 12, 13], [10, 11, 12, 22, 18, 20], [2, 3, 4, 21, 15, 17]]
theorem checkedRing3051_4072 : ReverseStar.ringCheck adjRow3051 orders3051_4072 = true := by decide +kernel
noncomputable def orders3052_4073 : Rules.Star.Rows := [[1, 17, 16, 15, 9, 19, 21], [9, 14, 16, 20, 11, 10], [14, 17, 18, 20, 15], [0, 18, 16, 14, 1], [0, 13, 20, 16, 17], [7, 23, 21, 14, 9, 8], [11, 15, 16, 18, 13, 12], [1, 14, 19, 23, 24, 22], [1, 21, 24, 3, 2], [5, 24, 21, 19, 7, 6], [3, 22, 21, 23, 5, 4]]
theorem checkedRing3052_4073 : ReverseStar.ringCheck adjRow3052 orders3052_4073 = true := by decide +kernel
noncomputable def orders3053_4074 : Rules.Star.Rows := [[0, 15, 20, 16, 7, 17, 22], [0, 1, 2, 18, 20, 14], [5, 6, 7, 14, 20, 21], [7, 19, 24, 23, 22, 14], [2, 3, 21, 20, 15], [7, 8, 9, 24, 17], [14, 15, 18, 21, 16], [3, 4, 5, 16, 20, 18], [0, 14, 17, 23, 12, 13], [11, 12, 22, 17, 24], [9, 10, 11, 23, 17, 19]]
theorem checkedRing3053_4074 : ReverseStar.ringCheck adjRow3053 orders3053_4074 = true := by decide +kernel
noncomputable def orders3054_4075 : Rules.Star.Rows := [[0, 15, 18, 16, 8, 21, 17], [0, 1, 19, 18, 14], [6, 7, 8, 14, 18, 20], [0, 14, 21, 22, 13], [14, 15, 19, 24, 20, 16], [1, 2, 24, 18, 15], [4, 5, 6, 16, 18, 24], [8, 9, 23, 22, 17, 14], [11, 12, 13, 17, 21, 23], [9, 10, 11, 22, 21], [2, 3, 4, 20, 18, 19]]
theorem checkedRing3054_4075 : ReverseStar.ringCheck adjRow3054 orders3054_4075 = true := by decide +kernel
noncomputable def orders3055_4076 : Rules.Star.Rows := [[5, 15, 16, 17, 11, 18, 19], [4, 20, 16, 14, 5], [14, 15, 20, 23, 21, 17], [11, 14, 16, 21, 13, 12], [9, 22, 19, 14, 11, 10], [5, 14, 18, 22, 24, 6], [3, 23, 16, 15, 4], [0, 13, 17, 16, 23, 1], [8, 24, 19, 18, 9], [1, 21, 16, 20, 3, 2], [6, 19, 22, 8, 7]]
theorem checkedRing3055_4076 : ReverseStar.ringCheck adjRow3055 orders3055_4076 = true := by decide +kernel
noncomputable def orders3057_4077 : Rules.Star.Rows := [[3, 17, 16, 15, 9, 19, 18], [9, 14, 16, 20, 11, 10], [14, 17, 21, 23, 20, 15], [1, 21, 16, 14, 3, 2], [3, 14, 19, 22, 24, 4], [7, 22, 18, 14, 9, 8], [11, 15, 16, 23, 12], [0, 13, 23, 16, 17, 1], [6, 24, 18, 19, 7], [12, 20, 16, 21, 13], [4, 18, 22, 6, 5]]
theorem checkedRing3057_4077 : ReverseStar.ringCheck adjRow3057 orders3057_4077 = true := by decide +kernel
noncomputable def orders3058_4078 : Rules.Star.Rows := [[2, 17, 16, 15, 10, 19, 18], [9, 10, 14, 16, 20], [14, 17, 21, 23, 20, 15], [2, 3, 4, 21, 16, 14], [1, 2, 14, 19, 22], [10, 11, 24, 22, 18, 14], [8, 9, 15, 16, 23], [4, 5, 6, 23, 16, 17], [0, 1, 18, 19, 24, 13], [6, 7, 8, 20, 16, 21], [11, 12, 13, 22, 19]]
theorem checkedRing3058_4078 : ReverseStar.ringCheck adjRow3058 orders3058_4078 = true := by decide +kernel
noncomputable def orders3059_4079 : Rules.Star.Rows := [[2, 16, 15, 17, 8, 21, 18], [14, 16, 23, 24, 19, 17], [0, 23, 15, 14, 2, 1], [8, 14, 15, 19, 9], [2, 14, 21, 20, 4, 3], [9, 17, 15, 24, 10], [4, 18, 21, 22, 6, 5], [8, 22, 20, 18, 14], [6, 20, 21, 8, 7], [0, 13, 12, 24, 15, 16], [10, 19, 15, 23, 12, 11]]
theorem checkedRing3059_4079 : ReverseStar.ringCheck adjRow3059 orders3059_4079 = true := by decide +kernel
noncomputable def orders3060_4080 : Rules.Star.Rows := [[0, 15, 20, 16, 7, 22, 17], [0, 1, 2, 18, 20, 14], [5, 6, 7, 14, 20, 21], [0, 14, 22, 23, 24, 19], [2, 3, 21, 20, 15], [0, 17, 24, 12, 13], [14, 15, 18, 21, 16], [3, 4, 5, 16, 20, 18], [7, 8, 9, 23, 17, 14], [9, 10, 24, 17, 22], [10, 11, 12, 19, 17, 23]]
theorem checkedRing3060_4080 : ReverseStar.ringCheck adjRow3060 orders3060_4080 = true := by decide +kernel
noncomputable def orders3061_4081 : Rules.Star.Rows := [[0, 17, 15, 16, 6, 18, 19], [14, 17, 20, 21, 16], [5, 6, 14, 15, 21], [0, 1, 2, 20, 15, 14], [6, 7, 8, 23, 19, 14], [0, 14, 18, 23, 24, 22], [2, 3, 4, 21, 15, 17], [4, 5, 16, 15, 20], [0, 19, 24, 12, 13], [8, 9, 10, 24, 19, 18], [10, 11, 12, 22, 19, 23]]
theorem checkedRing3061_4081 : ReverseStar.ringCheck adjRow3061 orders3061_4081 = true := by decide +kernel
noncomputable def orders3062_4082 : Rules.Star.Rows := [[2, 16, 15, 18, 10, 20, 17], [14, 16, 24, 23, 22, 18], [2, 3, 24, 15, 14], [0, 1, 2, 14, 20, 21], [8, 9, 10, 14, 15, 22], [10, 11, 12, 21, 20], [10, 19, 21, 17, 14], [0, 17, 20, 19, 12, 13], [6, 7, 8, 18, 15, 23], [4, 5, 6, 22, 15, 24], [3, 4, 23, 15, 16]]
theorem checkedRing3062_4082 : ReverseStar.ringCheck adjRow3062 orders3062_4082 = true := by decide +kernel
noncomputable def orders3063_4083 : Rules.Star.Rows := [[8, 9, 10, 16, 19], [10, 17, 20, 23, 19, 15], [3, 20, 16, 10, 18, 21], [10, 11, 22, 25, 24, 21, 17], [6, 7, 8, 15, 16, 23], [3, 4, 5, 23, 16, 17], [1, 2, 3, 17, 18, 24], [11, 12, 13, 25, 18], [5, 6, 19, 16, 20], [0, 1, 21, 18, 25, 14], [13, 14, 24, 18, 22]]
theorem checkedRing3063_4083 : ReverseStar.ringCheck adjRow3063 orders3063_4083 = true := by decide +kernel
noncomputable def orders3065_4084 : Rules.Star.Rows := [[9, 10, 11, 22, 18], [8, 9, 17, 20, 23, 19], [2, 20, 16, 9, 18, 21], [9, 15, 22, 25, 24, 21, 17], [6, 7, 8, 16, 23], [2, 3, 4, 23, 16, 17], [1, 2, 17, 18, 24], [11, 12, 13, 25, 18, 15], [4, 5, 6, 19, 16, 20], [0, 1, 21, 18, 25, 14], [13, 14, 24, 18, 22]]
theorem checkedRing3065_4084 : ReverseStar.ringCheck adjRow3065 orders3065_4084 = true := by decide +kernel
noncomputable def orders3066_4085 : Rules.Star.Rows := [[8, 21, 16, 17, 13, 19, 25], [2, 18, 17, 15, 21, 22], [0, 14, 13, 15, 16, 18], [0, 17, 16, 2, 1], [11, 20, 25, 15, 13, 12], [9, 25, 19, 11, 10], [8, 24, 23, 22, 16, 15], [2, 16, 21, 23, 4, 3], [4, 22, 21, 24, 6, 5], [6, 23, 21, 8, 7], [8, 15, 19, 20, 9]]
theorem checkedRing3066_4085 : ReverseStar.ringCheck adjRow3066 orders3066_4085 = true := by decide +kernel
noncomputable def orders3068_4086 : Rules.Star.Rows := [[0, 17, 16, 15, 8, 18, 19], [8, 14, 16, 22, 23], [14, 17, 24, 25, 22, 15], [0, 1, 2, 24, 16, 14], [8, 9, 10, 20, 19, 14], [0, 14, 18, 20, 21, 13], [10, 11, 21, 19, 18], [11, 12, 13, 19, 20], [6, 23, 15, 16, 25], [6, 7, 8, 15, 22], [2, 3, 4, 25, 16, 17], [4, 5, 6, 22, 16, 24]]
theorem checkedRing3068_4086 : ReverseStar.ringCheck adjRow3068 orders3068_4086 = true := by decide +kernel
noncomputable def orders3069_4087 : Rules.Star.Rows := [[0, 14, 13, 26, 25, 16], [0, 15, 25, 20, 19, 17], [0, 16, 19, 18, 2, 1], [2, 17, 19, 4, 3], [4, 18, 17, 16, 20, 5], [5, 19, 16, 25, 10, 24, 21], [5, 20, 24, 23, 22], [5, 21, 23, 7, 6], [7, 22, 21, 24, 8], [8, 23, 21, 20, 10, 9], [10, 20, 16, 15, 26, 11], [11, 25, 15, 13, 12]]
theorem checkedRing3069_4087 : ReverseStar.ringCheck adjRow3069 orders3069_4087 = true := by decide +kernel
noncomputable def orders3064_4088 : Rules.Star.Rows := [[2, 3, 4, 19, 16], [2, 15, 19, 23, 24, 20, 17], [2, 16, 20, 11, 21, 18], [1, 2, 17, 21, 25, 22], [4, 5, 6, 23, 16, 15], [9, 10, 11, 17, 16, 24], [11, 12, 25, 18, 17], [0, 1, 18, 25, 14], [6, 7, 8, 24, 16, 19], [8, 9, 20, 16, 23], [12, 13, 14, 22, 18, 21]]
theorem checkedRing3064_4088 : ReverseStar.ringCheck adjRow3064 orders3064_4088 = true := by decide +kernel
noncomputable def orders3067_4089 : Rules.Star.Rows := [[2, 3, 4, 19, 16], [2, 15, 19, 23, 24, 20, 17], [2, 16, 20, 10, 21, 18], [1, 2, 17, 21, 25, 22], [4, 5, 6, 23, 16, 15], [8, 9, 10, 17, 16, 24], [10, 11, 12, 25, 18, 17], [0, 1, 18, 25, 14], [6, 7, 24, 16, 19], [7, 8, 20, 16, 23], [12, 13, 14, 22, 18, 21]]
theorem checkedRing3067_4089 : ReverseStar.ringCheck adjRow3067 orders3067_4089 = true := by decide +kernel
end DFlat.Cartwheel.Cover
