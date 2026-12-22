import ReverseStar
import AdjProbeRows32
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders2092_3030 : Rules.Star.Rows := [[5, 15, 16, 18, 22], [5, 6, 7, 19, 16, 14], [9, 20, 17, 18, 14, 15, 19], [13, 23, 18, 16, 20, 21], [1, 2, 3, 22, 14, 16, 17, 23], [7, 8, 9, 16, 15], [9, 10, 11, 21, 17, 16], [11, 12, 13, 17, 20], [3, 4, 5, 14, 18], [0, 1, 18, 17, 13]]
theorem checkedRing2092_3030 : ReverseStar.ringCheck adjRow2092 orders2092_3030 = true := by decide +kernel
noncomputable def orders2102_3031 : Rules.Star.Rows := [[9, 10, 21, 16, 17, 15], [7, 8, 9, 14, 17, 18], [12, 13, 23, 22, 19, 17, 14, 21], [4, 5, 18, 15, 14, 16, 19], [5, 6, 7, 15, 17], [4, 17, 16, 22, 20], [2, 3, 4, 19, 22], [10, 11, 12, 16, 14], [1, 2, 20, 19, 16, 23], [0, 1, 22, 16, 13]]
theorem checkedRing2102_3031 : ReverseStar.ringCheck adjRow2102 orders2102_3031 = true := by decide +kernel
noncomputable def orders2110_3032 : Rules.Star.Rows := [[6, 7, 23, 17, 22, 19, 20, 18], [11, 12, 13, 16, 19, 22], [0, 1, 19, 15, 13], [9, 10, 22, 14, 23], [5, 6, 14, 20, 21], [1, 2, 20, 14, 22, 15, 16], [2, 3, 21, 18, 14, 19], [3, 4, 5, 18, 20], [10, 11, 15, 19, 14, 17], [7, 8, 9, 17, 14]]
theorem checkedRing2110_3032 : ReverseStar.ringCheck adjRow2110 orders2110_3032 = true := by decide +kernel
noncomputable def orders2048_3033 : Rules.Star.Rows := [[10, 11, 12, 22, 20, 19, 18, 17], [2, 3, 4, 18, 19, 21], [4, 5, 6, 16, 18], [6, 7, 8, 17, 18, 15], [8, 9, 10, 13, 18, 16], [4, 15, 16, 17, 13, 19, 14], [13, 20, 21, 14, 18], [1, 21, 19, 13, 22], [1, 2, 14, 19, 20], [0, 1, 20, 13, 12]]
theorem checkedRing2048_3033 : ReverseStar.ringCheck adjRow2048 orders2048_3033 = true := by decide +kernel
noncomputable def orders2049_3034 : Rules.Star.Rows := [[14, 18, 17, 21, 22], [1, 15, 18, 13, 22, 2], [1, 19, 16, 18, 14], [10, 18, 15, 19, 12, 11], [6, 20, 21, 13, 18, 8, 7], [8, 17, 13, 14, 15, 16, 10, 9], [0, 12, 16, 15, 1], [4, 21, 17, 6, 5], [3, 22, 13, 17, 20, 4], [2, 14, 13, 21, 3]]
theorem checkedRing2049_3034 : ReverseStar.ringCheck adjRow2049 orders2049_3034 = true := by decide +kernel
noncomputable def orders2050_3035 : Rules.Star.Rows := [[9, 10, 21, 19, 17, 18, 15, 16], [0, 1, 19, 21, 12], [5, 6, 7, 16, 13, 18, 22], [7, 8, 9, 13, 15], [1, 2, 20, 18, 13, 19], [13, 17, 20, 22, 15], [1, 17, 13, 21, 14], [2, 3, 22, 18, 17], [10, 11, 12, 14, 19, 13], [3, 4, 5, 15, 18, 20]]
theorem checkedRing2050_3035 : ReverseStar.ringCheck adjRow2050 orders2050_3035 = true := by decide +kernel
noncomputable def orders2051_3036 : Rules.Star.Rows := [[5, 6, 22, 14, 19], [13, 22, 15, 20, 19], [7, 8, 9, 20, 14, 22], [10, 11, 12, 21, 17, 20], [1, 18, 20, 16, 21], [1, 2, 3, 19, 20, 17], [3, 4, 5, 13, 14, 20, 18], [9, 10, 16, 17, 18, 19, 14, 15], [0, 1, 17, 16, 12], [6, 7, 15, 14, 13]]
theorem checkedRing2051_3036 : ReverseStar.ringCheck adjRow2051 orders2051_3036 = true := by decide +kernel
noncomputable def orders2052_3037 : Rules.Star.Rows := [[8, 9, 20, 14, 15], [13, 20, 19, 22, 15], [7, 8, 13, 14, 22], [10, 11, 12, 21, 17, 20], [1, 18, 20, 16, 21], [1, 2, 3, 19, 20, 17], [3, 4, 5, 22, 14, 20, 18], [9, 10, 16, 17, 18, 19, 14, 13], [0, 1, 17, 16, 12], [5, 6, 7, 15, 14, 19]]
theorem checkedRing2052_3037 : ReverseStar.ringCheck adjRow2052 orders2052_3037 = true := by decide +kernel
noncomputable def orders2053_3038 : Rules.Star.Rows := [[1, 2, 3, 18, 17, 16, 15, 19], [8, 9, 15, 16, 22], [9, 10, 21, 19, 13, 16, 14], [13, 17, 22, 14, 15], [5, 6, 22, 16, 13, 18], [3, 4, 5, 17, 13], [1, 13, 15, 21, 20], [0, 1, 19, 21, 12], [10, 11, 12, 20, 19, 15], [6, 7, 8, 14, 16, 17]]
theorem checkedRing2053_3038 : ReverseStar.ringCheck adjRow2053 orders2053_3038 = true := by decide +kernel
noncomputable def orders2054_3039 : Rules.Star.Rows := [[9, 10, 16, 14, 15, 18], [1, 15, 13, 16, 22], [1, 2, 3, 19, 17, 18, 13, 14], [10, 11, 12, 22, 14, 13], [15, 19, 20, 21, 18], [7, 8, 9, 13, 15, 17, 21], [3, 4, 20, 17, 15], [4, 5, 21, 17, 19], [5, 6, 7, 18, 17, 20], [0, 1, 14, 16, 12]]
theorem checkedRing2054_3039 : ReverseStar.ringCheck adjRow2054 orders2054_3039 = true := by decide +kernel
noncomputable def orders2055_3040 : Rules.Star.Rows := [[3, 4, 5, 21, 18, 16], [6, 7, 20, 18, 21], [8, 9, 10, 19, 17, 16, 20], [1, 2, 3, 13, 18, 20, 15, 17], [1, 16, 15, 19, 22], [13, 21, 14, 20, 16], [10, 11, 12, 22, 17, 15], [7, 8, 15, 16, 18, 14], [5, 6, 14, 18, 13], [0, 1, 17, 19, 12]]
theorem checkedRing2055_3040 : ReverseStar.ringCheck adjRow2055 orders2055_3040 = true := by decide +kernel
noncomputable def orders2056_3041 : Rules.Star.Rows := [[1, 2, 3, 16, 20, 19, 17, 15], [5, 6, 7, 18, 20, 16], [1, 13, 17, 21, 22], [3, 4, 5, 14, 20, 13], [8, 9, 10, 21, 15, 13, 19], [7, 8, 19, 20, 14], [8, 17, 13, 20, 18], [13, 16, 14, 18, 19], [10, 11, 12, 22, 15, 17], [0, 1, 15, 21, 12]]
theorem checkedRing2056_3041 : ReverseStar.ringCheck adjRow2056 orders2056_3041 = true := by decide +kernel
noncomputable def orders2057_3042 : Rules.Star.Rows := [[11, 12, 22, 20, 18, 14], [9, 10, 11, 13, 18, 15], [7, 8, 9, 14, 18, 16, 21], [15, 18, 17, 19, 21], [3, 4, 5, 19, 16, 18], [2, 3, 17, 16, 15, 14, 13, 20], [5, 6, 21, 16, 17], [1, 2, 18, 13, 22], [6, 7, 15, 16, 19], [0, 1, 20, 13, 12]]
theorem checkedRing2057_3042 : ReverseStar.ringCheck adjRow2057 orders2057_3042 = true := by decide +kernel
noncomputable def orders2058_3043 : Rules.Star.Rows := [[9, 10, 17, 14, 15], [5, 6, 7, 15, 13, 17, 16], [7, 8, 9, 13, 14], [3, 4, 5, 14, 17, 19, 18, 21], [10, 11, 19, 16, 14, 13], [16, 19, 20, 22, 21], [11, 20, 18, 16, 17], [11, 12, 22, 18, 19], [1, 2, 3, 16, 18, 22], [0, 1, 21, 18, 20, 12]]
theorem checkedRing2058_3043 : ReverseStar.ringCheck adjRow2058 orders2058_3043 = true := by decide +kernel
noncomputable def orders2059_3044 : Rules.Star.Rows := [[4, 5, 22, 15, 14], [3, 4, 13, 15, 18, 20], [13, 22, 16, 18, 14], [6, 7, 8, 18, 15, 22], [10, 11, 12, 21, 19, 20, 18], [8, 9, 10, 17, 20, 14, 15, 16], [1, 2, 20, 17, 21], [2, 3, 14, 18, 17, 19], [0, 1, 19, 17, 12], [5, 6, 16, 15, 13]]
theorem checkedRing2059_3044 : ReverseStar.ringCheck adjRow2059 orders2059_3044 = true := by decide +kernel
noncomputable def orders2060_3045 : Rules.Star.Rows := [[10, 11, 14, 20, 21, 17], [11, 12, 18, 15, 20, 13], [14, 18, 22, 16, 20], [2, 3, 20, 15, 22], [9, 10, 13, 21, 19], [0, 1, 22, 15, 14, 12], [7, 8, 9, 17, 21], [3, 4, 5, 21, 13, 14, 15, 16], [5, 6, 7, 19, 17, 13, 20], [1, 2, 16, 15, 18]]
theorem checkedRing2060_3045 : ReverseStar.ringCheck adjRow2060 orders2060_3045 = true := by decide +kernel
noncomputable def orders2061_3046 : Rules.Star.Rows := [[7, 8, 20, 18, 14, 22], [13, 18, 17, 21, 22], [1, 2, 18, 16, 19], [10, 11, 12, 19, 15, 18, 20], [3, 4, 21, 14, 18], [2, 3, 17, 14, 13, 20, 16, 15], [0, 1, 15, 16, 12], [8, 9, 10, 16, 18, 13], [4, 5, 22, 14, 17], [5, 6, 7, 13, 14, 21]]
theorem checkedRing2061_3046 : ReverseStar.ringCheck adjRow2061 orders2061_3046 = true := by decide +kernel
noncomputable def orders2062_3047 : Rules.Star.Rows := [[10, 11, 12, 19, 14, 18, 15], [1, 2, 18, 13, 19], [8, 9, 10, 13, 18, 16], [7, 8, 15, 18, 17, 22], [16, 18, 20, 21, 22], [2, 3, 20, 17, 16, 15, 13, 14], [0, 1, 14, 13, 12], [3, 4, 5, 21, 17, 18], [5, 6, 22, 17, 20], [6, 7, 16, 17, 21]]
theorem checkedRing2062_3047 : ReverseStar.ringCheck adjRow2062 orders2062_3047 = true := by decide +kernel
noncomputable def orders2063_3048 : Rules.Star.Rows := [[10, 11, 12, 22, 16, 15, 21, 20], [3, 4, 19, 21, 15], [2, 3, 14, 21, 13, 16], [1, 2, 15, 13, 22], [7, 8, 9, 20, 18], [5, 6, 7, 17, 20, 19], [4, 5, 18, 20, 21, 14], [9, 10, 13, 21, 19, 18, 17], [13, 15, 14, 19, 20], [0, 1, 16, 13, 12]]
theorem checkedRing2063_3048 : ReverseStar.ringCheck adjRow2063 orders2063_3048 = true := by decide +kernel
noncomputable def orders2064_3049 : Rules.Star.Rows := [[16, 18, 21, 20, 19], [9, 10, 11, 15, 20], [11, 12, 22, 17, 20, 14], [4, 5, 18, 13, 19], [1, 2, 19, 20, 15, 22], [5, 6, 21, 13, 16], [2, 3, 4, 16, 13, 20, 17], [8, 9, 14, 15, 17, 19, 13, 21], [6, 7, 8, 20, 13, 18], [0, 1, 17, 15, 12]]
theorem checkedRing2064_3049 : ReverseStar.ringCheck adjRow2064 orders2064_3049 = true := by decide +kernel
noncomputable def orders2065_3050 : Rules.Star.Rows := [[8, 9, 15, 16, 14, 19, 18, 17], [1, 2, 3, 19, 13, 16, 21], [9, 10, 11, 16, 13], [11, 12, 21, 14, 13, 15], [6, 7, 8, 13, 18, 22], [13, 19, 20, 22, 17], [3, 4, 20, 18, 13, 14], [4, 5, 22, 18, 19], [0, 1, 14, 16, 12], [5, 6, 17, 18, 20]]
theorem checkedRing2065_3050 : ReverseStar.ringCheck adjRow2065 orders2065_3050 = true := by decide +kernel
noncomputable def orders2066_3051 : Rules.Star.Rows := [[3, 4, 22, 20, 19, 16], [9, 10, 11, 15, 19], [11, 12, 17, 16, 19, 14], [1, 2, 3, 13, 19, 15, 17], [0, 1, 16, 15, 12], [6, 7, 21, 20, 22], [8, 9, 14, 15, 16, 13, 20, 21], [13, 22, 18, 21, 19], [7, 8, 19, 20, 18], [4, 5, 6, 18, 20, 13]]
theorem checkedRing2066_3051 : ReverseStar.ringCheck adjRow2066 orders2066_3051 = true := by decide +kernel
noncomputable def orders2067_3052 : Rules.Star.Rows := [[10, 11, 12, 22, 19, 15], [15, 20, 21, 17, 18], [8, 9, 10, 13, 19, 20, 14, 18], [4, 5, 6, 18, 17], [3, 4, 16, 18, 14, 21], [6, 7, 8, 15, 14, 17, 16], [1, 2, 20, 15, 13, 22], [2, 21, 14, 15, 19], [2, 3, 17, 14, 20], [0, 1, 19, 13, 12]]
theorem checkedRing2067_3052 : ReverseStar.ringCheck adjRow2067 orders2067_3052 = true := by decide +kernel
noncomputable def orders2068_3053 : Rules.Star.Rows := [[8, 9, 10, 16, 14], [6, 7, 8, 13, 16, 15, 19], [3, 4, 19, 14, 16, 18, 17, 21], [10, 11, 18, 15, 14, 13], [15, 18, 20, 22, 21], [11, 20, 17, 15, 16], [4, 5, 6, 14, 15], [11, 12, 22, 17, 18], [1, 2, 3, 15, 17, 22], [0, 1, 21, 17, 20, 12]]
theorem checkedRing2068_3053 : ReverseStar.ringCheck adjRow2068 orders2068_3053 = true := by decide +kernel
noncomputable def orders2069_3054 : Rules.Star.Rows := [[8, 9, 10, 21, 14, 18, 15, 19], [1, 2, 18, 13, 21, 22], [13, 18, 17, 20, 19], [3, 4, 5, 17, 18], [5, 6, 20, 15, 18, 16], [2, 3, 16, 17, 15, 13, 14], [7, 8, 13, 15, 20], [6, 7, 19, 15, 17], [10, 11, 12, 22, 14, 13], [0, 1, 14, 21, 12]]
theorem checkedRing2069_3054 : ReverseStar.ringCheck adjRow2069 orders2069_3054 = true := by decide +kernel
noncomputable def orders2070_3055 : Rules.Star.Rows := [[2, 3, 17, 16, 14], [1, 2, 13, 16, 15, 22], [10, 11, 12, 22, 14, 16, 18, 21], [13, 17, 18, 15, 14], [3, 4, 19, 18, 16, 13], [8, 21, 15, 16, 17, 19, 20], [4, 5, 6, 20, 18, 17], [6, 7, 8, 18, 19], [8, 9, 10, 15, 18], [0, 1, 14, 15, 12]]
theorem checkedRing2070_3055 : ReverseStar.ringCheck adjRow2070 orders2070_3055 = true := by decide +kernel
noncomputable def orders2071_3056 : Rules.Star.Rows := [[4, 5, 6, 21, 19, 20], [11, 12, 22, 17, 15, 19, 16], [14, 17, 18, 20, 19], [9, 10, 11, 14, 19], [1, 2, 18, 15, 14, 22], [2, 3, 20, 15, 17], [8, 9, 16, 14, 15, 20, 13, 21], [3, 4, 13, 19, 15, 18], [6, 7, 8, 19, 13], [0, 1, 17, 14, 12]]
theorem checkedRing2071_3056 : ReverseStar.ringCheck adjRow2071 orders2071_3056 = true := by decide +kernel
noncomputable def orders2072_3057 : Rules.Star.Rows := [[4, 5, 6, 18, 15, 16, 14, 17], [12, 21, 19, 17, 13, 16, 22], [8, 9, 20, 16, 13, 18], [13, 15, 20, 22, 14], [3, 4, 13, 14, 19], [6, 7, 8, 15, 13], [1, 2, 3, 17, 14, 21], [9, 10, 22, 16, 15], [0, 1, 19, 14, 12], [10, 11, 12, 14, 16, 20]]
theorem checkedRing2072_3057 : ReverseStar.ringCheck adjRow2072 orders2072_3057 = true := by decide +kernel
noncomputable def orders2073_3058 : Rules.Star.Rows := [[1, 2, 16, 20, 19], [6, 7, 17, 15, 21], [14, 17, 20, 16, 21], [2, 3, 22, 21, 15, 20, 13], [7, 8, 9, 20, 15, 14], [10, 11, 12, 19, 20], [0, 1, 13, 20, 18, 12], [9, 10, 18, 19, 13, 16, 15, 17], [5, 6, 14, 15, 16, 22], [3, 4, 5, 21, 16]]
theorem checkedRing2073_3058 : ReverseStar.ringCheck adjRow2073 orders2073_3058 = true := by decide +kernel
noncomputable def orders2074_3059 : Rules.Star.Rows := [[0, 1, 22, 14, 18, 12], [13, 22, 15, 21, 18], [2, 3, 21, 14, 22], [4, 5, 6, 17, 21], [6, 7, 8, 19, 20, 21, 16], [11, 12, 13, 14, 21, 20], [8, 9, 10, 20, 17], [10, 11, 18, 21, 17, 19], [3, 4, 16, 17, 20, 18, 14, 15], [1, 2, 15, 14, 13]]
theorem checkedRing2074_3059 : ReverseStar.ringCheck adjRow2074 orders2074_3059 = true := by decide +kernel
noncomputable def orders2075_3060 : Rules.Star.Rows := [[3, 4, 5, 14, 15, 17, 16, 19], [5, 6, 7, 22, 15, 13], [13, 14, 22, 21, 17], [12, 20, 19, 13, 17, 18], [9, 10, 18, 16, 13, 15, 21], [10, 11, 12, 16, 17], [1, 2, 3, 13, 16, 20], [0, 1, 19, 16, 12], [8, 9, 17, 15, 22], [7, 8, 21, 15, 14]]
theorem checkedRing2075_3060 : ReverseStar.ringCheck adjRow2075 orders2075_3060 = true := by decide +kernel
noncomputable def orders2076_3061 : Rules.Star.Rows := [[4, 5, 22, 21, 16], [2, 3, 4, 16, 17], [0, 1, 17, 19, 12], [4, 13, 21, 18, 17, 14], [1, 2, 14, 16, 18, 19, 15], [8, 9, 10, 19, 17, 16, 21, 20], [10, 11, 12, 15, 17, 18], [6, 7, 8, 18, 21, 22], [13, 22, 20, 18, 16], [5, 6, 20, 21, 13]]
theorem checkedRing2076_3061 : ReverseStar.ringCheck adjRow2076 orders2076_3061 = true := by decide +kernel
noncomputable def orders2077_3062 : Rules.Star.Rows := [[9, 10, 11, 14, 18, 20], [11, 12, 16, 18, 13], [3, 4, 22, 19, 17], [0, 1, 17, 18, 14, 12], [1, 2, 3, 15, 19, 18, 16], [7, 20, 13, 14, 16, 17, 19, 21], [15, 22, 21, 18, 17], [7, 8, 9, 13, 18], [5, 6, 7, 18, 19, 22], [4, 5, 21, 19, 15]]
theorem checkedRing2077_3062 : ReverseStar.ringCheck adjRow2077 orders2077_3062 = true := by decide +kernel
noncomputable def orders2078_3063 : Rules.Star.Rows := [[3, 14, 21, 16, 15, 18, 17, 19], [1, 21, 13, 3, 2], [13, 16, 20, 22, 18], [10, 20, 15, 13, 21, 12, 11], [5, 19, 13, 18, 7, 6], [7, 17, 13, 15, 22, 8], [3, 13, 17, 5, 4], [9, 22, 15, 16, 10], [0, 12, 16, 13, 14, 1], [8, 18, 15, 20, 9]]
theorem checkedRing2078_3063 : ReverseStar.ringCheck adjRow2078 orders2078_3063 = true := by decide +kernel
noncomputable def orders2079_3064 : Rules.Star.Rows := [[0, 1, 15, 18, 14, 12], [10, 11, 12, 13, 18, 20], [1, 2, 22, 16, 18, 13], [15, 22, 17, 19, 18], [3, 4, 19, 16, 22], [8, 20, 14, 13, 15, 16, 19, 21], [4, 5, 6, 21, 18, 16, 17], [8, 9, 10, 14, 18], [6, 7, 8, 18, 19], [2, 3, 17, 16, 15]]
theorem checkedRing2079_3064 : ReverseStar.ringCheck adjRow2079 orders2079_3064 = true := by decide +kernel
noncomputable def orders2080_3065 : Rules.Star.Rows := [[4, 5, 6, 17, 15], [3, 4, 14, 17, 16, 19, 18, 20], [8, 9, 19, 15, 17, 22], [6, 22, 16, 15, 14], [12, 13, 23, 20, 15, 19, 21], [9, 10, 21, 18, 15, 16], [1, 2, 3, 15, 18, 23], [10, 11, 12, 18, 19], [6, 7, 8, 16, 17], [0, 1, 20, 18, 13]]
theorem checkedRing2080_3065 : ReverseStar.ringCheck adjRow2080 orders2080_3065 = true := by decide +kernel
noncomputable def orders2081_3066 : Rules.Star.Rows := [[11, 12, 15, 16, 17], [12, 13, 21, 22, 20, 16, 14], [6, 7, 19, 17, 14, 15, 20, 18], [11, 14, 16, 19, 23], [4, 5, 6, 16, 20], [7, 8, 9, 23, 17, 16], [3, 4, 18, 16, 15, 22], [0, 1, 22, 15, 13], [1, 2, 3, 20, 15, 21], [9, 10, 11, 17, 19]]
theorem checkedRing2081_3066 : ReverseStar.ringCheck adjRow2081 orders2081_3066 = true := by decide +kernel
noncomputable def orders2082_3067 : Rules.Star.Rows := [[11, 17, 16, 18, 23], [12, 13, 21, 22, 19, 16, 17], [5, 6, 20, 18, 14, 17, 15, 19], [11, 12, 15, 16, 14], [8, 9, 23, 14, 16, 20], [3, 4, 5, 16, 15, 22], [6, 7, 8, 18, 16], [0, 1, 22, 15, 13], [1, 2, 3, 19, 15, 21], [9, 10, 11, 14, 18]]
theorem checkedRing2082_3067 : ReverseStar.ringCheck adjRow2082 orders2082_3067 = true := by decide +kernel
noncomputable def orders2083_3068 : Rules.Star.Rows := [[10, 11, 18, 19, 20, 21, 22, 15], [9, 10, 14, 22, 17], [4, 5, 6, 21, 20], [7, 8, 9, 15, 22], [11, 12, 13, 23, 19, 14], [1, 2, 20, 14, 18, 23], [2, 3, 4, 16, 21, 14, 19], [6, 22, 14, 20, 16], [6, 7, 17, 15, 14, 21], [0, 1, 19, 18, 13]]
theorem checkedRing2083_3068 : ReverseStar.ringCheck adjRow2083 orders2083_3068 = true := by decide +kernel
noncomputable def orders2084_3069 : Rules.Star.Rows := [[11, 12, 13, 19, 22, 20, 17], [7, 8, 18, 17, 20], [4, 5, 6, 20, 21, 23], [10, 11, 14, 20, 15, 18], [8, 9, 10, 17, 15], [0, 1, 22, 14, 13], [6, 7, 15, 17, 14, 22, 21, 16], [1, 2, 23, 16, 20, 22], [1, 21, 20, 14, 19], [2, 3, 4, 16, 21]]
theorem checkedRing2084_3069 : ReverseStar.ringCheck adjRow2084 orders2084_3069 = true := by decide +kernel
noncomputable def orders2085_3070 : Rules.Star.Rows := [[12, 13, 22, 17, 15], [11, 12, 14, 17, 18, 19, 20, 16], [9, 10, 11, 15, 20, 23], [1, 2, 3, 18, 15, 14, 22], [3, 4, 21, 19, 15, 17], [6, 20, 15, 18, 21], [6, 7, 23, 16, 15, 19], [4, 5, 6, 19, 18], [0, 1, 17, 14, 13], [7, 8, 9, 16, 20]]
theorem checkedRing2085_3070 : ReverseStar.ringCheck adjRow2085 orders2085_3070 = true := by decide +kernel
noncomputable def orders2086_3071 : Rules.Star.Rows := [[1, 2, 3, 21, 20], [3, 4, 22, 16, 17, 21], [6, 7, 8, 19, 17, 15, 22], [10, 11, 18, 20, 21, 15, 16, 19], [11, 12, 13, 23, 20, 17], [8, 9, 10, 17, 16], [1, 14, 21, 17, 18, 23], [3, 15, 17, 20, 14], [4, 5, 6, 16, 15], [0, 1, 20, 18, 13]]
theorem checkedRing2086_3071 : ReverseStar.ringCheck adjRow2086 orders2086_3071 = true := by decide +kernel
noncomputable def orders2087_3072 : Rules.Star.Rows := [[0, 1, 15, 16, 13], [1, 17, 19, 16, 14], [11, 12, 13, 14, 15, 19], [1, 2, 21, 18, 19, 15], [4, 5, 6, 20, 19, 17, 21], [10, 11, 16, 15, 17, 18, 20, 22], [6, 23, 22, 19, 18], [2, 3, 4, 18, 17], [8, 9, 10, 19, 20, 23], [6, 7, 8, 22, 20]]
theorem checkedRing2087_3072 : ReverseStar.ringCheck adjRow2087 orders2087_3072 = true := by decide +kernel
noncomputable def orders2088_3073 : Rules.Star.Rows := [[0, 1, 19, 15, 13], [11, 12, 13, 14, 19, 16], [10, 11, 15, 19, 20, 21], [5, 6, 7, 22, 20], [2, 3, 4, 20, 19], [1, 2, 18, 20, 16, 15, 14], [4, 5, 17, 22, 21, 16, 19, 18], [10, 16, 20, 22, 23], [7, 8, 23, 21, 20, 17], [8, 9, 10, 21, 22]]
theorem checkedRing2088_3073 : ReverseStar.ringCheck adjRow2088 orders2088_3073 = true := by decide +kernel
noncomputable def orders2089_3074 : Rules.Star.Rows := [[10, 11, 12, 22, 19, 15], [9, 10, 14, 19, 20, 16], [9, 15, 20, 17, 21], [6, 7, 21, 16, 20, 18], [4, 5, 6, 17, 20], [1, 2, 20, 15, 14, 22, 23], [2, 3, 4, 18, 17, 16, 15, 19], [7, 8, 9, 16, 17], [12, 13, 23, 19, 14], [0, 1, 19, 22, 13]]
theorem checkedRing2089_3074 : ReverseStar.ringCheck adjRow2089 orders2089_3074 = true := by decide +kernel
noncomputable def orders2090_3075 : Rules.Star.Rows := [[10, 11, 12, 21, 19, 15], [9, 10, 14, 19, 20, 16], [9, 15, 20, 17, 23], [5, 6, 7, 23, 16, 20], [1, 2, 3, 20, 19], [1, 18, 20, 15, 14, 21, 22], [3, 4, 5, 17, 16, 15, 19, 18], [12, 13, 22, 19, 14], [0, 1, 19, 21, 13], [7, 8, 9, 16, 17]]
theorem checkedRing2090_3075 : ReverseStar.ringCheck adjRow2090 orders2090_3075 = true := by decide +kernel
noncomputable def orders2091_3076 : Rules.Star.Rows := [[5, 6, 19, 20, 18], [13, 23, 22, 18, 20, 17], [9, 10, 11, 21, 17, 20], [13, 15, 20, 16, 21], [3, 4, 5, 14, 20, 15, 22], [6, 7, 8, 20, 14], [8, 9, 16, 17, 15, 18, 14, 19], [11, 12, 13, 17, 16], [1, 2, 3, 18, 15, 23], [0, 1, 22, 15, 13]]
theorem checkedRing2091_3076 : ReverseStar.ringCheck adjRow2091 orders2091_3076 = true := by decide +kernel
noncomputable def orders2093_3077 : Rules.Star.Rows := [[2, 3, 4, 15, 16], [4, 21, 17, 16, 14], [1, 2, 14, 15, 17, 19, 22, 23], [10, 19, 16, 15, 21, 20, 18], [8, 9, 10, 17, 20], [10, 11, 22, 16, 17], [6, 7, 8, 18, 17, 21], [4, 5, 6, 20, 17, 15], [11, 12, 13, 23, 16, 19], [0, 1, 16, 22, 13]]
theorem checkedRing2093_3077 : ReverseStar.ringCheck adjRow2093 orders2093_3077 = true := by decide +kernel
noncomputable def orders2094_3078 : Rules.Star.Rows := [[1, 17, 20, 22, 18, 21, 19], [4, 5, 20, 17, 23], [7, 8, 9, 22, 20], [1, 2, 23, 15, 20, 14], [9, 10, 11, 21, 14, 22], [0, 1, 14, 21, 13], [5, 6, 7, 16, 22, 14, 17, 15], [11, 12, 13, 19, 14, 18], [9, 18, 14, 20, 16], [2, 3, 4, 15, 17]]
theorem checkedRing2094_3078 : ReverseStar.ringCheck adjRow2094 orders2094_3078 = true := by decide +kernel
noncomputable def orders2095_3079 : Rules.Star.Rows := [[11, 12, 18, 19, 20, 15, 17, 16], [6, 7, 8, 17, 14, 20], [9, 10, 11, 14, 17], [8, 9, 16, 14, 15], [12, 13, 21, 22, 19, 14], [3, 4, 23, 20, 14, 18, 22], [6, 15, 14, 19, 23], [0, 1, 22, 18, 13], [1, 2, 3, 19, 18, 21], [4, 5, 6, 20, 19]]
theorem checkedRing2095_3079 : ReverseStar.ringCheck adjRow2095 orders2095_3079 = true := by decide +kernel
noncomputable def orders2096_3080 : Rules.Star.Rows := [[8, 9, 10, 20, 16, 15], [8, 14, 16, 17, 22], [3, 4, 17, 15, 14, 20, 19, 18], [4, 5, 6, 22, 15, 16], [3, 16, 19, 23, 21], [11, 12, 13, 23, 18, 16, 20], [10, 11, 19, 16, 14], [1, 2, 3, 18, 23], [6, 7, 8, 15, 17], [0, 1, 21, 18, 19, 13]]
theorem checkedRing2096_3080 : ReverseStar.ringCheck adjRow2096 orders2096_3080 = true := by decide +kernel
noncomputable def orders2097_3081 : Rules.Star.Rows := [[6, 7, 8, 18, 17, 23], [1, 2, 3, 17, 18, 16], [1, 15, 18, 19, 20], [3, 4, 23, 14, 18, 15], [8, 22, 21, 19, 16, 15, 17, 14], [11, 12, 13, 20, 16, 18, 21], [0, 1, 16, 19, 13], [10, 11, 19, 18, 22], [8, 9, 10, 21, 18], [4, 5, 6, 14, 17]]
theorem checkedRing2097_3081 : ReverseStar.ringCheck adjRow2097 orders2097_3081 = true := by decide +kernel
noncomputable def orders2098_3082 : Rules.Star.Rows := [[7, 8, 23, 22, 20], [5, 6, 7, 20, 16], [3, 4, 5, 15, 20, 17], [1, 2, 3, 16, 20, 18], [1, 17, 20, 21, 19], [0, 1, 18, 21, 13], [7, 14, 22, 21, 18, 17, 16, 15], [11, 12, 13, 19, 18, 20, 22], [10, 11, 21, 20, 14, 23], [8, 9, 10, 22, 14]]
theorem checkedRing2098_3082 : ReverseStar.ringCheck adjRow2098 orders2098_3082 = true := by decide +kernel
noncomputable def orders2099_3083 : Rules.Star.Rows := [[1, 2, 3, 17, 16], [10, 11, 22, 16, 17, 18, 19, 20], [1, 14, 17, 15, 22, 23], [3, 18, 15, 16, 14], [3, 4, 5, 19, 15, 17], [5, 6, 7, 21, 20, 15, 18], [9, 10, 15, 19, 21], [7, 8, 9, 20, 19], [11, 12, 13, 23, 16, 15], [0, 1, 16, 22, 13]]
theorem checkedRing2099_3083 : ReverseStar.ringCheck adjRow2099 orders2099_3083 = true := by decide +kernel
noncomputable def orders2100_3084 : Rules.Star.Rows := [[7, 8, 23, 19, 16, 15], [5, 6, 7, 14, 16], [4, 5, 15, 14, 19, 18, 17, 21], [12, 13, 22, 20, 21, 16, 18], [10, 11, 12, 17, 16, 19], [10, 18, 16, 14, 23], [1, 2, 21, 17, 22], [2, 3, 4, 16, 17, 20], [0, 1, 20, 17, 13], [8, 9, 10, 19, 14]]
theorem checkedRing2100_3084 : ReverseStar.ringCheck adjRow2100 orders2100_3084 = true := by decide +kernel
noncomputable def orders2101_3085 : Rules.Star.Rows := [[4, 5, 6, 20, 21, 22], [10, 18, 17, 19, 23, 22, 16], [8, 9, 10, 15, 22, 21], [12, 13, 19, 15, 18], [10, 11, 12, 17, 15], [0, 1, 23, 15, 17, 13], [6, 7, 8, 21, 14], [8, 16, 22, 14, 20], [2, 3, 4, 14, 21, 16, 15, 23], [1, 2, 22, 15, 19]]
theorem checkedRing2101_3085 : ReverseStar.ringCheck adjRow2101 orders2101_3085 = true := by decide +kernel
noncomputable def orders2103_3086 : Rules.Star.Rows := [[8, 9, 18, 16, 15], [6, 7, 8, 14, 16], [5, 6, 15, 14, 18, 17, 20, 19], [12, 20, 16, 18, 23], [9, 10, 23, 17, 16, 14], [3, 4, 5, 16, 20, 22], [12, 13, 21, 22, 19, 16, 17], [0, 1, 22, 20, 13], [1, 2, 3, 19, 20, 21], [10, 11, 12, 17, 18]]
theorem checkedRing2103_3086 : ReverseStar.ringCheck adjRow2103 orders2103_3086 = true := by decide +kernel
noncomputable def orders2105_3087 : Rules.Star.Rows := [[12, 18, 16, 15, 19], [8, 9, 10, 19, 14, 16], [6, 7, 8, 15, 14, 18, 17], [5, 6, 16, 18, 21, 20], [12, 13, 23, 22, 21, 17, 16, 14], [10, 11, 12, 14, 15], [3, 4, 5, 17, 21], [2, 3, 20, 17, 18, 22], [1, 2, 21, 18, 23], [0, 1, 22, 18, 13]]
theorem checkedRing2105_3087 : ReverseStar.ringCheck adjRow2105 orders2105_3087 = true := by decide +kernel
noncomputable def orders2106_3088 : Rules.Star.Rows := [[1, 2, 21, 20, 19, 17, 18, 22], [0, 1, 22, 16, 13], [11, 12, 13, 15, 22, 18], [8, 9, 18, 14, 19], [9, 10, 11, 16, 22, 14, 17], [6, 7, 8, 17, 14, 20], [5, 6, 19, 14, 21, 23], [2, 3, 23, 20, 14], [1, 14, 18, 16, 15], [3, 4, 5, 20, 21]]
theorem checkedRing2106_3088 : ReverseStar.ringCheck adjRow2106 orders2106_3088 = true := by decide +kernel
noncomputable def orders2107_3089 : Rules.Star.Rows := [[8, 9, 10, 17, 15], [6, 7, 8, 14, 17, 16, 18], [11, 12, 13, 21, 19, 18, 15, 17], [10, 11, 16, 15, 14], [5, 6, 15, 16, 19], [4, 5, 18, 16, 21, 20], [2, 3, 4, 19, 21, 22], [13, 23, 22, 20, 19, 16], [1, 2, 20, 21, 23], [0, 1, 22, 21, 13]]
theorem checkedRing2107_3089 : ReverseStar.ringCheck adjRow2107 orders2107_3089 = true := by decide +kernel
noncomputable def orders2108_3090 : Rules.Star.Rows := [[6, 7, 8, 18, 15, 16, 21], [11, 12, 13, 19, 16, 14, 18, 17], [4, 21, 14, 15, 19, 20], [9, 10, 11, 15, 18], [8, 9, 17, 15, 14], [13, 23, 22, 20, 16, 15], [2, 3, 4, 16, 19, 22], [4, 5, 6, 14, 16], [1, 2, 20, 19, 23], [0, 1, 22, 19, 13]]
theorem checkedRing2108_3090 : ReverseStar.ringCheck adjRow2108 orders2108_3090 = true := by decide +kernel
noncomputable def orders2109_3091 : Rules.Star.Rows := [[3, 4, 5, 20, 19], [8, 9, 10, 18, 16], [6, 7, 8, 15, 18, 17, 19, 20], [1, 23, 19, 16, 18, 21, 22], [10, 11, 21, 17, 16, 15], [3, 14, 20, 16, 17, 23], [5, 6, 16, 19, 14], [11, 12, 13, 22, 17, 18], [0, 1, 17, 21, 13], [1, 2, 3, 19, 17]]
theorem checkedRing2109_3091 : ReverseStar.ringCheck adjRow2109 orders2109_3091 = true := by decide +kernel
noncomputable def orders2111_3092 : Rules.Star.Rows := [[1, 2, 23, 21, 17, 15], [1, 14, 17, 16, 20, 19], [9, 10, 11, 20, 15, 17, 18], [5, 6, 22, 18, 16, 15, 14, 21], [8, 9, 16, 17, 22], [0, 1, 15, 20, 13], [11, 12, 13, 19, 15, 16], [4, 5, 17, 14, 23], [6, 7, 8, 18, 17], [2, 3, 4, 21, 14]]
theorem checkedRing2111_3092 : ReverseStar.ringCheck adjRow2111 orders2111_3092 = true := by decide +kernel
end DFlat.Cartwheel.Cover
