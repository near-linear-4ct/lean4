import ReverseStar
import AdjProbeRows33
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders2126_3093 : Rules.Star.Rows := [[7, 8, 18, 16, 20], [12, 13, 23, 22, 21, 19, 16, 17], [5, 20, 14, 18, 17, 15, 19], [10, 11, 12, 15, 16, 18], [8, 9, 10, 17, 16, 14], [3, 4, 5, 16, 15, 21], [5, 6, 7, 14, 16], [2, 3, 19, 15, 22], [1, 2, 21, 15, 23], [0, 1, 22, 15, 13]]
theorem checkedRing2126_3093 : ReverseStar.ringCheck adjRow2126 orders2126_3093 = true := by decide +kernel
noncomputable def orders2131_3094 : Rules.Star.Rows := [[12, 13, 23, 17, 18, 20], [8, 9, 22, 19, 16], [6, 7, 8, 15, 19], [1, 2, 3, 18, 14, 23], [3, 4, 5, 19, 20, 14, 17], [5, 6, 16, 15, 22, 21, 20, 18], [11, 12, 14, 18, 19, 21], [10, 11, 20, 19, 22], [9, 10, 21, 19, 15], [0, 1, 17, 14, 13]]
theorem checkedRing2131_3094 : ReverseStar.ringCheck adjRow2131 orders2131_3094 = true := by decide +kernel
noncomputable def orders2132_3095 : Rules.Star.Rows := [[11, 12, 16, 19, 17, 18, 15], [9, 10, 11, 14, 18], [12, 13, 23, 22, 21, 20, 19, 14], [5, 6, 7, 18, 14, 19], [7, 8, 9, 15, 14, 17], [4, 5, 17, 14, 16, 20], [3, 4, 19, 16, 21], [2, 3, 20, 16, 22], [1, 2, 21, 16, 23], [0, 1, 22, 16, 13]]
theorem checkedRing2132_3095 : ReverseStar.ringCheck adjRow2132 orders2132_3095 = true := by decide +kernel
noncomputable def orders2135_3096 : Rules.Star.Rows := [[1, 2, 22, 17, 15, 23], [11, 12, 13, 23, 14, 17], [9, 10, 17, 18, 20], [10, 11, 15, 14, 22, 18, 16], [5, 6, 19, 20, 16, 17, 22, 21], [6, 7, 8, 20, 18], [8, 9, 16, 18, 19], [3, 4, 5, 18, 22], [2, 3, 21, 18, 17, 14], [0, 1, 14, 15, 13]]
theorem checkedRing2135_3096 : ReverseStar.ringCheck adjRow2135 orders2135_3096 = true := by decide +kernel
noncomputable def orders2140_3097 : Rules.Star.Rows := [[6, 18, 19, 15, 17, 16, 22, 20], [9, 10, 11, 17, 14, 19], [12, 13, 23, 21, 22, 14, 17], [11, 12, 16, 14, 15], [6, 7, 8, 19, 14], [8, 9, 15, 14, 18], [4, 5, 6, 14, 22], [1, 2, 3, 22, 16, 23], [3, 4, 20, 14, 16, 21], [0, 1, 21, 16, 13]]
theorem checkedRing2140_3097 : ReverseStar.ringCheck adjRow2140 orders2140_3097 = true := by decide +kernel
noncomputable def orders2112_3098 : Rules.Star.Rows := [[10, 11, 20, 19, 18, 17, 16, 15], [9, 10, 14, 16, 23], [6, 7, 23, 15, 14, 17], [5, 6, 16, 14, 18], [3, 4, 5, 17, 14, 19, 22], [13, 21, 22, 18, 14, 20], [11, 12, 13, 19, 14], [0, 1, 22, 19, 13], [1, 2, 3, 18, 19, 21], [7, 8, 9, 15, 16]]
theorem checkedRing2112_3098 : ReverseStar.ringCheck adjRow2112 orders2112_3098 = true := by decide +kernel
noncomputable def orders2113_3099 : Rules.Star.Rows := [[3, 4, 17, 18, 23], [0, 1, 18, 16, 13], [11, 12, 13, 15, 18, 17, 22], [4, 5, 21, 20, 22, 16, 18, 14], [1, 23, 14, 17, 16, 15], [6, 7, 8, 20, 21], [8, 9, 22, 17, 21, 19], [5, 6, 19, 20, 17], [9, 10, 11, 16, 17, 20], [1, 2, 3, 14, 18]]
theorem checkedRing2113_3099 : ReverseStar.ringCheck adjRow2113 orders2113_3099 = true := by decide +kernel
noncomputable def orders2114_3100 : Rules.Star.Rows := [[9, 10, 17, 22, 20], [6, 7, 8, 20, 21], [12, 13, 23, 19, 22, 17], [10, 11, 12, 16, 22, 14], [3, 4, 5, 21, 20, 22], [1, 2, 22, 16, 23], [8, 9, 14, 22, 18, 21, 15], [5, 6, 15, 20, 18], [2, 3, 18, 20, 14, 17, 16, 19], [0, 1, 19, 16, 13]]
theorem checkedRing2114_3100 : ReverseStar.ringCheck adjRow2114 orders2114_3100 = true := by decide +kernel
noncomputable def orders2115_3101 : Rules.Star.Rows := [[10, 11, 12, 22, 16, 19], [3, 4, 5, 17, 21, 18, 16], [2, 3, 15, 18, 19, 14, 22, 20], [5, 6, 7, 21, 15], [8, 9, 19, 16, 15, 21], [9, 10, 14, 16, 18], [1, 2, 16, 22, 23], [7, 8, 18, 15, 17], [12, 13, 23, 20, 16, 14], [0, 1, 20, 22, 13]]
theorem checkedRing2115_3101 : ReverseStar.ringCheck adjRow2115 orders2115_3101 = true := by decide +kernel
noncomputable def orders2116_3102 : Rules.Star.Rows := [[3, 4, 5, 16, 20, 17, 18, 15], [1, 2, 3, 14, 18, 23], [5, 6, 7, 22, 19, 20, 14], [10, 11, 21, 18, 14, 20], [13, 23, 15, 14, 17, 21], [9, 10, 20, 16, 22], [10, 17, 14, 16, 19], [11, 12, 13, 18, 17], [7, 8, 9, 19, 16], [0, 1, 15, 18, 13]]
theorem checkedRing2116_3102 : ReverseStar.ringCheck adjRow2116 orders2116_3102 = true := by decide +kernel
noncomputable def orders2117_3103 : Rules.Star.Rows := [[0, 1, 18, 19, 15, 13], [11, 12, 13, 14, 19, 21], [5, 6, 7, 20, 19, 17], [5, 16, 19, 18, 22], [1, 2, 23, 22, 17, 19, 14], [9, 21, 15, 14, 18, 17, 16, 20], [7, 8, 9, 19, 16], [9, 10, 11, 15, 19], [4, 5, 17, 18, 23], [2, 3, 4, 22, 18]]
theorem checkedRing2117_3103 : ReverseStar.ringCheck adjRow2117 orders2117_3103 = true := by decide +kernel
noncomputable def orders2118_3104 : Rules.Star.Rows := [[5, 6, 7, 22, 15], [4, 5, 14, 22, 17, 16, 20], [9, 10, 11, 18, 21, 20, 15, 17], [8, 9, 16, 15, 22], [11, 12, 13, 19, 21, 16], [0, 1, 21, 18, 13], [3, 4, 15, 16, 21, 23], [1, 23, 20, 16, 18, 19], [7, 8, 17, 15, 14], [1, 2, 3, 20, 21]]
theorem checkedRing2118_3104 : ReverseStar.ringCheck adjRow2118 orders2118_3104 = true := by decide +kernel
noncomputable def orders2119_3105 : Rules.Star.Rows := [[9, 10, 18, 16, 17, 19], [3, 4, 5, 17, 16, 21], [13, 23, 21, 15, 17, 14, 18, 22], [5, 6, 20, 19, 14, 16, 15], [10, 11, 22, 16, 14], [8, 9, 14, 17, 20], [6, 7, 8, 19, 17], [1, 2, 3, 15, 16, 23], [11, 12, 13, 16, 18], [0, 1, 21, 16, 13]]
theorem checkedRing2119_3105 : ReverseStar.ringCheck adjRow2119 orders2119_3105 = true := by decide +kernel
noncomputable def orders2120_3106 : Rules.Star.Rows := [[11, 15, 17, 18, 20, 19, 21, 16], [9, 17, 14, 11, 10], [11, 14, 21, 22, 23, 13, 12], [7, 18, 14, 15, 9, 8], [6, 20, 14, 17, 7], [3, 21, 14, 20, 5, 4], [5, 19, 14, 18, 6], [2, 22, 16, 14, 19, 3], [1, 23, 16, 21, 2], [0, 13, 16, 22, 1]]
theorem checkedRing2120_3106 : ReverseStar.ringCheck adjRow2120 orders2120_3106 = true := by decide +kernel
noncomputable def orders2121_3107 : Rules.Star.Rows := [[6, 7, 15, 18, 16, 23], [7, 8, 9, 18, 14], [4, 23, 14, 18, 19, 21], [11, 12, 13, 20, 22, 19, 18], [9, 10, 11, 17, 19, 16, 14, 15], [2, 21, 16, 18, 17, 22], [0, 1, 22, 17, 13], [2, 3, 4, 16, 19], [1, 2, 19, 17, 20], [4, 5, 6, 14, 16]]
theorem checkedRing2121_3107 : ReverseStar.ringCheck adjRow2121 orders2121_3107 = true := by decide +kernel
noncomputable def orders2122_3108 : Rules.Star.Rows := [[5, 6, 7, 15, 16], [7, 8, 22, 19, 20, 16, 14], [3, 4, 5, 14, 15, 20, 17, 18], [13, 23, 18, 16, 20, 21], [1, 2, 3, 16, 17, 23], [10, 11, 20, 15, 22], [11, 21, 17, 16, 15, 19], [11, 12, 13, 17, 20], [8, 9, 10, 19, 15], [0, 1, 18, 17, 13]]
theorem checkedRing2122_3108 : ReverseStar.ringCheck adjRow2122 orders2122_3108 = true := by decide +kernel
noncomputable def orders2123_3109 : Rules.Star.Rows := [[9, 10, 20, 19, 17, 18, 16], [6, 7, 16, 18, 22], [7, 8, 9, 14, 18, 15], [13, 23, 21, 18, 14, 19], [3, 4, 22, 15, 16, 14, 17, 21], [12, 13, 17, 14, 20], [10, 11, 12, 19, 14], [1, 2, 3, 18, 17, 23], [4, 5, 6, 15, 18], [0, 1, 21, 17, 13]]
theorem checkedRing2123_3109 : ReverseStar.ringCheck adjRow2123 orders2123_3109 = true := by decide +kernel
noncomputable def orders2124_3110 : Rules.Star.Rows := [[11, 12, 21, 19, 18, 16, 17, 15], [9, 10, 11, 14, 17], [6, 7, 8, 17, 14, 18], [8, 9, 15, 14, 16], [5, 6, 16, 14, 19], [4, 5, 18, 14, 21, 20], [2, 3, 4, 19, 21, 22], [12, 13, 23, 22, 20, 19, 14], [1, 2, 20, 21, 23], [0, 1, 22, 21, 13]]
theorem checkedRing2124_3110 : ReverseStar.ringCheck adjRow2124 orders2124_3110 = true := by decide +kernel
noncomputable def orders2125_3111 : Rules.Star.Rows := [[4, 20, 16, 15, 19, 21], [10, 18, 17, 19, 14, 16, 12, 11], [12, 15, 14, 20, 22, 23, 13], [7, 19, 15, 18, 8], [8, 17, 15, 10, 9], [6, 21, 14, 15, 17, 7], [2, 22, 16, 14, 4, 3], [4, 14, 19, 6, 5], [1, 23, 16, 20, 2], [0, 13, 16, 22, 1]]
theorem checkedRing2125_3111 : ReverseStar.ringCheck adjRow2125 orders2125_3111 = true := by decide +kernel
noncomputable def orders2127_3112 : Rules.Star.Rows := [[0, 1, 18, 21, 13], [8, 9, 23, 22, 19, 16], [6, 7, 8, 15, 19], [3, 4, 19, 18, 20], [1, 20, 17, 19, 22, 21, 14], [4, 5, 6, 16, 15, 22, 18, 17], [1, 2, 3, 17, 18], [11, 12, 13, 14, 18, 22], [11, 21, 18, 19, 15, 23], [9, 10, 11, 22, 15]]
theorem checkedRing2127_3112 : ReverseStar.ringCheck adjRow2127 orders2127_3112 = true := by decide +kernel
noncomputable def orders2128_3113 : Rules.Star.Rows := [[5, 6, 7, 16, 15, 18, 17], [9, 10, 18, 14, 16], [7, 8, 9, 15, 14], [4, 5, 14, 18, 19], [10, 11, 22, 20, 19, 17, 14, 15], [3, 4, 17, 18, 20, 21], [13, 23, 21, 19, 18, 22], [1, 2, 3, 19, 20, 23], [11, 12, 13, 20, 18], [0, 1, 21, 20, 13]]
theorem checkedRing2128_3113 : ReverseStar.ringCheck adjRow2128 orders2128_3113 = true := by decide +kernel
noncomputable def orders2129_3114 : Rules.Star.Rows := [[8, 9, 10, 17, 15], [6, 7, 8, 14, 17, 16, 18], [11, 12, 22, 20, 19, 18, 15, 17], [10, 11, 16, 15, 14], [5, 6, 15, 16, 19], [4, 5, 18, 16, 20], [3, 4, 19, 16, 22, 21], [1, 2, 3, 20, 22, 23], [12, 13, 23, 21, 20, 16], [0, 1, 21, 22, 13]]
theorem checkedRing2129_3114 : ReverseStar.ringCheck adjRow2129 orders2129_3114 = true := by decide +kernel
noncomputable def orders2130_3115 : Rules.Star.Rows := [[10, 11, 22, 20, 16], [1, 2, 20, 22, 23], [9, 10, 14, 20, 19], [7, 8, 9, 19, 18], [5, 6, 7, 17, 19, 21], [9, 16, 20, 21, 18, 17], [2, 3, 21, 19, 16, 14, 22, 15], [3, 4, 5, 18, 19, 20], [11, 12, 13, 23, 15, 20, 14], [0, 1, 15, 22, 13]]
theorem checkedRing2130_3115 : ReverseStar.ringCheck adjRow2130 orders2130_3115 = true := by decide +kernel
noncomputable def orders2133_3116 : Rules.Star.Rows := [[12, 13, 23, 21, 22, 15, 17], [8, 19, 16, 17, 14, 22, 20, 18], [10, 11, 17, 15, 19], [11, 12, 14, 15, 16], [6, 7, 8, 15, 20], [8, 9, 10, 16, 15], [4, 5, 6, 18, 15, 22], [1, 2, 3, 22, 14, 23], [3, 4, 20, 15, 14, 21], [0, 1, 21, 14, 13]]
theorem checkedRing2133_3116 : ReverseStar.ringCheck adjRow2133 orders2133_3116 = true := by decide +kernel
noncomputable def orders2134_3117 : Rules.Star.Rows := [[5, 6, 16, 22, 20], [7, 8, 9, 21, 16], [6, 7, 15, 21, 17, 22, 14], [11, 19, 18, 22, 16, 21], [0, 1, 22, 17, 19, 13], [11, 12, 13, 18, 17], [4, 5, 14, 22, 23], [9, 10, 11, 17, 16, 15], [1, 2, 23, 20, 14, 16, 17, 18], [2, 3, 4, 20, 22]]
theorem checkedRing2134_3117 : ReverseStar.ringCheck adjRow2134 orders2134_3117 = true := by decide +kernel
noncomputable def orders2136_3118 : Rules.Star.Rows := [[4, 5, 6, 16, 19], [1, 2, 3, 21, 18], [6, 7, 8, 17, 19, 14], [8, 9, 10, 20, 18, 19, 16], [1, 15, 21, 19, 17, 20, 22, 23], [4, 14, 16, 17, 18, 21], [10, 11, 22, 18, 17], [3, 4, 19, 18, 15], [11, 12, 13, 23, 18, 20], [0, 1, 18, 22, 13]]
theorem checkedRing2136_3118 : ReverseStar.ringCheck adjRow2136 orders2136_3118 = true := by decide +kernel
noncomputable def orders2137_3119 : Rules.Star.Rows := [[8, 9, 10, 21, 22, 20, 18, 15], [7, 8, 14, 18, 16], [5, 6, 7, 15, 18, 17], [3, 4, 5, 16, 18], [3, 17, 16, 15, 14, 20, 19], [1, 2, 3, 18, 20, 23], [13, 23, 19, 18, 14, 22], [10, 11, 12, 22, 14], [12, 13, 20, 14, 21], [0, 1, 19, 20, 13]]
theorem checkedRing2137_3119 : ReverseStar.ringCheck adjRow2137 orders2137_3119 = true := by decide +kernel
noncomputable def orders2138_3120 : Rules.Star.Rows := [[7, 8, 9, 20, 18], [12, 13, 22, 18, 16], [10, 11, 12, 15, 18, 20], [3, 4, 5, 19, 18, 22, 21], [7, 14, 20, 16, 15, 22, 17, 19], [5, 6, 7, 18, 17], [9, 10, 16, 18, 14], [1, 2, 3, 17, 22, 23], [13, 23, 21, 17, 18, 15], [0, 1, 21, 22, 13]]
theorem checkedRing2138_3120 : ReverseStar.ringCheck adjRow2138 orders2138_3120 = true := by decide +kernel
noncomputable def orders2139_3121 : Rules.Star.Rows := [[1, 2, 3, 15, 22, 23], [3, 20, 19, 17, 18, 16, 22, 14], [9, 10, 11, 21, 22, 15, 18], [6, 7, 8, 18, 15, 19], [8, 9, 16, 15, 17], [5, 6, 17, 15, 20], [3, 4, 5, 19, 15], [11, 12, 13, 22, 16], [13, 23, 14, 15, 16, 21], [0, 1, 14, 22, 13]]
theorem checkedRing2139_3121 : ReverseStar.ringCheck adjRow2139 orders2139_3121 = true := by decide +kernel
noncomputable def orders2141_3122 : Rules.Star.Rows := [[4, 5, 6, 18, 15], [4, 14, 18, 17, 16, 19, 22, 21], [11, 12, 19, 15, 17, 23], [7, 8, 9, 23, 16, 15, 18], [6, 7, 17, 15, 14], [12, 13, 20, 22, 15, 16], [0, 1, 22, 19, 13], [2, 3, 4, 15, 22], [1, 2, 21, 15, 19, 20], [9, 10, 11, 16, 17]]
theorem checkedRing2141_3122 : ReverseStar.ringCheck adjRow2141 orders2141_3122 = true := by decide +kernel
noncomputable def orders2142_3123 : Rules.Star.Rows := [[8, 9, 17, 16, 19], [1, 2, 3, 16, 22, 23], [3, 20, 18, 19, 14, 17, 22, 15], [9, 10, 11, 21, 22, 16, 14], [5, 6, 7, 19, 16, 20], [7, 8, 14, 16, 18], [3, 4, 5, 18, 16], [11, 12, 13, 22, 17], [13, 23, 15, 16, 17, 21], [0, 1, 15, 22, 13]]
theorem checkedRing2142_3123 : ReverseStar.ringCheck adjRow2142 orders2142_3123 = true := by decide +kernel
noncomputable def orders2143_3124 : Rules.Star.Rows := [[11, 12, 18, 19, 15], [9, 10, 11, 14, 19, 20], [5, 6, 7, 20, 19], [4, 5, 19, 18, 22], [12, 13, 23, 21, 22, 17, 19, 14], [5, 16, 20, 15, 14, 18, 17], [7, 8, 9, 15, 19, 16], [1, 2, 3, 22, 18, 23], [3, 4, 17, 18, 21], [0, 1, 21, 18, 13]]
theorem checkedRing2143_3124 : ReverseStar.ringCheck adjRow2143 orders2143_3124 = true := by decide +kernel
noncomputable def orders2144_3125 : Rules.Star.Rows := [[3, 4, 13, 14, 19, 18, 17, 16], [4, 5, 6, 14, 12], [6, 7, 8, 20, 19, 12, 13], [0, 1, 16, 17, 21, 11], [1, 2, 3, 12, 17, 15], [12, 18, 21, 15, 16], [10, 21, 17, 12, 19, 22], [12, 14, 20, 22, 18], [8, 9, 22, 19, 14], [10, 11, 15, 17, 18], [9, 10, 18, 19, 20]]
theorem checkedRing2144_3125 : ReverseStar.ringCheck adjRow2144 orders2144_3125 = true := by decide +kernel
noncomputable def orders2145_3126 : Rules.Star.Rows := [[3, 4, 17, 14, 22], [11, 12, 21, 22, 13, 17, 15], [10, 11, 14, 17, 18, 23], [7, 8, 23, 18, 19], [4, 5, 20, 19, 18, 15, 14, 13], [15, 17, 19, 16, 23], [7, 16, 18, 17, 20], [5, 6, 7, 19, 17], [0, 1, 22, 14, 12], [1, 2, 3, 13, 14, 21], [8, 9, 10, 15, 18, 16]]
theorem checkedRing2145_3126 : ReverseStar.ringCheck adjRow2145 orders2145_3126 = true := by decide +kernel
noncomputable def orders2146_3127 : Rules.Star.Rows := [[2, 3, 4, 22, 15, 14, 21, 17], [13, 15, 19, 18, 21], [6, 19, 14, 13, 22], [9, 10, 20, 17, 21], [1, 2, 13, 21, 16, 20, 23], [7, 8, 9, 21, 14, 19], [6, 7, 18, 14, 15], [10, 11, 12, 23, 17, 16], [9, 16, 17, 13, 14, 18], [4, 5, 6, 15, 13], [0, 1, 17, 20, 12]]
theorem checkedRing2146_3127 : ReverseStar.ringCheck adjRow2146 orders2146_3127 = true := by decide +kernel
noncomputable def orders2147_3128 : Rules.Star.Rows := [[2, 3, 4, 18, 19, 20, 21, 22], [9, 10, 17, 21, 20], [0, 1, 22, 16, 12], [10, 11, 12, 15, 22, 17], [10, 16, 22, 21, 14], [4, 5, 6, 23, 19, 13], [8, 20, 13, 18, 23], [8, 9, 14, 21, 13, 19], [13, 20, 14, 17, 22], [1, 2, 13, 21, 17, 16, 15], [6, 7, 8, 19, 18]]
theorem checkedRing2147_3128 : ReverseStar.ringCheck adjRow2147 orders2147_3128 = true := by decide +kernel
noncomputable def orders2148_3129 : Rules.Star.Rows := [[7, 8, 18, 20, 17, 16, 15, 19], [10, 11, 12, 21, 17, 20], [13, 16, 22, 23, 19], [2, 22, 15, 13, 17], [1, 2, 16, 13, 20, 14, 21], [8, 9, 10, 20, 13], [5, 6, 7, 13, 15, 23], [10, 14, 17, 13, 18], [0, 1, 17, 14, 12], [2, 3, 23, 15, 16], [3, 4, 5, 19, 15, 22]]
theorem checkedRing2148_3129 : ReverseStar.ringCheck adjRow2148 orders2148_3129 = true := by decide +kernel
noncomputable def orders2149_3130 : Rules.Star.Rows := [[15, 18, 23, 22, 21], [1, 19, 17, 16, 21, 22, 2], [6, 18, 13, 21, 7], [10, 20, 21, 14, 17], [10, 16, 14, 19, 12, 11], [5, 23, 13, 15, 6], [0, 12, 17, 14, 1], [8, 21, 16, 10, 9], [7, 15, 13, 22, 14, 16, 20, 8], [2, 14, 21, 13, 23, 3], [3, 22, 13, 18, 5, 4]]
theorem checkedRing2149_3130 : ReverseStar.ringCheck adjRow2149 orders2149_3130 = true := by decide +kernel
noncomputable def orders2150_3131 : Rules.Star.Rows := [[8, 9, 10, 22, 19, 20], [4, 5, 6, 20, 15], [3, 4, 14, 20, 19, 18, 17, 16], [3, 15, 17, 23, 21], [11, 12, 23, 16, 15, 18], [11, 17, 15, 19, 22], [13, 22, 18, 15, 20], [6, 7, 8, 13, 19, 15, 14], [1, 2, 3, 16, 23], [10, 11, 18, 19, 13], [0, 1, 21, 16, 17, 12]]
theorem checkedRing2150_3131 : ReverseStar.ringCheck adjRow2150 orders2150_3131 = true := by decide +kernel
noncomputable def orders2151_3132 : Rules.Star.Rows := [[7, 8, 19, 20, 16, 14, 15, 17], [1, 2, 3, 15, 13, 16, 23], [3, 4, 21, 17, 13, 14], [12, 23, 14, 13, 20, 22], [6, 7, 13, 15, 21], [10, 11, 22, 20, 19], [8, 9, 10, 18, 20, 13], [13, 19, 18, 22, 16], [4, 5, 6, 17, 15], [11, 12, 16, 20, 18], [0, 1, 14, 16, 12]]
theorem checkedRing2151_3132 : ReverseStar.ringCheck adjRow2151 orders2151_3132 = true := by decide +kernel
noncomputable def orders2152_3133 : Rules.Star.Rows := [[10, 20, 22, 21, 23], [2, 3, 4, 17, 18, 15, 22], [7, 16, 21, 22, 14, 18], [7, 8, 9, 23, 21, 15], [4, 5, 6, 18, 14], [6, 7, 15, 14, 17], [0, 1, 22, 20, 12], [10, 11, 12, 19, 22, 13], [13, 22, 15, 16, 23], [1, 2, 14, 15, 21, 13, 20, 19], [9, 10, 13, 21, 16]]
theorem checkedRing2152_3133 : ReverseStar.ringCheck adjRow2152 orders2152_3133 = true := by decide +kernel
noncomputable def orders2153_3134 : Rules.Star.Rows := [[7, 21, 14, 15, 17, 23], [3, 20, 15, 13, 21, 22, 4], [11, 16, 17, 13, 14, 20, 19, 12], [10, 18, 17, 15, 11], [13, 15, 16, 18, 23], [9, 23, 17, 16, 10], [0, 12, 15, 20, 1], [1, 19, 15, 14, 3, 2], [6, 22, 14, 13, 7], [4, 14, 21, 6, 5], [7, 13, 17, 18, 9, 8]]
theorem checkedRing2153_3134 : ReverseStar.ringCheck adjRow2153 orders2153_3134 = true := by decide +kernel
noncomputable def orders2154_3135 : Rules.Star.Rows := [[3, 4, 5, 18, 14, 20, 19, 22], [11, 20, 13, 18, 15], [9, 10, 11, 14, 18, 16], [8, 9, 15, 18, 17], [6, 7, 8, 16, 18], [5, 6, 17, 16, 15, 14, 13], [13, 20, 21, 23, 22], [11, 21, 19, 13, 14], [11, 12, 23, 19, 20], [1, 2, 3, 13, 19, 23], [0, 1, 22, 19, 21, 12]]
theorem checkedRing2154_3135 : ReverseStar.ringCheck adjRow2154 orders2154_3135 = true := by decide +kernel
noncomputable def orders2155_3136 : Rules.Star.Rows := [[14, 15, 21, 23, 22], [2, 20, 15, 13, 22], [8, 9, 10, 21, 13, 14, 20, 16], [7, 8, 15, 20, 17], [5, 6, 7, 16, 20, 18], [4, 5, 17, 20, 19], [2, 3, 4, 18, 20], [2, 19, 18, 17, 16, 15, 14], [10, 11, 12, 23, 13, 15], [1, 2, 14, 13, 23], [0, 1, 22, 13, 21, 12]]
theorem checkedRing2155_3136 : ReverseStar.ringCheck adjRow2155 orders2155_3136 = true := by decide +kernel
noncomputable def orders2156_3137 : Rules.Star.Rows := [[4, 5, 6, 16, 17, 18, 19, 20], [11, 12, 18, 17, 15], [10, 11, 14, 17, 16, 22], [6, 7, 8, 22, 15, 17, 13], [13, 16, 15, 14, 18], [12, 19, 13, 17, 14], [12, 23, 21, 20, 13, 18], [3, 4, 13, 19, 21], [1, 2, 3, 20, 19, 23], [8, 9, 10, 15, 16], [0, 1, 21, 19, 12]]
theorem checkedRing2156_3137 : ReverseStar.ringCheck adjRow2156 orders2156_3137 = true := by decide +kernel
noncomputable def orders2157_3138 : Rules.Star.Rows := [[14, 15, 22, 16, 19], [9, 18, 17, 15, 13, 19], [2, 3, 4, 21, 22, 13, 14, 17], [7, 8, 19, 13, 22], [1, 2, 15, 14, 18, 20, 23], [9, 10, 20, 17, 14], [8, 9, 14, 13, 16], [10, 11, 12, 23, 17, 18], [4, 5, 6, 22, 15], [6, 7, 16, 13, 15, 21], [0, 1, 17, 20, 12]]
theorem checkedRing2157_3138 : ReverseStar.ringCheck adjRow2157 orders2157_3138 = true := by decide +kernel
noncomputable def orders2158_3139 : Rules.Star.Rows := [[14, 15, 17, 22, 20], [4, 5, 6, 18, 15, 13, 20], [8, 9, 19, 16, 17, 13, 14, 18], [1, 17, 15, 19, 21, 23], [1, 22, 13, 15, 16], [6, 7, 8, 15, 14], [9, 10, 21, 16, 15], [2, 3, 4, 14, 13, 22], [10, 11, 12, 23, 16, 19], [1, 2, 20, 13, 17], [0, 1, 16, 21, 12]]
theorem checkedRing2158_3139 : ReverseStar.ringCheck adjRow2158 orders2158_3139 = true := by decide +kernel
noncomputable def orders2159_3140 : Rules.Star.Rows := [[9, 10, 11, 14, 17], [11, 12, 22, 15, 16, 17, 13], [1, 2, 3, 16, 14, 22], [3, 20, 17, 14, 15], [8, 9, 13, 14, 16, 20, 18, 19], [17, 20, 21, 23, 19], [6, 7, 8, 17, 18, 23], [3, 21, 18, 17, 16], [3, 4, 23, 18, 20], [0, 1, 15, 14, 12], [4, 5, 6, 19, 18, 21]]
theorem checkedRing2159_3140 : ReverseStar.ringCheck adjRow2159 orders2159_3140 = true := by decide +kernel
noncomputable def orders2160_3141 : Rules.Star.Rows := [[10, 11, 19, 17, 15], [6, 7, 23, 20, 16], [9, 10, 13, 17, 20, 23], [5, 6, 14, 20, 17], [4, 5, 16, 20, 15, 13, 19, 18], [3, 4, 17, 19, 22], [11, 12, 21, 22, 18, 17, 13], [14, 23, 15, 17, 16], [0, 1, 22, 19, 12], [1, 2, 3, 18, 19, 21], [7, 8, 9, 15, 20, 14]]
theorem checkedRing2160_3141 : ReverseStar.ringCheck adjRow2160 orders2160_3141 = true := by decide +kernel
noncomputable def orders2161_3142 : Rules.Star.Rows := [[4, 5, 16, 18, 19, 20, 14, 15], [11, 12, 22, 17, 15, 13, 20], [3, 4, 13, 14, 17], [5, 6, 7, 23, 18, 13], [1, 2, 3, 15, 14, 22], [13, 16, 23, 21, 19], [10, 20, 13, 18, 21], [10, 11, 14, 13, 19], [9, 10, 19, 18, 23], [0, 1, 17, 14, 12], [7, 8, 9, 21, 18, 16]]
theorem checkedRing2161_3142 : ReverseStar.ringCheck adjRow2161 orders2161_3142 = true := by decide +kernel
noncomputable def orders2162_3143 : Rules.Star.Rows := [[10, 15, 20, 18, 21], [10, 23, 16, 20, 14], [7, 17, 20, 15, 23, 8], [5, 20, 16, 7, 6], [3, 22, 24, 19, 21, 14, 20], [12, 21, 18, 24, 13], [3, 18, 14, 15, 16, 17, 5, 4], [10, 14, 18, 19, 12, 11], [1, 24, 18, 3, 2], [8, 16, 15, 10, 9], [0, 13, 19, 18, 22, 1]]
theorem checkedRing2162_3143 : ReverseStar.ringCheck adjRow2162 orders2162_3143 = true := by decide +kernel
noncomputable def orders2163_3144 : Rules.Star.Rows := [[12, 13, 22, 21, 17, 18], [9, 10, 23, 18, 17, 16], [7, 8, 9, 15, 17], [7, 16, 15, 18, 14, 21, 20, 19], [12, 14, 17, 15, 23], [6, 7, 17, 20, 24], [3, 4, 24, 19, 17, 21], [1, 2, 3, 20, 17, 14, 22], [0, 1, 21, 14, 13], [10, 11, 12, 18, 15], [4, 5, 6, 19, 20]]
theorem checkedRing2163_3144 : ReverseStar.ringCheck adjRow2163 orders2163_3144 = true := by decide +kernel
noncomputable def orders2164_3145 : Rules.Star.Rows := [[3, 4, 21, 15, 22, 23, 16], [11, 12, 22, 14, 21, 17], [1, 2, 3, 14, 23], [11, 15, 21, 18, 24], [8, 9, 24, 17, 21, 19], [7, 8, 18, 21, 20], [5, 6, 7, 19, 21], [4, 5, 20, 19, 18, 17, 15, 14], [12, 13, 23, 14, 15], [0, 1, 16, 14, 22, 13], [9, 10, 11, 17, 18]]
theorem checkedRing2164_3145 : ReverseStar.ringCheck adjRow2164 orders2164_3145 = true := by decide +kernel
noncomputable def orders2165_3146 : Rules.Star.Rows := [[2, 3, 4, 21, 20], [10, 16, 23, 17, 18], [10, 11, 22, 19, 23, 15], [6, 7, 8, 18, 15, 23], [8, 9, 10, 15, 17], [1, 2, 20, 23, 16, 22, 24], [2, 14, 21, 23, 19], [4, 5, 23, 20, 14], [11, 12, 13, 24, 19, 16], [5, 6, 17, 15, 16, 19, 20, 21], [0, 1, 19, 22, 13]]
theorem checkedRing2165_3146 : ReverseStar.ringCheck adjRow2165 orders2165_3146 = true := by decide +kernel
noncomputable def orders2166_3147 : Rules.Star.Rows := [[6, 7, 17, 23, 21, 16], [11, 12, 13, 24, 19, 20], [4, 5, 6, 14, 21], [7, 8, 9, 23, 14], [2, 3, 4, 21, 23, 19], [1, 2, 18, 23, 20, 15, 24], [11, 15, 19, 23, 22], [4, 16, 14, 23, 18], [9, 10, 11, 20, 23], [9, 22, 20, 19, 18, 21, 14, 17], [0, 1, 19, 15, 13]]
theorem checkedRing2166_3147 : ReverseStar.ringCheck adjRow2166 orders2166_3147 = true := by decide +kernel
noncomputable def orders2167_3148 : Rules.Star.Rows := [[6, 7, 8, 19, 22], [12, 13, 20, 16, 17], [8, 9, 10, 17, 15, 20, 18, 19], [10, 11, 12, 15, 16], [4, 22, 19, 16, 20, 21], [8, 16, 18, 22, 14], [13, 24, 23, 21, 18, 16, 15], [2, 3, 4, 18, 20, 23], [4, 5, 6, 14, 19, 18], [1, 2, 21, 20, 24], [0, 1, 23, 20, 13]]
theorem checkedRing2167_3148 : ReverseStar.ringCheck adjRow2167 orders2167_3148 = true := by decide +kernel
noncomputable def orders2168_3149 : Rules.Star.Rows := [[8, 9, 10, 22, 23, 17, 20, 21], [5, 6, 24, 21, 20], [1, 2, 3, 17, 23], [3, 4, 20, 14, 23, 16], [11, 12, 13, 19, 23, 22], [0, 1, 23, 18, 13], [4, 5, 15, 21, 14, 17], [8, 14, 20, 15, 24], [10, 11, 18, 23, 14], [1, 16, 17, 14, 22, 18, 19], [6, 7, 8, 21, 15]]
theorem checkedRing2168_3149 : ReverseStar.ringCheck adjRow2168 orders2168_3149 = true := by decide +kernel
noncomputable def orders2169_3150 : Rules.Star.Rows := [[3, 4, 17, 19, 20, 22], [10, 11, 12, 20, 19], [7, 8, 9, 21, 23], [4, 5, 18, 19, 14], [5, 6, 23, 21, 19, 17], [9, 10, 15, 20, 14, 17, 18, 21], [12, 13, 24, 22, 14, 19, 15], [9, 19, 18, 23, 16], [1, 2, 3, 14, 20, 24], [6, 7, 16, 21, 18], [0, 1, 22, 20, 13]]
theorem checkedRing2169_3150 : ReverseStar.ringCheck adjRow2169 orders2169_3150 = true := by decide +kernel
noncomputable def orders2170_3151 : Rules.Star.Rows := [[5, 6, 19, 15, 18], [10, 11, 21, 16, 18, 14, 19, 17], [13, 24, 22, 23, 18, 15, 21], [9, 10, 15, 19, 20], [5, 14, 15, 16, 23], [6, 7, 20, 17, 15, 14], [7, 8, 9, 17, 19], [11, 12, 13, 16, 15], [1, 2, 3, 23, 16, 24], [3, 4, 5, 18, 16, 22], [0, 1, 22, 16, 13]]
theorem checkedRing2170_3151 : ReverseStar.ringCheck adjRow2170 orders2170_3151 = true := by decide +kernel
noncomputable def orders2171_3152 : Rules.Star.Rows := [[3, 4, 20, 16, 22], [11, 12, 16, 20, 19, 17, 18, 21], [12, 13, 24, 22, 14, 20, 15], [6, 7, 18, 15, 19], [7, 8, 23, 21, 15, 17], [4, 5, 6, 17, 15, 20], [4, 19, 15, 16, 14], [10, 11, 15, 18, 23], [1, 2, 3, 14, 16, 24], [8, 9, 10, 21, 18], [0, 1, 22, 16, 13]]
theorem checkedRing2171_3152 : ReverseStar.ringCheck adjRow2171 orders2171_3152 = true := by decide +kernel
noncomputable def orders2172_3153 : Rules.Star.Rows := [[8, 9, 22, 23, 24], [2, 3, 16, 22, 17, 20], [3, 4, 21, 22, 15], [10, 11, 18, 19, 20, 15, 22], [11, 12, 13, 19, 17], [0, 1, 20, 17, 18, 13], [1, 2, 15, 17, 19], [4, 5, 23, 22, 16], [9, 10, 17, 15, 16, 21, 23, 14], [5, 6, 24, 14, 22, 21], [6, 7, 8, 14, 23]]
theorem checkedRing2172_3153 : ReverseStar.ringCheck adjRow2172 orders2172_3153 = true := by decide +kernel
noncomputable def orders2173_3154 : Rules.Star.Rows := [[3, 4, 17, 19, 20, 21, 15, 23], [1, 23, 14, 21, 16, 22], [11, 12, 13, 22, 15, 21], [4, 5, 6, 24, 18, 19, 14], [8, 9, 19, 17, 24], [9, 20, 14, 17, 18], [9, 10, 11, 21, 14, 19], [11, 16, 15, 14, 20], [0, 1, 15, 16, 13], [1, 2, 3, 14, 15], [6, 7, 8, 18, 17]]
theorem checkedRing2173_3154 : ReverseStar.ringCheck adjRow2173 orders2173_3154 = true := by decide +kernel
noncomputable def orders2174_3155 : Rules.Star.Rows := [[2, 21, 20, 19, 18, 16, 17, 23], [10, 11, 22, 23, 17], [7, 8, 9, 17, 14, 18], [9, 10, 15, 23, 14, 16], [6, 7, 16, 14, 19], [5, 6, 18, 14, 20], [4, 5, 19, 14, 21], [2, 3, 4, 20, 14], [11, 12, 13, 24, 23, 15], [1, 2, 14, 17, 15, 22, 24], [0, 1, 23, 22, 13]]
theorem checkedRing2174_3155 : ReverseStar.ringCheck adjRow2174 orders2174_3155 = true := by decide +kernel
noncomputable def orders2175_3156 : Rules.Star.Rows := [[9, 10, 18, 17, 16], [7, 8, 9, 15, 17], [2, 21, 20, 7, 16, 15, 18, 24], [10, 11, 19, 24, 17, 15], [11, 12, 13, 23, 24, 18], [6, 7, 17, 21, 22], [2, 3, 4, 22, 20, 17], [4, 5, 6, 20, 21], [13, 14, 25, 24, 19], [1, 2, 17, 18, 19, 23, 25], [0, 1, 24, 23, 14]]
theorem checkedRing2175_3156 : ReverseStar.ringCheck adjRow2175 orders2175_3156 = true := by decide +kernel
end DFlat.Cartwheel.Cover
