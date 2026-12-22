import ReverseStar
import AdjProbeRows35
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders2255_3220 : Rules.Star.Rows := [[8, 9, 23, 15, 22, 20, 21], [14, 23, 18, 24, 19, 22], [2, 3, 20, 22, 19], [5, 6, 7, 21, 20], [11, 12, 13, 24, 15, 23], [1, 2, 16, 22, 15, 24], [3, 4, 5, 17, 21, 14, 22, 16], [7, 8, 14, 20, 17], [14, 15, 19, 16, 20], [9, 10, 11, 18, 15, 14], [0, 1, 19, 15, 18, 13]]
theorem checkedRing2255_3220 : ReverseStar.ringCheck adjRow2255 orders2255_3220 = true := by decide +kernel
noncomputable def orders2272_3221 : Rules.Star.Rows := [[14, 15, 16, 18, 17], [6, 7, 8, 15, 14], [4, 5, 6, 13, 15, 12, 17], [8, 16, 12, 14, 13], [8, 9, 18, 12, 15], [2, 3, 4, 14, 12, 18, 19], [9, 10, 11, 20, 19, 17, 12, 16], [1, 2, 17, 18, 20], [0, 1, 19, 18, 11]]
theorem checkedRing2272_3221 : ReverseStar.ringCheck adjRow2272 orders2272_3221 = true := by decide +kernel
noncomputable def orders2277_3222 : Rules.Star.Rows := [[3, 4, 5, 20, 19], [10, 11, 12, 21, 17, 18, 15, 16], [7, 8, 16, 14, 18], [8, 9, 10, 14, 15], [1, 19, 18, 14, 21], [6, 7, 15, 14, 17, 19, 20], [1, 2, 3, 13, 20, 18, 17], [5, 6, 18, 19, 13], [0, 1, 17, 14, 12]]
theorem checkedRing2277_3222 : ReverseStar.ringCheck adjRow2277 orders2277_3222 = true := by decide +kernel
noncomputable def orders2282_3223 : Rules.Star.Rows := [[4, 5, 19, 17, 21], [0, 1, 17, 18, 12], [9, 10, 18, 16, 20], [6, 7, 20, 15, 18, 17, 19], [1, 2, 21, 13, 19, 16, 18, 14], [10, 11, 12, 14, 17, 16, 15], [5, 6, 16, 17, 13], [7, 8, 9, 15, 16], [2, 3, 4, 13, 17]]
theorem checkedRing2282_3223 : ReverseStar.ringCheck adjRow2282 orders2282_3223 = true := by decide +kernel
noncomputable def orders2283_3224 : Rules.Star.Rows := [[11, 12, 18, 16, 17, 15, 19, 21], [4, 5, 17, 16, 20], [7, 8, 19, 13, 17], [1, 2, 20, 14, 17, 13, 18], [5, 6, 7, 15, 13, 16, 14], [0, 1, 16, 13, 12], [8, 9, 21, 13, 15], [2, 3, 4, 14, 16], [9, 10, 11, 13, 19]]
theorem checkedRing2283_3224 : ReverseStar.ringCheck adjRow2283 orders2283_3224 = true := by decide +kernel
noncomputable def orders2284_3225 : Rules.Star.Rows := [[10, 11, 15, 19, 14], [9, 10, 13, 19, 20], [11, 12, 21, 19, 13], [2, 3, 4, 18, 17, 20, 19], [6, 7, 20, 16, 18], [4, 5, 6, 17, 16], [1, 2, 16, 20, 14, 13, 15, 21], [7, 8, 9, 14, 19, 16, 17], [0, 1, 19, 15, 12]]
theorem checkedRing2284_3225 : ReverseStar.ringCheck adjRow2284 orders2284_3225 = true := by decide +kernel
noncomputable def orders2285_3226 : Rules.Star.Rows := [[8, 9, 14, 18, 20], [9, 10, 15, 18, 13], [10, 16, 19, 18, 14], [10, 11, 12, 21, 17, 19, 15], [1, 2, 19, 16, 21], [4, 5, 6, 20, 13, 14, 15, 19], [2, 3, 4, 18, 15, 16, 17], [6, 7, 8, 13, 18], [0, 1, 17, 16, 12]]
theorem checkedRing2285_3226 : ReverseStar.ringCheck adjRow2285 orders2285_3226 = true := by decide +kernel
noncomputable def orders2288_3227 : Rules.Star.Rows := [[5, 6, 7, 16, 14], [1, 2, 3, 14, 15, 18, 17, 20], [3, 4, 5, 12, 16, 15, 13], [13, 14, 16, 19, 18], [7, 8, 21, 19, 15, 14, 12], [10, 11, 20, 13, 18], [10, 17, 13, 15, 19], [10, 18, 15, 16, 21], [0, 1, 13, 17, 11], [8, 9, 10, 19, 16]]
theorem checkedRing2288_3227 : ReverseStar.ringCheck adjRow2288 orders2288_3227 = true := by decide +kernel
noncomputable def orders2290_3228 : Rules.Star.Rows := [[3, 4, 16, 18, 14, 17, 15], [10, 21, 14, 18, 20], [12, 18, 13, 21, 17], [1, 2, 3, 12, 17], [4, 5, 6, 18, 12], [0, 1, 15, 12, 14, 21, 11], [6, 7, 19, 20, 13, 14, 12, 16], [7, 8, 9, 20, 18], [9, 10, 13, 18, 19], [10, 11, 17, 14, 13]]
theorem checkedRing2290_3228 : ReverseStar.ringCheck adjRow2290 orders2290_3228 = true := by decide +kernel
noncomputable def orders2291_3229 : Rules.Star.Rows := [[5, 6, 7, 18, 14], [3, 4, 5, 13, 18, 19, 17], [10, 11, 12, 22, 21, 18, 16, 20], [7, 8, 20, 15, 18], [1, 2, 3, 14, 19], [7, 16, 15, 21, 19, 14, 13], [1, 17, 14, 18, 21], [8, 9, 10, 15, 16], [1, 19, 18, 15, 22], [0, 1, 21, 15, 12]]
theorem checkedRing2291_3229 : ReverseStar.ringCheck adjRow2291 orders2291_3229 = true := by decide +kernel
noncomputable def orders2292_3230 : Rules.Star.Rows := [[10, 11, 12, 22, 21, 18, 14, 17], [7, 8, 17, 13, 18], [4, 5, 6, 18, 16, 20, 19], [1, 20, 15, 18, 21], [8, 9, 10, 13, 14], [6, 7, 14, 13, 21, 16, 15], [2, 3, 4, 15, 20], [1, 2, 19, 15, 16], [1, 16, 18, 13, 22], [0, 1, 21, 13, 12]]
theorem checkedRing2292_3230 : ReverseStar.ringCheck adjRow2292 orders2292_3230 = true := by decide +kernel
noncomputable def orders2298_3231 : Rules.Star.Rows := [[6, 7, 8, 22, 16], [3, 4, 5, 16, 23], [5, 6, 14, 22, 18, 21, 23, 15], [1, 2, 19, 20, 24], [9, 10, 21, 16, 22], [2, 3, 23, 20, 17], [11, 12, 13, 24, 17, 19, 23], [10, 11, 23, 16, 18], [8, 9, 18, 16, 14], [3, 15, 16, 21, 11, 20, 19], [0, 1, 17, 20, 13]]
theorem checkedRing2298_3231 : ReverseStar.ringCheck adjRow2298 orders2298_3231 = true := by decide +kernel
noncomputable def orders2299_3232 : Rules.Star.Rows := [[3, 16, 20, 11, 18, 19, 21], [1, 17, 20, 16, 2], [2, 15, 20, 14, 3], [0, 13, 20, 15, 1], [10, 24, 19, 14, 11], [7, 22, 23, 21, 14, 18, 24, 8], [11, 14, 16, 15, 17, 13, 12], [3, 14, 19, 23, 4], [5, 23, 19, 7, 6], [4, 21, 19, 22, 5], [8, 19, 18, 10, 9]]
theorem checkedRing2299_3232 : ReverseStar.ringCheck adjRow2299 orders2299_3232 = true := by decide +kernel
noncomputable def orders2300_3233 : Rules.Star.Rows := [[6, 7, 23, 20, 19], [4, 5, 18, 16, 21], [1, 2, 21, 15, 18, 17, 24], [12, 13, 24, 16, 18], [5, 19, 20, 12, 17, 16, 15], [5, 6, 14, 20, 18], [10, 11, 12, 18, 19, 14, 23, 22], [2, 3, 4, 15, 16], [8, 9, 10, 20, 23], [7, 8, 22, 20, 14], [0, 1, 16, 17, 13]]
theorem checkedRing2300_3233 : ReverseStar.ringCheck adjRow2300 orders2300_3233 = true := by decide +kernel
noncomputable def orders2302_3234 : Rules.Star.Rows := [[7, 8, 9, 14, 15], [9, 10, 19, 16, 17, 15, 13], [7, 13, 14, 17, 18], [14, 19, 20, 21, 17], [3, 4, 5, 18, 15, 14, 16, 21], [5, 6, 7, 15, 17], [10, 11, 12, 22, 20, 16, 14], [1, 2, 21, 16, 19, 22], [2, 3, 17, 16, 20], [0, 1, 20, 19, 12]]
theorem checkedRing2302_3234 : ReverseStar.ringCheck adjRow2302 orders2302_3234 = true := by decide +kernel
noncomputable def orders2303_3235 : Rules.Star.Rows := [[1, 2, 3, 18, 14], [1, 13, 18, 15, 22], [10, 11, 12, 22, 14, 18, 16, 20], [15, 18, 17, 21, 20], [5, 6, 7, 21, 16, 18, 19], [3, 19, 17, 16, 15, 14, 13], [3, 4, 5, 17, 18], [9, 10, 15, 16, 21], [7, 8, 9, 20, 16, 17], [0, 1, 14, 15, 12]]
theorem checkedRing2303_3235 : ReverseStar.ringCheck adjRow2303 orders2303_3235 = true := by decide +kernel
noncomputable def orders2240_3236 : Rules.Star.Rows := [[1, 24, 17, 18, 19, 25], [8, 9, 10, 20, 23], [3, 4, 22, 21, 20, 18, 15, 24], [11, 12, 19, 15, 17, 20], [12, 13, 14, 25, 15, 18], [10, 11, 18, 17, 21, 23, 16], [6, 23, 20, 17, 22], [4, 5, 6, 21, 17], [6, 7, 8, 16, 20, 21], [1, 2, 3, 17, 15], [0, 1, 15, 19, 14]]
theorem checkedRing2240_3236 : ReverseStar.ringCheck adjRow2240 orders2240_3236 = true := by decide +kernel
noncomputable def orders2241_3237 : Rules.Star.Rows := [[12, 13, 14, 25, 24, 21, 18], [9, 10, 22, 18, 21, 17], [7, 8, 9, 16, 21, 19], [12, 15, 21, 16, 22], [6, 7, 17, 21, 20, 23], [2, 3, 4, 23, 19, 21], [2, 20, 19, 17, 16, 18, 15, 24], [10, 11, 12, 18, 16], [4, 5, 6, 19, 20], [1, 2, 21, 15, 25], [0, 1, 24, 15, 14]]
theorem checkedRing2241_3237 : ReverseStar.ringCheck adjRow2241 orders2241_3237 = true := by decide +kernel
noncomputable def orders2242_3238 : Rules.Star.Rows := [[3, 4, 19, 20, 16, 22, 21, 18], [9, 10, 17, 22, 15, 20], [10, 11, 12, 22, 16], [3, 15, 21, 25, 23], [4, 5, 6, 24, 20, 15], [8, 9, 16, 15, 19, 24], [12, 13, 14, 25, 18, 15, 22], [12, 21, 15, 16, 17], [1, 2, 3, 18, 25], [6, 7, 8, 20, 19], [0, 1, 23, 18, 21, 14]]
theorem checkedRing2242_3238 : ReverseStar.ringCheck adjRow2242 orders2242_3238 = true := by decide +kernel
noncomputable def orders2243_3239 : Rules.Star.Rows := [[13, 18, 16, 19, 23], [7, 8, 21, 19, 15, 18, 22, 20], [1, 2, 3, 22, 18, 24], [13, 14, 24, 17, 22, 16, 15], [10, 11, 23, 15, 16, 21], [5, 6, 7, 16, 22, 25], [8, 9, 10, 19, 16], [3, 25, 20, 16, 18, 17], [11, 12, 13, 15, 19], [0, 1, 17, 18, 14], [3, 4, 5, 20, 22]]
theorem checkedRing2243_3239 : ReverseStar.ringCheck adjRow2243 orders2243_3239 = true := by decide +kernel
noncomputable def orders2244_3240 : Rules.Star.Rows := [[8, 9, 10, 25, 16, 21], [12, 22, 18, 21, 15, 25], [3, 4, 5, 20, 19], [1, 23, 19, 21, 16, 22, 24], [3, 17, 20, 21, 18, 23], [5, 6, 21, 19, 17], [6, 7, 8, 15, 16, 18, 19, 20], [12, 13, 14, 24, 18, 16], [1, 2, 3, 19, 18], [0, 1, 18, 22, 14], [10, 11, 12, 16, 15]]
theorem checkedRing2244_3240 : ReverseStar.ringCheck adjRow2244 orders2244_3240 = true := by decide +kernel
noncomputable def orders2245_3241 : Rules.Star.Rows := [[11, 12, 22, 20, 19, 18, 17, 16], [10, 11, 15, 17, 25], [7, 8, 25, 16, 15, 18], [5, 6, 7, 17, 15, 19], [5, 18, 15, 20, 21], [14, 23, 24, 21, 19, 15, 22], [3, 4, 5, 19, 20, 24], [12, 13, 14, 20, 15], [0, 1, 24, 20, 14], [1, 2, 3, 21, 20, 23], [8, 9, 10, 16, 17]]
theorem checkedRing2245_3241 : ReverseStar.ringCheck adjRow2245 orders2245_3241 = true := by decide +kernel
noncomputable def orders2246_3242 : Rules.Star.Rows := [[12, 13, 14, 18, 19, 16], [10, 11, 12, 15, 19, 23], [4, 5, 20, 19, 18, 22], [14, 25, 24, 22, 17, 19, 15], [8, 23, 16, 15, 18, 17, 20, 21], [5, 6, 21, 19, 17], [6, 7, 8, 19, 20], [2, 3, 4, 17, 18, 24], [8, 9, 10, 16, 19], [1, 2, 22, 18, 25], [0, 1, 24, 18, 14]]
theorem checkedRing2246_3242 : ReverseStar.ringCheck adjRow2246 orders2246_3242 = true := by decide +kernel
noncomputable def orders2247_3243 : Rules.Star.Rows := [[12, 24, 20, 21, 16, 25], [8, 9, 10, 25, 15, 21], [6, 7, 8, 21, 18], [4, 5, 6, 17, 21, 19], [3, 4, 18, 21, 22], [1, 2, 22, 21, 15, 24, 23], [8, 16, 15, 20, 22, 19, 18, 17], [2, 3, 19, 21, 20], [0, 1, 20, 24, 14], [12, 13, 14, 23, 20, 15], [10, 11, 12, 15, 16]]
theorem checkedRing2247_3243 : ReverseStar.ringCheck adjRow2247 orders2247_3243 = true := by decide +kernel
noncomputable def orders2248_3244 : Rules.Star.Rows := [[17, 18, 19, 23, 24], [1, 2, 24, 16, 25], [11, 12, 13, 25, 15, 24], [14, 24, 20, 21, 18], [6, 19, 14, 17, 21], [6, 7, 22, 23, 14, 18], [2, 3, 4, 21, 17, 24], [4, 5, 6, 18, 17, 20], [7, 8, 9, 23, 19], [9, 10, 11, 24, 14, 19, 22], [2, 20, 17, 14, 23, 11, 16, 15], [0, 1, 15, 16, 13]]
theorem checkedRing2248_3244 : ReverseStar.ringCheck adjRow2248 orders2248_3244 = true := by decide +kernel
noncomputable def orders2249_3245 : Rules.Star.Rows := [[5, 6, 7, 21, 16], [3, 16, 20, 9, 19, 18, 17, 22], [3, 4, 5, 14, 21, 20, 15], [15, 18, 23, 25, 22], [15, 19, 24, 23, 17], [9, 10, 11, 24, 18, 15], [8, 9, 15, 16, 21], [7, 8, 20, 16, 14], [1, 2, 3, 15, 17, 25], [13, 25, 17, 18, 24], [11, 12, 13, 23, 18, 19], [0, 1, 22, 17, 23, 13]]
theorem checkedRing2249_3245 : ReverseStar.ringCheck adjRow2249 orders2249_3245 = true := by decide +kernel
noncomputable def orders2250_3246 : Rules.Star.Rows := [[7, 23, 22, 21, 16, 24, 17, 25], [1, 26, 20, 24, 15, 21, 2], [11, 19, 25, 15, 24], [4, 22, 23, 6, 5], [9, 25, 17, 11, 10], [12, 24, 16, 26, 14, 13], [2, 16, 15, 22, 4, 3], [4, 21, 15, 23, 18], [6, 18, 22, 15, 7], [11, 17, 15, 16, 20, 12], [7, 15, 17, 19, 9, 8], [0, 14, 20, 16, 1]]
theorem checkedRing2250_3246 : ReverseStar.ringCheck adjRow2250 orders2250_3246 = true := by decide +kernel
noncomputable def orders2251_3247 : Rules.Star.Rows := [[1, 2, 3, 24, 26], [4, 21, 20, 19, 10, 17, 18, 24], [10, 11, 12, 18, 16], [12, 22, 24, 16, 17], [8, 9, 10, 16, 20, 23], [16, 21, 25, 23, 19], [4, 5, 6, 25, 20, 16], [12, 13, 14, 26, 24, 18], [7, 8, 19, 20, 25], [3, 4, 16, 18, 22, 26, 15], [6, 7, 23, 20, 21], [0, 1, 15, 24, 22, 14]]
theorem checkedRing2251_3247 : ReverseStar.ringCheck adjRow2251 orders2251_3247 = true := by decide +kernel
noncomputable def orders2252_3248 : Rules.Star.Rows := [[1, 2, 3, 24, 26], [4, 19, 20, 21, 10, 18, 17, 24], [12, 22, 24, 16, 18], [10, 11, 12, 17, 16], [4, 5, 6, 25, 20, 16], [16, 19, 25, 23, 21], [9, 10, 16, 20, 23], [12, 13, 14, 26, 24, 17], [8, 9, 21, 20, 25], [3, 4, 16, 17, 22, 26, 15], [6, 7, 8, 23, 20, 19], [0, 1, 15, 24, 22, 14]]
theorem checkedRing2252_3248 : ReverseStar.ringCheck adjRow2252 orders2252_3248 = true := by decide +kernel
noncomputable def orders2253_3249 : Rules.Star.Rows := [[7, 8, 9, 19, 23, 24], [11, 12, 13, 17, 18], [13, 22, 19, 18, 16], [10, 11, 16, 17, 19], [9, 10, 18, 17, 22, 21, 23, 15], [1, 2, 3, 21, 22, 26], [3, 25, 23, 19, 22, 20], [13, 14, 26, 20, 21, 19, 17], [5, 24, 15, 19, 21, 25], [5, 6, 7, 15, 23], [3, 4, 5, 23, 21], [0, 1, 20, 22, 14]]
theorem checkedRing2253_3249 : ReverseStar.ringCheck adjRow2253 orders2253_3249 = true := by decide +kernel
noncomputable def orders2254_3250 : Rules.Star.Rows := [[2, 3, 23, 18, 16], [1, 2, 15, 18, 17, 24], [12, 13, 14, 24, 16, 18, 19], [15, 23, 22, 21, 20, 19, 17, 16], [10, 11, 12, 17, 18, 20], [8, 9, 10, 19, 18, 21], [7, 8, 20, 18, 22], [5, 6, 7, 21, 18, 23], [3, 4, 5, 22, 18, 15], [0, 1, 16, 17, 14]]
theorem checkedRing2254_3250 : ReverseStar.ringCheck adjRow2254 orders2254_3250 = true := by decide +kernel
noncomputable def orders2256_3251 : Rules.Star.Rows := [[5, 6, 7, 16, 18, 21], [7, 8, 9, 19, 20, 17, 18, 15], [13, 14, 24, 18, 16, 20], [15, 16, 17, 24, 25, 23, 21], [9, 10, 11, 22, 20, 16], [13, 17, 16, 19, 22], [3, 4, 5, 15, 18, 23], [11, 12, 13, 20, 19], [2, 3, 21, 18, 25], [0, 1, 25, 18, 17, 14], [1, 2, 23, 18, 24]]
theorem checkedRing2256_3251 : ReverseStar.ringCheck adjRow2256 orders2256_3251 = true := by decide +kernel
noncomputable def orders2257_3252 : Rules.Star.Rows := [[14, 16, 19, 18, 22, 25, 24], [13, 23, 21, 19, 15, 14], [9, 20, 21, 23, 11, 10], [4, 22, 15, 19, 6, 5], [6, 18, 15, 16, 21, 20, 8, 7], [8, 19, 21, 17, 9], [16, 23, 17, 20, 19], [2, 25, 15, 18, 4, 3], [11, 17, 21, 16, 13, 12], [0, 14, 15, 25, 1], [1, 24, 15, 22, 2]]
theorem checkedRing2257_3252 : ReverseStar.ringCheck adjRow2257 orders2257_3252 = true := by decide +kernel
noncomputable def orders2258_3253 : Rules.Star.Rows := [[11, 12, 13, 25, 16, 20], [15, 25, 24, 23, 18, 20], [7, 8, 9, 20, 19, 22], [2, 3, 19, 20, 16, 23], [3, 4, 21, 22, 17, 20, 18], [9, 10, 11, 15, 16, 18, 19, 17], [4, 5, 6, 22, 19], [6, 7, 17, 19, 21], [1, 2, 18, 16, 24], [0, 1, 23, 16, 25, 14], [13, 14, 24, 16, 15]]
theorem checkedRing2258_3253 : ReverseStar.ringCheck adjRow2258 orders2258_3253 = true := by decide +kernel
noncomputable def orders2259_3254 : Rules.Star.Rows := [[7, 8, 9, 24, 18, 16], [6, 7, 15, 18, 17], [4, 5, 6, 16, 18], [3, 4, 17, 16, 15, 24, 23, 22], [12, 13, 25, 23, 21], [0, 1, 22, 23, 25, 14], [10, 11, 12, 19, 23, 24], [1, 2, 3, 18, 23, 20], [18, 24, 21, 19, 25, 20, 22], [9, 10, 21, 23, 18, 15], [13, 14, 20, 23, 19]]
theorem checkedRing2259_3254 : ReverseStar.ringCheck adjRow2259 orders2259_3254 = true := by decide +kernel
noncomputable def orders2260_3255 : Rules.Star.Rows := [[4, 5, 16, 17, 22, 23], [5, 6, 24, 17, 15], [15, 16, 24, 21, 22], [12, 13, 14, 25, 20, 19], [10, 11, 12, 18, 20], [9, 10, 19, 18, 25, 22, 21], [8, 9, 20, 22, 17, 24], [1, 2, 23, 15, 17, 21, 20, 25], [2, 3, 4, 15, 22], [6, 7, 8, 21, 17, 16], [0, 1, 22, 20, 18, 14]]
theorem checkedRing2260_3255 : ReverseStar.ringCheck adjRow2260 orders2260_3255 = true := by decide +kernel
noncomputable def orders2261_3256 : Rules.Star.Rows := [[9, 10, 19, 24, 23, 22], [3, 4, 5, 23, 17, 20], [1, 20, 16, 23, 24, 18], [0, 1, 17, 24, 25, 14], [10, 11, 12, 21, 24, 15], [1, 2, 3, 16, 17], [12, 13, 25, 24, 19], [7, 8, 9, 15, 23], [5, 6, 7, 22, 15, 24, 17, 16], [15, 19, 21, 25, 18, 17, 23], [13, 14, 18, 24, 21]]
theorem checkedRing2261_3256 : ReverseStar.ringCheck adjRow2261 orders2261_3256 = true := by decide +kernel
noncomputable def orders2262_3257 : Rules.Star.Rows := [[1, 2, 23, 16, 24], [15, 23, 19, 17, 20, 22, 24], [7, 8, 9, 21, 20, 16, 19, 18], [5, 6, 7, 17, 19, 25], [3, 25, 18, 17, 16, 23], [11, 12, 22, 16, 17, 21], [9, 10, 11, 20, 17], [12, 13, 14, 24, 16, 20], [2, 3, 19, 16, 15], [0, 1, 15, 16, 22, 14], [3, 4, 5, 18, 19]]
theorem checkedRing2262_3257 : ReverseStar.ringCheck adjRow2262 orders2262_3257 = true := by decide +kernel
noncomputable def orders2263_3258 : Rules.Star.Rows := [[12, 13, 14, 22, 16, 20], [15, 22, 26, 25, 23, 18, 20], [7, 8, 24, 21, 19], [5, 6, 19, 20, 16, 23], [6, 7, 17, 21, 20, 18], [10, 11, 12, 15, 16, 18, 19, 21], [10, 20, 19, 17, 24], [0, 1, 26, 16, 15, 14], [3, 4, 5, 18, 16, 25], [8, 9, 10, 21, 17], [2, 3, 23, 16, 26], [1, 2, 25, 16, 22]]
theorem checkedRing2263_3258 : ReverseStar.ringCheck adjRow2263 orders2263_3258 = true := by decide +kernel
noncomputable def orders2264_3259 : Rules.Star.Rows := [[1, 2, 3, 19, 25], [4, 5, 6, 23, 17, 19], [11, 20, 18, 19, 16, 23, 22, 21], [13, 14, 25, 19, 17, 20], [3, 4, 16, 17, 18, 25, 15], [11, 12, 13, 18, 17], [9, 10, 11, 17, 22, 26], [17, 23, 24, 26, 21], [6, 7, 24, 22, 17, 16], [7, 8, 26, 22, 23], [0, 1, 15, 19, 18, 14], [8, 9, 21, 22, 24]]
theorem checkedRing2264_3259 : ReverseStar.ringCheck adjRow2264 orders2264_3259 = true := by decide +kernel
noncomputable def orders2265_3260 : Rules.Star.Rows := [[0, 1, 22, 20, 14], [5, 6, 7, 23, 17, 26], [16, 23, 21, 24, 26], [12, 20, 22, 23, 19, 25], [8, 9, 10, 25, 18, 23], [12, 13, 14, 15, 22, 18], [2, 24, 17, 23, 22], [1, 2, 21, 23, 18, 20, 15], [7, 8, 19, 18, 22, 21, 17, 16], [2, 3, 26, 17, 21], [10, 11, 12, 18, 19], [3, 4, 5, 16, 17, 24]]
theorem checkedRing2265_3260 : ReverseStar.ringCheck adjRow2265 orders2265_3260 = true := by decide +kernel
noncomputable def orders2266_3261 : Rules.Star.Rows := [[13, 22, 21, 18, 25], [3, 24, 18, 21, 5, 4], [6, 21, 23, 8, 7], [15, 21, 16, 24, 26, 25], [9, 23, 20, 11, 10], [11, 19, 23, 22, 13, 12], [5, 16, 18, 15, 22, 23, 17, 6], [13, 20, 23, 21, 15], [8, 17, 21, 22, 20, 19, 9], [1, 26, 18, 16, 3, 2], [13, 15, 18, 26, 14], [0, 14, 25, 18, 24, 1]]
theorem checkedRing2266_3261 : ReverseStar.ringCheck adjRow2266 orders2266_3261 = true := by decide +kernel
noncomputable def orders2267_3262 : Rules.Star.Rows := [[8, 9, 10, 21, 17, 24], [12, 18, 24, 16, 21], [12, 13, 19, 26, 24, 17], [13, 14, 15, 27, 26, 18], [5, 6, 7, 23, 22], [10, 11, 12, 17, 16], [4, 5, 20, 23, 24, 25], [7, 8, 24, 22, 20], [8, 16, 17, 18, 26, 25, 22, 23], [2, 3, 4, 22, 24, 26], [1, 2, 25, 24, 18, 19, 27], [0, 1, 26, 19, 15]]
theorem checkedRing2267_3262 : ReverseStar.ringCheck adjRow2267 orders2267_3262 = true := by decide +kernel
noncomputable def orders2268_3263 : Rules.Star.Rows := [[3, 4, 5, 18, 22], [11, 12, 13, 23, 20, 25], [5, 6, 19, 20, 22, 16], [6, 7, 24, 20, 18], [17, 23, 21, 22, 18, 19, 24, 25], [1, 2, 22, 20, 23, 26], [2, 3, 16, 18, 20, 21], [13, 14, 15, 26, 21, 20, 17], [7, 8, 9, 25, 20, 19], [9, 10, 11, 17, 20, 24], [0, 1, 21, 23, 15]]
theorem checkedRing2268_3263 : ReverseStar.ringCheck adjRow2268 orders2268_3263 = true := by decide +kernel
noncomputable def orders2269_3264 : Rules.Star.Rows := [[8, 9, 20, 21, 23], [4, 5, 6, 23, 18, 25], [15, 26, 27, 25, 17, 23, 22], [12, 13, 14, 22, 21, 24], [9, 10, 24, 21, 16], [16, 20, 24, 19, 22, 23], [14, 15, 18, 23, 21, 19], [6, 7, 8, 16, 21, 22, 18, 17], [10, 11, 12, 19, 21, 20], [2, 3, 4, 17, 18, 27], [0, 1, 27, 18, 15], [1, 2, 25, 18, 26]]
theorem checkedRing2269_3264 : ReverseStar.ringCheck adjRow2269 orders2269_3264 = true := by decide +kernel
noncomputable def orders2270_3265 : Rules.Star.Rows := [[8, 9, 24, 20, 22, 17], [6, 7, 8, 16, 22], [14, 15, 27, 26, 21, 22, 19], [13, 14, 18, 22, 20, 23], [16, 24, 25, 23, 19, 22], [3, 4, 5, 22, 18, 26], [5, 6, 17, 16, 20, 19, 18, 21], [12, 13, 19, 20, 25], [9, 10, 25, 20, 16], [10, 11, 12, 23, 20, 24], [1, 2, 3, 21, 18, 27], [0, 1, 26, 18, 15]]
theorem checkedRing2270_3265 : ReverseStar.ringCheck adjRow2270 orders2270_3265 = true := by decide +kernel
noncomputable def orders2271_3266 : Rules.Star.Rows := [[7, 8, 13, 15, 16], [8, 9, 10, 18, 19, 15, 12], [5, 6, 7, 16, 17], [12, 13, 19, 17, 16], [7, 12, 15, 17, 14], [3, 4, 5, 14, 16, 15, 19], [10, 11, 20, 19, 13], [1, 2, 3, 17, 15, 13, 18, 20], [0, 1, 19, 18, 11]]
theorem checkedRing2271_3266 : ReverseStar.ringCheck adjRow2271 orders2271_3266 = true := by decide +kernel
noncomputable def orders2273_3267 : Rules.Star.Rows := [[5, 16, 18, 17, 20], [6, 20, 17, 8, 7], [1, 19, 16, 3, 2], [3, 15, 19, 18, 13, 5, 4], [8, 14, 20, 13, 18, 10, 9], [10, 17, 13, 16, 19, 21, 12, 11], [1, 21, 18, 16, 15], [5, 13, 17, 14, 6], [0, 12, 18, 19, 1]]
theorem checkedRing2273_3267 : ReverseStar.ringCheck adjRow2273 orders2273_3267 = true := by decide +kernel
noncomputable def orders2274_3268 : Rules.Star.Rows := [[5, 6, 7, 16, 18], [3, 4, 5, 18, 17], [9, 10, 19, 17, 16], [7, 8, 9, 15, 17, 18, 13], [2, 3, 14, 18, 16, 15, 19, 20], [5, 13, 16, 17, 14], [10, 11, 12, 21, 20, 17, 15], [1, 2, 17, 19, 21], [0, 1, 20, 19, 12]]
theorem checkedRing2274_3268 : ReverseStar.ringCheck adjRow2274 orders2274_3268 = true := by decide +kernel
noncomputable def orders2275_3269 : Rules.Star.Rows := [[9, 10, 20, 16, 18], [1, 2, 3, 15, 17], [3, 4, 5, 16, 20, 17, 14], [5, 6, 19, 18, 13, 20, 15], [1, 14, 15, 20, 21], [8, 9, 13, 16, 19], [6, 7, 8, 18, 16], [10, 11, 12, 21, 17, 15, 16, 13], [0, 1, 17, 20, 12]]
theorem checkedRing2275_3269 : ReverseStar.ringCheck adjRow2275 orders2275_3269 = true := by decide +kernel
noncomputable def orders2276_3270 : Rules.Star.Rows := [[10, 11, 12, 21, 19, 16, 15, 17], [2, 3, 4, 16, 20], [5, 6, 7, 18, 17, 13, 16], [4, 5, 15, 13, 19, 20, 14], [9, 10, 13, 15, 18], [7, 8, 9, 17, 15], [1, 20, 16, 13, 21], [1, 2, 14, 16, 19], [0, 1, 19, 13, 12]]
theorem checkedRing2276_3270 : ReverseStar.ringCheck adjRow2276 orders2276_3270 = true := by decide +kernel
noncomputable def orders2278_3271 : Rules.Star.Rows := [[7, 8, 9, 14, 18], [9, 10, 15, 18, 13], [10, 11, 12, 21, 20, 18, 14], [3, 4, 5, 19, 17], [1, 2, 3, 16, 19, 18, 20], [6, 7, 13, 14, 15, 20, 17, 19], [5, 6, 18, 17, 16], [1, 17, 18, 15, 21], [0, 1, 20, 15, 12]]
theorem checkedRing2278_3271 : ReverseStar.ringCheck adjRow2278 orders2278_3271 = true := by decide +kernel
noncomputable def orders2279_3272 : Rules.Star.Rows := [[6, 7, 8, 19, 20], [2, 3, 4, 20, 15, 17, 16, 18], [9, 17, 14, 20, 19], [10, 11, 12, 21, 18, 14, 17], [9, 10, 16, 14, 15], [1, 2, 14, 16, 21], [8, 9, 15, 20, 13], [4, 5, 6, 13, 19, 15, 14], [0, 1, 18, 16, 12]]
theorem checkedRing2279_3272 : ReverseStar.ringCheck adjRow2279 orders2279_3272 = true := by decide +kernel
noncomputable def orders2280_3273 : Rules.Star.Rows := [[7, 8, 9, 17, 18, 19, 16, 14], [6, 7, 13, 16, 15], [4, 5, 6, 14, 16], [2, 3, 4, 15, 14, 13, 19], [9, 10, 11, 18, 13], [11, 12, 21, 20, 19, 13, 17], [2, 16, 13, 18, 20], [1, 2, 19, 18, 21], [0, 1, 20, 18, 12]]
theorem checkedRing2280_3273 : ReverseStar.ringCheck adjRow2280 orders2280_3273 = true := by decide +kernel
noncomputable def orders2281_3274 : Rules.Star.Rows := [[8, 9, 10, 15, 16, 14, 18], [3, 4, 5, 17, 18, 13, 16, 19], [10, 11, 12, 16, 13], [12, 20, 21, 19, 14, 13, 15], [5, 6, 7, 18, 14], [7, 8, 13, 14, 17], [2, 3, 14, 16, 21], [0, 1, 21, 16, 12], [1, 2, 19, 16, 20]]
theorem checkedRing2281_3274 : ReverseStar.ringCheck adjRow2281 orders2281_3274 = true := by decide +kernel
noncomputable def orders2286_3275 : Rules.Star.Rows := [[2, 3, 16, 14, 18, 21, 19, 17], [6, 7, 8, 18, 13, 16, 15], [4, 5, 6, 14, 16], [3, 4, 15, 14, 13], [1, 2, 13, 19, 20], [8, 9, 21, 13, 14], [10, 11, 12, 20, 17, 13, 21], [0, 1, 17, 19, 12], [9, 10, 19, 13, 18]]
theorem checkedRing2286_3275 : ReverseStar.ringCheck adjRow2286 orders2286_3275 = true := by decide +kernel
noncomputable def orders2287_3276 : Rules.Star.Rows := [[4, 5, 6, 13, 15, 14, 17, 16], [6, 7, 8, 15, 12], [12, 15, 20, 19, 17], [8, 9, 18, 20, 14, 12, 13], [2, 3, 4, 12, 17], [1, 2, 16, 12, 14, 19, 21], [9, 10, 11, 20, 15], [11, 21, 17, 14, 20], [11, 19, 14, 15, 18], [0, 1, 17, 19, 11]]
theorem checkedRing2287_3276 : ReverseStar.ringCheck adjRow2287 orders2287_3276 = true := by decide +kernel
noncomputable def orders2289_3277 : Rules.Star.Rows := [[8, 13, 20, 14, 17], [6, 20, 12, 8, 7], [12, 20, 19, 18, 17], [4, 21, 19, 20, 5], [0, 11, 18, 19, 1], [8, 12, 14, 18, 9], [9, 17, 14, 19, 16, 11, 10], [1, 16, 18, 14, 20, 15, 21, 2], [5, 15, 19, 14, 12, 13, 6], [2, 19, 15, 4, 3]]
theorem checkedRing2289_3277 : ReverseStar.ringCheck adjRow2289 orders2289_3277 = true := by decide +kernel
noncomputable def orders2293_3278 : Rules.Star.Rows := [[4, 5, 17, 18, 21, 20, 19], [8, 9, 10, 15, 18], [10, 11, 12, 22, 16, 18, 14], [1, 21, 18, 15, 22], [5, 6, 7, 18, 13], [7, 8, 14, 15, 16, 21, 13, 17], [2, 3, 4, 13, 20], [1, 2, 19, 13, 21], [1, 20, 13, 18, 16], [0, 1, 16, 15, 12]]
theorem checkedRing2293_3278 : ReverseStar.ringCheck adjRow2293 orders2293_3278 = true := by decide +kernel
noncomputable def orders2294_3279 : Rules.Star.Rows := [[0, 1, 22, 20, 13], [8, 9, 10, 16, 18], [10, 11, 17, 18, 15], [3, 23, 19, 18, 16, 11, 20, 21], [6, 7, 8, 15, 16, 17, 19], [5, 6, 18, 17, 23], [11, 12, 13, 14, 22, 21, 17], [2, 3, 17, 20, 22], [1, 2, 21, 20, 14], [3, 4, 5, 19, 17]]
theorem checkedRing2294_3279 : ReverseStar.ringCheck adjRow2294 orders2294_3279 = true := by decide +kernel
noncomputable def orders2295_3280 : Rules.Star.Rows := [[0, 1, 22, 20, 13], [8, 9, 23, 16, 17], [3, 19, 17, 15, 23, 11, 20, 21], [6, 7, 8, 15, 16, 19, 18], [4, 5, 6, 17, 19], [3, 4, 18, 17, 16], [11, 12, 13, 14, 22, 21, 16], [2, 3, 16, 20, 22], [1, 2, 21, 20, 14], [9, 10, 11, 16, 15]]
theorem checkedRing2295_3280 : ReverseStar.ringCheck adjRow2295 orders2295_3280 = true := by decide +kernel
noncomputable def orders2296_3281 : Rules.Star.Rows := [[3, 18, 16, 15, 20, 7, 23, 22], [10, 19, 20, 14, 16, 12, 11], [12, 15, 14, 18, 17], [12, 16, 18, 21, 13], [1, 21, 17, 16, 14, 3, 2], [8, 20, 15, 10, 9], [7, 14, 15, 19, 8], [0, 13, 17, 18, 1], [3, 14, 23, 24, 4], [6, 24, 22, 14, 7], [4, 22, 23, 6, 5]]
theorem checkedRing2296_3281 : ReverseStar.ringCheck adjRow2296 orders2296_3281 = true := by decide +kernel
noncomputable def orders2297_3282 : Rules.Star.Rows := [[9, 10, 11, 18, 15], [8, 9, 14, 18, 16], [8, 15, 18, 21, 20], [11, 12, 22, 23, 18], [3, 21, 16, 15, 14, 11, 17, 23], [5, 6, 7, 20, 21], [7, 8, 16, 21, 19], [3, 4, 5, 19, 20, 16, 18], [12, 13, 24, 23, 17], [1, 2, 3, 18, 17, 22, 24], [0, 1, 23, 22, 13]]
theorem checkedRing2297_3282 : ReverseStar.ringCheck adjRow2297 orders2297_3282 = true := by decide +kernel
noncomputable def orders2301_3283 : Rules.Star.Rows := [[8, 9, 10, 14, 16, 15, 18], [10, 11, 19, 16, 13], [3, 4, 5, 17, 18, 13, 16, 20], [13, 14, 19, 20, 15], [5, 6, 7, 18, 15], [7, 8, 13, 15, 17], [11, 12, 21, 20, 16, 14], [1, 2, 3, 15, 16, 19, 21], [0, 1, 20, 19, 12]]
theorem checkedRing2301_3283 : ReverseStar.ringCheck adjRow2301 orders2301_3283 = true := by decide +kernel
end DFlat.Cartwheel.Cover
