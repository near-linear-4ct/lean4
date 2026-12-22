import ReverseStar
import AdjProbeRows1
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders64_2141 : Rules.Star.Rows := [[1, 11, 12, 13, 16], [1, 2, 3, 15, 14, 12, 10], [6, 7, 13, 10, 11, 14], [7, 8, 9, 16, 10, 12], [5, 6, 12, 11, 15], [3, 4, 5, 14, 11], [0, 1, 10, 13, 9]]
theorem checkedRing64_2141 : ReverseStar.ringCheck adjRow64 orders64_2141 = true := by decide +kernel
noncomputable def orders73_2142 : Rules.Star.Rows := [[6, 7, 8, 12, 11], [5, 6, 10, 12, 13], [8, 14, 13, 11, 10], [4, 5, 11, 12, 14, 16], [8, 9, 17, 15, 16, 13, 12], [1, 2, 3, 16, 14, 17], [3, 4, 13, 14, 15], [0, 1, 15, 14, 9]]
theorem checkedRing73_2142 : ReverseStar.ringCheck adjRow73 orders73_2142 = true := by decide +kernel
noncomputable def orders78_2143 : Rules.Star.Rows := [[5, 13, 14, 10, 18, 16, 17], [7, 8, 9, 14, 13], [5, 6, 7, 12, 14, 11], [9, 10, 11, 13, 12], [2, 3, 4, 17, 16], [1, 2, 15, 17, 11, 18], [4, 5, 11, 16, 15], [0, 1, 16, 11, 10]]
theorem checkedRing78_2143 : ReverseStar.ringCheck adjRow78 orders78_2143 = true := by decide +kernel
noncomputable def orders79_2144 : Rules.Star.Rows := [[4, 14, 12, 9, 17, 15, 16], [8, 9, 11, 14, 13], [6, 7, 8, 12, 14], [4, 5, 6, 13, 12, 11], [1, 2, 16, 11, 17, 18], [2, 3, 4, 11, 15], [9, 10, 18, 15, 11], [0, 1, 15, 17, 10]]
theorem checkedRing79_2144 : ReverseStar.ringCheck adjRow79 orders79_2144 = true := by decide +kernel
noncomputable def orders96_2145 : Rules.Star.Rows := [[8, 9, 10, 17, 13], [6, 7, 8, 13, 15], [8, 11, 17, 16, 14, 15, 12], [2, 3, 4, 15, 13, 16], [4, 5, 6, 12, 13, 14], [1, 2, 14, 13, 17], [0, 1, 16, 13, 11, 10]]
theorem checkedRing96_2145 : ReverseStar.ringCheck adjRow96 orders96_2145 = true := by decide +kernel
noncomputable def orders103_2146 : Rules.Star.Rows := [[5, 6, 7, 13, 15], [7, 8, 9, 18, 14, 13], [7, 12, 14, 15, 11], [3, 15, 13, 12, 18, 16, 17], [3, 4, 5, 11, 13, 14], [0, 1, 17, 14, 18, 10], [1, 2, 3, 14, 16], [9, 10, 16, 14, 12]]
theorem checkedRing103_2146 : ReverseStar.ringCheck adjRow103 orders103_2146 = true := by decide +kernel
noncomputable def orders124_2147 : Rules.Star.Rows := [[8, 9, 10, 17, 13, 12], [6, 7, 8, 11, 13], [5, 6, 12, 11, 17, 14], [4, 5, 13, 17, 16], [1, 2, 16, 17, 18], [2, 3, 4, 14, 17, 15], [10, 18, 15, 16, 14, 13, 11], [0, 1, 15, 17, 10]]
theorem checkedRing124_2147 : ReverseStar.ringCheck adjRow124 orders124_2147 = true := by decide +kernel
noncomputable def orders65_2148 : Rules.Star.Rows := [[1, 2, 13, 15, 16], [6, 7, 8, 15, 13, 14, 12], [4, 5, 6, 11, 14], [2, 3, 14, 11, 15, 10], [3, 4, 12, 11, 13], [8, 9, 16, 10, 13, 11], [0, 1, 10, 15, 9]]
theorem checkedRing65_2148 : ReverseStar.ringCheck adjRow65 orders65_2148 = true := by decide +kernel
noncomputable def orders66_2149 : Rules.Star.Rows := [[4, 5, 6, 12, 11, 13, 14], [8, 9, 13, 10, 12], [6, 7, 8, 11, 10], [9, 15, 16, 14, 10, 11], [2, 3, 4, 10, 13, 16], [0, 1, 16, 13, 9], [1, 2, 14, 13, 15]]
theorem checkedRing66_2149 : ReverseStar.ringCheck adjRow66 orders66_2149 = true := by decide +kernel
noncomputable def orders67_2150 : Rules.Star.Rows := [[7, 8, 9, 16, 11, 14], [1, 2, 12, 14, 10, 16], [2, 3, 4, 15, 13, 14, 11], [6, 7, 14, 12, 15], [7, 10, 11, 12, 13], [4, 5, 6, 13, 12], [0, 1, 11, 10, 9]]
theorem checkedRing67_2150 : ReverseStar.ringCheck adjRow67 orders67_2150 = true := by decide +kernel
noncomputable def orders68_2151 : Rules.Star.Rows := [[8, 9, 16, 15, 13, 14, 11], [6, 7, 8, 10, 14, 12], [4, 5, 6, 11, 14], [2, 3, 14, 10, 15], [3, 4, 12, 11, 10, 13], [1, 2, 13, 10, 16], [0, 1, 15, 10, 9]]
theorem checkedRing68_2151 : ReverseStar.ringCheck adjRow68 orders68_2151 = true := by decide +kernel
noncomputable def orders69_2152 : Rules.Star.Rows := [[4, 5, 6, 12, 11, 14, 13], [8, 9, 14, 10, 12], [6, 7, 8, 11, 10], [3, 4, 10, 14, 15], [9, 16, 15, 13, 10, 11], [1, 2, 3, 13, 14, 16], [0, 1, 15, 14, 9]]
theorem checkedRing69_2152 : ReverseStar.ringCheck adjRow69 orders69_2152 = true := by decide +kernel
noncomputable def orders70_2153 : Rules.Star.Rows := [[5, 6, 7, 11, 15, 12], [7, 8, 9, 15, 10], [4, 5, 10, 15, 14], [1, 2, 14, 15, 16], [2, 3, 4, 12, 15, 13], [9, 16, 13, 14, 12, 10, 11], [0, 1, 13, 15, 9]]
theorem checkedRing70_2153 : ReverseStar.ringCheck adjRow70 orders70_2153 = true := by decide +kernel
noncomputable def orders71_2154 : Rules.Star.Rows := [[5, 6, 7, 16, 14, 13], [0, 1, 12, 14, 15, 9], [1, 2, 3, 14, 11], [3, 4, 5, 10, 14], [3, 13, 10, 16, 15, 11, 12], [8, 9, 11, 14, 16], [7, 8, 15, 14, 10]]
theorem checkedRing71_2154 : ReverseStar.ringCheck adjRow71 orders71_2154 = true := by decide +kernel
noncomputable def orders72_2155 : Rules.Star.Rows := [[1, 2, 12, 11, 13], [4, 5, 15, 13, 10, 12], [2, 3, 4, 11, 10], [0, 1, 10, 11, 15, 16, 9], [6, 7, 17, 16, 15], [5, 6, 14, 16, 13, 11], [9, 13, 15, 14, 17], [7, 8, 9, 16, 14]]
theorem checkedRing72_2155 : ReverseStar.ringCheck adjRow72 orders72_2155 = true := by decide +kernel
noncomputable def orders74_2156 : Rules.Star.Rows := [[7, 8, 11, 15, 16], [8, 9, 13, 12, 15, 10], [1, 2, 15, 11, 13], [0, 1, 12, 11, 9], [4, 5, 6, 16, 17], [2, 3, 17, 16, 10, 11, 12], [6, 7, 10, 15, 17, 14], [3, 4, 14, 16, 15]]
theorem checkedRing74_2156 : ReverseStar.ringCheck adjRow74 orders74_2156 = true := by decide +kernel
noncomputable def orders75_2157 : Rules.Star.Rows := [[2, 3, 4, 16, 18], [1, 18, 16, 5, 14, 15, 17], [8, 9, 10, 17, 15], [5, 6, 7, 15, 12], [7, 8, 13, 17, 12, 14], [4, 5, 12, 18, 11], [0, 1, 12, 15, 13, 10], [1, 2, 11, 16, 12]]
theorem checkedRing75_2157 : ReverseStar.ringCheck adjRow75 orders75_2157 = true := by decide +kernel
noncomputable def orders76_2158 : Rules.Star.Rows := [[1, 2, 15, 12, 18], [8, 9, 10, 18, 11, 15], [7, 8, 15, 17, 14], [6, 7, 13, 17, 16], [2, 17, 13, 8, 12, 11], [4, 5, 6, 14, 17], [2, 3, 4, 16, 14, 13, 15], [0, 1, 11, 12, 10]]
theorem checkedRing76_2158 : ReverseStar.ringCheck adjRow76 orders76_2158 = true := by decide +kernel
noncomputable def orders77_2159 : Rules.Star.Rows := [[7, 8, 9, 13, 14], [4, 5, 6, 14, 13], [4, 12, 14, 11, 9, 15, 16], [6, 7, 11, 13, 12], [9, 10, 18, 17, 16, 13], [2, 3, 4, 13, 15, 17], [1, 2, 16, 15, 18], [0, 1, 17, 15, 10]]
theorem checkedRing77_2159 : ReverseStar.ringCheck adjRow77 orders77_2159 = true := by decide +kernel
noncomputable def orders80_2160 : Rules.Star.Rows := [[3, 4, 12, 18, 16, 17], [4, 14, 13, 15, 9, 18, 11], [6, 7, 15, 12, 14], [4, 5, 6, 13, 12], [7, 8, 9, 12, 13], [0, 1, 17, 11, 18, 10], [1, 2, 3, 11, 16], [9, 10, 16, 11, 12]]
theorem checkedRing80_2160 : ReverseStar.ringCheck adjRow80 orders80_2160 = true := by decide +kernel
noncomputable def orders81_2161 : Rules.Star.Rows := [[6, 7, 12, 15, 14], [0, 1, 13, 18, 16, 9], [3, 15, 10, 7, 17, 18, 13], [1, 2, 3, 12, 18, 11], [4, 5, 6, 10, 15], [3, 4, 14, 10, 12], [8, 9, 11, 18, 17], [7, 8, 16, 18, 12], [11, 13, 12, 17, 16]]
theorem checkedRing81_2161 : ReverseStar.ringCheck adjRow81 orders81_2161 = true := by decide +kernel
noncomputable def orders82_2162 : Rules.Star.Rows := [[1, 2, 18, 12, 13], [0, 1, 13, 16, 14, 9], [4, 5, 13, 10, 18], [1, 10, 12, 5, 17, 16, 11], [8, 9, 11, 16, 15], [7, 8, 14, 16, 17], [11, 13, 17, 15, 14], [5, 6, 7, 15, 16, 13], [2, 3, 4, 12, 10]]
theorem checkedRing82_2162 : ReverseStar.ringCheck adjRow82 orders82_2162 = true := by decide +kernel
noncomputable def orders83_2163 : Rules.Star.Rows := [[6, 7, 18, 17, 15], [5, 6, 15, 14, 13], [3, 4, 5, 12, 14], [2, 3, 13, 12, 15], [2, 14, 12, 6, 11, 17], [8, 9, 10, 19, 17, 18], [1, 2, 15, 11, 18, 16, 19], [7, 8, 16, 17, 11], [0, 1, 17, 16, 10]]
theorem checkedRing83_2163 : ReverseStar.ringCheck adjRow83 orders83_2163 = true := by decide +kernel
noncomputable def orders84_2164 : Rules.Star.Rows := [[0, 1, 15, 13, 12, 10], [9, 10, 11, 13, 16], [4, 5, 16, 12, 11, 15, 14], [2, 3, 4, 13, 15], [1, 2, 14, 13, 11], [5, 17, 19, 9, 12, 13], [5, 6, 18, 19, 16], [6, 7, 8, 19, 17], [8, 9, 16, 17, 18]]
theorem checkedRing84_2164 : ReverseStar.ringCheck adjRow84 orders84_2164 = true := by decide +kernel
noncomputable def orders85_2165 : Rules.Star.Rows := [[3, 4, 5, 13, 14], [1, 2, 14, 13, 18], [5, 6, 16, 18, 12, 14, 11], [2, 3, 11, 13, 12], [6, 7, 19, 17, 16], [6, 15, 17, 10, 18, 13], [9, 10, 16, 15, 19], [0, 1, 12, 13, 16, 10], [7, 8, 9, 17, 15]]
theorem checkedRing85_2165 : ReverseStar.ringCheck adjRow85 orders85_2165 = true := by decide +kernel
noncomputable def orders86_2166 : Rules.Star.Rows := [[1, 2, 3, 13, 16, 12], [5, 6, 7, 15, 13], [0, 1, 10, 16, 14, 9], [3, 4, 5, 11, 15, 16, 10], [8, 9, 12, 16, 15], [7, 8, 14, 16, 13, 11], [10, 13, 15, 14, 12]]
theorem checkedRing86_2166 : ReverseStar.ringCheck adjRow86 orders86_2166 = true := by decide +kernel
noncomputable def orders87_2167 : Rules.Star.Rows := [[6, 7, 8, 11, 12], [8, 9, 13, 16, 12, 10], [4, 5, 6, 10, 11, 16, 14], [0, 1, 15, 16, 11, 9], [2, 3, 4, 12, 16, 15], [1, 2, 14, 16, 13], [11, 13, 15, 14, 12]]
theorem checkedRing87_2167 : ReverseStar.ringCheck adjRow87 orders87_2167 = true := by decide +kernel
noncomputable def orders88_2168 : Rules.Star.Rows := [[6, 7, 12, 16, 14, 11], [4, 5, 6, 10, 14], [7, 8, 9, 13, 16, 10], [0, 1, 15, 16, 12, 9], [2, 3, 4, 11, 10, 16, 15], [1, 2, 14, 16, 13], [10, 12, 13, 15, 14]]
theorem checkedRing88_2168 : ReverseStar.ringCheck adjRow88 orders88_2168 = true := by decide +kernel
noncomputable def orders89_2169 : Rules.Star.Rows := [[5, 6, 7, 12, 14, 13], [7, 8, 9, 14, 11], [3, 4, 5, 11, 14, 15, 16], [9, 15, 13, 11, 12], [9, 10, 17, 16, 13, 14], [1, 2, 3, 13, 15, 17], [0, 1, 16, 15, 10]]
theorem checkedRing89_2169 : ReverseStar.ringCheck adjRow89 orders89_2169 = true := by decide +kernel
noncomputable def orders90_2170 : Rules.Star.Rows := [[6, 7, 8, 12, 16, 13], [8, 9, 10, 17, 16, 11], [6, 11, 16, 14, 15], [2, 3, 4, 15, 13, 16], [4, 5, 6, 13, 14], [1, 2, 14, 13, 11, 12, 17], [0, 1, 16, 12, 10]]
theorem checkedRing90_2170 : ReverseStar.ringCheck adjRow90 orders90_2170 = true := by decide +kernel
noncomputable def orders91_2171 : Rules.Star.Rows := [[3, 4, 5, 12, 14, 16], [5, 6, 7, 14, 11], [8, 9, 10, 15, 17, 16, 14], [7, 8, 13, 16, 11, 12], [0, 1, 17, 13, 10], [2, 3, 11, 14, 13, 17], [1, 2, 16, 13, 15]]
theorem checkedRing91_2171 : ReverseStar.ringCheck adjRow91 orders91_2171 = true := by decide +kernel
noncomputable def orders92_2172 : Rules.Star.Rows := [[8, 14, 12, 15, 17, 16], [3, 15, 11, 14, 13, 5, 4], [5, 12, 14, 7, 6], [7, 13, 12, 11, 8], [1, 17, 11, 12, 3, 2], [8, 11, 17, 10, 9], [0, 10, 16, 11, 15, 1]]
theorem checkedRing92_2172 : ReverseStar.ringCheck adjRow92 orders92_2172 = true := by decide +kernel
noncomputable def orders93_2173 : Rules.Star.Rows := [[1, 2, 3, 12, 15], [3, 4, 14, 15, 11], [8, 9, 10, 17, 15, 16], [4, 5, 6, 16, 15, 12], [1, 11, 12, 14, 16, 13, 17], [6, 7, 8, 13, 15, 14], [0, 1, 15, 13, 10]]
theorem checkedRing93_2173 : ReverseStar.ringCheck adjRow93 orders93_2173 = true := by decide +kernel
noncomputable def orders94_2174 : Rules.Star.Rows := [[9, 10, 17, 15, 16, 13, 14], [2, 3, 4, 16, 15], [5, 6, 7, 14, 11, 16], [7, 8, 9, 11, 13], [1, 2, 12, 16, 11, 17], [4, 5, 13, 11, 15, 12], [0, 1, 15, 11, 10]]
theorem checkedRing94_2174 : ReverseStar.ringCheck adjRow94 orders94_2174 = true := by decide +kernel
noncomputable def orders95_2175 : Rules.Star.Rows := [[4, 5, 6, 13, 14, 12], [3, 4, 11, 14, 17, 15], [6, 7, 8, 14, 11], [8, 16, 17, 12, 11, 13], [1, 2, 3, 12, 17], [8, 9, 10, 17, 14], [0, 1, 15, 12, 14, 16, 10]]
theorem checkedRing95_2175 : ReverseStar.ringCheck adjRow95 orders95_2175 = true := by decide +kernel
noncomputable def orders97_2176 : Rules.Star.Rows := [[1, 2, 3, 12, 16, 14], [4, 5, 6, 13, 12], [3, 4, 11, 13, 15, 16, 10], [6, 7, 8, 15, 12, 11], [0, 1, 10, 16, 17, 9], [8, 17, 16, 12, 13], [10, 12, 15, 17, 14], [8, 9, 14, 16, 15]]
theorem checkedRing97_2176 : ReverseStar.ringCheck adjRow97 orders97_2176 = true := by decide +kernel
noncomputable def orders98_2177 : Rules.Star.Rows := [[0, 1, 18, 16, 10], [3, 4, 13, 16, 18, 15], [4, 5, 14, 17, 16, 12], [5, 6, 7, 17, 13], [1, 2, 3, 12, 18], [9, 10, 11, 18, 12, 13, 17], [7, 8, 9, 16, 13, 14], [1, 15, 12, 16, 11]]
theorem checkedRing98_2177 : ReverseStar.ringCheck adjRow98 orders98_2177 = true := by decide +kernel
noncomputable def orders99_2178 : Rules.Star.Rows := [[6, 7, 8, 12, 14], [8, 15, 13, 14, 11], [3, 4, 14, 12, 15, 17, 16], [4, 5, 6, 11, 12, 13], [8, 9, 17, 13, 12], [1, 2, 3, 13, 17, 18], [9, 10, 18, 16, 13, 15], [0, 1, 16, 17, 10]]
theorem checkedRing99_2178 : ReverseStar.ringCheck adjRow99 orders99_2178 = true := by decide +kernel
noncomputable def orders100_2179 : Rules.Star.Rows := [[3, 4, 5, 16, 12, 13], [7, 14, 13, 11, 16], [1, 2, 3, 11, 12, 14, 18], [7, 8, 15, 18, 13, 12], [8, 9, 10, 17, 18, 14], [5, 6, 7, 12, 11], [0, 1, 18, 15, 10], [1, 13, 14, 15, 17]]
theorem checkedRing100_2179 : ReverseStar.ringCheck adjRow100 orders100_2179 = true := by decide +kernel
noncomputable def orders101_2180 : Rules.Star.Rows := [[1, 2, 3, 16, 17], [6, 7, 8, 15, 13, 17, 14], [1, 17, 12, 15, 18], [5, 6, 12, 17, 16], [8, 9, 10, 18, 13, 12], [3, 4, 5, 14, 17, 11], [1, 11, 16, 14, 12, 13], [0, 1, 13, 15, 10]]
theorem checkedRing101_2180 : ReverseStar.ringCheck adjRow101 orders101_2180 = true := by decide +kernel
noncomputable def orders102_2181 : Rules.Star.Rows := [[3, 4, 5, 16, 14, 13], [1, 15, 13, 14, 17, 18], [3, 11, 14, 12, 15], [7, 8, 17, 12, 13, 11, 16], [1, 2, 3, 13, 12], [5, 6, 7, 14, 11], [8, 9, 10, 18, 12, 14], [0, 1, 12, 17, 10]]
theorem checkedRing102_2181 : ReverseStar.ringCheck adjRow102 orders102_2181 = true := by decide +kernel
noncomputable def orders104_2182 : Rules.Star.Rows := [[8, 9, 10, 18, 16], [1, 2, 13, 15, 17, 16, 18], [2, 3, 14, 15, 12], [3, 4, 5, 15, 13], [5, 17, 12, 13, 14], [7, 8, 11, 18, 12, 17], [5, 6, 7, 16, 12, 15], [0, 1, 12, 16, 11, 10]]
theorem checkedRing104_2182 : ReverseStar.ringCheck adjRow104 orders104_2182 = true := by decide +kernel
noncomputable def orders105_2183 : Rules.Star.Rows := [[8, 9, 10, 15, 18, 16], [6, 7, 16, 17, 13, 14], [3, 4, 14, 12, 17], [4, 5, 6, 12, 13], [0, 1, 18, 11, 10], [7, 8, 11, 18, 17, 12], [1, 2, 3, 13, 12, 16, 18], [1, 17, 16, 11, 15]]
theorem checkedRing105_2183 : ReverseStar.ringCheck adjRow105 orders105_2183 = true := by decide +kernel
noncomputable def orders106_2184 : Rules.Star.Rows := [[5, 6, 17, 16, 12], [4, 5, 11, 16, 14, 13], [3, 4, 12, 14, 18, 15], [8, 9, 10, 18, 13, 12, 16], [1, 2, 3, 13, 18], [8, 14, 12, 11, 17], [6, 7, 8, 16, 11], [0, 1, 15, 13, 14, 10]]
theorem checkedRing106_2184 : ReverseStar.ringCheck adjRow106 orders106_2184 = true := by decide +kernel
noncomputable def orders107_2185 : Rules.Star.Rows := [[8, 9, 15, 13, 12], [6, 7, 8, 11, 13, 17], [3, 4, 17, 12, 11, 15, 14], [3, 13, 15, 18, 16], [9, 10, 18, 14, 13, 11], [1, 2, 3, 14, 18], [4, 5, 6, 12, 13], [0, 1, 16, 14, 15, 10]]
theorem checkedRing107_2185 : ReverseStar.ringCheck adjRow107 orders107_2185 = true := by decide +kernel
noncomputable def orders108_2186 : Rules.Star.Rows := [[6, 7, 12, 13, 15], [7, 8, 9, 13, 11], [9, 16, 15, 11, 12], [3, 4, 5, 15, 16, 17], [5, 6, 11, 13, 16, 14], [9, 10, 18, 17, 14, 15, 13], [1, 2, 3, 14, 16, 18], [0, 1, 17, 16, 10]]
theorem checkedRing108_2186 : ReverseStar.ringCheck adjRow108 orders108_2186 = true := by decide +kernel
noncomputable def orders109_2187 : Rules.Star.Rows := [[8, 9, 16, 15, 13, 14, 12], [6, 7, 8, 11, 14], [3, 4, 14, 11, 15], [4, 5, 6, 12, 11, 13], [2, 3, 13, 11, 16, 17], [9, 10, 18, 17, 15, 11], [1, 2, 15, 16, 18], [0, 1, 17, 16, 10]]
theorem checkedRing109_2187 : ReverseStar.ringCheck adjRow109 orders109_2187 = true := by decide +kernel
noncomputable def orders110_2188 : Rules.Star.Rows := [[7, 8, 14, 12, 13], [4, 5, 13, 11, 14, 16], [5, 6, 7, 11, 12], [8, 9, 15, 16, 12, 11], [9, 10, 18, 17, 16, 14], [2, 3, 4, 12, 14, 15, 17], [1, 2, 16, 15, 18], [0, 1, 17, 15, 10]]
theorem checkedRing110_2188 : ReverseStar.ringCheck adjRow110 orders110_2188 = true := by decide +kernel
noncomputable def orders111_2189 : Rules.Star.Rows := [[1, 2, 15, 12, 13, 14, 18], [6, 7, 13, 11, 15, 17], [7, 8, 9, 14, 11, 12], [9, 10, 18, 11, 13], [2, 3, 16, 17, 12, 11], [3, 4, 5, 17, 15], [5, 6, 12, 15, 16], [0, 1, 11, 14, 10]]
theorem checkedRing111_2189 : ReverseStar.ringCheck adjRow111 orders111_2189 = true := by decide +kernel
noncomputable def orders112_2190 : Rules.Star.Rows := [[3, 4, 15, 17, 16, 12], [1, 2, 3, 11, 16, 14, 18], [7, 8, 9, 14, 16], [9, 10, 18, 12, 16, 13], [4, 5, 6, 17, 11], [7, 13, 14, 12, 11, 17], [6, 7, 16, 11, 15], [0, 1, 12, 14, 10]]
theorem checkedRing112_2190 : ReverseStar.ringCheck adjRow112 orders112_2190 = true := by decide +kernel
noncomputable def orders113_2191 : Rules.Star.Rows := [[5, 6, 7, 13, 12], [3, 4, 5, 11, 13, 14, 17], [7, 15, 18, 14, 12, 11], [10, 16, 17, 12, 13, 18], [7, 8, 9, 18, 13], [0, 1, 17, 14, 10], [1, 2, 3, 12, 14, 16], [9, 10, 14, 13, 15]]
theorem checkedRing113_2191 : ReverseStar.ringCheck adjRow113 orders113_2191 = true := by decide +kernel
noncomputable def orders114_2192 : Rules.Star.Rows := [[7, 8, 9, 15, 16], [1, 13, 14, 17, 16, 18], [1, 2, 3, 14, 12], [3, 4, 17, 12, 13], [9, 10, 18, 16, 11], [6, 7, 11, 15, 18, 12, 17], [4, 5, 6, 16, 12, 14], [0, 1, 12, 16, 15, 10]]
theorem checkedRing114_2192 : ReverseStar.ringCheck adjRow114 orders114_2192 = true := by decide +kernel
noncomputable def orders115_2193 : Rules.Star.Rows := [[5, 6, 7, 16, 17, 12, 13], [1, 2, 14, 13, 11, 17], [4, 5, 11, 12, 14], [2, 3, 4, 13, 12], [8, 9, 10, 18, 17, 16], [7, 8, 15, 17, 11], [1, 12, 11, 16, 15, 18], [0, 1, 17, 15, 10]]
theorem checkedRing115_2193 : ReverseStar.ringCheck adjRow115 orders115_2193 = true := by decide +kernel
noncomputable def orders116_2194 : Rules.Star.Rows := [[4, 5, 6, 12, 14, 13], [6, 7, 8, 14, 11], [2, 3, 4, 11, 14, 16, 17], [8, 15, 16, 13, 11, 12], [8, 9, 10, 16, 14], [10, 18, 17, 13, 14, 15], [1, 2, 13, 16, 18], [0, 1, 17, 16, 10]]
theorem checkedRing116_2194 : ReverseStar.ringCheck adjRow116 orders116_2194 = true := by decide +kernel
noncomputable def orders117_2195 : Rules.Star.Rows := [[1, 2, 16, 17, 18], [6, 7, 15, 16, 13, 14], [3, 4, 14, 12, 16], [4, 5, 6, 12, 13], [7, 8, 9, 17, 16, 12], [2, 3, 13, 12, 15, 17, 11], [9, 10, 18, 11, 16, 15], [0, 1, 11, 17, 10]]
theorem checkedRing117_2195 : ReverseStar.ringCheck adjRow117 orders117_2195 = true := by decide +kernel
noncomputable def orders118_2196 : Rules.Star.Rows := [[1, 2, 3, 14, 15], [6, 7, 8, 18, 17], [4, 5, 17, 16, 14], [3, 4, 13, 16, 15, 11], [0, 1, 11, 14, 16, 10], [9, 10, 15, 14, 13, 17, 18], [5, 6, 12, 18, 16, 13], [8, 9, 16, 17, 12]]
theorem checkedRing118_2196 : ReverseStar.ringCheck adjRow118 orders118_2196 = true := by decide +kernel
noncomputable def orders119_2197 : Rules.Star.Rows := [[8, 9, 10, 17, 13, 12], [6, 7, 8, 11, 13], [5, 6, 12, 11, 17, 15], [2, 3, 15, 17, 16], [3, 4, 5, 13, 17, 14], [1, 2, 14, 17, 18], [10, 18, 16, 14, 15, 13, 11], [0, 1, 16, 17, 10]]
theorem checkedRing119_2197 : ReverseStar.ringCheck adjRow119 orders119_2197 = true := by decide +kernel
noncomputable def orders120_2198 : Rules.Star.Rows := [[5, 13, 12, 16, 15, 14], [7, 8, 9, 16, 11, 13], [5, 6, 7, 12, 11], [3, 4, 5, 11, 15], [2, 3, 14, 11, 16, 17], [9, 10, 18, 17, 15, 11, 12], [1, 2, 15, 16, 18], [0, 1, 17, 16, 10]]
theorem checkedRing120_2198 : ReverseStar.ringCheck adjRow120 orders120_2198 = true := by decide +kernel
noncomputable def orders121_2199 : Rules.Star.Rows := [[6, 7, 8, 13, 17], [1, 2, 14, 16, 18], [8, 16, 14, 15, 17, 11], [2, 3, 15, 13, 16, 12], [3, 4, 17, 13, 14], [8, 9, 10, 18, 12, 14, 13], [4, 5, 6, 11, 13, 15], [0, 1, 12, 16, 10]]
theorem checkedRing121_2199 : ReverseStar.ringCheck adjRow121 orders121_2199 = true := by decide +kernel
noncomputable def orders122_2200 : Rules.Star.Rows := [[3, 4, 5, 17, 16], [8, 9, 10, 18, 15], [1, 16, 14, 15, 18], [6, 7, 15, 13, 16, 17], [7, 8, 12, 18, 13, 14], [1, 2, 3, 11, 17, 14, 13], [5, 6, 14, 16, 11], [0, 1, 13, 15, 12, 10]]
theorem checkedRing122_2200 : ReverseStar.ringCheck adjRow122 orders122_2200 = true := by decide +kernel
noncomputable def orders123_2201 : Rules.Star.Rows := [[5, 6, 7, 13, 12], [4, 5, 11, 13, 14, 15, 17], [7, 8, 14, 12, 11], [8, 9, 10, 15, 12, 13], [10, 18, 17, 12, 14], [1, 2, 3, 17, 18], [3, 4, 12, 15, 18, 16], [0, 1, 16, 17, 15, 10]]
theorem checkedRing123_2201 : ReverseStar.ringCheck adjRow123 orders123_2201 = true := by decide +kernel
noncomputable def orders125_2202 : Rules.Star.Rows := [[6, 7, 17, 15, 12], [5, 6, 11, 15, 13, 14], [1, 2, 3, 14, 12, 15], [3, 4, 5, 12, 13], [1, 13, 12, 11, 17, 16, 18], [8, 9, 10, 18, 15, 17], [7, 8, 16, 15, 11], [0, 1, 15, 16, 10]]
theorem checkedRing125_2202 : ReverseStar.ringCheck adjRow125 orders125_2202 = true := by decide +kernel
noncomputable def orders126_2203 : Rules.Star.Rows := [[4, 5, 6, 16, 12, 15], [8, 9, 13, 15, 11, 16], [9, 10, 18, 17, 14, 15, 12], [3, 4, 15, 13, 17], [4, 11, 12, 13, 14], [6, 7, 8, 12, 11], [1, 2, 3, 14, 13, 18], [0, 1, 17, 13, 10]]
theorem checkedRing126_2203 : ReverseStar.ringCheck adjRow126 orders126_2203 = true := by decide +kernel
noncomputable def orders127_2204 : Rules.Star.Rows := [[5, 6, 7, 15, 14], [8, 9, 10, 18, 13, 17], [1, 2, 16, 15, 17, 12, 18], [3, 4, 5, 11, 15, 16], [7, 17, 13, 16, 14, 11], [2, 3, 14, 15, 13], [7, 8, 12, 13, 15], [0, 1, 13, 12, 10]]
theorem checkedRing127_2204 : ReverseStar.ringCheck adjRow127 orders127_2204 = true := by decide +kernel
end DFlat.Cartwheel.Cover
