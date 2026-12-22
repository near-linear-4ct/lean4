import ReverseStar
import AdjProbeRows99
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders6353_7129 : Rules.Star.Rows := [[14, 15, 16, 17, 18], [0, 15, 13, 18, 20], [0, 1, 2, 16, 13, 14], [2, 3, 4, 21, 19, 17, 13, 15], [7, 8, 9, 18, 13, 16, 19], [9, 10, 11, 20, 14, 13, 17], [6, 7, 17, 16, 21], [0, 14, 18, 11, 12], [4, 5, 6, 19, 16]]
theorem checkedRing6353_7129 : ReverseStar.ringCheck adjRow6353 orders6353_7129 = true := by decide +kernel
noncomputable def orders6356_7130 : Rules.Star.Rows := [[7, 8, 9, 20, 17, 16, 14], [5, 6, 7, 13, 16, 15, 21], [0, 1, 22, 21, 14, 16, 18, 19], [13, 17, 18, 15, 14], [11, 18, 16, 13, 20], [11, 19, 15, 16, 17], [0, 15, 18, 11, 12], [9, 10, 11, 17, 13], [3, 4, 5, 14, 15, 22], [1, 2, 3, 21, 15]]
theorem checkedRing6356_7130 : ReverseStar.ringCheck adjRow6356 orders6356_7130 = true := by decide +kernel
noncomputable def orders6358_7131 : Rules.Star.Rows := [[4, 5, 6, 18, 17, 14, 19, 20], [9, 10, 16, 15, 19, 13, 17], [0, 21, 22, 19, 14, 16, 12], [10, 11, 12, 15, 14], [8, 9, 14, 13, 18], [6, 7, 8, 17, 13], [13, 14, 15, 22, 20], [3, 4, 13, 19, 22], [0, 1, 2, 22, 15], [2, 3, 20, 19, 15, 21]]
theorem checkedRing6358_7131 : ReverseStar.ringCheck adjRow6358 orders6358_7131 = true := by decide +kernel
noncomputable def orders6362_7132 : Rules.Star.Rows := [[3, 4, 5, 18, 17, 16, 15, 14], [2, 3, 13, 15, 19], [13, 16, 20, 19, 14], [11, 12, 20, 15, 13, 17, 21], [7, 8, 22, 21, 16, 13, 18], [5, 6, 7, 17, 13], [1, 2, 14, 15, 20], [0, 1, 19, 15, 16, 12], [10, 11, 16, 17, 22], [8, 9, 10, 21, 17]]
theorem checkedRing6362_7132 : ReverseStar.ringCheck adjRow6362 orders6362_7132 = true := by decide +kernel
noncomputable def orders6364_7133 : Rules.Star.Rows := [[2, 3, 4, 16, 15, 14, 17, 18], [11, 12, 17, 13, 15, 19, 20], [6, 7, 22, 19, 14, 13, 16], [4, 5, 6, 15, 13], [0, 18, 13, 14, 12], [0, 1, 2, 13, 17], [14, 15, 22, 21, 20], [10, 11, 14, 19, 21], [9, 10, 20, 19, 22], [7, 8, 9, 21, 19, 15]]
theorem checkedRing6364_7133 : ReverseStar.ringCheck adjRow6364 orders6364_7133 = true := by decide +kernel
noncomputable def orders6365_7134 : Rules.Star.Rows := [[2, 3, 4, 18, 16, 15, 14, 17], [0, 17, 13, 15, 19, 20, 12], [7, 8, 22, 19, 14, 13, 16], [6, 7, 15, 13, 18], [0, 1, 2, 13, 14], [4, 5, 6, 16, 13], [14, 15, 22, 21, 20], [11, 12, 14, 19, 21], [10, 11, 20, 19, 22], [8, 9, 10, 21, 19, 15]]
theorem checkedRing6365_7134 : ReverseStar.ringCheck adjRow6365 orders6365_7134 = true := by decide +kernel
noncomputable def orders6367_7135 : Rules.Star.Rows := [[4, 5, 6, 17, 18, 14, 15, 16], [13, 18, 21, 19, 15], [2, 16, 13, 14, 19], [2, 3, 4, 13, 15], [6, 7, 8, 22, 20, 18, 13], [11, 12, 21, 14, 13, 17, 20], [1, 2, 15, 14, 21], [10, 11, 18, 17, 22], [0, 1, 19, 14, 18, 12], [8, 9, 10, 20, 17]]
theorem checkedRing6367_7135 : ReverseStar.ringCheck adjRow6367 orders6367_7135 = true := by decide +kernel
noncomputable def orders6368_7136 : Rules.Star.Rows := [[8, 9, 10, 17, 14, 16, 21], [0, 19, 15, 16, 13, 17, 12], [4, 5, 18, 16, 14, 19, 20, 22], [13, 14, 15, 18, 21], [10, 11, 12, 14, 13], [5, 6, 21, 16, 15], [0, 1, 20, 15, 14], [1, 2, 22, 15, 19], [6, 7, 8, 13, 16, 18], [2, 3, 4, 15, 20]]
theorem checkedRing6368_7136 : ReverseStar.ringCheck adjRow6368 orders6368_7136 = true := by decide +kernel
noncomputable def orders6369_7137 : Rules.Star.Rows := [[5, 6, 7, 22, 14, 20], [9, 10, 21, 16, 20, 13, 22], [0, 1, 18, 19, 20, 16, 17, 12], [14, 21, 17, 15, 20], [11, 12, 15, 16, 21], [1, 2, 3, 19, 15], [3, 4, 20, 15, 18], [4, 5, 13, 14, 16, 15, 19], [10, 11, 17, 16, 14], [7, 8, 9, 14, 13]]
theorem checkedRing6369_7137 : ReverseStar.ringCheck adjRow6369 orders6369_7137 = true := by decide +kernel
noncomputable def orders6375_7138 : Rules.Star.Rows := [[8, 9, 21, 14, 16, 15, 20], [0, 22, 16, 13, 21, 11, 12], [5, 6, 20, 13, 16, 17, 18, 19], [13, 14, 22, 17, 15], [2, 18, 15, 16, 22], [2, 3, 19, 15, 17], [3, 4, 5, 15, 18], [6, 7, 8, 13, 15], [9, 10, 11, 14, 13], [0, 1, 2, 17, 16, 14]]
theorem checkedRing6375_7138 : ReverseStar.ringCheck adjRow6375 orders6375_7138 = true := by decide +kernel
noncomputable def orders6376_7139 : Rules.Star.Rows := [[2, 3, 4, 18, 16, 14, 22], [0, 22, 13, 16, 15, 20, 21], [7, 8, 9, 20, 14, 16, 17, 19], [13, 18, 17, 15, 14], [5, 19, 15, 16, 18], [4, 5, 17, 16, 13], [5, 6, 7, 15, 17], [9, 10, 11, 21, 14, 15], [0, 14, 20, 11, 12], [0, 1, 2, 13, 14]]
theorem checkedRing6376_7139 : ReverseStar.ringCheck adjRow6376 orders6376_7139 = true := by decide +kernel
noncomputable def orders6390_7140 : Rules.Star.Rows := [[6, 7, 15, 22, 21], [7, 8, 9, 23, 16, 22, 14], [11, 12, 22, 15, 23], [0, 1, 18, 19, 20, 21, 22, 13], [1, 2, 3, 19, 17], [3, 4, 20, 17, 18], [4, 5, 21, 17, 19], [5, 6, 14, 22, 17, 20], [12, 13, 17, 21, 14, 15, 16], [9, 10, 11, 16, 15]]
theorem checkedRing6390_7140 : ReverseStar.ringCheck adjRow6390 orders6390_7140 = true := by decide +kernel
noncomputable def orders6391_7141 : Rules.Star.Rows := [[10, 20, 21, 15, 22], [5, 6, 7, 23, 22, 14, 21], [1, 2, 3, 21, 20, 19, 18, 17], [0, 1, 16, 18, 13], [12, 13, 17, 16, 19], [11, 12, 18, 16, 20], [10, 11, 19, 16, 21, 14], [3, 4, 5, 15, 14, 20, 16], [9, 10, 14, 15, 23], [7, 8, 9, 22, 15]]
theorem checkedRing6391_7141 : ReverseStar.ringCheck adjRow6391 orders6391_7141 = true := by decide +kernel
noncomputable def orders6397_7142 : Rules.Star.Rows := [[3, 4, 5, 16, 15, 19, 18, 17], [7, 8, 19, 14, 16], [5, 6, 7, 15, 14], [1, 2, 3, 14, 18], [1, 17, 14, 19, 20, 22, 21], [8, 9, 23, 20, 18, 14, 15], [11, 12, 22, 18, 19, 23], [0, 1, 18, 22, 13], [12, 13, 21, 18, 20], [9, 10, 11, 20, 19]]
theorem checkedRing6397_7142 : ReverseStar.ringCheck adjRow6397 orders6397_7142 = true := by decide +kernel
noncomputable def orders6336_7143 : Rules.Star.Rows := [[6, 7, 8, 18, 17, 16, 15, 14], [5, 6, 13, 15, 19], [1, 2, 3, 19, 14, 13, 16], [1, 15, 13, 17, 20], [11, 12, 20, 16, 13, 18, 21], [8, 22, 21, 17, 13], [3, 4, 5, 14, 15], [0, 1, 16, 17, 12], [10, 11, 17, 18, 22], [8, 9, 10, 21, 18]]
theorem checkedRing6336_7143 : ReverseStar.ringCheck adjRow6336 orders6336_7143 = true := by decide +kernel
noncomputable def orders6338_7144 : Rules.Star.Rows := [[5, 6, 7, 21, 18, 15, 16], [0, 17, 15, 19, 20, 11, 12], [3, 16, 13, 18, 19, 14, 17, 22], [3, 4, 5, 13, 15], [0, 1, 22, 15, 14], [9, 19, 15, 13, 21], [9, 20, 14, 15, 18], [9, 10, 11, 14, 19], [7, 8, 9, 18, 13], [1, 2, 3, 15, 17]]
theorem checkedRing6338_7144 : ReverseStar.ringCheck adjRow6338 orders6338_7144 = true := by decide +kernel
noncomputable def orders6339_7145 : Rules.Star.Rows := [[1, 2, 19, 18, 17, 16, 15, 14], [0, 1, 13, 15, 12], [12, 14, 13, 16, 20], [8, 9, 22, 20, 15, 13, 17], [8, 16, 13, 18, 21], [4, 5, 6, 21, 17, 13, 19], [2, 3, 4, 18, 13], [11, 12, 15, 16, 22], [6, 7, 8, 17, 18], [9, 10, 11, 20, 16]]
theorem checkedRing6339_7145 : ReverseStar.ringCheck adjRow6339 orders6339_7145 = true := by decide +kernel
noncomputable def orders6340_7146 : Rules.Star.Rows := [[5, 6, 19, 14, 15, 16, 17, 18], [11, 15, 13, 19, 21], [11, 12, 16, 13, 14], [12, 20, 17, 13, 15], [1, 2, 3, 18, 13, 16, 20], [3, 4, 5, 13, 17], [6, 7, 8, 22, 21, 14, 13], [0, 1, 17, 16, 12], [10, 11, 14, 19, 22], [8, 9, 10, 21, 19]]
theorem checkedRing6340_7146 : ReverseStar.ringCheck adjRow6340 orders6340_7146 = true := by decide +kernel
noncomputable def orders6341_7147 : Rules.Star.Rows := [[9, 18, 14, 16, 15, 19, 21, 22], [0, 17, 16, 13, 18, 11, 12], [2, 3, 4, 20, 19, 13, 16], [2, 15, 13, 14, 17], [0, 1, 2, 16, 14], [9, 10, 11, 14, 13], [6, 21, 13, 15, 20], [4, 5, 6, 19, 15], [6, 7, 22, 13, 19], [7, 8, 9, 13, 21]]
theorem checkedRing6341_7147 : ReverseStar.ringCheck adjRow6341 orders6341_7147 = true := by decide +kernel
noncomputable def orders6342_7148 : Rules.Star.Rows := [[4, 5, 6, 18, 14, 15, 16, 17], [11, 15, 13, 18, 20], [11, 19, 16, 13, 14], [1, 2, 17, 13, 15, 19, 21], [2, 3, 4, 13, 16], [6, 7, 8, 22, 20, 14, 13], [11, 12, 21, 16, 15], [10, 11, 14, 18, 22], [0, 1, 16, 19, 12], [8, 9, 10, 20, 18]]
theorem checkedRing6342_7148 : ReverseStar.ringCheck adjRow6342 orders6342_7148 = true := by decide +kernel
noncomputable def orders6344_7149 : Rules.Star.Rows := [[3, 17, 16, 15, 10, 20, 19, 18], [10, 14, 16, 12, 11], [12, 15, 14, 17, 21], [1, 23, 21, 16, 14, 3, 2], [3, 14, 19, 22, 24, 5, 4], [8, 22, 18, 14, 20], [8, 19, 14, 10, 9], [12, 16, 17, 23, 13], [7, 24, 18, 19, 8], [0, 13, 21, 17, 1], [5, 18, 22, 7, 6]]
theorem checkedRing6344_7149 : ReverseStar.ringCheck adjRow6344 orders6344_7149 = true := by decide +kernel
noncomputable def orders6345_7150 : Rules.Star.Rows := [[2, 15, 16, 6, 17, 18, 19, 20], [2, 3, 21, 16, 14], [5, 6, 14, 15, 21], [6, 7, 8, 18, 14], [8, 9, 24, 22, 19, 14, 17], [12, 13, 23, 20, 14, 18, 22], [1, 2, 14, 19, 23], [3, 4, 5, 16, 15], [11, 12, 19, 18, 24], [0, 1, 20, 19, 13], [9, 10, 11, 22, 18]]
theorem checkedRing6345_7150 : ReverseStar.ringCheck adjRow6345 orders6345_7150 = true := by decide +kernel
noncomputable def orders6346_7151 : Rules.Star.Rows := [[5, 15, 16, 17, 18, 11, 19, 20], [3, 16, 14, 5, 4], [2, 17, 14, 15, 3], [2, 21, 18, 14, 16], [11, 14, 17, 21, 23, 13, 12], [10, 22, 20, 14, 11], [5, 14, 19, 22, 24, 7, 6], [1, 23, 18, 17, 2], [9, 24, 20, 19, 10], [0, 13, 18, 21, 1], [7, 20, 22, 9, 8]]
theorem checkedRing6346_7151 : ReverseStar.ringCheck adjRow6346 orders6346_7151 = true := by decide +kernel
noncomputable def orders6347_7152 : Rules.Star.Rows := [[4, 15, 16, 17, 11, 18, 19, 20], [2, 16, 14, 4, 3], [2, 21, 17, 14, 15], [11, 14, 16, 21, 23, 13, 12], [9, 19, 14, 11, 10], [9, 22, 20, 14, 18], [4, 14, 19, 22, 24, 6, 5], [1, 23, 17, 16, 2], [8, 24, 20, 19, 9], [0, 13, 17, 21, 1], [6, 20, 22, 8, 7]]
theorem checkedRing6347_7152 : ReverseStar.ringCheck adjRow6347 orders6347_7152 = true := by decide +kernel
noncomputable def orders6348_7153 : Rules.Star.Rows := [[3, 17, 16, 15, 20, 7, 19, 18], [12, 23, 20, 14, 16], [12, 15, 14, 17, 21], [1, 24, 21, 16, 14, 3, 2], [3, 14, 19, 22, 4], [6, 22, 18, 14, 7], [7, 14, 15, 23, 25, 9, 8], [12, 16, 17, 24, 13], [4, 18, 19, 6, 5], [11, 25, 20, 15, 12], [0, 13, 21, 17, 1], [9, 20, 23, 11, 10]]
theorem checkedRing6348_7153 : ReverseStar.ringCheck adjRow6348 orders6348_7153 = true := by decide +kernel
noncomputable def orders6354_7154 : Rules.Star.Rows := [[2, 3, 19, 18, 15, 16, 14, 17], [0, 17, 13, 16, 20, 11, 12], [6, 7, 22, 21, 16, 13, 18], [13, 15, 21, 20, 14], [0, 1, 2, 13, 14], [5, 6, 15, 13, 19], [3, 4, 5, 18, 13], [10, 11, 14, 16, 21], [9, 10, 20, 16, 15, 22], [7, 8, 9, 21, 15]]
theorem checkedRing6354_7154 : ReverseStar.ringCheck adjRow6354 orders6354_7154 = true := by decide +kernel
noncomputable def orders6355_7155 : Rules.Star.Rows := [[4, 20, 19, 14, 16, 15, 21, 22], [7, 8, 9, 17, 16, 13, 19], [0, 21, 13, 16, 18, 11, 12], [13, 14, 17, 18, 15], [9, 10, 18, 16, 14], [10, 11, 15, 16, 17], [6, 7, 14, 13, 20], [4, 5, 6, 19, 13], [0, 1, 2, 22, 13, 15], [2, 3, 4, 13, 21]]
theorem checkedRing6355_7155 : ReverseStar.ringCheck adjRow6355 orders6355_7155 = true := by decide +kernel
noncomputable def orders6357_7156 : Rules.Star.Rows := [[3, 19, 14, 16, 15, 20, 21, 22], [5, 6, 7, 17, 16, 13, 19], [9, 10, 11, 20, 13, 16, 18], [13, 14, 17, 18, 15], [7, 8, 18, 16, 14], [8, 9, 15, 16, 17], [3, 4, 5, 14, 13], [0, 21, 13, 15, 11, 12], [0, 1, 22, 13, 20], [1, 2, 3, 13, 21]]
theorem checkedRing6357_7156 : ReverseStar.ringCheck adjRow6357 orders6357_7156 = true := by decide +kernel
noncomputable def orders6359_7157 : Rules.Star.Rows := [[3, 19, 18, 14, 16, 15, 20, 21], [0, 12, 11, 17, 16, 13, 18], [6, 20, 13, 16, 22, 8, 7], [13, 14, 17, 22, 15], [10, 22, 16, 14, 11], [0, 14, 13, 19, 1], [1, 18, 13, 3, 2], [5, 21, 13, 15, 6], [3, 13, 20, 5, 4], [8, 15, 16, 17, 10, 9]]
theorem checkedRing6359_7157 : ReverseStar.ringCheck adjRow6359 orders6359_7157 = true := by decide +kernel
noncomputable def orders6360_7158 : Rules.Star.Rows := [[5, 6, 7, 16, 17, 18, 14, 15], [1, 19, 15, 13, 18], [3, 4, 5, 13, 14, 19], [7, 8, 9, 22, 20, 17, 13], [13, 16, 20, 21, 18], [0, 1, 14, 13, 17, 21, 12], [1, 2, 3, 15, 14], [11, 21, 17, 16, 22], [11, 12, 18, 17, 20], [9, 10, 11, 20, 16]]
theorem checkedRing6360_7158 : ReverseStar.ringCheck adjRow6360 orders6360_7158 = true := by decide +kernel
noncomputable def orders6361_7159 : Rules.Star.Rows := [[0, 1, 15, 14, 18, 17, 16, 12], [13, 15, 19, 21, 18], [1, 2, 3, 19, 14, 13], [11, 12, 13, 17, 20], [7, 8, 22, 20, 16, 13, 18], [5, 6, 7, 17, 13, 14, 21], [3, 4, 21, 14, 15], [10, 11, 16, 17, 22], [4, 5, 18, 14, 19], [8, 9, 10, 20, 17]]
theorem checkedRing6361_7159 : ReverseStar.ringCheck adjRow6361 orders6361_7159 = true := by decide +kernel
noncomputable def orders6366_7160 : Rules.Star.Rows := [[6, 7, 8, 17, 14, 15, 16], [10, 11, 19, 18, 15, 13, 17], [3, 4, 16, 13, 14, 18, 21, 22], [4, 5, 6, 13, 15], [8, 9, 10, 14, 13], [14, 19, 20, 21, 15], [11, 12, 20, 18, 14], [0, 21, 18, 19, 12], [0, 1, 22, 15, 18, 20], [1, 2, 3, 15, 21]]
theorem checkedRing6366_7160 : ReverseStar.ringCheck adjRow6366 orders6366_7160 = true := by decide +kernel
noncomputable def orders6371_7161 : Rules.Star.Rows := [[1, 2, 3, 14, 18, 17, 16, 15], [3, 4, 5, 18, 13], [0, 1, 13, 16, 19, 12], [13, 17, 20, 19, 15], [9, 10, 20, 16, 13, 18, 21], [5, 6, 22, 21, 17, 13, 14], [11, 12, 15, 16, 20], [10, 11, 19, 16, 17], [8, 9, 17, 18, 22], [6, 7, 8, 21, 18]]
theorem checkedRing6371_7161 : ReverseStar.ringCheck adjRow6371 orders6371_7161 = true := by decide +kernel
noncomputable def orders6372_7162 : Rules.Star.Rows := [[9, 10, 22, 21, 16, 15, 18], [1, 2, 20, 19, 15, 16, 17], [5, 6, 7, 18, 13, 16, 14, 19], [13, 21, 17, 14, 15], [0, 1, 14, 16, 21], [7, 8, 9, 13, 15], [4, 5, 15, 14, 20], [2, 3, 4, 19, 14], [0, 17, 16, 13, 22, 12], [10, 11, 12, 21, 13]]
theorem checkedRing6372_7162 : ReverseStar.ringCheck adjRow6372 orders6372_7162 = true := by decide +kernel
noncomputable def orders6373_7163 : Rules.Star.Rows := [[9, 10, 19, 17, 16, 14, 20], [5, 6, 7, 20, 13, 16, 15, 21], [0, 1, 22, 21, 14, 16, 18], [13, 17, 18, 15, 14], [12, 18, 16, 13, 19], [0, 15, 16, 17, 12], [10, 11, 12, 17, 13], [7, 8, 9, 13, 14], [3, 4, 5, 14, 15, 22], [1, 2, 3, 21, 15]]
theorem checkedRing6373_7163 : ReverseStar.ringCheck adjRow6373 orders6373_7163 = true := by decide +kernel
noncomputable def orders6374_7164 : Rules.Star.Rows := [[2, 3, 21, 20, 16, 15, 14, 17], [0, 17, 13, 15, 22, 19, 12], [13, 16, 18, 22, 14], [7, 8, 9, 18, 15, 13, 20], [0, 1, 2, 13, 14], [9, 10, 22, 15, 16], [10, 11, 12, 14, 22], [5, 6, 7, 16, 13, 21], [3, 4, 5, 20, 13], [10, 19, 14, 15, 18]]
theorem checkedRing6374_7164 : ReverseStar.ringCheck adjRow6374 orders6374_7164 = true := by decide +kernel
noncomputable def orders6377_7165 : Rules.Star.Rows := [[6, 7, 8, 19, 18, 17, 16, 15], [5, 6, 14, 16, 20], [3, 20, 15, 14, 17, 21], [0, 1, 21, 16, 14, 18, 13], [13, 17, 14, 19, 22], [8, 9, 10, 23, 22, 18, 14], [3, 4, 5, 15, 16], [1, 2, 3, 16, 17], [12, 13, 18, 19, 23], [10, 11, 12, 22, 19]]
theorem checkedRing6377_7165 : ReverseStar.ringCheck adjRow6377 orders6377_7165 = true := by decide +kernel
noncomputable def orders6378_7166 : Rules.Star.Rows := [[7, 8, 20, 19, 18, 17, 16, 15], [5, 6, 7, 14, 16], [4, 5, 15, 14, 17], [3, 4, 16, 14, 18, 21], [1, 21, 17, 14, 19], [0, 1, 18, 14, 20, 22, 13], [8, 9, 10, 23, 22, 19, 14], [1, 2, 3, 17, 18], [12, 13, 19, 20, 23], [10, 11, 12, 22, 20]]
theorem checkedRing6378_7166 : ReverseStar.ringCheck adjRow6378 orders6378_7166 = true := by decide +kernel
noncomputable def orders6379_7167 : Rules.Star.Rows := [[3, 4, 5, 19, 15, 16, 17, 18], [10, 16, 14, 19, 21], [10, 11, 17, 14, 15], [11, 12, 20, 18, 14, 16], [1, 2, 3, 14, 17, 20, 22], [5, 6, 7, 23, 21, 15, 14], [12, 13, 22, 18, 17], [9, 10, 15, 19, 23], [0, 1, 18, 20, 13], [7, 8, 9, 21, 19]]
theorem checkedRing6379_7167 : ReverseStar.ringCheck adjRow6379 orders6379_7167 = true := by decide +kernel
noncomputable def orders6380_7168 : Rules.Star.Rows := [[3, 4, 5, 17, 16, 15, 19, 18], [8, 21, 19, 14, 16], [7, 8, 15, 14, 17], [5, 6, 7, 16, 14], [1, 2, 3, 14, 19, 20, 22], [10, 23, 20, 18, 14, 15, 21], [12, 13, 22, 18, 19, 23], [8, 9, 10, 19, 15], [0, 1, 18, 20, 13], [10, 11, 12, 20, 19]]
theorem checkedRing6380_7168 : ReverseStar.ringCheck adjRow6380 orders6380_7168 = true := by decide +kernel
noncomputable def orders6381_7169 : Rules.Star.Rows := [[0, 1, 17, 16, 15, 19, 18, 13], [7, 8, 19, 14, 16], [6, 7, 15, 14, 17, 20], [1, 2, 3, 22, 20, 16, 14], [12, 13, 14, 19, 21], [8, 9, 23, 21, 18, 14, 15], [5, 6, 16, 17, 22], [11, 12, 18, 19, 23], [3, 4, 5, 20, 17], [9, 10, 11, 21, 19]]
theorem checkedRing6381_7169 : ReverseStar.ringCheck adjRow6381 orders6381_7169 = true := by decide +kernel
noncomputable def orders6382_7170 : Rules.Star.Rows := [[1, 2, 3, 17, 18, 19, 15, 16], [13, 16, 14, 19, 21], [0, 1, 14, 15, 13], [3, 4, 5, 22, 20, 18, 14], [8, 9, 19, 14, 17, 20], [9, 10, 23, 21, 15, 14, 18], [7, 8, 18, 17, 22], [12, 13, 15, 19, 23], [5, 6, 7, 20, 17], [10, 11, 12, 21, 19]]
theorem checkedRing6382_7170 : ReverseStar.ringCheck adjRow6382 orders6382_7170 = true := by decide +kernel
noncomputable def orders6383_7171 : Rules.Star.Rows := [[6, 7, 20, 19, 18, 17, 16, 15], [4, 5, 6, 14, 16], [3, 4, 15, 14, 17], [1, 2, 3, 16, 14, 18], [1, 17, 14, 19, 21], [12, 13, 21, 18, 14, 20, 22], [7, 8, 9, 23, 22, 19, 14], [0, 1, 18, 19, 13], [11, 12, 19, 20, 23], [9, 10, 11, 22, 20]]
theorem checkedRing6383_7171 : ReverseStar.ringCheck adjRow6383 orders6383_7171 = true := by decide +kernel
noncomputable def orders6384_7172 : Rules.Star.Rows := [[6, 7, 8, 19, 18, 17, 16, 15], [4, 5, 6, 14, 16], [3, 4, 15, 14, 17, 20], [1, 20, 16, 14, 18], [0, 1, 17, 14, 19, 21, 13], [8, 9, 23, 22, 21, 18, 14], [1, 2, 3, 16, 17], [12, 13, 18, 19, 22], [11, 12, 21, 19, 23], [9, 10, 11, 22, 19]]
theorem checkedRing6384_7172 : ReverseStar.ringCheck adjRow6384 orders6384_7172 = true := by decide +kernel
noncomputable def orders6385_7173 : Rules.Star.Rows := [[0, 1, 16, 17, 18, 19, 15, 13], [12, 13, 14, 19, 22], [1, 20, 21, 17, 14], [5, 6, 7, 18, 14, 16, 21], [7, 8, 19, 14, 17], [8, 9, 23, 22, 15, 14, 18], [1, 2, 3, 21, 16], [3, 4, 5, 17, 16, 20], [11, 12, 15, 19, 23], [9, 10, 11, 22, 19]]
theorem checkedRing6385_7173 : ReverseStar.ringCheck adjRow6385 orders6385_7173 = true := by decide +kernel
noncomputable def orders6386_7174 : Rules.Star.Rows := [[4, 5, 6, 19, 15, 16, 17, 18], [11, 16, 14, 19, 21], [11, 12, 20, 17, 14, 15], [1, 2, 18, 14, 16, 20, 22], [2, 3, 4, 14, 17], [6, 7, 8, 23, 21, 15, 14], [12, 13, 22, 17, 16], [10, 11, 15, 19, 23], [0, 1, 17, 20, 13], [8, 9, 10, 21, 19]]
theorem checkedRing6386_7174 : ReverseStar.ringCheck adjRow6386 orders6386_7174 = true := by decide +kernel
noncomputable def orders6387_7175 : Rules.Star.Rows := [[4, 5, 6, 19, 18, 17, 16, 15], [3, 4, 14, 16, 20], [0, 1, 20, 15, 14, 17, 13], [13, 16, 14, 18, 21], [10, 23, 21, 17, 14, 19, 22], [6, 7, 8, 22, 18, 14], [1, 2, 3, 15, 16], [12, 13, 17, 18, 23], [8, 9, 10, 18, 19], [10, 11, 12, 21, 18]]
theorem checkedRing6387_7175 : ReverseStar.ringCheck adjRow6387 orders6387_7175 = true := by decide +kernel
noncomputable def orders6388_7176 : Rules.Star.Rows := [[3, 15, 16, 17, 18, 19, 20, 21], [3, 4, 5, 16, 14], [5, 6, 7, 17, 14, 15], [7, 22, 18, 14, 16], [9, 10, 11, 19, 14, 17, 22], [11, 23, 20, 14, 18], [0, 1, 21, 14, 19, 23, 13], [1, 2, 3, 14, 20], [7, 8, 9, 18, 17], [11, 12, 13, 20, 19]]
theorem checkedRing6388_7176 : ReverseStar.ringCheck adjRow6388 orders6388_7176 = true := by decide +kernel
noncomputable def orders6389_7177 : Rules.Star.Rows := [[7, 8, 20, 19, 18, 17, 16, 15], [5, 6, 7, 14, 16], [4, 5, 15, 14, 17], [3, 4, 16, 14, 18], [1, 2, 3, 17, 14, 19, 21], [13, 21, 18, 14, 20, 22], [8, 9, 10, 23, 22, 19, 14], [0, 1, 18, 19, 13], [12, 13, 19, 20, 23], [10, 11, 12, 22, 20]]
theorem checkedRing6389_7177 : ReverseStar.ringCheck adjRow6389 orders6389_7177 = true := by decide +kernel
noncomputable def orders6392_7178 : Rules.Star.Rows := [[4, 5, 6, 17, 16, 15, 19, 18], [12, 13, 19, 14, 16], [11, 12, 15, 14, 17, 20], [6, 7, 23, 22, 20, 16, 14], [3, 4, 14, 19, 21], [0, 1, 21, 18, 14, 15, 13], [10, 11, 16, 17, 22], [1, 2, 3, 18, 19], [9, 10, 20, 17, 23], [7, 8, 9, 22, 17]]
theorem checkedRing6392_7178 : ReverseStar.ringCheck adjRow6392 orders6392_7178 = true := by decide +kernel
noncomputable def orders6393_7179 : Rules.Star.Rows := [[1, 2, 3, 17, 16, 15, 19, 18], [6, 7, 19, 14, 16], [5, 6, 15, 14, 17], [3, 4, 5, 16, 14], [1, 14, 19, 21, 23, 22, 20], [7, 8, 9, 21, 18, 14, 15], [0, 1, 18, 22, 13], [9, 10, 11, 23, 18, 19], [12, 13, 20, 18, 23], [11, 12, 22, 18, 21]]
theorem checkedRing6393_7179 : ReverseStar.ringCheck adjRow6393 orders6393_7179 = true := by decide +kernel
noncomputable def orders6394_7180 : Rules.Star.Rows := [[8, 18, 17, 16, 15, 21, 20, 19], [1, 21, 14, 16, 2], [2, 15, 14, 17, 3], [3, 16, 14, 18, 22, 5, 4], [7, 22, 17, 14, 8], [8, 14, 20, 10, 9], [10, 19, 14, 21, 23, 11], [0, 13, 23, 20, 14, 15, 1], [5, 17, 18, 7, 6], [11, 20, 21, 13, 12]]
theorem checkedRing6394_7180 : ReverseStar.ringCheck adjRow6394 orders6394_7180 = true := by decide +kernel
noncomputable def orders6395_7181 : Rules.Star.Rows := [[7, 8, 15, 16, 17, 18, 19, 20], [8, 9, 10, 16, 14], [10, 23, 21, 17, 14, 15], [0, 1, 18, 14, 16, 21, 13], [1, 2, 19, 14, 17], [2, 3, 4, 22, 20, 14, 18], [6, 7, 14, 19, 22], [12, 13, 17, 16, 23], [4, 5, 6, 20, 19], [10, 11, 12, 21, 16]]
theorem checkedRing6395_7181 : ReverseStar.ringCheck adjRow6395 orders6395_7181 = true := by decide +kernel
noncomputable def orders6396_7182 : Rules.Star.Rows := [[1, 2, 3, 17, 16, 15, 19, 18], [6, 7, 19, 14, 16], [5, 6, 15, 14, 17], [3, 4, 5, 16, 14], [1, 14, 19, 21, 23, 22, 20], [7, 8, 9, 21, 18, 14, 15], [0, 1, 18, 22, 13], [9, 10, 23, 18, 19], [12, 13, 20, 18, 23], [10, 11, 12, 22, 18, 21]]
theorem checkedRing6396_7182 : ReverseStar.ringCheck adjRow6396 orders6396_7182 = true := by decide +kernel
noncomputable def orders6398_7183 : Rules.Star.Rows := [[6, 7, 8, 19, 18, 17, 16, 15], [4, 5, 6, 14, 16], [4, 15, 14, 17, 20, 22], [0, 1, 20, 16, 14, 18, 13], [13, 17, 14, 19, 21], [8, 9, 10, 23, 21, 18, 14], [1, 2, 22, 16, 17], [12, 13, 18, 19, 23], [2, 3, 4, 16, 20], [10, 11, 12, 21, 19]]
theorem checkedRing6398_7183 : ReverseStar.ringCheck adjRow6398 orders6398_7183 = true := by decide +kernel
noncomputable def orders6399_7184 : Rules.Star.Rows := [[3, 4, 15, 16, 17, 18, 19, 20], [4, 5, 6, 16, 14], [6, 7, 17, 14, 15], [7, 8, 21, 18, 14, 16], [10, 23, 22, 19, 14, 17, 21], [0, 1, 20, 14, 18, 22, 13], [1, 2, 3, 14, 19], [8, 9, 10, 18, 17], [12, 13, 19, 18, 23], [10, 11, 12, 22, 18]]
theorem checkedRing6399_7184 : ReverseStar.ringCheck adjRow6399 orders6399_7184 = true := by decide +kernel
end DFlat.Cartwheel.Cover
