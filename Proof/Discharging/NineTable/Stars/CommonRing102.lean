import ReverseStar
import AdjProbeRows102
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders6532_168 : Rules.Star.Rows := [[9, 18, 17, 15, 24, 23, 22], [0, 24, 14, 17, 16, 20, 1], [4, 21, 20, 15, 17, 19, 6, 5], [14, 18, 19, 16, 15], [8, 19, 17, 14, 9], [6, 16, 17, 18, 8, 7], [1, 15, 16, 21, 2], [2, 20, 16, 4, 3], [9, 14, 23, 11, 10], [11, 22, 14, 24, 13, 12], [0, 13, 23, 14, 15]]
theorem checkedRing6532_168 : ReverseStar.ringCheck adjRow6532 orders6532_168 = true := by decide +kernel
noncomputable def orders6545_169 : Rules.Star.Rows := [[5, 6, 7, 19, 18, 17, 16, 15], [4, 5, 14, 16, 20], [14, 17, 21, 20, 15], [1, 21, 16, 14, 18, 22, 23], [9, 10, 24, 22, 17, 14, 19], [7, 8, 9, 18, 14], [3, 4, 15, 16, 21], [1, 2, 3, 20, 16, 17], [12, 13, 23, 17, 18, 24], [0, 1, 17, 22, 13], [10, 11, 12, 22, 18]]
theorem checkedRing6545_169 : ReverseStar.ringCheck adjRow6545 orders6545_169 = true := by decide +kernel
noncomputable def orders6546_170 : Rules.Star.Rows := [[3, 4, 17, 16, 15, 21, 24], [11, 12, 13, 22, 21, 14, 16], [10, 11, 15, 14, 17, 18, 19, 20], [4, 5, 6, 18, 16, 14], [6, 7, 19, 16, 17], [7, 8, 20, 16, 18], [8, 9, 10, 16, 19], [14, 15, 22, 23, 24], [0, 23, 21, 15, 13], [0, 1, 24, 21, 22], [1, 2, 3, 14, 21, 23]]
theorem checkedRing6546_170 : ReverseStar.ringCheck adjRow6546 orders6546_170 = true := by decide +kernel
noncomputable def orders6552_171 : Rules.Star.Rows := [[4, 5, 21, 15, 17, 16, 22], [9, 10, 18, 17, 14, 21, 23], [0, 24, 22, 14, 17, 19, 20, 13], [14, 15, 18, 19, 16], [10, 11, 19, 17, 15], [11, 20, 16, 17, 18], [11, 12, 13, 16, 19], [5, 6, 7, 23, 15, 14], [2, 3, 4, 14, 16, 24], [7, 8, 9, 15, 21], [0, 1, 2, 22, 16]]
theorem checkedRing6552_171 : ReverseStar.ringCheck adjRow6552 orders6552_171 = true := by decide +kernel
noncomputable def orders6553_172 : Rules.Star.Rows := [[7, 8, 20, 19, 18, 17, 16, 15], [5, 6, 7, 14, 16], [5, 15, 14, 17, 21], [14, 18, 22, 21, 16], [1, 2, 22, 17, 14, 19, 23], [10, 11, 24, 23, 18, 14, 20], [8, 9, 10, 19, 14], [4, 5, 16, 17, 22], [2, 3, 4, 21, 17, 18], [0, 1, 18, 19, 24, 13], [11, 12, 13, 23, 19]]
theorem checkedRing6553_172 : ReverseStar.ringCheck adjRow6553 orders6553_172 = true := by decide +kernel
noncomputable def orders6556_173 : Rules.Star.Rows := [[3, 4, 5, 16, 15, 19, 18, 17], [14, 16, 20, 22, 19], [5, 6, 20, 15, 14], [1, 2, 3, 14, 18], [1, 17, 14, 19, 21, 24, 23], [9, 10, 21, 18, 14, 15, 22], [6, 7, 22, 15, 16], [10, 11, 24, 18, 19], [7, 8, 9, 19, 15, 20], [0, 1, 18, 24, 13], [11, 12, 13, 23, 18, 21]]
theorem checkedRing6556_173 : ReverseStar.ringCheck adjRow6556 orders6556_173 = true := by decide +kernel
noncomputable def orders6557_174 : Rules.Star.Rows := [[8, 18, 17, 15, 24, 23, 22], [0, 24, 14, 17, 16, 20, 1], [4, 21, 20, 15, 17, 19, 6, 5], [14, 18, 19, 16, 15], [7, 19, 17, 14, 8], [6, 16, 17, 18, 7], [1, 15, 16, 21, 2], [2, 20, 16, 4, 3], [8, 14, 23, 10, 9], [10, 22, 14, 24, 12, 11], [0, 13, 12, 23, 14, 15]]
theorem checkedRing6557_174 : ReverseStar.ringCheck adjRow6557 orders6557_174 = true := by decide +kernel
noncomputable def orders6566_175 : Rules.Star.Rows := [[11, 22, 21, 15, 17, 23, 24], [6, 19, 16, 17, 14, 21, 7], [1, 18, 17, 15, 19, 20, 3, 2], [14, 15, 16, 18, 23], [0, 23, 17, 16, 1], [5, 20, 16, 15, 6], [3, 16, 19, 5, 4], [7, 15, 14, 22, 9, 8], [9, 21, 14, 11, 10], [0, 13, 24, 14, 17, 18], [11, 14, 23, 13, 12]]
theorem checkedRing6566_175 : ReverseStar.ringCheck adjRow6566 orders6566_175 = true := by decide +kernel
noncomputable def orders6570_176 : Rules.Star.Rows := [[0, 13, 12, 22, 15, 17, 21], [9, 23, 16, 17, 14, 22, 10], [5, 20, 19, 18, 17, 15, 23, 24], [14, 15, 16, 18, 21], [2, 21, 17, 16, 19], [2, 18, 16, 20, 3], [3, 19, 16, 5, 4], [0, 14, 17, 18, 2, 1], [10, 15, 14, 12, 11], [7, 24, 16, 15, 9, 8], [5, 16, 23, 7, 6]]
theorem checkedRing6570_176 : ReverseStar.ringCheck adjRow6570 orders6570_176 = true := by decide +kernel
noncomputable def orders6579_177 : Rules.Star.Rows := [[0, 1, 22, 17, 15, 21, 23], [8, 9, 21, 14, 17, 16, 19], [3, 4, 5, 20, 19, 15, 17, 18], [14, 22, 18, 16, 15], [2, 3, 16, 17, 22], [7, 8, 15, 16, 20], [5, 6, 7, 19, 16], [9, 10, 24, 23, 14, 15], [1, 2, 18, 17, 14], [0, 14, 21, 24, 12, 13], [10, 11, 12, 23, 21]]
theorem checkedRing6579_177 : ReverseStar.ringCheck adjRow6579 orders6579_177 = true := by decide +kernel
noncomputable def orders6528_178 : Rules.Star.Rows := [[2, 18, 24, 23, 15, 17, 16, 19], [9, 20, 17, 14, 23, 11, 10], [4, 19, 14, 17, 21, 22, 5], [14, 15, 20, 21, 16], [0, 24, 14, 2, 1], [2, 14, 16, 4, 3], [8, 21, 17, 15, 9], [7, 22, 16, 17, 20, 8], [5, 16, 21, 7, 6], [11, 15, 14, 24, 13, 12], [0, 13, 23, 14, 18]]
theorem checkedRing6528_178 : ReverseStar.ringCheck adjRow6528 orders6528_178 = true := by decide +kernel
noncomputable def orders6529_179 : Rules.Star.Rows := [[0, 1, 24, 23, 20, 16, 17, 15], [0, 14, 17, 18, 19, 12, 13], [6, 7, 8, 17, 14, 20, 21], [8, 9, 18, 15, 14, 16], [9, 10, 19, 15, 17], [10, 11, 12, 15, 18], [14, 23, 22, 21, 16], [5, 6, 16, 20, 22], [4, 5, 21, 20, 23], [3, 4, 22, 20, 14, 24], [1, 2, 3, 23, 14]]
theorem checkedRing6529_179 : ReverseStar.ringCheck adjRow6529 orders6529_179 = true := by decide +kernel
noncomputable def orders6530_180 : Rules.Star.Rows := [[0, 1, 2, 24, 23, 20, 15, 16], [7, 8, 17, 16, 14, 20, 21], [0, 14, 15, 17, 18, 19, 13], [8, 9, 10, 18, 16, 15], [10, 11, 19, 16, 17], [11, 12, 13, 16, 18], [14, 23, 22, 21, 15], [6, 7, 15, 20, 22], [5, 6, 21, 20, 23], [4, 5, 22, 20, 14, 24], [2, 3, 4, 23, 14]]
theorem checkedRing6530_180 : ReverseStar.ringCheck adjRow6530 orders6530_180 = true := by decide +kernel
noncomputable def orders6531_181 : Rules.Star.Rows := [[7, 19, 18, 16, 17, 15, 20, 23], [1, 2, 3, 21, 20, 14, 17], [10, 11, 12, 24, 17, 14, 18], [0, 1, 15, 14, 16, 24], [9, 10, 16, 14, 19], [7, 8, 9, 18, 14], [14, 15, 21, 22, 23], [3, 4, 22, 20, 15], [4, 5, 23, 20, 21], [5, 6, 7, 14, 20, 22], [0, 17, 16, 12, 13]]
theorem checkedRing6531_181 : ReverseStar.ringCheck adjRow6531 orders6531_181 = true := by decide +kernel
noncomputable def orders6533_182 : Rules.Star.Rows := [[8, 9, 10, 22, 20, 16, 15, 17], [14, 16, 24, 23, 19, 18, 17], [0, 1, 24, 15, 14, 20, 21], [6, 7, 8, 14, 15, 18], [5, 6, 17, 15, 19], [4, 5, 18, 15, 23], [12, 21, 16, 14, 22], [0, 16, 20, 12, 13], [10, 11, 12, 20, 14], [3, 4, 19, 15, 24], [1, 2, 3, 23, 15, 16]]
theorem checkedRing6533_182 : ReverseStar.ringCheck adjRow6533 orders6533_182 = true := by decide +kernel
noncomputable def orders6534_183 : Rules.Star.Rows := [[3, 18, 17, 15, 16, 20, 23, 24], [8, 9, 10, 16, 14, 17, 19], [10, 11, 12, 21, 20, 14, 15], [5, 6, 19, 15, 14, 18], [3, 4, 5, 17, 14], [6, 7, 8, 15, 17], [14, 16, 21, 22, 23], [12, 13, 22, 20, 16], [0, 23, 20, 21, 13], [0, 1, 24, 14, 20, 22], [1, 2, 3, 14, 23]]
theorem checkedRing6534_183 : ReverseStar.ringCheck adjRow6534 orders6534_183 = true := by decide +kernel
noncomputable def orders6535_184 : Rules.Star.Rows := [[7, 8, 9, 22, 15, 17, 16, 20], [0, 19, 17, 14, 22, 23, 24], [3, 4, 21, 20, 14, 17, 18], [14, 15, 19, 18, 16], [2, 3, 16, 17, 19], [0, 1, 2, 18, 17, 15], [6, 7, 14, 16, 21], [4, 5, 6, 20, 16], [9, 10, 23, 15, 14], [10, 11, 12, 24, 15, 22], [0, 15, 23, 12, 13]]
theorem checkedRing6535_184 : ReverseStar.ringCheck adjRow6535 orders6535_184 = true := by decide +kernel
noncomputable def orders6536_185 : Rules.Star.Rows := [[15, 17, 16, 19, 21, 22, 20, 18], [8, 9, 10, 23, 17, 14, 18], [0, 1, 2, 19, 14, 17, 24], [12, 24, 16, 14, 15, 23], [7, 8, 15, 14, 20], [2, 3, 21, 14, 16], [6, 7, 18, 14, 22], [3, 4, 22, 14, 19], [4, 5, 6, 20, 14, 21], [10, 11, 12, 17, 15], [0, 16, 17, 12, 13]]
theorem checkedRing6536_185 : ReverseStar.ringCheck adjRow6536 orders6536_185 = true := by decide +kernel
noncomputable def orders6538_186 : Rules.Star.Rows := [[6, 7, 18, 19, 20, 15, 16, 17], [1, 21, 16, 14, 20], [14, 15, 21, 22, 17], [4, 5, 6, 14, 16, 22], [7, 8, 23, 19, 14], [10, 11, 24, 20, 14, 18, 23], [0, 1, 15, 14, 19, 24, 13], [1, 2, 22, 16, 15], [2, 3, 4, 17, 16, 21], [8, 9, 10, 19, 18], [11, 12, 13, 20, 19]]
theorem checkedRing6538_186 : ReverseStar.ringCheck adjRow6538 orders6538_186 = true := by decide +kernel
noncomputable def orders6539_187 : Rules.Star.Rows := [[1, 2, 22, 19, 15, 16, 17, 20], [6, 7, 8, 16, 14, 19, 24], [8, 9, 18, 17, 14, 15], [11, 12, 21, 20, 14, 16, 18], [9, 10, 11, 17, 16], [14, 22, 23, 24, 15], [0, 1, 14, 17, 21], [0, 20, 17, 12, 13], [2, 3, 23, 19, 14], [3, 4, 24, 19, 22], [4, 5, 6, 15, 19, 23]]
theorem checkedRing6539_187 : ReverseStar.ringCheck adjRow6539 orders6539_187 = true := by decide +kernel
noncomputable def orders6542_188 : Rules.Star.Rows := [[4, 5, 6, 16, 15, 19, 18, 17], [14, 16, 20, 22, 19], [6, 7, 8, 20, 15, 14], [2, 3, 4, 14, 18], [1, 2, 17, 14, 19, 21, 23], [10, 24, 21, 18, 14, 15, 22], [8, 9, 22, 15, 16], [12, 13, 23, 18, 19, 24], [9, 10, 19, 15, 20], [0, 1, 18, 21, 13], [10, 11, 12, 21, 19]]
theorem checkedRing6542_188 : ReverseStar.ringCheck adjRow6542 orders6542_188 = true := by decide +kernel
noncomputable def orders6543_189 : Rules.Star.Rows := [[3, 22, 20, 16, 15, 17, 21, 23], [14, 16, 18, 19, 24, 17], [6, 7, 8, 18, 15, 14, 20], [0, 21, 14, 15, 24, 12, 13], [8, 9, 19, 15, 16], [9, 10, 24, 15, 18], [5, 6, 16, 14, 22], [0, 1, 23, 14, 17], [3, 4, 5, 20, 14], [1, 2, 3, 14, 21], [10, 11, 12, 17, 15, 19]]
theorem checkedRing6543_189 : ReverseStar.ringCheck adjRow6543 orders6543_189 = true := by decide +kernel
noncomputable def orders6544_190 : Rules.Star.Rows := [[9, 20, 19, 18, 15, 17, 16, 21], [2, 23, 17, 14, 18, 24, 3], [11, 21, 14, 17, 22, 13, 12], [14, 15, 23, 22, 16], [5, 24, 15, 14, 19, 6], [6, 18, 14, 20, 7], [7, 19, 14, 9, 8], [9, 14, 16, 11, 10], [0, 13, 16, 17, 23], [0, 22, 17, 15, 2, 1], [3, 15, 18, 5, 4]]
theorem checkedRing6544_190 : ReverseStar.ringCheck adjRow6544 orders6544_190 = true := by decide +kernel
noncomputable def orders6548_191 : Rules.Star.Rows := [[5, 6, 22, 15, 17, 18, 16, 21], [8, 9, 10, 23, 17, 14, 22], [2, 3, 21, 14, 18, 20, 24], [12, 19, 18, 14, 15, 23], [14, 17, 19, 20, 16], [12, 13, 20, 18, 17], [0, 24, 16, 18, 19, 13], [3, 4, 5, 14, 16], [6, 7, 8, 15, 14], [10, 11, 12, 17, 15], [0, 1, 2, 16, 20]]
theorem checkedRing6548_191 : ReverseStar.ringCheck adjRow6548 orders6548_191 = true := by decide +kernel
noncomputable def orders6549_192 : Rules.Star.Rows := [[6, 7, 22, 21, 15, 17, 16, 23], [11, 12, 24, 18, 17, 14, 21], [3, 4, 23, 14, 17, 19, 20], [14, 15, 18, 19, 16], [0, 19, 17, 15, 24], [0, 1, 20, 16, 17, 18], [1, 2, 3, 16, 19], [9, 10, 11, 15, 14, 22], [7, 8, 9, 21, 14], [4, 5, 6, 14, 16], [0, 18, 15, 12, 13]]
theorem checkedRing6549_192 : ReverseStar.ringCheck adjRow6549 orders6549_192 = true := by decide +kernel
noncomputable def orders6550_193 : Rules.Star.Rows := [[4, 5, 6, 16, 15, 19, 18, 17], [8, 9, 19, 14, 16], [6, 7, 8, 15, 14], [3, 4, 14, 18, 20, 23, 22], [14, 19, 21, 20, 17], [9, 10, 24, 21, 18, 14, 15], [13, 23, 17, 18, 21], [12, 13, 20, 18, 19, 24], [1, 2, 3, 17, 23], [0, 1, 22, 17, 20, 13], [10, 11, 12, 21, 19]]
theorem checkedRing6550_193 : ReverseStar.ringCheck adjRow6550 orders6550_193 = true := by decide +kernel
noncomputable def orders6551_194 : Rules.Star.Rows := [[4, 20, 18, 15, 17, 16, 22, 21], [8, 9, 24, 17, 14, 18, 19], [0, 22, 14, 17, 23, 12, 13], [14, 15, 24, 23, 16], [6, 19, 15, 14, 20], [6, 7, 8, 15, 18], [4, 5, 6, 18, 14], [2, 3, 4, 14, 22], [0, 1, 2, 21, 14, 16], [11, 12, 16, 17, 24], [9, 10, 11, 23, 17, 15]]
theorem checkedRing6551_194 : ReverseStar.ringCheck adjRow6551 orders6551_194 = true := by decide +kernel
noncomputable def orders6554_195 : Rules.Star.Rows := [[2, 3, 20, 15, 16, 19, 21, 24], [5, 6, 22, 17, 16, 14, 20], [14, 15, 17, 18, 19], [8, 9, 18, 16, 15, 22], [9, 10, 23, 19, 16, 17], [12, 13, 21, 14, 16, 18, 23], [3, 4, 5, 15, 14], [0, 24, 14, 19, 13], [6, 7, 8, 17, 15], [10, 11, 12, 19, 18], [0, 1, 2, 14, 21]]
theorem checkedRing6554_195 : ReverseStar.ringCheck adjRow6554 orders6554_195 = true := by decide +kernel
noncomputable def orders6555_196 : Rules.Star.Rows := [[7, 22, 15, 18, 17, 19, 16, 23], [9, 10, 11, 21, 18, 14, 22], [2, 3, 4, 24, 23, 14, 19], [0, 1, 19, 14, 18, 20], [14, 15, 21, 20, 17], [1, 2, 16, 14, 17], [0, 17, 18, 21, 13], [11, 12, 13, 20, 18, 15], [7, 8, 9, 15, 14], [6, 7, 14, 16, 24], [4, 5, 6, 23, 16]]
theorem checkedRing6555_196 : ReverseStar.ringCheck adjRow6555 orders6555_196 = true := by decide +kernel
noncomputable def orders6558_197 : Rules.Star.Rows := [[2, 3, 20, 15, 17, 16, 22, 23], [6, 7, 18, 17, 14, 20, 21], [9, 10, 11, 22, 14, 17, 19], [14, 15, 18, 19, 16], [7, 8, 19, 17, 15], [8, 9, 16, 17, 18], [3, 4, 21, 15, 14], [4, 5, 6, 15, 20], [11, 12, 24, 23, 14, 16], [0, 1, 2, 14, 22, 24], [0, 23, 22, 12, 13]]
theorem checkedRing6558_197 : ReverseStar.ringCheck adjRow6558 orders6558_197 = true := by decide +kernel
noncomputable def orders6561_198 : Rules.Star.Rows := [[3, 22, 21, 15, 17, 16, 20, 23], [11, 18, 17, 14, 21, 13, 12], [7, 20, 14, 17, 19, 9, 8], [14, 15, 18, 19, 16], [10, 19, 17, 15, 11], [9, 16, 17, 18, 10], [5, 23, 14, 16, 7, 6], [0, 13, 15, 14, 22, 24], [2, 24, 21, 14, 3], [3, 14, 20, 5, 4], [0, 21, 22, 2, 1]]
theorem checkedRing6561_198 : ReverseStar.ringCheck adjRow6561 orders6561_198 = true := by decide +kernel
noncomputable def orders6562_199 : Rules.Star.Rows := [[3, 4, 5, 18, 15, 16, 22, 23], [14, 18, 21, 20, 19, 17, 16], [0, 22, 14, 15, 17, 12, 13], [10, 11, 12, 16, 15, 19], [5, 6, 7, 21, 15, 14], [9, 10, 17, 15, 20], [8, 9, 19, 15, 21], [7, 8, 20, 15, 18], [0, 24, 23, 14, 16], [2, 3, 14, 22, 24], [0, 1, 2, 23, 22]]
theorem checkedRing6562_199 : ReverseStar.ringCheck adjRow6562 orders6562_199 = true := by decide +kernel
noncomputable def orders6563_200 : Rules.Star.Rows := [[11, 20, 19, 15, 17, 16, 21, 22], [0, 1, 24, 23, 17, 14, 19], [5, 6, 7, 21, 14, 17, 18], [14, 15, 23, 18, 16], [4, 5, 16, 17, 23], [0, 15, 14, 20, 13], [11, 12, 13, 19, 14], [7, 8, 9, 22, 14, 16], [9, 10, 11, 14, 21], [3, 4, 18, 17, 15, 24], [1, 2, 3, 23, 15]]
theorem checkedRing6563_200 : ReverseStar.ringCheck adjRow6563 orders6563_200 = true := by decide +kernel
noncomputable def orders6564_201 : Rules.Star.Rows := [[3, 4, 5, 15, 16, 17, 18, 19], [5, 6, 7, 20, 16, 14], [9, 24, 21, 17, 14, 15, 20], [12, 13, 22, 18, 14, 16, 21], [14, 17, 22, 23, 19], [2, 3, 14, 18, 23], [7, 8, 9, 16, 15], [11, 12, 17, 16, 24], [0, 1, 23, 18, 17, 13], [1, 2, 19, 18, 22], [9, 10, 11, 21, 16]]
theorem checkedRing6564_201 : ReverseStar.ringCheck adjRow6564 orders6564_201 = true := by decide +kernel
noncomputable def orders6565_202 : Rules.Star.Rows := [[2, 22, 21, 15, 17, 16, 23, 24], [5, 6, 7, 20, 17, 14, 21], [11, 12, 23, 14, 17, 18, 19], [14, 15, 20, 18, 16], [9, 19, 16, 17, 20], [9, 10, 11, 16, 18], [7, 8, 9, 18, 17, 15], [4, 5, 15, 14, 22], [2, 3, 4, 21, 14], [0, 24, 14, 16, 12, 13], [0, 1, 2, 14, 23]]
theorem checkedRing6565_202 : ReverseStar.ringCheck adjRow6565 orders6565_202 = true := by decide +kernel
noncomputable def orders6567_203 : Rules.Star.Rows := [[7, 8, 19, 17, 16, 20, 21], [11, 12, 24, 23, 16, 17, 18], [1, 2, 22, 20, 14, 17, 15, 23], [14, 19, 18, 15, 16], [10, 11, 15, 17, 19], [8, 9, 10, 18, 17, 14], [4, 5, 21, 14, 16, 22], [5, 6, 7, 14, 20], [2, 3, 4, 20, 16], [0, 1, 16, 15, 24], [0, 23, 15, 12, 13]]
theorem checkedRing6567_203 : ReverseStar.ringCheck adjRow6567 orders6567_203 = true := by decide +kernel
noncomputable def orders6568_204 : Rules.Star.Rows := [[3, 4, 17, 16, 15, 20, 19, 18], [9, 20, 14, 16, 21], [14, 17, 22, 21, 15], [4, 5, 6, 22, 16, 14], [1, 2, 3, 14, 19], [0, 1, 18, 14, 20, 23, 13], [9, 10, 24, 23, 19, 14, 15], [8, 9, 15, 16, 22], [6, 7, 8, 21, 16, 17], [12, 13, 19, 20, 24], [10, 11, 12, 23, 20]]
theorem checkedRing6568_204 : ReverseStar.ringCheck adjRow6568 orders6568_204 = true := by decide +kernel
noncomputable def orders6569_205 : Rules.Star.Rows := [[1, 2, 3, 15, 16, 17, 18, 19], [3, 4, 20, 16, 14], [14, 15, 20, 21, 17], [8, 9, 18, 14, 16, 21, 23], [9, 10, 24, 22, 19, 14, 17], [0, 1, 14, 18, 22, 13], [4, 5, 21, 16, 15], [5, 6, 23, 17, 16, 20], [12, 13, 19, 18, 24], [6, 7, 8, 17, 21], [10, 11, 12, 22, 18]]
theorem checkedRing6569_205 : ReverseStar.ringCheck adjRow6569 orders6569_205 = true := by decide +kernel
noncomputable def orders6571_206 : Rules.Star.Rows := [[11, 21, 18, 15, 17, 16, 22, 23], [5, 17, 14, 18, 19, 7, 6], [2, 24, 22, 14, 17, 4, 3], [4, 16, 14, 15, 5], [14, 21, 20, 19, 15], [7, 15, 18, 20, 8], [8, 19, 18, 21, 9], [9, 20, 18, 14, 11, 10], [0, 13, 23, 14, 16, 24], [11, 14, 22, 13, 12], [0, 22, 16, 2, 1]]
theorem checkedRing6571_206 : ReverseStar.ringCheck adjRow6571 orders6571_206 = true := by decide +kernel
noncomputable def orders6572_207 : Rules.Star.Rows := [[6, 19, 18, 16, 17, 15, 23, 21], [11, 22, 23, 14, 17, 13, 12], [0, 17, 14, 18, 24, 2, 1], [0, 13, 15, 14, 16], [14, 19, 20, 24, 16], [5, 20, 18, 14, 6], [4, 24, 18, 19, 5], [6, 14, 23, 8, 7], [9, 23, 15, 11, 10], [8, 21, 14, 15, 22, 9], [2, 16, 18, 20, 4, 3]]
theorem checkedRing6572_207 : ReverseStar.ringCheck adjRow6572 orders6572_207 = true := by decide +kernel
noncomputable def orders6573_208 : Rules.Star.Rows := [[5, 6, 17, 16, 15, 20, 19, 18], [12, 13, 20, 14, 16], [11, 12, 15, 14, 17, 21], [6, 7, 8, 24, 21, 16, 14], [3, 4, 5, 14, 19, 22], [14, 20, 23, 22, 18], [0, 1, 23, 19, 14, 15, 13], [10, 11, 16, 17, 24], [2, 3, 18, 19, 23], [1, 2, 22, 19, 20], [8, 9, 10, 21, 17]]
theorem checkedRing6573_208 : ReverseStar.ringCheck adjRow6573 orders6573_208 = true := by decide +kernel
noncomputable def orders6575_209 : Rules.Star.Rows := [[2, 3, 4, 16, 15, 19, 18, 17], [14, 16, 20, 22, 19], [4, 5, 20, 15, 14], [1, 2, 14, 18, 21, 24, 23], [10, 21, 17, 14, 19], [8, 9, 10, 18, 14, 15, 22], [5, 6, 22, 15, 16], [10, 11, 12, 24, 17, 18], [6, 7, 8, 19, 15, 20], [0, 1, 17, 24, 13], [12, 13, 23, 17, 21]]
theorem checkedRing6575_209 : ReverseStar.ringCheck adjRow6575 orders6575_209 = true := by decide +kernel
noncomputable def orders6576_210 : Rules.Star.Rows := [[10, 20, 19, 17, 15, 16, 21, 22], [2, 16, 14, 17, 18, 3], [0, 24, 21, 14, 15, 2, 1], [5, 18, 15, 14, 19, 7, 6], [3, 15, 17, 5, 4], [7, 17, 14, 20, 8], [8, 19, 14, 10, 9], [14, 16, 24, 23, 22], [10, 14, 21, 23, 11], [11, 22, 21, 24, 12], [0, 13, 12, 23, 21, 16]]
theorem checkedRing6576_210 : ReverseStar.ringCheck adjRow6576 orders6576_210 = true := by decide +kernel
noncomputable def orders6577_211 : Rules.Star.Rows := [[1, 2, 3, 17, 16, 15, 23], [11, 12, 24, 23, 14, 16, 22], [14, 17, 18, 19, 20, 21, 22, 15], [3, 4, 5, 18, 16, 14], [5, 6, 7, 19, 16, 17], [7, 8, 20, 16, 18], [8, 9, 21, 16, 19], [9, 10, 22, 16, 20], [10, 11, 15, 16, 21], [0, 1, 14, 15, 24], [0, 23, 15, 12, 13]]
theorem checkedRing6577_211 : ReverseStar.ringCheck adjRow6577 orders6577_211 = true := by decide +kernel
noncomputable def orders6578_212 : Rules.Star.Rows := [[15, 16, 18, 21, 24, 23, 19, 17], [7, 8, 16, 14, 17], [8, 9, 22, 18, 14, 15], [5, 6, 7, 15, 14, 19, 20], [11, 12, 13, 21, 14, 16, 22], [3, 20, 17, 14, 23], [3, 4, 5, 17, 19], [0, 24, 14, 18, 13], [9, 10, 11, 18, 16], [1, 2, 3, 19, 14, 24], [0, 1, 23, 14, 21]]
theorem checkedRing6578_212 : ReverseStar.ringCheck adjRow6578 orders6578_212 = true := by decide +kernel
noncomputable def orders6580_213 : Rules.Star.Rows := [[7, 8, 9, 19, 18, 17, 16, 15], [5, 6, 7, 14, 16, 20], [14, 17, 21, 20, 15], [1, 2, 3, 21, 16, 14, 18], [1, 17, 14, 19, 22, 24, 23], [9, 10, 22, 18, 14], [4, 5, 15, 16, 21], [3, 4, 20, 16, 17], [10, 11, 12, 24, 18, 19], [0, 1, 18, 24, 13], [12, 13, 23, 18, 22]]
theorem checkedRing6580_213 : ReverseStar.ringCheck adjRow6580 orders6580_213 = true := by decide +kernel
noncomputable def orders6581_214 : Rules.Star.Rows := [[10, 11, 18, 19, 16, 15, 17], [6, 7, 8, 17, 14, 16, 20], [0, 1, 24, 21, 20, 15, 14, 19], [8, 9, 10, 14, 15], [11, 12, 13, 19, 14], [0, 16, 14, 18, 13], [5, 6, 15, 16, 21, 22], [16, 24, 23, 22, 20], [4, 5, 20, 21, 23], [3, 4, 22, 21, 24], [1, 2, 3, 23, 21, 16]]
theorem checkedRing6581_214 : ReverseStar.ringCheck adjRow6581 orders6581_214 = true := by decide +kernel
noncomputable def orders6582_215 : Rules.Star.Rows := [[0, 21, 16, 18, 17, 15, 22, 24], [4, 23, 22, 14, 17, 6, 5], [10, 20, 18, 14, 21, 12, 11], [6, 15, 14, 18, 19, 7], [14, 16, 20, 19, 17], [7, 17, 18, 20, 8], [8, 19, 18, 16, 10, 9], [0, 13, 12, 16, 14], [2, 24, 14, 15, 23], [2, 22, 15, 4, 3], [0, 14, 22, 2, 1]]
theorem checkedRing6582_215 : ReverseStar.ringCheck adjRow6582 orders6582_215 = true := by decide +kernel
noncomputable def orders6583_216 : Rules.Star.Rows := [[3, 4, 5, 19, 15, 16, 17, 18], [14, 19, 22, 20, 16], [11, 17, 14, 15, 20], [11, 12, 21, 18, 14, 16], [1, 2, 3, 14, 17, 21, 23], [5, 6, 7, 24, 22, 15, 14], [10, 11, 16, 15, 22], [12, 13, 23, 18, 17], [9, 10, 20, 15, 19, 24], [0, 1, 18, 21, 13], [7, 8, 9, 22, 19]]
theorem checkedRing6583_216 : ReverseStar.ringCheck adjRow6583 orders6583_216 = true := by decide +kernel
noncomputable def orders6584_217 : Rules.Star.Rows := [[5, 6, 19, 15, 17, 18, 16, 20], [9, 10, 11, 17, 14, 19, 24], [2, 3, 20, 14, 18, 22, 23], [11, 21, 18, 14, 15], [14, 17, 21, 22, 16], [6, 7, 24, 15, 14], [3, 4, 5, 14, 16], [11, 12, 13, 22, 18, 17], [0, 23, 16, 18, 21, 13], [0, 1, 2, 16, 22], [7, 8, 9, 15, 19]]
theorem checkedRing6584_217 : ReverseStar.ringCheck adjRow6584 orders6584_217 = true := by decide +kernel
noncomputable def orders6586_218 : Rules.Star.Rows := [[6, 7, 8, 16, 15, 19, 18, 17], [14, 16, 20, 22, 19], [8, 9, 10, 20, 15, 14], [5, 6, 14, 18, 21], [1, 2, 3, 21, 17, 14, 19], [1, 18, 14, 15, 22, 24, 23], [10, 11, 22, 15, 16], [3, 4, 5, 17, 18], [11, 24, 19, 15, 20], [0, 1, 19, 24, 13], [11, 12, 13, 23, 19, 22]]
theorem checkedRing6586_218 : ReverseStar.ringCheck adjRow6586 orders6586_218 = true := by decide +kernel
noncomputable def orders6587_219 : Rules.Star.Rows := [[9, 22, 21, 20, 15, 17, 16, 23], [0, 1, 2, 18, 17, 14, 20], [5, 6, 24, 23, 14, 17, 19], [14, 15, 18, 19, 16], [2, 3, 19, 17, 15], [3, 4, 5, 16, 17, 18], [0, 15, 14, 21, 13], [11, 12, 13, 20, 14, 22], [9, 10, 11, 21, 14], [8, 9, 14, 16, 24], [6, 7, 8, 23, 16]]
theorem checkedRing6587_219 : ReverseStar.ringCheck adjRow6587 orders6587_219 = true := by decide +kernel
noncomputable def orders6588_220 : Rules.Star.Rows := [[15, 16, 18, 22, 24, 23, 21, 17], [6, 7, 8, 16, 14, 17, 19], [8, 9, 10, 20, 18, 14, 15], [3, 4, 19, 15, 14, 21], [12, 13, 22, 14, 16, 20], [4, 5, 6, 15, 17], [10, 11, 12, 18, 16], [2, 3, 17, 14, 23], [0, 24, 14, 18, 13], [1, 2, 21, 14, 24], [0, 1, 23, 14, 22]]
theorem checkedRing6588_220 : ReverseStar.ringCheck adjRow6588 orders6588_220 = true := by decide +kernel
noncomputable def orders6589_221 : Rules.Star.Rows := [[3, 4, 5, 17, 16, 15, 19, 18], [14, 16, 20, 22, 19], [7, 8, 20, 15, 14, 17], [5, 6, 7, 16, 14], [1, 2, 3, 14, 19, 21, 23], [10, 24, 21, 18, 14, 15, 22], [8, 9, 22, 15, 16], [12, 13, 23, 18, 19, 24], [9, 10, 19, 15, 20], [0, 1, 18, 21, 13], [10, 11, 12, 21, 19]]
theorem checkedRing6589_221 : ReverseStar.ringCheck adjRow6589 orders6589_221 = true := by decide +kernel
noncomputable def orders6590_222 : Rules.Star.Rows := [[2, 18, 15, 16, 17, 21, 23, 24], [0, 13, 20, 22, 16, 14, 18], [14, 15, 22, 19, 17], [7, 21, 14, 16, 19, 9, 8], [0, 15, 14, 2, 1], [9, 17, 16, 22, 10], [11, 22, 15, 13, 12], [6, 23, 14, 17, 7], [10, 19, 16, 15, 20, 11], [4, 24, 14, 21, 6, 5], [2, 14, 23, 4, 3]]
theorem checkedRing6590_222 : ReverseStar.ringCheck adjRow6590 orders6590_222 = true := by decide +kernel
end DFlat.Cartwheel.Cover
