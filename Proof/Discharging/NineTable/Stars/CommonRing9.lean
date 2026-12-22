import ReverseStar
import AdjProbeRows9
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders576_7185 : Rules.Star.Rows := [[4, 5, 6, 19, 21, 16], [10, 11, 23, 18, 17], [0, 1, 22, 18, 23, 12], [2, 3, 4, 13, 21], [8, 9, 10, 14, 18, 22], [14, 23, 15, 22, 17], [6, 7, 20, 21, 13], [7, 8, 22, 21, 19], [1, 2, 16, 13, 19, 20, 22], [1, 21, 20, 8, 17, 18, 15], [11, 12, 15, 18, 14]]
theorem checkedRing576_7185 : ReverseStar.ringCheck adjRow576 orders576_7185 = true := by decide +kernel
noncomputable def orders577_7186 : Rules.Star.Rows := [[8, 9, 14, 15, 19], [9, 10, 18, 15, 13], [3, 4, 20, 19, 13, 14, 18], [10, 11, 12, 23, 21, 18], [1, 2, 22, 21, 23], [3, 15, 14, 10, 16, 21, 22], [6, 7, 8, 13, 15, 20], [4, 5, 6, 19, 15], [16, 23, 17, 22, 18], [2, 3, 18, 21, 17], [0, 1, 17, 21, 16, 12]]
theorem checkedRing577_7186 : ReverseStar.ringCheck adjRow577 orders577_7186 = true := by decide +kernel
noncomputable def orders578_7187 : Rules.Star.Rows := [[11, 12, 13, 24, 17, 22], [2, 3, 21, 20, 19], [6, 7, 8, 23, 18, 20], [1, 2, 19, 22, 14, 24], [10, 19, 20, 16, 23], [2, 15, 20, 18, 10, 22, 17], [5, 6, 16, 18, 19, 15, 21], [3, 4, 5, 20, 15], [10, 11, 14, 17, 19], [8, 9, 10, 18, 16], [0, 1, 17, 14, 13]]
theorem checkedRing578_7187 : ReverseStar.ringCheck adjRow578 orders578_7187 = true := by decide +kernel
noncomputable def orders579_7188 : Rules.Star.Rows := [[4, 15, 17, 20, 12, 22, 21], [4, 5, 19, 16, 18, 17, 14], [7, 8, 18, 15, 19], [9, 10, 20, 14, 15, 18], [8, 9, 17, 15, 16], [5, 6, 7, 16, 15], [10, 11, 12, 14, 17], [2, 3, 4, 14, 22, 23], [12, 13, 24, 23, 21, 14], [1, 2, 21, 22, 24], [0, 1, 23, 22, 13]]
theorem checkedRing579_7188 : ReverseStar.ringCheck adjRow579 orders579_7188 = true := by decide +kernel
noncomputable def orders580_7189 : Rules.Star.Rows := [[12, 13, 21, 22, 17, 18, 16], [7, 8, 9, 24, 23, 16], [7, 15, 23, 12, 14, 18, 20], [2, 3, 4, 18, 14, 22], [4, 19, 20, 16, 14, 17], [4, 5, 6, 20, 18], [6, 7, 16, 18, 19], [0, 1, 22, 14, 13], [1, 2, 17, 14, 21], [11, 12, 16, 15, 24], [9, 10, 11, 23, 15]]
theorem checkedRing580_7189 : ReverseStar.ringCheck adjRow580 orders580_7189 = true := by decide +kernel
noncomputable def orders581_7190 : Rules.Star.Rows := [[5, 6, 16, 23, 22], [10, 11, 19, 18, 20], [6, 18, 19, 13, 24, 23, 14], [6, 7, 8, 20, 18], [6, 17, 20, 15, 19, 16], [11, 12, 13, 16, 18, 15], [8, 9, 10, 15, 18, 17], [2, 3, 4, 22, 23], [4, 5, 14, 23, 21], [1, 2, 21, 22, 14, 16, 24], [0, 1, 23, 16, 13]]
theorem checkedRing581_7190 : ReverseStar.ringCheck adjRow581 orders581_7190 = true := by decide +kernel
noncomputable def orders582_7191 : Rules.Star.Rows := [[6, 7, 8, 21, 20, 14, 16], [13, 20, 19, 18, 15, 16], [1, 2, 17, 16, 14, 18], [4, 5, 6, 13, 14, 15, 17], [2, 3, 4, 16, 15], [0, 1, 15, 14, 19, 12], [10, 11, 12, 18, 14, 20], [10, 19, 14, 13, 21], [8, 9, 10, 20, 13]]
theorem checkedRing582_7191 : ReverseStar.ringCheck adjRow582 orders582_7191 = true := by decide +kernel
noncomputable def orders583_7192 : Rules.Star.Rows := [[9, 10, 20, 17, 18], [1, 2, 3, 15, 16, 17, 21], [3, 4, 5, 16, 14], [5, 19, 17, 14, 15], [13, 20, 21, 14, 16, 19, 18], [7, 8, 9, 13, 17, 19], [5, 6, 7, 18, 17, 16], [10, 11, 12, 21, 17, 13], [0, 1, 14, 17, 20, 12]]
theorem checkedRing583_7192 : ReverseStar.ringCheck adjRow583 orders583_7192 = true := by decide +kernel
noncomputable def orders584_7193 : Rules.Star.Rows := [[1, 2, 3, 15, 19, 21], [6, 7, 20, 15, 16], [3, 4, 16, 14, 20, 19, 13], [4, 5, 6, 14, 15], [10, 11, 12, 21, 19, 18], [9, 10, 17, 19, 20], [13, 15, 20, 18, 17, 21], [7, 8, 9, 18, 19, 15, 14], [0, 1, 13, 19, 17, 12]]
theorem checkedRing584_7193 : ReverseStar.ringCheck adjRow584 orders584_7193 = true := by decide +kernel
noncomputable def orders585_7194 : Rules.Star.Rows := [[14, 17, 18, 20, 19, 21], [10, 17, 13, 21, 12, 11], [5, 18, 16, 7, 6], [7, 15, 18, 17, 8], [8, 16, 18, 13, 14, 10, 9], [4, 20, 13, 17, 16, 15, 5], [1, 21, 13, 20, 3, 2], [3, 19, 13, 18, 4], [0, 12, 14, 13, 19, 1]]
theorem checkedRing585_7194 : ReverseStar.ringCheck adjRow585 orders585_7194 = true := by decide +kernel
noncomputable def orders586_7195 : Rules.Star.Rows := [[10, 11, 12, 21, 20, 16, 17], [5, 6, 15, 16, 19], [6, 7, 8, 17, 16, 14], [13, 20, 19, 14, 15, 17], [8, 9, 10, 13, 16, 15], [2, 3, 4, 19, 20], [4, 5, 14, 16, 20, 18], [1, 2, 18, 19, 16, 13, 21], [0, 1, 20, 13, 12]]
theorem checkedRing586_7195 : ReverseStar.ringCheck adjRow586 orders586_7195 = true := by decide +kernel
noncomputable def orders587_7196 : Rules.Star.Rows := [[15, 16, 20, 19, 21, 17, 18], [5, 20, 16, 7, 6], [8, 16, 13, 18, 9], [7, 14, 20, 13, 15, 8], [10, 18, 13, 21, 12, 11], [9, 15, 13, 17, 10], [1, 21, 13, 20, 3, 2], [3, 19, 13, 16, 14, 5, 4], [0, 12, 17, 13, 19, 1]]
theorem checkedRing587_7196 : ReverseStar.ringCheck adjRow587 orders587_7196 = true := by decide +kernel
noncomputable def orders588_7197 : Rules.Star.Rows := [[8, 9, 10, 16, 18, 19], [2, 3, 17, 18, 15], [1, 2, 14, 18, 16, 21], [10, 11, 12, 21, 15, 18, 13], [3, 4, 5, 20, 18, 14], [13, 16, 15, 14, 17, 20, 19], [6, 7, 8, 13, 18, 20], [5, 6, 19, 18, 17], [0, 1, 15, 16, 12]]
theorem checkedRing588_7197 : ReverseStar.ringCheck adjRow588 orders588_7197 = true := by decide +kernel
noncomputable def orders589_7198 : Rules.Star.Rows := [[5, 6, 7, 14, 20, 16], [7, 8, 19, 20, 13], [2, 3, 16, 20, 17], [3, 4, 5, 13, 20, 15], [1, 2, 15, 20, 18, 21], [10, 11, 12, 21, 17, 20, 19], [8, 9, 10, 18, 20, 14], [13, 14, 19, 18, 17, 15, 16], [0, 1, 17, 18, 12]]
theorem checkedRing589_7198 : ReverseStar.ringCheck adjRow589 orders589_7198 = true := by decide +kernel
noncomputable def orders590_7199 : Rules.Star.Rows := [[14, 15, 17, 18, 16], [3, 19, 21, 15, 13, 16, 4], [11, 17, 13, 14, 21, 12], [4, 14, 13, 18, 20, 6, 5], [9, 18, 13, 15, 11, 10], [8, 20, 16, 13, 17, 9], [1, 21, 14, 3, 2], [6, 16, 18, 8, 7], [0, 12, 15, 14, 19, 1]]
theorem checkedRing590_7199 : ReverseStar.ringCheck adjRow590 orders590_7199 = true := by decide +kernel
noncomputable def orders591_7200 : Rules.Star.Rows := [[7, 8, 9, 14, 15, 17], [9, 10, 16, 15, 13], [13, 14, 16, 20, 19, 17], [10, 11, 12, 21, 20, 15, 14], [5, 6, 7, 13, 15, 19], [2, 3, 4, 19, 20], [4, 5, 17, 15, 20, 18], [1, 2, 18, 19, 15, 16, 21], [0, 1, 20, 16, 12]]
theorem checkedRing591_7200 : ReverseStar.ringCheck adjRow591 orders591_7200 = true := by decide +kernel
noncomputable def orders592_7201 : Rules.Star.Rows := [[5, 6, 17, 18, 20], [1, 2, 19, 18, 16, 21], [8, 9, 10, 16, 18, 17], [10, 11, 12, 21, 14, 18, 15], [6, 7, 8, 15, 18, 13], [13, 17, 15, 16, 14, 19, 20], [2, 3, 4, 20, 18, 14], [4, 5, 13, 18, 19], [0, 1, 14, 16, 12]]
theorem checkedRing592_7201 : ReverseStar.ringCheck adjRow592 orders592_7201 = true := by decide +kernel
noncomputable def orders593_7202 : Rules.Star.Rows := [[4, 5, 20, 19, 18], [10, 11, 12, 21, 16, 19, 15], [8, 9, 10, 14, 19, 17], [1, 2, 18, 19, 14, 21], [7, 8, 15, 19, 20], [2, 3, 4, 13, 19, 16], [13, 20, 17, 15, 14, 16, 18], [5, 6, 7, 17, 19, 13], [0, 1, 16, 14, 12]]
theorem checkedRing593_7202 : ReverseStar.ringCheck adjRow593 orders593_7202 = true := by decide +kernel
noncomputable def orders594_7203 : Rules.Star.Rows := [[4, 5, 6, 19, 14, 17], [13, 19, 15, 20, 16, 18, 17], [7, 8, 20, 14, 19], [10, 11, 12, 21, 18, 14, 20], [2, 3, 4, 13, 14, 18], [1, 2, 17, 14, 16, 21], [6, 7, 15, 14, 13], [8, 9, 10, 16, 14, 15], [0, 1, 18, 16, 12]]
theorem checkedRing594_7203 : ReverseStar.ringCheck adjRow594 orders594_7203 = true := by decide +kernel
noncomputable def orders595_7204 : Rules.Star.Rows := [[14, 15, 19, 20, 18, 16, 17], [4, 5, 6, 15, 13, 17], [6, 7, 19, 13, 14], [1, 2, 17, 13, 18, 21], [2, 3, 4, 14, 13, 16], [10, 11, 12, 21, 16, 13, 20], [7, 8, 9, 20, 13, 15], [9, 10, 18, 13, 19], [0, 1, 16, 18, 12]]
theorem checkedRing595_7204 : ReverseStar.ringCheck adjRow595 orders595_7204 = true := by decide +kernel
noncomputable def orders596_7205 : Rules.Star.Rows := [[14, 16, 17, 18, 15, 20, 19], [11, 21, 16, 13, 19, 12], [3, 20, 13, 18, 5, 4], [7, 17, 13, 14, 21, 9, 8], [6, 18, 13, 16, 7], [5, 15, 13, 17, 6], [0, 12, 14, 13, 20, 1], [1, 19, 13, 15, 3, 2], [9, 16, 14, 11, 10]]
theorem checkedRing596_7205 : ReverseStar.ringCheck adjRow596 orders596_7205 = true := by decide +kernel
noncomputable def orders597_7206 : Rules.Star.Rows := [[8, 9, 17, 15, 14], [6, 7, 8, 13, 15, 16], [13, 17, 18, 16, 14], [4, 5, 6, 14, 15, 18, 20], [9, 10, 11, 18, 15, 13], [11, 12, 21, 20, 16, 15, 17], [1, 2, 3, 20, 21], [3, 4, 16, 18, 21, 19], [0, 1, 19, 20, 18, 12]]
theorem checkedRing597_7206 : ReverseStar.ringCheck adjRow597 orders597_7206 = true := by decide +kernel
noncomputable def orders598_7207 : Rules.Star.Rows := [[1, 2, 3, 18, 20, 14, 21], [8, 16, 15, 21, 13, 20, 19], [10, 11, 12, 21, 14, 16], [8, 9, 10, 15, 14], [5, 6, 19, 20, 18], [3, 4, 5, 17, 20, 13], [6, 7, 8, 14, 20, 17], [13, 18, 17, 19, 14], [0, 1, 13, 14, 15, 12]]
theorem checkedRing598_7207 : ReverseStar.ringCheck adjRow598 orders598_7207 = true := by decide +kernel
noncomputable def orders599_7208 : Rules.Star.Rows := [[1, 2, 3, 14, 17, 19, 21], [3, 4, 5, 20, 17, 13], [10, 11, 12, 21, 19, 16], [8, 9, 10, 15, 19], [13, 14, 20, 18, 19], [7, 8, 19, 17, 20], [8, 16, 15, 21, 13, 17, 18], [5, 6, 7, 18, 17, 14], [0, 1, 13, 19, 15, 12]]
theorem checkedRing599_7208 : ReverseStar.ringCheck adjRow599 orders599_7208 = true := by decide +kernel
noncomputable def orders600_7209 : Rules.Star.Rows := [[3, 4, 16, 20, 17], [10, 11, 12, 21, 15], [9, 10, 14, 21, 17, 20, 19], [4, 5, 18, 20, 13], [1, 2, 3, 13, 20, 15, 21], [5, 6, 7, 19, 20, 16], [7, 8, 9, 15, 20, 18], [13, 16, 18, 19, 15, 17], [0, 1, 17, 15, 14, 12]]
theorem checkedRing600_7209 : ReverseStar.ringCheck adjRow600 orders600_7209 = true := by decide +kernel
noncomputable def orders601_7210 : Rules.Star.Rows := [[10, 11, 12, 21, 20, 19], [15, 16, 18, 20, 21, 17], [2, 3, 4, 16, 14, 17], [4, 5, 18, 14, 15], [1, 2, 15, 14, 21], [5, 6, 7, 20, 14, 16], [8, 9, 10, 13, 20], [7, 8, 19, 13, 21, 14, 18], [0, 1, 17, 14, 20, 13, 12]]
theorem checkedRing601_7210 : ReverseStar.ringCheck adjRow601 orders601_7210 = true := by decide +kernel
noncomputable def orders602_7211 : Rules.Star.Rows := [[8, 9, 10, 18, 16, 14], [7, 8, 13, 16, 15], [5, 6, 7, 14, 16, 17], [13, 18, 19, 17, 15, 14], [3, 4, 5, 15, 16, 19, 20], [10, 11, 19, 16, 13], [11, 12, 21, 20, 17, 16, 18], [1, 2, 3, 17, 19, 21], [0, 1, 20, 19, 12]]
theorem checkedRing602_7211 : ReverseStar.ringCheck adjRow602 orders602_7211 = true := by decide +kernel
noncomputable def orders603_7212 : Rules.Star.Rows := [[10, 11, 12, 19, 18, 14], [8, 9, 10, 13, 18, 17, 16], [4, 5, 6, 16, 17], [6, 7, 8, 14, 17, 15], [3, 4, 15, 16, 14, 18, 20], [13, 19, 21, 20, 17, 14], [0, 1, 21, 18, 13, 12], [2, 3, 17, 18, 21], [1, 2, 20, 18, 19]]
theorem checkedRing603_7212 : ReverseStar.ringCheck adjRow603 orders603_7212 = true := by decide +kernel
noncomputable def orders604_7213 : Rules.Star.Rows := [[1, 2, 3, 15, 20, 19, 22], [3, 4, 5, 21, 20, 14], [11, 12, 13, 22, 19, 17], [9, 10, 11, 16, 19, 18], [7, 8, 9, 17, 19], [7, 18, 17, 16, 22, 14, 20], [7, 19, 14, 15, 21], [5, 6, 7, 20, 15], [0, 1, 14, 19, 16, 13]]
theorem checkedRing604_7213 : ReverseStar.ringCheck adjRow604 orders604_7213 = true := by decide +kernel
noncomputable def orders605_7214 : Rules.Star.Rows := [[7, 8, 9, 21, 18], [11, 12, 13, 22, 18, 21], [4, 5, 19, 20, 17], [2, 3, 4, 16, 20], [7, 14, 21, 15, 22, 20, 19], [5, 6, 7, 18, 20, 16], [1, 2, 17, 16, 19, 18, 22], [9, 10, 11, 15, 18, 14], [0, 1, 20, 18, 15, 13]]
theorem checkedRing605_7214 : ReverseStar.ringCheck adjRow605 orders605_7214 = true := by decide +kernel
noncomputable def orders606_7215 : Rules.Star.Rows := [[2, 3, 4, 20, 18, 19, 17], [8, 9, 10, 18, 20, 16], [6, 7, 8, 15, 20, 21], [1, 2, 14, 19, 22], [10, 11, 19, 14, 20, 15], [11, 12, 13, 22, 17, 14, 18], [4, 21, 16, 15, 18, 14], [4, 5, 6, 16, 20], [0, 1, 17, 19, 13]]
theorem checkedRing606_7215 : ReverseStar.ringCheck adjRow606 orders606_7215 = true := by decide +kernel
noncomputable def orders607_7216 : Rules.Star.Rows := [[8, 9, 10, 16, 15], [6, 7, 8, 14, 16, 18, 17], [10, 11, 18, 15, 14], [4, 5, 6, 15, 18, 19], [11, 12, 21, 19, 17, 15, 16], [3, 4, 17, 18, 21, 20], [1, 2, 3, 19, 21, 22], [12, 13, 22, 20, 19, 18], [0, 1, 20, 21, 13]]
theorem checkedRing607_7216 : ReverseStar.ringCheck adjRow607 orders607_7216 = true := by decide +kernel
noncomputable def orders608_7217 : Rules.Star.Rows := [[4, 5, 6, 19, 17, 16], [10, 11, 18, 22, 21, 16, 20], [3, 4, 14, 17, 20, 15, 21], [8, 9, 20, 16, 14, 19], [11, 12, 13, 22, 15], [6, 7, 8, 17, 14], [9, 10, 15, 16, 17], [1, 2, 3, 16, 15, 22], [0, 1, 21, 15, 18, 13]]
theorem checkedRing608_7217 : ReverseStar.ringCheck adjRow608 orders608_7217 = true := by decide +kernel
noncomputable def orders609_7218 : Rules.Star.Rows := [[5, 16, 15, 19, 17, 21], [3, 18, 22, 20, 19, 14, 16], [3, 15, 14, 5, 4], [7, 21, 14, 19, 9, 8], [1, 22, 15, 3, 2], [9, 17, 14, 15, 20, 11, 10], [11, 19, 15, 22, 13, 12], [5, 14, 17, 7, 6], [0, 13, 20, 15, 18, 1]]
theorem checkedRing609_7218 : ReverseStar.ringCheck adjRow609 orders609_7218 = true := by decide +kernel
noncomputable def orders610_7219 : Rules.Star.Rows := [[3, 4, 5, 20, 17], [1, 17, 20, 16, 18, 22], [9, 10, 11, 18, 15, 20, 19], [1, 2, 3, 14, 20, 15], [11, 12, 13, 22, 15, 16], [7, 8, 9, 16, 20, 21], [5, 21, 19, 16, 15, 17, 14], [5, 6, 7, 19, 20], [0, 1, 15, 18, 13]]
theorem checkedRing610_7219 : ReverseStar.ringCheck adjRow610 orders610_7219 = true := by decide +kernel
noncomputable def orders611_7220 : Rules.Star.Rows := [[12, 13, 22, 20, 18, 17, 16], [9, 10, 11, 16, 17, 19], [11, 12, 14, 17, 15], [5, 21, 19, 15, 16, 14, 18], [3, 4, 5, 17, 14, 20], [7, 8, 9, 15, 17, 21], [1, 2, 3, 18, 14, 22], [5, 6, 7, 19, 17], [0, 1, 20, 14, 13]]
theorem checkedRing611_7220 : ReverseStar.ringCheck adjRow611 orders611_7220 = true := by decide +kernel
noncomputable def orders612_7221 : Rules.Star.Rows := [[13, 14, 16, 18, 15], [9, 14, 12, 15, 20], [9, 17, 16, 12, 13], [5, 6, 7, 20, 13, 12, 18], [12, 14, 17, 21, 19, 18], [9, 10, 11, 21, 16, 14], [3, 4, 5, 15, 12, 16, 19], [1, 2, 3, 18, 16, 21], [7, 8, 9, 13, 15], [0, 1, 19, 16, 17, 11]]
theorem checkedRing612_7221 : ReverseStar.ringCheck adjRow612 orders612_7221 = true := by decide +kernel
noncomputable def orders613_7222 : Rules.Star.Rows := [[6, 7, 14, 21, 13, 17], [1, 2, 18, 17, 12, 21, 15], [7, 20, 16, 21, 12], [0, 1, 13, 21, 16, 19, 11], [14, 20, 19, 15, 21], [4, 5, 6, 12, 13, 18], [2, 3, 4, 17, 13], [9, 10, 11, 15, 16, 20], [7, 8, 9, 19, 16, 14], [12, 14, 16, 15, 13]]
theorem checkedRing613_7222 : ReverseStar.ringCheck adjRow613 orders613_7222 = true := by decide +kernel
noncomputable def orders614_7223 : Rules.Star.Rows := [[14, 18, 17, 15, 20, 21], [8, 16, 17, 18, 9], [9, 18, 12, 21, 11, 10], [3, 20, 12, 17, 16, 19, 4], [6, 19, 15, 17, 13, 8, 7], [12, 18, 13, 16, 15], [9, 13, 17, 12, 14], [4, 15, 16, 6, 5], [1, 21, 12, 15, 3, 2], [0, 11, 14, 12, 20, 1]]
theorem checkedRing614_7223 : ReverseStar.ringCheck adjRow614 orders614_7223 = true := by decide +kernel
noncomputable def orders615_7224 : Rules.Star.Rows := [[2, 3, 4, 19, 18, 20, 15], [9, 10, 16, 15, 20, 21], [1, 2, 13, 20, 14, 16, 22], [10, 11, 12, 22, 15, 14], [6, 7, 21, 20, 18], [6, 17, 20, 13, 19], [4, 5, 6, 18, 13], [13, 18, 17, 21, 14, 15], [7, 8, 9, 14, 20, 17], [0, 1, 15, 16, 12]]
theorem checkedRing615_7224 : ReverseStar.ringCheck adjRow615 orders615_7224 = true := by decide +kernel
noncomputable def orders616_7225 : Rules.Star.Rows := [[9, 10, 19, 14, 21, 16, 20], [1, 21, 13, 19, 22], [5, 6, 7, 20, 16, 18], [13, 21, 17, 18, 15, 20], [3, 4, 18, 16, 21], [4, 5, 15, 16, 17], [10, 11, 12, 22, 14, 13], [7, 8, 9, 13, 16, 15], [1, 2, 3, 17, 16, 13, 14], [0, 1, 14, 19, 12]]
theorem checkedRing616_7225 : ReverseStar.ringCheck adjRow616 orders616_7225 = true := by decide +kernel
noncomputable def orders617_7226 : Rules.Star.Rows := [[6, 7, 8, 14, 16, 18], [8, 9, 10, 15, 19, 16, 13], [10, 11, 12, 22, 20, 19, 14], [13, 14, 19, 21, 17, 18], [4, 5, 18, 16, 21], [5, 6, 13, 16, 17], [2, 21, 16, 14, 15, 20], [1, 2, 19, 15, 22], [2, 3, 4, 17, 16, 19], [0, 1, 20, 15, 12]]
theorem checkedRing617_7226 : ReverseStar.ringCheck adjRow617 orders617_7226 = true := by decide +kernel
noncomputable def orders618_7227 : Rules.Star.Rows := [[14, 16, 17, 22, 21, 18], [7, 8, 16, 13, 18], [10, 11, 12, 20, 19, 17, 16], [8, 9, 10, 15, 17, 13, 14], [2, 22, 13, 16, 15, 19], [6, 7, 14, 13, 21], [1, 2, 17, 15, 20], [0, 1, 19, 15, 12], [4, 5, 6, 18, 13, 22], [2, 3, 4, 21, 13, 17]]
theorem checkedRing618_7227 : ReverseStar.ringCheck adjRow618 orders618_7227 = true := by decide +kernel
noncomputable def orders619_7228 : Rules.Star.Rows := [[14, 18, 16, 17, 19], [9, 10, 18, 13, 19], [6, 7, 8, 19, 17], [3, 4, 17, 13, 18, 21, 20], [4, 5, 6, 15, 19, 13, 16], [10, 11, 21, 16, 13, 14], [8, 9, 14, 13, 17, 15], [1, 2, 3, 16, 21, 22], [11, 12, 22, 20, 16, 18], [0, 1, 20, 21, 12]]
theorem checkedRing619_7228 : ReverseStar.ringCheck adjRow619 orders619_7228 = true := by decide +kernel
noncomputable def orders620_7229 : Rules.Star.Rows := [[1, 2, 3, 16, 21, 18, 17], [6, 7, 20, 18, 21], [8, 9, 10, 19, 17, 20], [3, 4, 5, 21, 13], [1, 13, 18, 20, 15, 19, 22], [13, 21, 14, 20, 17], [10, 11, 12, 22, 17, 15], [7, 8, 15, 17, 18, 14], [5, 6, 14, 18, 13, 16], [0, 1, 17, 19, 12]]
theorem checkedRing620_7229 : ReverseStar.ringCheck adjRow620 orders620_7229 = true := by decide +kernel
noncomputable def orders621_7230 : Rules.Star.Rows := [[3, 4, 5, 18, 14, 19], [7, 8, 16, 19, 13, 18], [10, 11, 12, 21, 20, 17, 16], [8, 9, 10, 15, 17, 19, 14], [15, 20, 22, 19, 16], [5, 6, 7, 14, 13], [3, 13, 14, 16, 17, 22], [1, 2, 22, 17, 15, 21], [0, 1, 20, 15, 12], [2, 3, 19, 17, 20]]
theorem checkedRing621_7230 : ReverseStar.ringCheck adjRow621 orders621_7230 = true := by decide +kernel
noncomputable def orders622_7231 : Rules.Star.Rows := [[5, 6, 7, 17, 14, 21], [9, 10, 18, 15, 21, 13, 17], [14, 18, 19, 20, 16, 21], [4, 5, 21, 15, 20], [7, 8, 9, 14, 13], [10, 11, 12, 22, 19, 15, 14], [1, 2, 20, 15, 18, 22], [2, 3, 4, 16, 15, 19], [5, 13, 14, 15, 16], [0, 1, 19, 18, 12]]
theorem checkedRing622_7231 : ReverseStar.ringCheck adjRow622 orders622_7231 = true := by decide +kernel
noncomputable def orders623_7232 : Rules.Star.Rows := [[8, 9, 10, 15, 17, 14], [7, 8, 13, 17, 16, 19, 20], [10, 11, 22, 17, 13], [0, 1, 19, 14, 17, 22, 12], [13, 15, 22, 16, 14], [4, 5, 6, 20, 21], [1, 2, 21, 20, 14, 16], [6, 7, 14, 19, 21, 18], [2, 3, 4, 18, 20, 19], [11, 12, 16, 17, 15]]
theorem checkedRing623_7232 : ReverseStar.ringCheck adjRow623 orders623_7232 = true := by decide +kernel
noncomputable def orders624_7233 : Rules.Star.Rows := [[15, 20, 18, 19, 21], [8, 20, 15, 17, 16, 10, 9], [2, 17, 14, 20, 13, 21, 3], [10, 14, 17, 22, 12, 11], [1, 22, 16, 14, 15, 2], [7, 19, 13, 20, 8], [5, 21, 13, 18, 7, 6], [8, 18, 13, 15, 14], [3, 15, 13, 19, 5, 4], [0, 12, 16, 17, 1]]
theorem checkedRing624_7233 : ReverseStar.ringCheck adjRow624 orders624_7233 = true := by decide +kernel
noncomputable def orders625_7234 : Rules.Star.Rows := [[5, 6, 7, 14, 18], [7, 8, 15, 21, 17, 18, 13], [8, 9, 10, 19, 20, 21, 14], [1, 2, 17, 21, 20], [2, 3, 18, 14, 21, 16], [3, 4, 5, 13, 14, 17], [10, 11, 12, 22, 20, 15], [1, 16, 21, 15, 19, 22], [14, 15, 20, 16, 17], [0, 1, 20, 19, 12]]
theorem checkedRing625_7234 : ReverseStar.ringCheck adjRow625 orders625_7234 = true := by decide +kernel
noncomputable def orders626_7235 : Rules.Star.Rows := [[2, 3, 4, 21, 20], [8, 9, 10, 22, 16, 19], [11, 12, 17, 16, 22], [14, 22, 15, 17, 20, 19], [0, 1, 20, 16, 15, 12], [6, 7, 8, 19, 21], [8, 14, 16, 20, 21, 18], [1, 2, 13, 21, 19, 16, 17], [4, 5, 6, 18, 19, 20, 13], [10, 11, 15, 16, 14]]
theorem checkedRing626_7235 : ReverseStar.ringCheck adjRow626 orders626_7235 = true := by decide +kernel
noncomputable def orders627_7236 : Rules.Star.Rows := [[4, 5, 15, 14, 21], [13, 15, 18, 22, 20, 21], [5, 6, 17, 16, 18, 14, 13], [8, 9, 10, 19, 18, 15, 17], [6, 7, 8, 16, 15], [12, 22, 14, 15, 16, 19], [10, 11, 12, 18, 16], [1, 2, 3, 21, 14, 22], [3, 4, 13, 14, 20], [0, 1, 20, 14, 18, 12]]
theorem checkedRing627_7236 : ReverseStar.ringCheck adjRow627 orders627_7236 = true := by decide +kernel
noncomputable def orders628_7237 : Rules.Star.Rows := [[8, 14, 16, 19, 15], [8, 9, 10, 18, 16, 13], [6, 7, 8, 13, 19, 21], [13, 14, 18, 22, 20, 17, 19], [1, 2, 3, 19, 16, 20], [10, 11, 22, 16, 14], [3, 4, 21, 15, 13, 16, 17], [0, 1, 17, 16, 22, 12], [4, 5, 6, 15, 19], [11, 12, 20, 16, 18]]
theorem checkedRing628_7237 : ReverseStar.ringCheck adjRow628 orders628_7237 = true := by decide +kernel
noncomputable def orders629_7238 : Rules.Star.Rows := [[2, 16, 18, 21, 14, 22], [9, 10, 19, 20, 22, 13, 21], [5, 6, 7, 21, 18, 17], [2, 3, 4, 17, 18, 13], [4, 5, 15, 18, 16], [13, 16, 17, 15, 21], [10, 11, 12, 20, 14], [0, 1, 22, 14, 19, 12], [7, 8, 9, 14, 13, 18, 15], [1, 2, 13, 14, 20]]
theorem checkedRing629_7238 : ReverseStar.ringCheck adjRow629 orders629_7238 = true := by decide +kernel
noncomputable def orders630_7239 : Rules.Star.Rows := [[10, 11, 14, 19, 17], [11, 12, 18, 19, 13], [3, 4, 16, 18, 21], [4, 5, 6, 22, 19, 18, 15], [8, 9, 10, 13, 19, 22], [12, 20, 21, 15, 16, 19, 14], [13, 14, 18, 16, 22, 17], [0, 1, 21, 18, 12], [1, 2, 3, 15, 18, 20], [6, 7, 8, 17, 19, 16]]
theorem checkedRing630_7239 : ReverseStar.ringCheck adjRow630 orders630_7239 = true := by decide +kernel
noncomputable def orders631_7240 : Rules.Star.Rows := [[8, 9, 21, 19, 18, 20], [10, 11, 12, 15, 21], [0, 1, 22, 21, 14, 12], [3, 4, 5, 17, 18, 19], [5, 6, 20, 18, 16], [13, 19, 16, 17, 20], [2, 3, 16, 18, 13, 21, 22], [6, 7, 8, 13, 18, 17], [9, 10, 14, 15, 22, 19, 13], [1, 2, 19, 21, 15]]
theorem checkedRing631_7240 : ReverseStar.ringCheck adjRow631 orders631_7240 = true := by decide +kernel
noncomputable def orders632_7241 : Rules.Star.Rows := [[8, 9, 22, 19, 14, 15], [3, 4, 16, 15, 13, 19, 18], [6, 7, 8, 13, 14, 16], [4, 5, 6, 15, 14], [0, 1, 18, 19, 21, 12], [1, 2, 3, 14, 19, 17], [13, 22, 20, 21, 17, 18, 14], [10, 11, 21, 19, 22], [11, 12, 17, 19, 20], [9, 10, 20, 19, 13]]
theorem checkedRing632_7241 : ReverseStar.ringCheck adjRow632 orders632_7241 = true := by decide +kernel
noncomputable def orders633_7242 : Rules.Star.Rows := [[5, 6, 15, 14, 19, 18, 21], [13, 15, 16, 17, 19], [6, 7, 16, 14, 13], [7, 8, 17, 14, 15], [8, 9, 10, 19, 14, 16], [11, 12, 22, 20, 21, 13, 19], [10, 11, 18, 13, 14, 17], [1, 2, 3, 21, 18, 22], [3, 4, 5, 13, 18, 20], [0, 1, 20, 18, 12]]
theorem checkedRing633_7242 : ReverseStar.ringCheck adjRow633 orders633_7242 = true := by decide +kernel
noncomputable def orders634_7243 : Rules.Star.Rows := [[14, 18, 20, 21, 19], [4, 5, 18, 13, 19], [8, 9, 10, 17, 16], [7, 8, 15, 17, 22, 21, 20], [10, 11, 12, 22, 16, 15], [5, 6, 20, 13, 14], [2, 3, 4, 14, 13, 21], [6, 7, 16, 21, 13, 18], [1, 2, 19, 13, 20, 16, 22], [0, 1, 21, 16, 17, 12]]
theorem checkedRing634_7243 : ReverseStar.ringCheck adjRow634 orders634_7243 = true := by decide +kernel
noncomputable def orders635_7244 : Rules.Star.Rows := [[2, 3, 17, 18, 16, 20, 22], [0, 1, 19, 21, 15, 12], [10, 11, 12, 14, 21, 20], [7, 8, 9, 20, 13, 18], [3, 4, 5, 18, 13], [5, 6, 7, 16, 13, 17], [1, 2, 22, 21, 14], [9, 10, 15, 21, 22, 13, 16], [14, 19, 22, 20, 15], [2, 13, 20, 21, 19]]
theorem checkedRing635_7244 : ReverseStar.ringCheck adjRow635 orders635_7244 = true := by decide +kernel
noncomputable def orders636_7245 : Rules.Star.Rows := [[9, 16, 18, 23, 19, 15, 17], [6, 7, 17, 14, 19, 21], [9, 10, 11, 18, 14], [7, 8, 9, 14, 15], [11, 12, 13, 23, 14, 16], [1, 2, 20, 21, 15, 14, 23], [2, 3, 4, 22, 21, 19], [6, 15, 19, 20, 22], [4, 5, 6, 21, 20], [0, 1, 19, 14, 18, 13]]
theorem checkedRing636_7245 : ReverseStar.ringCheck adjRow636 orders636_7245 = true := by decide +kernel
noncomputable def orders637_7246 : Rules.Star.Rows := [[11, 12, 13, 23, 22, 21], [5, 16, 18, 19, 20], [5, 6, 7, 17, 18, 15], [7, 8, 9, 18, 16], [9, 10, 21, 19, 15, 16, 17], [2, 3, 20, 15, 18, 21, 22], [3, 4, 5, 15, 19], [10, 11, 14, 22, 19, 18], [1, 2, 19, 21, 14, 23], [0, 1, 22, 14, 13]]
theorem checkedRing637_7246 : ReverseStar.ringCheck adjRow637 orders637_7246 = true := by decide +kernel
noncomputable def orders638_7247 : Rules.Star.Rows := [[10, 17, 16, 15, 18], [6, 7, 8, 18, 14, 16], [5, 6, 15, 14, 17, 20], [10, 11, 12, 23, 20, 16, 14], [8, 9, 10, 14, 15], [3, 4, 5, 20, 22], [5, 16, 17, 23, 21, 22, 19], [0, 1, 22, 20, 23, 13], [1, 2, 3, 19, 20, 21], [12, 13, 21, 20, 17]]
theorem checkedRing638_7247 : ReverseStar.ringCheck adjRow638 orders638_7247 = true := by decide +kernel
noncomputable def orders639_7248 : Rules.Star.Rows := [[11, 12, 13, 23, 18, 20], [3, 17, 20, 18, 19], [9, 10, 20, 17, 21, 22], [3, 4, 5, 21, 16, 20, 15], [1, 19, 15, 20, 14, 23], [1, 2, 3, 15, 18], [10, 11, 14, 18, 15, 17, 16], [5, 6, 7, 22, 16, 17], [7, 8, 9, 16, 21], [0, 1, 18, 14, 13]]
theorem checkedRing639_7248 : ReverseStar.ringCheck adjRow639 orders639_7248 = true := by decide +kernel
end DFlat.Cartwheel.Cover
