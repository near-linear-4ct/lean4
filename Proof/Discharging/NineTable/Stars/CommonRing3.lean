import ReverseStar
import AdjProbeRows3
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders251_3539 : Rules.Star.Rows := [[5, 6, 18, 17, 20], [1, 2, 21, 19, 24], [3, 20, 17, 10, 19, 21], [10, 16, 20, 14, 18, 23], [6, 7, 8, 23, 17, 14], [10, 11, 22, 24, 15, 21, 16], [3, 4, 5, 14, 17, 16], [2, 3, 16, 19, 15], [11, 12, 13, 24, 19], [8, 9, 10, 17, 18], [0, 1, 15, 19, 22, 13]]
theorem checkedRing251_3539 : ReverseStar.ringCheck adjRow251 orders251_3539 = true := by decide +kernel
noncomputable def orders192_3540 : Rules.Star.Rows := [[8, 9, 10, 18, 15, 14], [6, 7, 8, 13, 15], [6, 14, 13, 18, 17, 16], [4, 5, 6, 15, 17], [2, 3, 4, 16, 15, 18], [2, 17, 15, 13, 10, 20, 19], [1, 2, 18, 20, 21], [10, 11, 12, 21, 19, 18], [0, 1, 19, 20, 12]]
theorem checkedRing192_3540 : ReverseStar.ringCheck adjRow192 orders192_3540 = true := by decide +kernel
noncomputable def orders193_3541 : Rules.Star.Rows := [[2, 3, 16, 20, 21], [0, 1, 21, 20, 18, 11], [5, 6, 7, 15, 19, 17], [7, 8, 9, 19, 14], [3, 17, 19, 9, 18, 20, 12], [3, 4, 5, 14, 19, 16], [9, 10, 11, 13, 20, 16], [9, 16, 17, 14, 15], [12, 16, 18, 13, 21], [1, 2, 12, 20, 13]]
theorem checkedRing193_3541 : ReverseStar.ringCheck adjRow193 orders193_3541 = true := by decide +kernel
noncomputable def orders194_3542 : Rules.Star.Rows := [[1, 2, 3, 17, 14, 19], [6, 7, 15, 16, 18], [12, 17, 20, 21, 19], [7, 8, 9, 17, 16, 13], [3, 4, 18, 13, 15, 17], [3, 16, 15, 9, 20, 14, 12], [4, 5, 6, 13, 16], [0, 1, 12, 14, 21, 11], [9, 10, 21, 14, 17], [10, 11, 19, 14, 20]]
theorem checkedRing194_3542 : ReverseStar.ringCheck adjRow194 orders194_3542 = true := by decide +kernel
noncomputable def orders195_3543 : Rules.Star.Rows := [[1, 2, 17, 18, 16, 14], [7, 8, 9, 19, 15, 14], [1, 12, 16, 7, 13, 15, 20], [13, 19, 21, 20, 14], [5, 6, 7, 14, 12, 18], [2, 3, 4, 18, 12], [4, 5, 16, 12, 17], [9, 10, 21, 15, 13], [0, 1, 14, 15, 21, 11], [10, 11, 20, 15, 19]]
theorem checkedRing195_3543 : ReverseStar.ringCheck adjRow195 orders195_3543 = true := by decide +kernel
noncomputable def orders196_3544 : Rules.Star.Rows := [[6, 7, 15, 16, 18], [2, 3, 17, 19, 21], [0, 1, 21, 19, 20, 11], [7, 8, 9, 17, 16, 12], [3, 4, 18, 12, 15, 17], [3, 16, 15, 9, 20, 19, 13], [4, 5, 6, 12, 16], [13, 17, 20, 14, 21], [9, 10, 11, 14, 19, 17], [1, 2, 13, 19, 14]]
theorem checkedRing196_3544 : ReverseStar.ringCheck adjRow196 orders196_3544 = true := by decide +kernel
noncomputable def orders197_3545 : Rules.Star.Rows := [[4, 14, 21, 10, 13, 18, 17], [8, 15, 18, 12, 10, 9], [3, 20, 19, 21, 12, 4], [6, 16, 18, 13, 8, 7], [5, 17, 18, 15, 6], [4, 12, 18, 16, 5], [12, 13, 15, 16, 17], [0, 11, 21, 14, 20, 1], [1, 19, 14, 3, 2], [10, 12, 14, 19, 11]]
theorem checkedRing197_3545 : ReverseStar.ringCheck adjRow197 orders197_3545 = true := by decide +kernel
noncomputable def orders199_3546 : Rules.Star.Rows := [[11, 12, 21, 16, 14], [9, 10, 11, 13, 16], [1, 2, 19, 20, 18], [8, 9, 14, 13, 21, 18], [3, 4, 5, 22, 20, 19], [1, 15, 20, 8, 16, 21], [2, 3, 17, 20, 15], [7, 8, 18, 15, 19, 17, 22], [0, 1, 18, 16, 13, 12], [5, 6, 7, 20, 17]]
theorem checkedRing199_3546 : ReverseStar.ringCheck adjRow199 orders199_3546 = true := by decide +kernel
noncomputable def orders200_3547 : Rules.Star.Rows := [[8, 9, 17, 14, 21], [2, 3, 19, 18, 21, 13, 17], [1, 2, 17, 20, 16, 22], [10, 11, 12, 22, 15, 20], [2, 14, 13, 9, 20, 15], [5, 6, 7, 21, 14, 19], [3, 4, 5, 18, 14], [9, 10, 16, 15, 17], [7, 8, 13, 14, 18], [0, 1, 15, 16, 12]]
theorem checkedRing200_3547 : ReverseStar.ringCheck adjRow200 orders200_3547 = true := by decide +kernel
noncomputable def orders201_3548 : Rules.Star.Rows := [[5, 6, 7, 14, 18, 15], [9, 10, 11, 19, 17, 18, 14], [7, 8, 9, 13, 18, 12], [3, 4, 5, 12, 18, 16], [1, 2, 3, 15, 18, 17], [1, 16, 18, 13, 19], [12, 14, 13, 17, 16, 15], [0, 1, 17, 13, 11]]
theorem checkedRing201_3548 : ReverseStar.ringCheck adjRow201 orders201_3548 = true := by decide +kernel
noncomputable def orders202_3549 : Rules.Star.Rows := [[7, 8, 9, 15, 13], [5, 6, 7, 12, 15, 17, 14], [3, 4, 5, 13, 17, 16], [9, 10, 19, 17, 13, 12], [1, 2, 3, 14, 17, 18], [13, 15, 19, 18, 16, 14], [0, 1, 16, 17, 19, 11], [10, 11, 18, 17, 15]]
theorem checkedRing202_3549 : ReverseStar.ringCheck adjRow202 orders202_3549 = true := by decide +kernel
noncomputable def orders203_3550 : Rules.Star.Rows := [[5, 6, 18, 13, 16], [12, 18, 14, 19, 17, 16], [10, 11, 19, 13, 18, 15], [8, 9, 10, 14, 18], [3, 4, 5, 12, 13, 17], [1, 2, 3, 16, 13, 19], [6, 7, 8, 15, 14, 13, 12], [0, 1, 17, 13, 14, 11]]
theorem checkedRing203_3550 : ReverseStar.ringCheck adjRow203 orders203_3550 = true := by decide +kernel
noncomputable def orders204_3551 : Rules.Star.Rows := [[13, 14, 18, 19, 17, 15, 16], [5, 6, 7, 14, 12, 16], [7, 8, 9, 18, 12, 13], [2, 3, 16, 12, 17], [3, 4, 5, 13, 12, 15], [1, 2, 15, 12, 19], [9, 10, 11, 19, 12, 14], [0, 1, 17, 12, 18, 11]]
theorem checkedRing204_3551 : ReverseStar.ringCheck adjRow204 orders204_3551 = true := by decide +kernel
noncomputable def orders205_3552 : Rules.Star.Rows := [[13, 14, 16, 15, 18, 17, 19], [1, 2, 3, 14, 12, 19], [3, 4, 16, 12, 13], [6, 7, 8, 18, 12, 16], [4, 5, 6, 15, 12, 14], [9, 10, 11, 19, 12, 18], [8, 9, 17, 12, 15], [0, 1, 13, 12, 17, 11]]
theorem checkedRing205_3552 : ReverseStar.ringCheck adjRow205 orders205_3552 = true := by decide +kernel
noncomputable def orders206_3553 : Rules.Star.Rows := [[12, 15, 16, 14, 18, 19], [0, 10, 15, 11, 19, 1], [2, 17, 18, 14, 4, 3], [4, 13, 18, 11, 16, 6, 5], [8, 16, 11, 12, 10, 9], [6, 14, 11, 15, 8, 7], [1, 19, 18, 13, 2], [11, 14, 13, 17, 19], [1, 12, 11, 18, 17]]
theorem checkedRing206_3553 : ReverseStar.ringCheck adjRow206 orders206_3553 = true := by decide +kernel
noncomputable def orders207_3554 : Rules.Star.Rows := [[13, 14, 16, 18, 19, 17], [6, 15, 14, 12, 17, 8, 7], [3, 16, 12, 13, 15, 4], [4, 14, 13, 6, 5], [1, 18, 12, 14, 3, 2], [8, 13, 12, 19, 20, 9], [0, 11, 19, 12, 16, 1], [11, 20, 17, 12, 18], [9, 17, 19, 11, 10]]
theorem checkedRing207_3554 : ReverseStar.ringCheck adjRow207 orders207_3554 = true := by decide +kernel
noncomputable def orders208_3555 : Rules.Star.Rows := [[3, 14, 13, 19, 16, 18], [5, 6, 19, 12, 14], [3, 4, 5, 13, 12], [0, 1, 18, 16, 20, 11], [12, 19, 17, 20, 15, 18], [8, 9, 10, 20, 16, 19], [1, 2, 3, 12, 16, 15], [6, 7, 8, 17, 16, 12, 13], [10, 11, 15, 16, 17]]
theorem checkedRing208_3555 : ReverseStar.ringCheck adjRow208 orders208_3555 = true := by decide +kernel
noncomputable def orders209_3556 : Rules.Star.Rows := [[9, 10, 11, 20, 19, 17], [14, 16, 15, 18, 17], [2, 3, 16, 13, 17, 19], [4, 5, 6, 18, 13, 16], [3, 4, 15, 13, 14], [8, 9, 12, 19, 14, 13, 18], [6, 7, 8, 17, 13, 15], [1, 2, 14, 17, 12, 20], [0, 1, 19, 12, 11]]
theorem checkedRing209_3556 : ReverseStar.ringCheck adjRow209 orders209_3556 = true := by decide +kernel
noncomputable def orders210_3557 : Rules.Star.Rows := [[13, 15, 14, 19, 18], [3, 15, 12, 18, 5, 4], [8, 19, 12, 15, 16, 17, 9], [2, 16, 14, 12, 13, 3], [1, 20, 17, 14, 15, 2], [9, 14, 16, 20, 11, 10], [5, 13, 12, 19, 7, 6], [7, 18, 12, 14, 8], [0, 11, 17, 16, 1]]
theorem checkedRing210_3557 : ReverseStar.ringCheck adjRow210 orders210_3557 = true := by decide +kernel
noncomputable def orders211_3558 : Rules.Star.Rows := [[1, 2, 3, 19, 13, 15, 20], [7, 14, 15, 12, 19, 18], [7, 8, 17, 15, 13], [12, 13, 14, 17, 16, 20], [9, 10, 11, 20, 15, 17], [8, 9, 16, 15, 14], [5, 6, 7, 13, 19], [3, 4, 5, 18, 13, 12], [0, 1, 12, 15, 16, 11]]
theorem checkedRing211_3558 : ReverseStar.ringCheck adjRow211 orders211_3558 = true := by decide +kernel
noncomputable def orders212_3559 : Rules.Star.Rows := [[1, 2, 3, 16, 14, 18], [7, 8, 9, 17, 18, 14, 19], [12, 16, 15, 19, 13, 18], [4, 5, 19, 14, 16], [3, 4, 15, 14, 12], [9, 10, 11, 20, 18, 13], [1, 12, 14, 13, 17, 20], [5, 6, 7, 13, 14, 15], [0, 1, 18, 17, 11]]
theorem checkedRing212_3559 : ReverseStar.ringCheck adjRow212 orders212_3559 = true := by decide +kernel
noncomputable def orders213_3560 : Rules.Star.Rows := [[6, 7, 14, 19, 16], [1, 20, 19, 14, 15, 17], [7, 8, 9, 15, 13, 19, 12], [9, 10, 11, 17, 13, 14], [5, 6, 12, 19, 18], [0, 1, 13, 15, 11], [3, 4, 5, 16, 19, 20], [12, 14, 13, 20, 18, 16], [1, 2, 3, 18, 19, 13]]
theorem checkedRing213_3560 : ReverseStar.ringCheck adjRow213 orders213_3560 = true := by decide +kernel
noncomputable def orders214_3561 : Rules.Star.Rows := [[8, 9, 13, 17, 16], [9, 10, 11, 20, 17, 12], [3, 4, 18, 15, 16, 17, 19], [6, 7, 8, 16, 14, 18], [8, 12, 17, 14, 15], [12, 13, 20, 19, 14, 16], [4, 5, 6, 15, 14], [1, 2, 3, 14, 17, 20], [0, 1, 19, 17, 13, 11]]
theorem checkedRing214_3561 : ReverseStar.ringCheck adjRow214 orders214_3561 = true := by decide +kernel
noncomputable def orders215_3562 : Rules.Star.Rows := [[4, 5, 13, 18, 19], [5, 6, 14, 18, 12], [6, 7, 8, 16, 18, 13], [9, 10, 11, 17, 16], [8, 9, 15, 17, 20, 18, 14], [0, 1, 20, 16, 15, 11], [12, 13, 14, 16, 20, 19], [2, 3, 4, 12, 18, 20], [1, 2, 19, 18, 16, 17]]
theorem checkedRing215_3562 : ReverseStar.ringCheck adjRow215 orders215_3562 = true := by decide +kernel
noncomputable def orders216_3563 : Rules.Star.Rows := [[8, 9, 14, 13, 16], [12, 14, 15, 19, 17, 16], [9, 10, 15, 13, 12], [10, 11, 20, 18, 19, 13, 14], [6, 7, 8, 12, 13, 17], [4, 5, 6, 16, 13, 19], [1, 2, 3, 19, 15, 20], [3, 4, 17, 13, 15, 18], [0, 1, 18, 15, 11]]
theorem checkedRing216_3563 : ReverseStar.ringCheck adjRow216 orders216_3563 = true := by decide +kernel
noncomputable def orders217_3564 : Rules.Star.Rows := [[5, 6, 7, 16, 14, 18, 17], [11, 18, 13, 16, 15], [9, 10, 11, 14, 16], [7, 8, 9, 15, 14, 13], [5, 13, 18, 21, 19, 20], [11, 12, 21, 17, 13, 14], [1, 2, 3, 20, 17, 21], [3, 4, 5, 17, 19], [0, 1, 19, 17, 18, 12]]
theorem checkedRing217_3564 : ReverseStar.ringCheck adjRow217 orders217_3564 = true := by decide +kernel
noncomputable def orders218_3565 : Rules.Star.Rows := [[8, 9, 19, 14, 15, 16], [3, 4, 15, 13, 19, 18], [4, 5, 6, 16, 13, 14], [6, 7, 8, 13, 15], [1, 18, 19, 20, 21], [1, 2, 3, 14, 19, 17], [9, 10, 20, 17, 18, 14, 13], [10, 11, 12, 21, 17, 19], [0, 1, 17, 20, 12]]
theorem checkedRing218_3565 : ReverseStar.ringCheck adjRow218 orders218_3565 = true := by decide +kernel
noncomputable def orders219_3566 : Rules.Star.Rows := [[8, 9, 10, 15, 14], [6, 7, 8, 13, 15, 16], [10, 20, 16, 14, 13], [5, 6, 14, 15, 20, 17, 18], [12, 21, 19, 18, 16, 20], [3, 4, 5, 16, 17, 19], [1, 2, 3, 18, 17, 21], [10, 11, 12, 17, 16, 15], [0, 1, 19, 17, 12]]
theorem checkedRing219_3566 : ReverseStar.ringCheck adjRow219 orders219_3566 = true := by decide +kernel
noncomputable def orders220_3567 : Rules.Star.Rows := [[6, 7, 8, 15, 18], [8, 9, 10, 20, 16, 17, 15], [8, 14, 17, 18, 13], [3, 17, 14, 20, 21, 19], [3, 4, 18, 15, 14, 16], [4, 5, 6, 13, 15, 17], [1, 2, 3, 16, 21], [10, 11, 12, 21, 16, 14], [0, 1, 19, 16, 20, 12]]
theorem checkedRing220_3567 : ReverseStar.ringCheck adjRow220 orders220_3567 = true := by decide +kernel
noncomputable def orders221_3568 : Rules.Star.Rows := [[4, 5, 19, 14, 17, 15], [9, 17, 13, 19, 20], [2, 3, 4, 13, 17, 18], [10, 11, 12, 21, 18, 17], [9, 10, 16, 18, 15, 13, 14], [1, 2, 15, 17, 16, 21], [5, 6, 7, 20, 14, 13], [7, 8, 9, 14, 19], [0, 1, 18, 16, 12]]
theorem checkedRing221_3568 : ReverseStar.ringCheck adjRow221 orders221_3568 = true := by decide +kernel
noncomputable def orders222_3569 : Rules.Star.Rows := [[4, 5, 17, 16, 18, 14], [3, 4, 13, 18, 15, 20, 19], [9, 10, 11, 20, 14, 18], [7, 8, 18, 13, 17], [5, 6, 7, 16, 13], [8, 9, 15, 14, 13, 16], [1, 2, 3, 14, 20, 21], [11, 12, 21, 19, 14, 15], [0, 1, 19, 20, 12]]
theorem checkedRing222_3569 : ReverseStar.ringCheck adjRow222 orders222_3569 = true := by decide +kernel
noncomputable def orders223_3570 : Rules.Star.Rows := [[8, 9, 10, 19, 14, 15], [5, 16, 15, 13, 19, 18], [7, 8, 13, 14, 16], [5, 6, 7, 15, 14], [1, 2, 3, 18, 20, 21], [3, 4, 5, 14, 19, 20, 17], [10, 11, 20, 18, 14, 13], [11, 12, 21, 17, 18, 19], [0, 1, 17, 20, 12]]
theorem checkedRing223_3570 : ReverseStar.ringCheck adjRow223 orders223_3570 = true := by decide +kernel
noncomputable def orders224_3571 : Rules.Star.Rows := [[1, 2, 14, 19, 17, 18, 21], [2, 15, 16, 20, 19, 13], [2, 3, 4, 16, 14], [4, 5, 20, 14, 15], [8, 9, 10, 18, 13, 19], [10, 11, 12, 21, 13, 17], [7, 8, 17, 13, 14, 20], [5, 6, 7, 19, 14, 16], [0, 1, 13, 18, 12]]
theorem checkedRing224_3571 : ReverseStar.ringCheck adjRow224 orders224_3571 = true := by decide +kernel
noncomputable def orders225_3572 : Rules.Star.Rows := [[8, 15, 16, 21, 14, 18], [1, 2, 19, 18, 13, 21], [8, 9, 10, 16, 13], [10, 11, 12, 21, 13, 15], [5, 6, 18, 19, 20], [6, 7, 8, 13, 14, 19, 17], [2, 3, 20, 17, 18, 14], [3, 4, 5, 17, 19], [0, 1, 14, 13, 16, 12]]
theorem checkedRing225_3572 : ReverseStar.ringCheck adjRow225 orders225_3572 = true := by decide +kernel
noncomputable def orders226_3573 : Rules.Star.Rows := [[7, 8, 9, 14, 15], [9, 10, 17, 15, 13], [6, 7, 13, 14, 17, 16], [4, 5, 6, 15, 17, 20], [10, 11, 18, 20, 16, 15, 14], [11, 12, 21, 19, 20, 17], [1, 2, 3, 20, 18, 21], [3, 4, 16, 17, 18, 19], [0, 1, 19, 18, 12]]
theorem checkedRing226_3573 : ReverseStar.ringCheck adjRow226 orders226_3573 = true := by decide +kernel
noncomputable def orders227_3574 : Rules.Star.Rows := [[8, 9, 10, 17, 15, 14], [7, 8, 13, 15, 16, 18, 20], [1, 16, 14, 13, 17, 21], [1, 2, 3, 18, 14, 15], [10, 11, 12, 21, 15, 13], [3, 4, 19, 20, 14, 16], [4, 5, 6, 20, 18], [6, 7, 14, 18, 19], [0, 1, 15, 17, 12]]
theorem checkedRing227_3574 : ReverseStar.ringCheck adjRow227 orders227_3574 = true := by decide +kernel
noncomputable def orders228_3575 : Rules.Star.Rows := [[9, 10, 11, 18, 14, 15], [5, 6, 16, 15, 13, 18, 17], [8, 9, 13, 14, 16], [6, 7, 8, 15, 14], [5, 14, 18, 21, 19, 20], [11, 12, 21, 17, 14, 13], [1, 2, 3, 20, 17, 21], [3, 4, 5, 17, 19], [0, 1, 19, 17, 18, 12]]
theorem checkedRing228_3575 : ReverseStar.ringCheck adjRow228 orders228_3575 = true := by decide +kernel
noncomputable def orders229_3576 : Rules.Star.Rows := [[6, 7, 17, 18, 14], [4, 5, 6, 13, 18], [3, 4, 18, 21, 19, 20], [9, 10, 11, 21, 18, 17], [7, 8, 9, 16, 18, 13], [4, 14, 13, 17, 16, 21, 15], [0, 1, 20, 15, 21, 12], [1, 2, 3, 15, 19], [11, 12, 19, 15, 18, 16]]
theorem checkedRing229_3576 : ReverseStar.ringCheck adjRow229 orders229_3576 = true := by decide +kernel
noncomputable def orders230_3577 : Rules.Star.Rows := [[6, 7, 8, 16, 14, 15], [10, 17, 20, 15, 13, 16], [4, 5, 6, 13, 14, 20], [8, 9, 10, 14, 13], [10, 11, 12, 21, 19, 20, 14], [2, 3, 4, 20, 19], [1, 2, 18, 20, 17, 21], [4, 15, 14, 17, 19, 18], [0, 1, 19, 17, 12]]
theorem checkedRing230_3577 : ReverseStar.ringCheck adjRow230 orders230_3577 = true := by decide +kernel
noncomputable def orders231_3578 : Rules.Star.Rows := [[7, 8, 9, 17, 15, 14], [5, 6, 7, 13, 15, 16], [3, 16, 14, 13, 17, 20], [3, 4, 5, 14, 15], [9, 10, 18, 19, 20, 15, 13], [10, 11, 12, 21, 19, 17], [1, 2, 20, 17, 18, 21], [2, 3, 15, 17, 19], [0, 1, 19, 18, 12]]
theorem checkedRing231_3578 : ReverseStar.ringCheck adjRow231 orders231_3578 = true := by decide +kernel
noncomputable def orders232_3579 : Rules.Star.Rows := [[6, 7, 8, 18, 20, 14], [6, 13, 20, 21, 17, 15, 19], [1, 2, 16, 19, 14, 17], [2, 3, 4, 19, 15], [0, 1, 15, 14, 21, 12], [8, 9, 10, 20, 13], [4, 5, 6, 14, 15, 16], [10, 11, 21, 14, 13, 18], [11, 12, 17, 14, 20]]
theorem checkedRing232_3579 : ReverseStar.ringCheck adjRow232 orders232_3579 = true := by decide +kernel
noncomputable def orders233_3580 : Rules.Star.Rows := [[6, 7, 8, 14, 15], [8, 9, 16, 17, 15, 13], [4, 5, 6, 13, 14, 17], [9, 10, 21, 18, 17, 14], [3, 4, 15, 14, 16, 18, 20], [12, 19, 20, 17, 16, 21], [0, 1, 20, 18, 12], [1, 2, 3, 17, 18, 19], [10, 11, 12, 18, 16]]
theorem checkedRing233_3580 : ReverseStar.ringCheck adjRow233 orders233_3580 = true := by decide +kernel
noncomputable def orders234_3581 : Rules.Star.Rows := [[7, 8, 9, 20, 17], [1, 2, 18, 20, 15, 21], [10, 11, 12, 21, 14, 20], [5, 6, 7, 17, 19], [7, 13, 20, 18, 19, 16], [2, 3, 19, 17, 20, 14], [3, 4, 5, 16, 17, 18], [9, 10, 15, 14, 18, 17, 13], [0, 1, 14, 15, 12]]
theorem checkedRing234_3581 : ReverseStar.ringCheck adjRow234 orders234_3581 = true := by decide +kernel
noncomputable def orders235_3582 : Rules.Star.Rows := [[9, 10, 18, 16, 19, 20, 15], [4, 5, 6, 17, 15, 20], [8, 9, 13, 20, 14, 17], [1, 2, 19, 13, 18, 21], [6, 7, 8, 15, 14], [10, 11, 12, 21, 16, 13], [2, 3, 4, 20, 13, 16], [4, 14, 15, 13, 19], [0, 1, 16, 18, 12]]
theorem checkedRing235_3582 : ReverseStar.ringCheck adjRow235 orders235_3582 = true := by decide +kernel
noncomputable def orders236_3583 : Rules.Star.Rows := [[3, 4, 5, 19, 14, 15], [7, 8, 20, 15, 13, 19], [2, 3, 13, 14, 20, 18, 21], [10, 11, 12, 17, 18], [0, 1, 21, 18, 16, 12], [10, 16, 17, 21, 15, 20], [5, 6, 7, 14, 13], [8, 9, 10, 18, 15, 14], [1, 2, 15, 18, 17]]
theorem checkedRing236_3583 : ReverseStar.ringCheck adjRow236 orders236_3583 = true := by decide +kernel
noncomputable def orders237_3584 : Rules.Star.Rows := [[8, 9, 10, 15, 19, 20], [4, 5, 6, 19, 17], [10, 18, 16, 17, 19, 13], [1, 2, 17, 15, 18, 21], [2, 3, 4, 14, 19, 15, 16], [10, 11, 12, 21, 16, 15], [6, 20, 13, 15, 17, 14], [6, 7, 8, 13, 19], [0, 1, 16, 18, 12]]
theorem checkedRing237_3584 : ReverseStar.ringCheck adjRow237 orders237_3584 = true := by decide +kernel
noncomputable def orders238_3585 : Rules.Star.Rows := [[4, 5, 6, 14, 19, 20], [6, 7, 8, 19, 13], [9, 10, 11, 21, 16, 20, 19], [3, 20, 15, 21, 17, 18], [0, 1, 18, 16, 21, 12], [1, 2, 3, 16, 17], [8, 9, 15, 20, 13, 14], [3, 4, 13, 19, 15, 16], [11, 12, 17, 16, 15]]
theorem checkedRing238_3585 : ReverseStar.ringCheck adjRow238 orders238_3585 = true := by decide +kernel
noncomputable def orders239_3586 : Rules.Star.Rows := [[7, 8, 9, 14, 16, 15], [9, 10, 11, 16, 13], [5, 6, 7, 13, 16, 18], [11, 17, 18, 15, 13, 14], [11, 12, 21, 19, 20, 18, 16], [4, 5, 15, 16, 17, 20], [1, 2, 3, 20, 17, 21], [3, 4, 18, 17, 19], [0, 1, 19, 17, 12]]
theorem checkedRing239_3586 : ReverseStar.ringCheck adjRow239 orders239_3586 = true := by decide +kernel
noncomputable def orders240_3587 : Rules.Star.Rows := [[3, 14, 19, 16, 7, 17, 20], [1, 21, 19, 13, 3, 2], [10, 18, 19, 21, 12, 11], [7, 13, 19, 18, 8], [6, 22, 20, 13, 7], [8, 16, 19, 15, 10, 9], [13, 14, 21, 15, 18, 16], [3, 13, 17, 22, 4], [0, 12, 15, 19, 14, 1], [4, 20, 17, 6, 5]]
theorem checkedRing240_3587 : ReverseStar.ringCheck adjRow240 orders240_3587 = true := by decide +kernel
noncomputable def orders241_3588 : Rules.Star.Rows := [[2, 3, 4, 15, 17, 18, 20], [7, 8, 9, 17, 15, 16], [4, 21, 16, 14, 17, 13], [6, 7, 14, 15, 21], [9, 10, 18, 13, 15, 14], [10, 19, 20, 13, 17], [10, 11, 12, 22, 20, 18], [1, 2, 13, 18, 19, 22], [4, 5, 6, 16, 15], [0, 1, 20, 19, 12]]
theorem checkedRing241_3588 : ReverseStar.ringCheck adjRow241 orders241_3588 = true := by decide +kernel
noncomputable def orders242_3589 : Rules.Star.Rows := [[5, 6, 7, 20, 21], [1, 2, 3, 16, 17, 22], [8, 9, 19, 17, 16], [3, 21, 20, 8, 15, 17, 14], [14, 16, 15, 19, 18, 22], [10, 11, 12, 22, 17, 19], [9, 10, 18, 17, 15], [7, 8, 16, 21, 13], [3, 4, 5, 13, 20, 16], [0, 1, 14, 17, 18, 12]]
theorem checkedRing242_3589 : ReverseStar.ringCheck adjRow242 orders242_3589 = true := by decide +kernel
noncomputable def orders243_3590 : Rules.Star.Rows := [[8, 9, 21, 16, 19], [1, 2, 15, 17, 22], [2, 18, 16, 21, 10, 17, 14], [13, 21, 15, 18, 20, 19], [10, 11, 12, 22, 14, 15], [2, 3, 4, 20, 16, 15], [6, 7, 8, 13, 16, 20], [4, 5, 6, 19, 16, 18], [9, 10, 15, 16, 13], [0, 1, 14, 17, 12]]
theorem checkedRing243_3590 : ReverseStar.ringCheck adjRow243 orders243_3590 = true := by decide +kernel
noncomputable def orders244_3591 : Rules.Star.Rows := [[7, 8, 9, 15, 16], [17, 19, 20, 22, 21], [9, 10, 17, 18, 16, 13], [5, 6, 7, 13, 15, 18], [3, 18, 15, 10, 19, 14, 21], [3, 4, 5, 16, 15, 17], [10, 11, 20, 14, 17], [11, 12, 22, 14, 19], [1, 2, 3, 17, 14, 22], [0, 1, 21, 14, 20, 12]]
theorem checkedRing244_3591 : ReverseStar.ringCheck adjRow244 orders244_3591 = true := by decide +kernel
noncomputable def orders245_3592 : Rules.Star.Rows := [[11, 12, 17, 16, 15, 14], [9, 10, 11, 13, 15], [7, 8, 9, 14, 13, 16], [5, 6, 7, 15, 13, 17], [5, 16, 13, 12, 18, 22, 19], [0, 1, 21, 22, 17, 12], [3, 4, 5, 17, 22, 20], [2, 3, 19, 22, 21], [1, 2, 20, 22, 18], [17, 18, 21, 20, 19]]
theorem checkedRing245_3592 : ReverseStar.ringCheck adjRow245 orders245_3592 = true := by decide +kernel
noncomputable def orders246_3593 : Rules.Star.Rows := [[0, 1, 22, 20, 17, 12], [2, 3, 19, 20, 22], [9, 10, 19, 18, 16, 21], [5, 6, 7, 21, 15, 18], [10, 11, 12, 13, 20, 19], [3, 4, 5, 16, 15, 19], [3, 18, 15, 10, 17, 20, 14], [13, 22, 14, 19, 17], [7, 8, 9, 15, 16], [1, 2, 14, 20, 13]]
theorem checkedRing246_3593 : ReverseStar.ringCheck adjRow246 orders246_3593 = true := by decide +kernel
noncomputable def orders247_3594 : Rules.Star.Rows := [[8, 9, 10, 15, 19], [10, 11, 12, 18, 19, 14], [6, 7, 8, 19, 17], [4, 5, 6, 16, 19, 18], [4, 17, 19, 15, 12, 20, 21], [8, 14, 15, 18, 17, 16], [12, 13, 23, 22, 21, 18], [2, 3, 4, 18, 20, 22], [1, 2, 21, 20, 23], [0, 1, 22, 20, 13]]
theorem checkedRing247_3594 : ReverseStar.ringCheck adjRow247 orders247_3594 = true := by decide +kernel
noncomputable def orders248_3595 : Rules.Star.Rows := [[6, 7, 23, 15, 18, 16, 17], [9, 10, 11, 18, 14, 23], [12, 13, 17, 14, 18], [6, 14, 16, 13, 21, 20], [11, 12, 16, 14, 15], [3, 4, 5, 20, 22], [5, 6, 17, 21, 22, 19], [0, 1, 22, 20, 17, 13], [1, 2, 3, 19, 20, 21], [7, 8, 9, 15, 14]]
theorem checkedRing248_3595 : ReverseStar.ringCheck adjRow248 orders248_3595 = true := by decide +kernel
noncomputable def orders249_3596 : Rules.Star.Rows := [[5, 6, 18, 19, 20], [16, 17, 21, 23, 22], [8, 9, 10, 19, 18], [3, 20, 19, 10, 17, 14, 22], [10, 11, 21, 14, 16], [6, 7, 8, 15, 19, 13], [10, 16, 20, 13, 18, 15], [3, 4, 5, 13, 19, 16], [11, 12, 23, 14, 17], [1, 2, 3, 16, 14, 23], [0, 1, 22, 14, 21, 12]]
theorem checkedRing249_3596 : ReverseStar.ringCheck adjRow249 orders249_3596 = true := by decide +kernel
noncomputable def orders250_3597 : Rules.Star.Rows := [[5, 6, 7, 17, 14, 18], [12, 18, 13, 17, 16, 15], [10, 11, 12, 14, 16], [8, 9, 10, 15, 14, 17], [7, 8, 16, 14, 13], [5, 13, 14, 12, 21, 19, 20], [18, 21, 23, 22, 20], [3, 4, 5, 18, 19, 22], [0, 1, 23, 19, 18, 12], [2, 3, 20, 19, 23], [1, 2, 22, 19, 21]]
theorem checkedRing250_3597 : ReverseStar.ringCheck adjRow250 orders250_3597 = true := by decide +kernel
noncomputable def orders252_3598 : Rules.Star.Rows := [[8, 9, 19, 14, 16, 17], [5, 6, 7, 17, 16, 15], [12, 19, 20, 18, 15, 16], [3, 4, 5, 13, 16, 14, 18], [12, 14, 15, 13, 17], [7, 8, 12, 16, 13], [1, 2, 3, 15, 14, 20], [9, 10, 11, 20, 14, 12], [0, 1, 18, 14, 19, 11]]
theorem checkedRing252_3598 : ReverseStar.ringCheck adjRow252 orders252_3598 = true := by decide +kernel
noncomputable def orders253_3599 : Rules.Star.Rows := [[8, 9, 14, 19, 13, 16], [12, 19, 18, 15, 17, 16], [9, 10, 11, 20, 19, 12], [3, 4, 5, 17, 13, 18], [7, 8, 12, 13, 17], [5, 6, 7, 16, 13, 15], [1, 2, 3, 15, 13, 19, 20], [12, 14, 20, 18, 13], [0, 1, 18, 19, 14, 11]]
theorem checkedRing253_3599 : ReverseStar.ringCheck adjRow253 orders253_3599 = true := by decide +kernel
noncomputable def orders254_3600 : Rules.Star.Rows := [[7, 8, 9, 14, 16, 15], [9, 10, 11, 16, 13], [5, 6, 7, 13, 16, 17, 20], [11, 18, 17, 15, 13, 14], [15, 16, 18, 21, 19, 20], [11, 12, 21, 17, 16], [1, 2, 3, 20, 17, 21], [3, 4, 5, 15, 17, 19], [0, 1, 19, 17, 18, 12]]
theorem checkedRing254_3600 : ReverseStar.ringCheck adjRow254 orders254_3600 = true := by decide +kernel
noncomputable def orders255_3601 : Rules.Star.Rows := [[8, 9, 10, 17, 20, 19, 16], [3, 4, 15, 19, 18], [4, 5, 6, 16, 19, 14], [6, 7, 8, 13, 19, 15], [10, 11, 12, 21, 20, 13], [1, 2, 3, 14, 19, 20], [13, 20, 18, 14, 15, 16], [1, 18, 19, 13, 17, 21], [0, 1, 20, 17, 12]]
theorem checkedRing255_3601 : ReverseStar.ringCheck adjRow255 orders255_3601 = true := by decide +kernel
noncomputable def orders198_3602 : Rules.Star.Rows := [[10, 11, 12, 22, 15, 17], [1, 2, 19, 21, 20], [1, 20, 16, 18, 17, 13, 22], [5, 6, 7, 18, 15, 20], [8, 9, 10, 13, 15, 18], [7, 8, 17, 15, 16], [2, 3, 4, 21, 14], [1, 14, 21, 5, 16, 15], [4, 5, 20, 14, 19], [0, 1, 15, 13, 12]]
theorem checkedRing198_3602 : ReverseStar.ringCheck adjRow198 orders198_3602 = true := by decide +kernel
end DFlat.Cartwheel.Cover
