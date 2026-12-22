import ReverseStar
import AdjProbeRows8
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders512_6584 : Rules.Star.Rows := [[6, 7, 8, 19, 20, 15], [2, 3, 20, 16, 17], [4, 5, 6, 13, 20], [9, 10, 18, 17, 14, 20, 19], [1, 2, 14, 16, 18, 21], [10, 11, 12, 21, 17, 16], [8, 9, 16, 20, 13], [3, 4, 15, 13, 19, 16, 14], [0, 1, 17, 18, 12]]
theorem checkedRing512_6584 : ReverseStar.ringCheck adjRow512 orders512_6584 = true := by decide +kernel
noncomputable def orders513_6585 : Rules.Star.Rows := [[7, 8, 9, 14, 18, 16, 21], [9, 10, 11, 18, 13], [12, 19, 20, 17, 16, 18], [4, 5, 21, 13, 18, 15, 17], [3, 4, 16, 15, 20], [11, 12, 15, 16, 13, 14], [0, 1, 20, 15, 12], [1, 2, 3, 17, 15, 19], [5, 6, 7, 13, 16]]
theorem checkedRing513_6585 : ReverseStar.ringCheck adjRow513 orders513_6585 = true := by decide +kernel
noncomputable def orders514_6586 : Rules.Star.Rows := [[1, 2, 3, 18, 17], [10, 11, 12, 21, 17, 15], [9, 10, 14, 17, 16], [8, 9, 15, 17, 18, 20, 19], [1, 13, 18, 16, 15, 14, 21], [3, 4, 20, 16, 17, 13], [6, 7, 8, 16, 20], [4, 5, 6, 19, 16, 18], [0, 1, 17, 14, 12]]
theorem checkedRing514_6586 : ReverseStar.ringCheck adjRow514 orders514_6586 = true := by decide +kernel
noncomputable def orders515_6587 : Rules.Star.Rows := [[2, 14, 16, 19, 20, 17, 18], [2, 3, 4, 16, 13], [10, 11, 12, 21, 18, 17], [4, 5, 6, 19, 13, 14], [8, 9, 10, 15, 18, 13, 20], [1, 2, 13, 17, 15, 21], [6, 7, 20, 13, 16], [7, 8, 17, 13, 19], [0, 1, 18, 15, 12]]
theorem checkedRing515_6587 : ReverseStar.ringCheck adjRow515 orders515_6587 = true := by decide +kernel
noncomputable def orders516_6588 : Rules.Star.Rows := [[8, 9, 10, 15, 14], [6, 7, 8, 13, 15, 18, 17], [10, 21, 20, 18, 14, 13], [1, 2, 3, 18, 20, 19], [4, 5, 6, 14, 18], [3, 4, 17, 14, 15, 20, 16], [0, 1, 16, 20, 12], [12, 19, 16, 18, 15, 21], [10, 11, 12, 20, 15]]
theorem checkedRing516_6588 : ReverseStar.ringCheck adjRow516 orders516_6588 = true := by decide +kernel
noncomputable def orders517_6589 : Rules.Star.Rows := [[7, 8, 9, 19, 17, 14, 15], [3, 16, 15, 13, 17, 20], [5, 6, 7, 13, 14, 16], [3, 4, 5, 15, 14], [1, 20, 14, 13, 19, 18, 21], [10, 11, 12, 21, 17, 19], [9, 10, 18, 17, 13], [1, 2, 3, 14, 17], [0, 1, 17, 18, 12]]
theorem checkedRing517_6589 : ReverseStar.ringCheck adjRow517 orders517_6589 = true := by decide +kernel
noncomputable def orders518_6590 : Rules.Star.Rows := [[5, 6, 7, 20, 19], [3, 4, 5, 19, 17, 15], [1, 2, 3, 14, 17], [10, 11, 12, 18, 17, 19, 21], [1, 15, 14, 19, 16, 18], [0, 1, 17, 16, 12], [5, 13, 20, 21, 16, 17, 14], [7, 8, 9, 21, 19, 13], [9, 10, 16, 19, 20]]
theorem checkedRing518_6590 : ReverseStar.ringCheck adjRow518 orders518_6590 = true := by decide +kernel
noncomputable def orders519_6591 : Rules.Star.Rows := [[8, 9, 10, 18, 16, 14], [7, 8, 13, 16, 15], [7, 14, 16, 17, 20, 19], [12, 21, 17, 15, 14, 13, 18], [1, 2, 3, 20, 15, 16, 21], [10, 11, 12, 16, 13], [5, 6, 7, 15, 20], [3, 4, 5, 19, 15, 17], [0, 1, 17, 16, 12]]
theorem checkedRing519_6591 : ReverseStar.ringCheck adjRow519 orders519_6591 = true := by decide +kernel
noncomputable def orders520_6592 : Rules.Star.Rows := [[3, 4, 16, 18, 20], [10, 11, 18, 16, 17], [6, 7, 8, 17, 16, 21], [4, 21, 15, 17, 14, 18, 13], [8, 9, 10, 14, 16, 15], [11, 12, 19, 20, 13, 16, 14], [0, 1, 20, 18, 12], [1, 2, 3, 13, 18, 19], [4, 5, 6, 15, 16]]
theorem checkedRing520_6592 : ReverseStar.ringCheck adjRow520 orders520_6592 = true := by decide +kernel
noncomputable def orders521_6593 : Rules.Star.Rows := [[5, 6, 7, 15, 14, 16], [4, 16, 14, 17, 18], [12, 15, 17, 13, 16], [7, 8, 9, 17, 14, 12], [4, 5, 12, 14, 13], [9, 10, 19, 18, 13, 14, 15], [2, 3, 4, 13, 17, 19, 20], [10, 11, 21, 20, 18, 17], [1, 2, 18, 19, 21], [0, 1, 20, 19, 11]]
theorem checkedRing521_6593 : ReverseStar.ringCheck adjRow521 orders521_6593 = true := by decide +kernel
noncomputable def orders522_6594 : Rules.Star.Rows := [[13, 14, 16, 17, 15], [7, 8, 14, 12, 15], [8, 9, 16, 12, 13], [5, 6, 7, 13, 12, 17], [9, 10, 11, 18, 17, 12, 14], [4, 5, 15, 12, 16, 18, 20], [11, 21, 20, 17, 16], [1, 2, 3, 20, 21], [3, 4, 17, 18, 21, 19], [0, 1, 19, 20, 18, 11]]
theorem checkedRing522_6594 : ReverseStar.ringCheck adjRow522 orders522_6594 = true := by decide +kernel
noncomputable def orders523_6595 : Rules.Star.Rows := [[6, 7, 8, 13, 17, 14], [8, 9, 10, 17, 12], [4, 5, 6, 12, 17, 20, 18], [1, 2, 3, 18, 16], [0, 1, 15, 18, 21, 11], [10, 19, 20, 14, 12, 13], [3, 4, 14, 20, 21, 16, 15], [10, 11, 21, 20, 17], [14, 17, 19, 21, 18], [11, 16, 18, 20, 19]]
theorem checkedRing523_6595 : ReverseStar.ringCheck adjRow523 orders523_6595 = true := by decide +kernel
noncomputable def orders524_6596 : Rules.Star.Rows := [[7, 13, 14, 15, 17, 19], [5, 14, 12, 7, 6], [3, 16, 15, 12, 13, 5, 4], [11, 20, 17, 12, 14, 16, 18], [1, 18, 15, 14, 3, 2], [12, 15, 20, 21, 19], [0, 11, 15, 16, 1], [7, 12, 17, 21, 8], [9, 21, 17, 15, 11, 10], [8, 19, 17, 20, 9]]
theorem checkedRing524_6596 : ReverseStar.ringCheck adjRow524 orders524_6596 = true := by decide +kernel
noncomputable def orders525_6597 : Rules.Star.Rows := [[13, 14, 20, 19, 16], [4, 14, 12, 16, 5], [3, 20, 12, 13, 4], [9, 17, 16, 19, 21, 11, 10], [5, 13, 12, 19, 15, 17, 18], [7, 18, 16, 15, 9, 8], [5, 16, 17, 7, 6], [1, 21, 15, 16, 12, 20], [1, 19, 12, 14, 3, 2], [0, 11, 15, 19, 1]]
theorem checkedRing525_6597 : ReverseStar.ringCheck adjRow525 orders525_6597 = true := by decide +kernel
noncomputable def orders526_6598 : Rules.Star.Rows := [[9, 10, 19, 13, 17, 16], [4, 5, 18, 17, 12, 19, 14], [3, 4, 13, 19, 20], [6, 7, 16, 17, 18], [7, 8, 9, 12, 17, 15], [12, 13, 18, 15, 16], [5, 6, 15, 17, 13], [10, 11, 21, 20, 14, 13, 12], [1, 2, 3, 14, 19, 21], [0, 1, 20, 19, 11]]
theorem checkedRing526_6598 : ReverseStar.ringCheck adjRow526 orders526_6598 = true := by decide +kernel
noncomputable def orders527_6599 : Rules.Star.Rows := [[5, 6, 7, 13, 16, 17], [7, 8, 14, 16, 12], [8, 9, 15, 16, 13], [9, 10, 19, 17, 16, 14], [12, 13, 14, 15, 17], [4, 5, 12, 16, 15, 19, 18], [3, 4, 17, 19, 20], [10, 11, 21, 20, 18, 17, 15], [1, 2, 3, 18, 19, 21], [0, 1, 20, 19, 11]]
theorem checkedRing527_6599 : ReverseStar.ringCheck adjRow527 orders527_6599 = true := by decide +kernel
noncomputable def orders528_6600 : Rules.Star.Rows := [[14, 15, 20, 21, 19], [2, 21, 20, 16, 18, 17, 3], [0, 11, 15, 12, 19, 1], [9, 20, 12, 14, 11, 10], [7, 18, 13, 20, 8], [3, 13, 18, 5, 4], [5, 17, 13, 16, 7, 6], [1, 14, 12, 21, 2], [8, 16, 13, 21, 12, 15, 9], [2, 19, 12, 20, 13]]
theorem checkedRing528_6600 : ReverseStar.ringCheck adjRow528 orders528_6600 = true := by decide +kernel
noncomputable def orders529_6601 : Rules.Star.Rows := [[4, 5, 6, 16, 17], [8, 9, 19, 17, 16, 15], [6, 7, 8, 14, 16], [6, 15, 14, 17, 13], [3, 4, 13, 16, 14, 19, 18], [3, 17, 19, 20, 21], [9, 10, 11, 20, 18, 17, 14], [11, 12, 22, 21, 18, 19], [1, 2, 3, 18, 20, 22], [0, 1, 21, 20, 12]]
theorem checkedRing529_6601 : ReverseStar.ringCheck adjRow529 orders529_6601 = true := by decide +kernel
noncomputable def orders530_6602 : Rules.Star.Rows := [[7, 8, 9, 16, 14, 17], [11, 15, 19, 17, 13, 16], [11, 12, 22, 20, 21, 19, 14], [9, 10, 11, 14, 13], [7, 13, 14, 19, 18], [5, 6, 7, 17, 19], [4, 5, 18, 17, 14, 15, 21], [1, 2, 3, 21, 15, 22], [3, 4, 19, 15, 20], [0, 1, 20, 15, 12]]
theorem checkedRing530_6602 : ReverseStar.ringCheck adjRow530 orders530_6602 = true := by decide +kernel
noncomputable def orders531_6603 : Rules.Star.Rows := [[1, 2, 15, 17, 16, 18, 19], [6, 7, 8, 17, 15, 20], [2, 3, 21, 20, 14, 17, 13], [10, 18, 13, 17, 22], [8, 22, 16, 13, 15, 14], [10, 11, 12, 19, 13, 16], [0, 1, 13, 18, 12], [5, 6, 14, 15, 21], [3, 4, 5, 20, 15], [8, 9, 10, 16, 17]]
theorem checkedRing531_6603 : ReverseStar.ringCheck adjRow531 orders531_6603 = true := by decide +kernel
noncomputable def orders532_6604 : Rules.Star.Rows := [[3, 14, 16, 15, 19], [3, 4, 5, 17, 16, 13], [9, 10, 20, 21, 19, 13, 16], [8, 9, 15, 13, 14, 17, 18], [5, 6, 18, 16, 14], [6, 7, 8, 16, 17], [1, 2, 3, 13, 15, 21], [10, 11, 12, 22, 21, 15], [1, 19, 15, 20, 22], [0, 1, 21, 20, 12]]
theorem checkedRing532_6604 : ReverseStar.ringCheck adjRow532 orders532_6604 = true := by decide +kernel
noncomputable def orders533_6605 : Rules.Star.Rows := [[6, 7, 14, 17, 15, 18], [7, 8, 9, 17, 13], [4, 18, 13, 17, 16, 19, 21], [9, 10, 11, 19, 15, 17], [9, 16, 15, 13, 14], [4, 5, 6, 13, 15], [11, 12, 22, 20, 21, 15, 16], [1, 2, 3, 21, 19, 22], [3, 4, 15, 19, 20], [0, 1, 20, 19, 12]]
theorem checkedRing533_6605 : ReverseStar.ringCheck adjRow533 orders533_6605 = true := by decide +kernel
noncomputable def orders534_6606 : Rules.Star.Rows := [[9, 10, 20, 21, 19, 17, 14], [8, 9, 13, 17, 15], [6, 7, 8, 14, 17, 16], [5, 6, 15, 17, 18], [3, 18, 16, 15, 14, 13, 19], [3, 4, 5, 16, 17], [1, 2, 3, 17, 13, 21], [10, 11, 12, 22, 21, 13], [1, 19, 13, 20, 22], [0, 1, 21, 20, 12]]
theorem checkedRing534_6606 : ReverseStar.ringCheck adjRow534 orders534_6606 = true := by decide +kernel
noncomputable def orders535_6607 : Rules.Star.Rows := [[5, 14, 16, 15, 20, 17, 18], [5, 6, 7, 16, 13], [8, 9, 10, 20, 13, 16], [7, 8, 15, 13, 14], [1, 2, 3, 18, 13, 20, 19], [3, 4, 5, 13, 17], [1, 17, 20, 21, 22], [10, 21, 19, 17, 13, 15], [10, 11, 12, 22, 19, 20], [0, 1, 19, 21, 12]]
theorem checkedRing535_6607 : ReverseStar.ringCheck adjRow535 orders535_6607 = true := by decide +kernel
noncomputable def orders536_6608 : Rules.Star.Rows := [[9, 10, 16, 17, 19, 15], [7, 8, 9, 15, 20], [9, 13, 19, 18, 22, 20, 14], [10, 11, 12, 21, 17, 13], [1, 19, 13, 16, 21], [3, 4, 22, 15, 19], [1, 2, 3, 18, 15, 13, 17], [6, 7, 14, 15, 22], [0, 1, 17, 16, 12], [4, 5, 6, 20, 15, 18]]
theorem checkedRing536_6608 : ReverseStar.ringCheck adjRow536 orders536_6608 = true := by decide +kernel
noncomputable def orders537_6609 : Rules.Star.Rows := [[6, 7, 8, 17, 14], [5, 6, 13, 17, 16], [1, 2, 3, 16, 17, 18], [3, 4, 5, 14, 17, 15], [8, 19, 18, 15, 16, 14, 13], [0, 1, 15, 17, 19, 21, 12], [8, 9, 20, 21, 18, 17], [9, 10, 22, 21, 19], [12, 18, 19, 20, 22], [10, 11, 12, 21, 20]]
theorem checkedRing537_6609 : ReverseStar.ringCheck adjRow537 orders537_6609 = true := by decide +kernel
noncomputable def orders538_6610 : Rules.Star.Rows := [[7, 8, 9, 18, 16], [9, 10, 11, 20, 15, 17, 18], [4, 5, 17, 14, 20, 19], [6, 7, 13, 18, 17], [5, 6, 16, 18, 14, 15], [9, 14, 17, 16, 13], [2, 3, 4, 15, 20, 21], [11, 12, 22, 21, 19, 15, 14], [1, 2, 19, 20, 22], [0, 1, 21, 20, 12]]
theorem checkedRing538_6610 : ReverseStar.ringCheck adjRow538 orders538_6610 = true := by decide +kernel
noncomputable def orders539_6611 : Rules.Star.Rows := [[6, 7, 8, 16, 14], [4, 5, 6, 13, 16, 15], [3, 4, 14, 16, 17, 19], [8, 18, 20, 17, 15, 14, 13], [11, 12, 21, 19, 15, 16, 20], [8, 9, 22, 20, 16], [1, 2, 3, 15, 17, 21], [11, 17, 16, 18, 22], [0, 1, 19, 17, 12], [9, 10, 11, 20, 18]]
theorem checkedRing539_6611 : ReverseStar.ringCheck adjRow539 orders539_6611 = true := by decide +kernel
noncomputable def orders540_6612 : Rules.Star.Rows := [[7, 8, 16, 22, 15, 14, 17], [3, 4, 18, 17, 13, 15, 21], [12, 20, 21, 14, 13, 22], [8, 9, 10, 22, 13], [7, 13, 14, 18, 19], [4, 5, 19, 17, 14], [5, 6, 7, 17, 18], [0, 1, 21, 15, 12], [1, 2, 3, 14, 15, 20], [10, 11, 12, 15, 13, 16]]
theorem checkedRing540_6612 : ReverseStar.ringCheck adjRow540 orders540_6612 = true := by decide +kernel
noncomputable def orders541_6613 : Rules.Star.Rows := [[1, 2, 21, 16, 15, 14, 20], [10, 11, 19, 20, 13, 15], [9, 10, 14, 13, 16, 17], [4, 5, 18, 17, 15, 13, 21], [7, 8, 9, 15, 16, 18], [5, 6, 7, 17, 16], [11, 12, 22, 20, 14], [1, 13, 14, 19, 22], [2, 3, 4, 16, 13], [0, 1, 20, 19, 12]]
theorem checkedRing541_6613 : ReverseStar.ringCheck adjRow541 orders541_6613 = true := by decide +kernel
noncomputable def orders542_6614 : Rules.Star.Rows := [[1, 2, 3, 14, 16, 22], [3, 15, 19, 17, 16, 13], [3, 4, 5, 19, 14], [11, 12, 22, 13, 14, 17, 18], [6, 7, 21, 18, 16, 14, 19], [10, 11, 16, 17, 21, 20], [5, 6, 17, 14, 15], [8, 9, 10, 18, 21], [7, 8, 20, 18, 17], [0, 1, 13, 16, 12]]
theorem checkedRing542_6614 : ReverseStar.ringCheck adjRow542 orders542_6614 = true := by decide +kernel
noncomputable def orders543_6615 : Rules.Star.Rows := [[1, 2, 3, 19, 17, 14], [0, 1, 13, 17, 12], [8, 9, 10, 16, 17, 18], [10, 11, 12, 17, 15], [12, 14, 13, 19, 18, 15, 16], [7, 8, 15, 17, 19, 21, 20], [3, 21, 18, 17, 13], [6, 7, 18, 21, 22], [3, 4, 22, 20, 18, 19], [4, 5, 6, 20, 21]]
theorem checkedRing543_6615 : ReverseStar.ringCheck adjRow543 orders543_6615 = true := by decide +kernel
noncomputable def orders544_6616 : Rules.Star.Rows := [[1, 2, 3, 15, 18, 22], [5, 6, 7, 21, 19], [3, 19, 20, 16, 17, 18, 13], [8, 9, 17, 15, 20], [9, 10, 11, 18, 15, 16], [11, 12, 22, 13, 15, 17], [3, 4, 5, 14, 21, 20, 15], [8, 16, 15, 19, 21], [7, 8, 20, 19, 14], [0, 1, 13, 18, 12]]
theorem checkedRing544_6616 : ReverseStar.ringCheck adjRow544 orders544_6616 = true := by decide +kernel
noncomputable def orders545_6617 : Rules.Star.Rows := [[9, 18, 17, 22, 15, 14, 21], [11, 21, 13, 15, 12], [0, 12, 14, 13, 22, 1], [6, 20, 18, 8, 7], [2, 22, 13, 18, 19, 3], [8, 16, 20, 19, 17, 13, 9], [3, 17, 18, 20, 4], [4, 19, 18, 16, 6, 5], [9, 13, 14, 11, 10], [1, 15, 13, 17, 2]]
theorem checkedRing545_6617 : ReverseStar.ringCheck adjRow545 orders545_6617 = true := by decide +kernel
noncomputable def orders546_6618 : Rules.Star.Rows := [[8, 9, 16, 14, 21, 20, 19], [2, 3, 21, 13, 16, 22], [9, 10, 11, 17, 16], [9, 15, 17, 18, 22, 14, 13], [11, 12, 18, 16, 15], [0, 1, 22, 16, 17, 12], [6, 7, 8, 13, 20], [5, 6, 19, 13, 21], [3, 4, 5, 20, 13, 14], [1, 2, 14, 16, 18]]
theorem checkedRing546_6618 : ReverseStar.ringCheck adjRow546 orders546_6618 = true := by decide +kernel
noncomputable def orders547_6619 : Rules.Star.Rows := [[2, 3, 4, 19, 15, 20, 22], [5, 6, 7, 21, 15, 19], [9, 20, 13, 19, 14, 21], [11, 12, 18, 20, 17], [9, 10, 11, 16, 20], [0, 1, 22, 20, 16, 12], [4, 5, 14, 15, 13], [9, 17, 16, 18, 22, 13, 15], [7, 8, 9, 15, 14], [1, 2, 13, 20, 18]]
theorem checkedRing547_6619 : ReverseStar.ringCheck adjRow547 orders547_6619 = true := by decide +kernel
noncomputable def orders548_6620 : Rules.Star.Rows := [[6, 7, 8, 14, 15], [8, 9, 16, 15, 13], [6, 13, 14, 16, 18, 17, 19], [9, 10, 11, 18, 15, 14], [12, 22, 20, 21, 19, 15, 18], [11, 12, 17, 15, 16], [4, 5, 6, 15, 17, 21], [1, 2, 3, 21, 17, 22], [3, 4, 19, 17, 20], [0, 1, 20, 17, 12]]
theorem checkedRing548_6620 : ReverseStar.ringCheck adjRow548 orders548_6620 = true := by decide +kernel
noncomputable def orders549_6621 : Rules.Star.Rows := [[6, 7, 8, 14, 18, 19], [8, 9, 17, 18, 13], [1, 2, 3, 16, 21, 20], [3, 18, 17, 21, 15], [9, 10, 22, 21, 16, 18, 14], [3, 4, 19, 13, 14, 17, 16], [4, 5, 6, 13, 18], [0, 1, 15, 21, 12], [12, 20, 15, 16, 17, 22], [10, 11, 12, 21, 17]]
theorem checkedRing549_6621 : ReverseStar.ringCheck adjRow549 orders549_6621 = true := by decide +kernel
noncomputable def orders550_6622 : Rules.Star.Rows := [[6, 7, 8, 15, 18, 22], [9, 17, 19, 18, 15], [8, 9, 14, 18, 13], [1, 2, 3, 19, 21], [9, 10, 11, 20, 19, 14], [3, 4, 22, 13, 15, 14, 19], [3, 18, 14, 17, 20, 21, 16], [11, 12, 21, 19, 17], [0, 1, 16, 19, 20, 12], [4, 5, 6, 13, 18]]
theorem checkedRing550_6622 : ReverseStar.ringCheck adjRow550 orders550_6622 = true := by decide +kernel
noncomputable def orders551_6623 : Rules.Star.Rows := [[11, 12, 15, 19, 18, 17, 14], [9, 10, 11, 13, 17], [12, 22, 20, 21, 16, 19, 13], [4, 5, 19, 15, 21], [7, 8, 9, 14, 13, 18], [6, 7, 17, 13, 19], [5, 6, 18, 13, 15, 16], [1, 2, 3, 21, 15, 22], [3, 4, 16, 15, 20], [0, 1, 20, 15, 12]]
theorem checkedRing551_6623 : ReverseStar.ringCheck adjRow551 orders551_6623 = true := by decide +kernel
noncomputable def orders552_6624 : Rules.Star.Rows := [[9, 10, 11, 15, 22, 20], [11, 12, 13, 23, 22, 14], [7, 8, 9, 20, 21, 17, 19], [4, 5, 19, 16, 21], [2, 3, 4, 21, 20], [5, 6, 7, 16, 17], [2, 18, 21, 16, 9, 14, 22], [4, 17, 16, 20, 18], [1, 2, 20, 14, 15, 23], [0, 1, 22, 15, 13]]
theorem checkedRing552_6624 : ReverseStar.ringCheck adjRow552 orders552_6624 = true := by decide +kernel
noncomputable def orders553_6625 : Rules.Star.Rows := [[7, 8, 9, 18, 17, 22], [3, 4, 18, 16, 20, 23, 21], [11, 20, 15, 18, 19], [4, 5, 22, 14, 18], [4, 17, 14, 9, 19, 16, 15], [9, 10, 11, 16, 18], [11, 12, 13, 23, 15, 16], [1, 2, 3, 15, 23], [5, 6, 7, 14, 17], [0, 1, 21, 15, 20, 13]]
theorem checkedRing553_6625 : ReverseStar.ringCheck adjRow553 orders553_6625 = true := by decide +kernel
noncomputable def orders554_6626 : Rules.Star.Rows := [[7, 8, 16, 15, 18], [10, 11, 18, 14, 16], [8, 9, 10, 15, 14], [5, 6, 7, 18, 19, 22], [7, 14, 15, 11, 20, 19, 17], [13, 23, 21, 22, 17, 18, 20], [11, 12, 13, 19, 18], [1, 2, 3, 22, 19, 23], [3, 4, 5, 17, 19, 21], [0, 1, 21, 19, 13]]
theorem checkedRing554_6626 : ReverseStar.ringCheck adjRow554 orders554_6626 = true := by decide +kernel
noncomputable def orders555_6627 : Rules.Star.Rows := [[6, 7, 8, 19, 18], [5, 18, 19, 9, 17, 16, 20], [13, 21, 22, 20, 15, 17, 23], [9, 10, 11, 23, 16, 15], [5, 6, 14, 19, 15], [8, 9, 15, 18, 14], [3, 4, 5, 15, 16, 22], [0, 1, 22, 16, 13], [1, 2, 3, 20, 16, 21], [11, 12, 13, 16, 17]]
theorem checkedRing555_6627 : ReverseStar.ringCheck adjRow555 orders555_6627 = true := by decide +kernel
noncomputable def orders556_6628 : Rules.Star.Rows := [[11, 12, 13, 23, 21, 17], [9, 10, 11, 17, 19, 22], [5, 6, 7, 19, 20], [2, 18, 19, 15, 11, 14, 21], [2, 3, 20, 19, 17], [7, 22, 15, 17, 18, 20, 16], [3, 4, 5, 16, 19, 18], [1, 2, 17, 14, 23], [7, 8, 9, 15, 19], [0, 1, 21, 14, 13]]
theorem checkedRing556_6628 : ReverseStar.ringCheck adjRow556 orders556_6628 = true := by decide +kernel
noncomputable def orders557_6629 : Rules.Star.Rows := [[9, 10, 18, 16, 17, 15], [7, 8, 9, 14, 17], [12, 13, 17, 14, 18], [7, 15, 14, 16, 13, 23, 19], [10, 11, 12, 16, 14], [6, 7, 17, 23, 21, 22, 20], [4, 5, 6, 19, 22], [1, 2, 3, 22, 19, 23], [3, 4, 20, 19, 21], [0, 1, 21, 19, 17, 13]]
theorem checkedRing557_6629 : ReverseStar.ringCheck adjRow557 orders557_6629 = true := by decide +kernel
noncomputable def orders558_6630 : Rules.Star.Rows := [[8, 9, 10, 16, 19, 23], [12, 13, 17, 19, 16], [10, 11, 12, 15, 19, 14], [5, 19, 15, 13, 22, 20, 18], [4, 5, 17, 20, 21], [5, 6, 23, 14, 16, 15, 17], [1, 2, 21, 18, 17, 22], [2, 3, 4, 18, 20], [0, 1, 20, 17, 13], [6, 7, 8, 14, 19]]
theorem checkedRing558_6630 : ReverseStar.ringCheck adjRow558 orders558_6630 = true := by decide +kernel
noncomputable def orders559_6631 : Rules.Star.Rows := [[1, 2, 21, 22, 23], [8, 9, 10, 17, 16], [6, 7, 8, 15, 17, 19], [10, 11, 18, 19, 16, 15], [3, 20, 19, 17, 11, 22, 21], [5, 6, 16, 17, 18, 20], [3, 4, 5, 19, 18], [2, 3, 18, 22, 14], [11, 12, 13, 23, 14, 21, 18], [0, 1, 14, 22, 13]]
theorem checkedRing559_6631 : ReverseStar.ringCheck adjRow559 orders559_6631 = true := by decide +kernel
noncomputable def orders560_6632 : Rules.Star.Rows := [[2, 3, 21, 22, 15], [1, 2, 14, 22, 23], [9, 10, 11, 21, 18, 17], [7, 8, 9, 16, 18, 19], [5, 19, 17, 16, 21, 20], [5, 6, 7, 17, 18], [3, 4, 5, 18, 21], [3, 20, 18, 16, 11, 22, 14], [11, 12, 13, 23, 15, 14, 21], [0, 1, 15, 22, 13]]
theorem checkedRing560_6632 : ReverseStar.ringCheck adjRow560 orders560_6632 = true := by decide +kernel
noncomputable def orders561_6633 : Rules.Star.Rows := [[7, 8, 22, 21, 20], [8, 9, 18, 19, 23, 22], [1, 2, 3, 21, 22], [4, 5, 6, 20, 21], [9, 10, 11, 19, 15], [11, 12, 13, 23, 15, 18], [6, 7, 14, 21, 17], [3, 4, 17, 20, 14, 22, 16], [1, 16, 21, 14, 8, 15, 23], [0, 1, 22, 15, 19, 13]]
theorem checkedRing561_6633 : ReverseStar.ringCheck adjRow561 orders561_6633 = true := by decide +kernel
noncomputable def orders562_6634 : Rules.Star.Rows := [[1, 2, 22, 21, 23], [9, 10, 11, 16, 19, 17], [3, 20, 19, 15, 11, 21, 22], [7, 8, 9, 15, 19], [5, 6, 7, 19, 20], [7, 17, 15, 16, 20, 18], [3, 4, 5, 18, 19, 16], [11, 12, 13, 23, 14, 22, 16], [2, 3, 16, 21, 14], [0, 1, 14, 21, 13]]
theorem checkedRing562_6634 : ReverseStar.ringCheck adjRow562 orders562_6634 = true := by decide +kernel
noncomputable def orders563_6635 : Rules.Star.Rows := [[3, 4, 18, 22, 23, 21], [6, 7, 16, 20, 17, 18, 19], [7, 8, 9, 20, 15], [10, 11, 18, 15, 20], [4, 19, 15, 17, 11, 22, 14], [4, 5, 6, 15, 18], [9, 10, 17, 15, 16], [1, 2, 3, 14, 23], [11, 12, 13, 23, 14, 18], [0, 1, 21, 14, 22, 13]]
theorem checkedRing563_6635 : ReverseStar.ringCheck adjRow563 orders563_6635 = true := by decide +kernel
noncomputable def orders564_6636 : Rules.Star.Rows := [[9, 10, 16, 21, 22, 23, 17], [2, 3, 4, 19, 17], [10, 11, 12, 21, 14], [2, 15, 19, 18, 9, 14, 23], [7, 8, 9, 17, 19, 20], [4, 5, 20, 18, 17, 15], [5, 6, 7, 18, 19], [12, 13, 22, 14, 16], [0, 1, 23, 14, 21, 13], [1, 2, 17, 14, 22]]
theorem checkedRing564_6636 : ReverseStar.ringCheck adjRow564 orders564_6636 = true := by decide +kernel
noncomputable def orders565_6637 : Rules.Star.Rows := [[0, 1, 15, 22, 13], [1, 2, 18, 16, 22, 14], [10, 11, 22, 15, 18], [9, 10, 18, 19, 23], [2, 20, 19, 17, 10, 16, 15], [6, 7, 23, 17, 18, 20, 21], [2, 3, 4, 21, 19, 18], [4, 5, 6, 19, 20], [11, 12, 13, 14, 15, 16], [7, 8, 9, 17, 19]]
theorem checkedRing565_6637 : ReverseStar.ringCheck adjRow565 orders565_6637 = true := by decide +kernel
noncomputable def orders566_6638 : Rules.Star.Rows := [[5, 6, 7, 17, 16], [18, 20, 21, 23, 22], [10, 18, 16, 17, 19], [3, 4, 5, 13, 17, 15, 18], [7, 8, 19, 15, 16, 13], [3, 16, 15, 10, 20, 14, 22], [8, 9, 10, 15, 17], [10, 11, 21, 14, 18], [11, 12, 23, 14, 20], [1, 2, 3, 18, 14, 23], [0, 1, 22, 14, 21, 12]]
theorem checkedRing566_6638 : ReverseStar.ringCheck adjRow566 orders566_6638 = true := by decide +kernel
noncomputable def orders567_6639 : Rules.Star.Rows := [[9, 10, 18, 16, 17, 14], [7, 8, 9, 13, 17], [5, 17, 16, 12, 21, 19, 20], [12, 15, 17, 13, 18], [5, 6, 7, 14, 13, 16, 15], [10, 11, 12, 16, 13], [15, 21, 23, 22, 20], [3, 4, 5, 15, 19, 22], [0, 1, 23, 19, 15, 12], [2, 3, 20, 19, 23], [1, 2, 22, 19, 21]]
theorem checkedRing567_6639 : ReverseStar.ringCheck adjRow567 orders567_6639 = true := by decide +kernel
noncomputable def orders568_6640 : Rules.Star.Rows := [[14, 18, 20, 22, 23], [10, 18, 13, 23, 12, 11], [10, 19, 17, 16, 18], [3, 18, 15, 17, 21, 5, 4], [7, 21, 16, 15, 19, 8], [3, 20, 13, 14, 10, 15, 16], [8, 17, 15, 10, 9], [2, 22, 13, 18, 3], [5, 16, 17, 7, 6], [1, 23, 13, 20, 2], [0, 12, 14, 13, 22, 1]]
theorem checkedRing568_6640 : ReverseStar.ringCheck adjRow568 orders568_6640 = true := by decide +kernel
noncomputable def orders569_6641 : Rules.Star.Rows := [[1, 2, 22, 17, 23], [7, 8, 9, 19, 18], [5, 18, 19, 16, 20], [15, 19, 22, 21, 20], [10, 11, 12, 23, 13, 22], [5, 6, 7, 14, 19, 15], [9, 10, 22, 16, 15, 18, 14], [4, 5, 15, 16, 21], [2, 3, 4, 20, 16, 22], [2, 21, 16, 19, 10, 17, 13], [0, 1, 13, 17, 12]]
theorem checkedRing569_6641 : ReverseStar.ringCheck adjRow569 orders569_6641 = true := by decide +kernel
noncomputable def orders570_6642 : Rules.Star.Rows := [[14, 21, 18, 19, 22], [7, 20, 21, 13, 22], [10, 18, 16, 17, 12, 11], [1, 17, 15, 18, 2], [0, 12, 15, 16, 1], [2, 16, 15, 10, 19, 13, 21], [8, 22, 13, 18, 10, 9], [5, 23, 21, 14, 7, 6], [2, 18, 13, 14, 20, 23, 3], [7, 14, 13, 19, 8], [3, 21, 20, 5, 4]]
theorem checkedRing570_6642 : ReverseStar.ringCheck adjRow570 orders570_6642 = true := by decide +kernel
noncomputable def orders571_6643 : Rules.Star.Rows := [[14, 17, 22, 23, 21], [3, 17, 13, 21, 10, 18, 20], [4, 20, 16, 6, 5], [6, 15, 20, 19, 7], [1, 22, 13, 14, 3, 2], [9, 19, 20, 14, 10], [7, 16, 20, 18, 9, 8], [3, 14, 18, 19, 16, 15, 4], [10, 14, 13, 23, 11], [0, 12, 23, 13, 17, 1], [11, 21, 13, 22, 12]]
theorem checkedRing571_6643 : ReverseStar.ringCheck adjRow571 orders571_6643 = true := by decide +kernel
noncomputable def orders572_6644 : Rules.Star.Rows := [[3, 4, 5, 20, 19, 21], [11, 12, 20, 16, 15], [9, 10, 11, 14, 16, 17], [5, 6, 18, 17, 15, 14, 20], [8, 9, 15, 16, 18], [6, 7, 8, 17, 16], [13, 20, 22, 23, 21], [5, 16, 14, 12, 22, 19, 13], [2, 3, 13, 19, 23], [0, 1, 23, 19, 20, 12], [1, 2, 21, 19, 22]]
theorem checkedRing572_6644 : ReverseStar.ringCheck adjRow572 orders572_6644 = true := by decide +kernel
noncomputable def orders573_6645 : Rules.Star.Rows := [[6, 7, 19, 14, 20], [3, 4, 20, 13, 19, 17, 18], [10, 11, 12, 23, 21, 18], [1, 2, 22, 21, 23], [9, 10, 18, 14, 19], [3, 14, 17, 10, 15, 21, 22], [7, 8, 9, 17, 14, 13], [4, 5, 6, 13, 14], [15, 23, 16, 22, 18], [2, 3, 18, 21, 16], [0, 1, 16, 21, 15, 12]]
theorem checkedRing573_6645 : ReverseStar.ringCheck adjRow573 orders573_6645 = true := by decide +kernel
noncomputable def orders574_6646 : Rules.Star.Rows := [[14, 15, 19, 18, 20], [9, 10, 15, 13, 20], [10, 11, 19, 13, 14], [3, 4, 19, 22, 21], [6, 7, 8, 20, 18], [4, 5, 6, 17, 20, 13, 19], [4, 18, 13, 15, 11, 22, 16], [8, 9, 14, 13, 18, 17], [1, 2, 3, 16, 22, 23], [11, 12, 23, 21, 16, 19], [0, 1, 21, 22, 12]]
theorem checkedRing574_6646 : ReverseStar.ringCheck adjRow574 orders574_6646 = true := by decide +kernel
noncomputable def orders575_6647 : Rules.Star.Rows := [[3, 4, 15, 18, 17, 16, 19], [19, 20, 21, 23, 22], [4, 5, 6, 18, 13], [9, 10, 19, 13, 17], [8, 9, 16, 13, 18], [6, 7, 8, 17, 13, 15], [3, 13, 16, 10, 20, 14, 22], [10, 11, 21, 14, 19], [11, 12, 23, 14, 20], [1, 2, 3, 19, 14, 23], [0, 1, 22, 14, 21, 12]]
theorem checkedRing575_6647 : ReverseStar.ringCheck adjRow575 orders575_6647 = true := by decide +kernel
end DFlat.Cartwheel.Cover
