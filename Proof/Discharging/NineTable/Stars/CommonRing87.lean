import ReverseStar
import AdjProbeRows87
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders5570_6410 : Rules.Star.Rows := [[2, 3, 21, 17, 14, 13, 18], [0, 18, 12, 14, 15, 16, 10, 11], [7, 15, 13, 12, 17, 19], [7, 8, 16, 13, 14], [8, 9, 10, 13, 15], [12, 21, 20, 19, 14], [0, 1, 2, 12, 13], [6, 7, 14, 17, 20], [5, 6, 19, 17, 21], [3, 4, 5, 20, 17, 12]]
theorem checkedRing5570_6410 : ReverseStar.ringCheck adjRow5570 orders5570_6410 = true := by decide +kernel
noncomputable def orders5571_6411 : Rules.Star.Rows := [[4, 5, 6, 16, 20, 13, 14, 15], [9, 10, 21, 17, 14, 12, 20], [2, 15, 12, 13, 17, 18], [2, 3, 4, 12, 14], [6, 7, 8, 20, 12], [13, 21, 19, 18, 14], [1, 2, 14, 17, 19], [0, 1, 18, 17, 21], [8, 9, 13, 12, 16], [0, 19, 17, 13, 10, 11]]
theorem checkedRing5571_6411 : ReverseStar.ringCheck adjRow5571 orders5571_6411 = true := by decide +kernel
noncomputable def orders5585_6412 : Rules.Star.Rows := [[2, 15, 14, 19, 21, 22, 20], [8, 19, 13, 15, 16, 9], [0, 18, 17, 16, 14, 13, 2, 1], [9, 14, 15, 17, 10], [10, 16, 15, 18, 11], [0, 12, 11, 17, 15], [7, 21, 13, 14, 8], [2, 13, 22, 4, 3], [5, 22, 13, 19, 7, 6], [4, 20, 13, 21, 5]]
theorem checkedRing5585_6412 : ReverseStar.ringCheck adjRow5585 orders5585_6412 = true := by decide +kernel
noncomputable def orders5595_6413 : Rules.Star.Rows := [[11, 18, 20, 21, 16, 14, 15, 22], [4, 17, 19, 15, 13, 16, 5], [0, 22, 13, 14, 19], [5, 14, 13, 21, 6], [2, 19, 14, 4, 3], [9, 20, 13, 11, 10], [0, 15, 14, 17, 2, 1], [7, 21, 13, 18, 9, 8], [6, 16, 13, 20, 7], [0, 12, 11, 13, 15]]
theorem checkedRing5595_6413 : ReverseStar.ringCheck adjRow5595 orders5595_6413 = true := by decide +kernel
noncomputable def orders5604_6414 : Rules.Star.Rows := [[4, 5, 16, 15, 14, 17, 21, 18], [11, 12, 17, 13, 15, 22, 19], [7, 22, 14, 13, 16], [5, 6, 7, 15, 13], [0, 21, 13, 14, 12], [2, 3, 4, 13, 21], [10, 11, 14, 22, 20], [8, 9, 10, 19, 22], [0, 1, 2, 18, 13, 17], [7, 8, 20, 19, 14, 15]]
theorem checkedRing5604_6414 : ReverseStar.ringCheck adjRow5604 orders5604_6414 = true := by decide +kernel
noncomputable def orders5612_6415 : Rules.Star.Rows := [[5, 6, 7, 21, 19, 14, 15], [11, 22, 17, 18, 16, 15, 13, 19], [3, 4, 5, 13, 14, 16], [2, 3, 15, 14, 18], [0, 1, 18, 14, 22], [1, 2, 16, 14, 17], [10, 11, 14, 13, 21, 20], [8, 9, 10, 19, 21], [7, 8, 20, 19, 13], [0, 17, 14, 11, 12]]
theorem checkedRing5612_6415 : ReverseStar.ringCheck adjRow5612 orders5612_6415 = true := by decide +kernel
noncomputable def orders5568_6416 : Rules.Star.Rows := [[3, 4, 5, 17, 18, 14, 15, 16], [11, 15, 13, 18, 20], [11, 12, 19, 16, 13, 14], [1, 2, 3, 13, 15, 19], [5, 6, 7, 18, 13], [7, 8, 21, 20, 14, 13, 17], [0, 1, 16, 15, 12], [10, 11, 14, 18, 21], [8, 9, 10, 20, 18]]
theorem checkedRing5568_6416 : ReverseStar.ringCheck adjRow5568 orders5568_6416 = true := by decide +kernel
noncomputable def orders5569_6417 : Rules.Star.Rows := [[3, 4, 5, 18, 14, 15, 16, 17], [10, 15, 13, 18, 20], [10, 11, 16, 13, 14], [11, 12, 19, 17, 13, 15], [1, 2, 3, 13, 16, 19], [5, 6, 7, 21, 20, 14, 13], [0, 1, 17, 16, 12], [9, 10, 14, 18, 21], [7, 8, 9, 20, 18]]
theorem checkedRing5569_6417 : ReverseStar.ringCheck adjRow5569 orders5569_6417 = true := by decide +kernel
noncomputable def orders5572_6418 : Rules.Star.Rows := [[3, 4, 13, 14, 15, 16, 17, 18], [4, 5, 19, 14, 12], [12, 13, 19, 20, 15], [8, 9, 16, 12, 14, 20], [9, 21, 17, 12, 15], [0, 1, 18, 12, 16, 21, 11], [1, 2, 3, 12, 17], [5, 6, 20, 14, 13], [6, 7, 8, 15, 14, 19], [9, 10, 11, 17, 16]]
theorem checkedRing5572_6418 : ReverseStar.ringCheck adjRow5572 orders5572_6418 = true := by decide +kernel
noncomputable def orders5573_6419 : Rules.Star.Rows := [[6, 7, 18, 17, 16, 15, 14, 13], [5, 6, 12, 14, 19], [2, 3, 19, 13, 12, 15], [1, 2, 14, 12, 16], [0, 1, 15, 12, 17, 20, 11], [12, 18, 21, 20, 16], [7, 8, 9, 21, 17, 12], [3, 4, 5, 13, 14], [10, 11, 16, 17, 21], [9, 10, 20, 17, 18]]
theorem checkedRing5573_6419 : ReverseStar.ringCheck adjRow5573 orders5573_6419 = true := by decide +kernel
noncomputable def orders5575_6420 : Rules.Star.Rows := [[0, 1, 2, 20, 14, 13, 16], [6, 7, 18, 17, 16, 12, 14, 15], [12, 20, 21, 15, 13], [5, 6, 13, 14, 21], [0, 12, 13, 17, 19, 11], [9, 19, 16, 13, 18], [7, 8, 9, 17, 13], [9, 10, 11, 16, 17], [2, 3, 4, 21, 14, 12], [4, 5, 15, 14, 20]]
theorem checkedRing5575_6420 : ReverseStar.ringCheck adjRow5575 orders5575_6420 = true := by decide +kernel
noncomputable def orders5576_6421 : Rules.Star.Rows := [[11, 16, 15, 14, 17, 18, 19], [2, 3, 20, 14, 15, 21], [5, 6, 7, 17, 12, 15, 13, 20], [12, 16, 21, 13, 14], [0, 21, 15, 12, 11], [7, 8, 18, 12, 14], [8, 9, 19, 12, 17], [9, 10, 11, 12, 18], [3, 4, 5, 14, 13], [0, 1, 2, 13, 15, 16]]
theorem checkedRing5576_6421 : ReverseStar.ringCheck adjRow5576 orders5576_6421 = true := by decide +kernel
noncomputable def orders5578_6422 : Rules.Star.Rows := [[1, 2, 13, 14, 15, 16, 17, 18], [2, 3, 4, 14, 12], [4, 5, 6, 15, 12, 13], [6, 7, 16, 12, 14], [7, 8, 21, 19, 17, 12, 15], [12, 16, 19, 20, 18], [0, 1, 12, 17, 20, 11], [10, 20, 17, 16, 21], [10, 11, 18, 17, 19], [8, 9, 10, 19, 16]]
theorem checkedRing5578_6422 : ReverseStar.ringCheck adjRow5578 orders5578_6422 = true := by decide +kernel
noncomputable def orders5579_6423 : Rules.Star.Rows := [[9, 10, 17, 13, 15, 18], [4, 5, 21, 15, 12, 17, 14, 16], [0, 1, 2, 16, 13, 17, 19], [12, 13, 21, 20, 18], [2, 3, 4, 13, 14], [10, 19, 14, 13, 12], [8, 9, 12, 15, 20], [0, 14, 17, 10, 11], [7, 8, 18, 15, 21], [5, 6, 7, 20, 15, 13]]
theorem checkedRing5579_6423 : ReverseStar.ringCheck adjRow5579 orders5579_6423 = true := by decide +kernel
noncomputable def orders5580_6424 : Rules.Star.Rows := [[7, 8, 18, 17, 16, 14, 15, 19], [0, 1, 22, 20, 15, 13, 16], [5, 19, 13, 14, 20, 21], [0, 14, 13, 17, 12], [10, 11, 12, 16, 13, 18], [8, 9, 10, 17, 13], [5, 6, 7, 13, 15], [3, 21, 15, 14, 22], [3, 4, 5, 15, 20], [1, 2, 3, 20, 14]]
theorem checkedRing5580_6424 : ReverseStar.ringCheck adjRow5580 orders5580_6424 = true := by decide +kernel
noncomputable def orders5581_6425 : Rules.Star.Rows := [[7, 8, 19, 14, 15, 16, 17], [2, 3, 15, 13, 19, 20, 21, 22], [3, 18, 16, 13, 14], [5, 17, 13, 15, 18], [5, 6, 7, 13, 16], [3, 4, 5, 16, 15], [8, 9, 10, 20, 14, 13], [10, 11, 12, 21, 14, 19], [0, 22, 14, 20, 12], [0, 1, 2, 14, 21]]
theorem checkedRing5581_6425 : ReverseStar.ringCheck adjRow5581 orders5581_6425 = true := by decide +kernel
noncomputable def orders5582_6426 : Rules.Star.Rows := [[3, 4, 17, 18, 19, 14, 15, 16], [12, 15, 13, 19, 21], [0, 1, 16, 13, 14, 12], [1, 2, 3, 13, 15], [4, 5, 6, 20, 18, 13], [8, 19, 13, 17, 20], [8, 9, 22, 21, 14, 13, 18], [6, 7, 8, 18, 17], [11, 12, 14, 19, 22], [9, 10, 11, 21, 19]]
theorem checkedRing5582_6426 : ReverseStar.ringCheck adjRow5582 orders5582_6426 = true := by decide +kernel
noncomputable def orders5583_6427 : Rules.Star.Rows := [[1, 2, 3, 18, 17, 16, 15, 14], [1, 13, 15, 19, 21], [10, 11, 19, 14, 13, 16], [9, 10, 15, 13, 17], [8, 9, 16, 13, 18, 20], [3, 4, 5, 22, 20, 17, 13], [11, 12, 21, 14, 15], [7, 8, 17, 18, 22], [0, 1, 14, 19, 12], [5, 6, 7, 20, 18]]
theorem checkedRing5583_6427 : ReverseStar.ringCheck adjRow5583 orders5583_6427 = true := by decide +kernel
noncomputable def orders5584_6428 : Rules.Star.Rows := [[2, 3, 17, 16, 15, 14, 19, 18], [8, 9, 19, 13, 15], [7, 8, 14, 13, 16], [5, 6, 7, 15, 13, 17], [3, 4, 5, 16, 13], [1, 2, 13, 19, 20], [9, 22, 21, 20, 18, 13, 14], [0, 1, 18, 19, 21, 12], [11, 12, 20, 19, 22], [9, 10, 11, 21, 19]]
theorem checkedRing5584_6428 : ReverseStar.ringCheck adjRow5584 orders5584_6428 = true := by decide +kernel
noncomputable def orders5586_6429 : Rules.Star.Rows := [[1, 2, 14, 15, 16, 17, 18, 19], [2, 3, 20, 15, 13], [5, 16, 13, 14, 20], [5, 6, 21, 17, 13, 15], [8, 9, 10, 18, 13, 16, 21], [10, 22, 19, 13, 17], [0, 1, 13, 18, 22, 12], [3, 4, 5, 15, 14], [6, 7, 8, 17, 16], [10, 11, 12, 19, 18]]
theorem checkedRing5586_6429 : ReverseStar.ringCheck adjRow5586 orders5586_6429 = true := by decide +kernel
noncomputable def orders5587_6430 : Rules.Star.Rows := [[0, 12, 11, 17, 15, 14, 18], [2, 18, 13, 15, 16, 19, 20, 21], [8, 16, 14, 13, 17, 9], [7, 22, 19, 14, 15, 8], [9, 15, 13, 11, 10], [0, 13, 14, 2, 1], [5, 20, 14, 16, 22], [4, 21, 14, 19, 5], [2, 14, 20, 4, 3], [5, 19, 16, 7, 6]]
theorem checkedRing5587_6430 : ReverseStar.ringCheck adjRow5587 orders5587_6430 = true := by decide +kernel
noncomputable def orders5588_6431 : Rules.Star.Rows := [[9, 16, 15, 14, 18, 19, 21, 22], [3, 18, 13, 15, 17, 5, 4], [7, 17, 14, 13, 16], [7, 15, 13, 9, 8], [5, 14, 15, 7, 6], [2, 20, 19, 13, 14, 3], [0, 12, 21, 13, 18, 20], [0, 19, 18, 2, 1], [11, 22, 13, 19, 12], [9, 13, 21, 11, 10]]
theorem checkedRing5588_6431 : ReverseStar.ringCheck adjRow5588 orders5588_6431 = true := by decide +kernel
noncomputable def orders5589_6432 : Rules.Star.Rows := [[2, 3, 4, 16, 15, 14, 18, 17], [8, 9, 18, 13, 15], [8, 14, 13, 16, 19], [4, 5, 6, 19, 15, 13], [1, 2, 13, 18, 20], [9, 22, 21, 20, 17, 13, 14], [6, 7, 8, 15, 16], [0, 1, 17, 18, 21, 12], [11, 12, 20, 18, 22], [9, 10, 11, 21, 18]]
theorem checkedRing5589_6432 : ReverseStar.ringCheck adjRow5589 orders5589_6432 = true := by decide +kernel
noncomputable def orders5591_6433 : Rules.Star.Rows := [[1, 2, 3, 16, 17, 18, 14, 15], [12, 15, 13, 18, 20], [0, 1, 13, 14, 12], [3, 4, 5, 17, 13], [5, 21, 19, 18, 13, 16], [9, 22, 20, 14, 13, 17, 19], [7, 8, 9, 18, 17, 21], [11, 12, 14, 18, 22], [5, 6, 7, 19, 17], [9, 10, 11, 20, 18]]
theorem checkedRing5591_6433 : ReverseStar.ringCheck adjRow5591 orders5591_6433 = true := by decide +kernel
noncomputable def orders5592_6434 : Rules.Star.Rows := [[2, 3, 14, 15, 16, 17, 18, 19], [3, 4, 5, 15, 13], [5, 6, 16, 13, 14], [6, 20, 17, 13, 15], [8, 9, 18, 13, 16, 20], [9, 10, 22, 21, 19, 13, 17], [1, 2, 13, 18, 21], [6, 7, 8, 17, 16], [0, 1, 19, 18, 22, 12], [10, 11, 12, 21, 18]]
theorem checkedRing5592_6434 : ReverseStar.ringCheck adjRow5592 orders5592_6434 = true := by decide +kernel
noncomputable def orders5593_6435 : Rules.Star.Rows := [[7, 14, 15, 16, 17, 18, 19, 20], [5, 15, 13, 7, 6], [4, 16, 13, 14, 5], [2, 17, 13, 15, 4, 3], [1, 18, 13, 16, 2], [0, 12, 19, 13, 17, 1], [12, 21, 20, 13, 18], [7, 13, 19, 21, 22, 9, 8], [11, 22, 20, 19, 12], [9, 20, 21, 11, 10]]
theorem checkedRing5593_6435 : ReverseStar.ringCheck adjRow5593 orders5593_6435 = true := by decide +kernel
noncomputable def orders5594_6436 : Rules.Star.Rows := [[4, 15, 14, 16, 18, 19, 20, 21], [0, 17, 16, 13, 15, 2, 1], [2, 14, 13, 4, 3], [10, 18, 13, 14, 17, 22], [0, 12, 22, 16, 14], [9, 19, 13, 16, 10], [7, 20, 13, 18, 9, 8], [6, 21, 13, 19, 7], [4, 13, 20, 6, 5], [10, 16, 17, 12, 11]]
theorem checkedRing5594_6436 : ReverseStar.ringCheck adjRow5594 orders5594_6436 = true := by decide +kernel
noncomputable def orders5596_6437 : Rules.Star.Rows := [[1, 2, 3, 16, 15, 14, 18, 17], [7, 8, 18, 13, 15], [6, 7, 14, 13, 16, 19], [3, 20, 19, 15, 13], [0, 1, 13, 18, 21, 12], [8, 9, 22, 21, 17, 13, 14], [5, 6, 15, 16, 20], [3, 4, 5, 19, 16], [11, 12, 17, 18, 22], [9, 10, 11, 21, 18]]
theorem checkedRing5596_6437 : ReverseStar.ringCheck adjRow5596 orders5596_6437 = true := by decide +kernel
noncomputable def orders5597_6438 : Rules.Star.Rows := [[5, 6, 7, 18, 14, 15, 16, 17], [12, 15, 13, 18, 20], [12, 19, 16, 13, 14], [3, 17, 13, 15, 19, 21], [3, 4, 5, 13, 16], [7, 8, 9, 22, 20, 14, 13], [0, 1, 21, 16, 15, 12], [11, 12, 14, 18, 22], [1, 2, 3, 16, 19], [9, 10, 11, 20, 18]]
theorem checkedRing5597_6438 : ReverseStar.ringCheck adjRow5597 orders5597_6438 = true := by decide +kernel
noncomputable def orders5598_6439 : Rules.Star.Rows := [[11, 12, 14, 15, 16, 17, 18, 19], [0, 1, 15, 13, 12], [1, 2, 3, 16, 13, 14], [3, 20, 17, 13, 15], [5, 6, 18, 13, 16, 20], [6, 7, 22, 21, 19, 13, 17], [10, 11, 13, 18, 21], [3, 4, 5, 17, 16], [9, 10, 19, 18, 22], [7, 8, 9, 21, 18]]
theorem checkedRing5598_6439 : ReverseStar.ringCheck adjRow5598 orders5598_6439 = true := by decide +kernel
noncomputable def orders5600_6440 : Rules.Star.Rows := [[0, 1, 22, 17, 15, 14, 16, 19], [7, 8, 9, 16, 13, 15, 20], [5, 20, 14, 13, 17, 18], [9, 10, 21, 19, 13, 14], [3, 18, 15, 13, 22], [3, 4, 5, 15, 17], [0, 13, 16, 21, 12], [5, 6, 7, 14, 15], [10, 11, 12, 19, 16], [1, 2, 3, 17, 13]]
theorem checkedRing5600_6440 : ReverseStar.ringCheck adjRow5600 orders5600_6440 = true := by decide +kernel
noncomputable def orders5602_6441 : Rules.Star.Rows := [[0, 19, 18, 14, 15, 16, 20, 21], [7, 17, 15, 13, 18, 9, 8], [5, 16, 13, 14, 17], [4, 20, 13, 15, 5], [5, 15, 14, 7, 6], [9, 14, 13, 19, 22, 10], [0, 12, 22, 18, 13], [2, 21, 13, 16, 4, 3], [0, 13, 20, 2, 1], [10, 18, 19, 12, 11]]
theorem checkedRing5602_6441 : ReverseStar.ringCheck adjRow5602 orders5602_6441 = true := by decide +kernel
noncomputable def orders5603_6442 : Rules.Star.Rows := [[6, 7, 8, 16, 15, 14, 19], [0, 22, 21, 20, 19, 13, 15, 17], [11, 17, 14, 13, 16, 18], [8, 9, 18, 15, 13], [0, 14, 15, 11, 12], [9, 10, 11, 15, 16], [5, 6, 13, 14, 20], [4, 5, 19, 14, 21], [2, 3, 4, 20, 14, 22], [0, 1, 2, 21, 14]]
theorem checkedRing5603_6442 : ReverseStar.ringCheck adjRow5603 orders5603_6442 = true := by decide +kernel
noncomputable def orders5605_6443 : Rules.Star.Rows := [[11, 15, 14, 16, 21, 18, 19, 20], [0, 1, 17, 22, 16, 13, 15], [0, 14, 13, 11, 12], [5, 21, 13, 14, 22], [1, 2, 3, 22, 14], [7, 8, 19, 13, 21], [8, 9, 20, 13, 18], [9, 10, 11, 13, 19], [5, 6, 7, 18, 13, 16], [3, 4, 5, 16, 14, 17]]
theorem checkedRing5605_6443 : ReverseStar.ringCheck adjRow5605 orders5605_6443 = true := by decide +kernel
noncomputable def orders5606_6444 : Rules.Star.Rows := [[8, 9, 14, 15, 16, 17, 19, 20], [9, 10, 11, 15, 13], [11, 12, 16, 13, 14], [0, 18, 17, 13, 15, 12], [2, 19, 13, 16, 18], [0, 1, 2, 17, 16], [2, 3, 21, 22, 20, 13, 17], [7, 8, 13, 19, 22], [3, 4, 5, 22, 19], [5, 6, 7, 20, 19, 21]]
theorem checkedRing5606_6444 : ReverseStar.ringCheck adjRow5606 orders5606_6444 = true := by decide +kernel
noncomputable def orders5607_6445 : Rules.Star.Rows := [[3, 14, 15, 16, 17, 18, 19, 20], [3, 4, 5, 15, 13], [5, 6, 16, 13, 14], [6, 7, 17, 13, 15], [7, 8, 9, 18, 13, 16], [9, 10, 22, 21, 19, 13, 17], [1, 20, 13, 18, 21], [1, 2, 3, 13, 19], [0, 1, 19, 18, 22, 12], [10, 11, 12, 21, 18]]
theorem checkedRing5607_6445 : ReverseStar.ringCheck adjRow5607 orders5607_6445 = true := by decide +kernel
noncomputable def orders5608_6446 : Rules.Star.Rows := [[4, 5, 6, 18, 14, 15, 16, 17], [11, 15, 13, 18, 20], [11, 12, 16, 13, 14], [12, 21, 19, 17, 13, 15], [3, 4, 13, 16, 19], [6, 7, 8, 22, 20, 14, 13], [1, 2, 3, 17, 16, 21], [10, 11, 14, 18, 22], [0, 1, 19, 16, 12], [8, 9, 10, 20, 18]]
theorem checkedRing5608_6446 : ReverseStar.ringCheck adjRow5608 orders5608_6446 = true := by decide +kernel
noncomputable def orders5609_6447 : Rules.Star.Rows := [[6, 7, 14, 15, 16, 17, 18, 19], [7, 8, 9, 15, 13], [9, 22, 20, 16, 13, 14], [0, 1, 17, 13, 15, 20, 12], [1, 2, 18, 13, 16], [2, 3, 21, 19, 13, 17], [5, 6, 13, 18, 21], [11, 12, 16, 15, 22], [3, 4, 5, 19, 18], [9, 10, 11, 20, 15]]
theorem checkedRing5609_6447 : ReverseStar.ringCheck adjRow5609 orders5609_6447 = true := by decide +kernel
noncomputable def orders5610_6448 : Rules.Star.Rows := [[8, 17, 14, 15, 16, 20, 21, 22], [2, 15, 13, 17, 18, 19, 3], [1, 16, 13, 14, 2], [0, 20, 13, 15, 1], [7, 18, 14, 13, 8], [5, 19, 14, 17, 7, 6], [3, 14, 18, 5, 4], [0, 12, 11, 21, 13, 16], [10, 22, 13, 20, 11], [8, 13, 21, 10, 9]]
theorem checkedRing5610_6448 : ReverseStar.ringCheck adjRow5610 orders5610_6448 = true := by decide +kernel
noncomputable def orders5613_6449 : Rules.Star.Rows := [[7, 8, 18, 19, 14, 15, 16, 17], [1, 2, 15, 13, 19], [2, 3, 16, 13, 14], [3, 20, 17, 13, 15], [5, 6, 7, 13, 16, 20], [8, 9, 22, 21, 19, 13], [0, 1, 14, 13, 18, 21, 12], [3, 4, 5, 17, 16], [11, 12, 19, 18, 22], [9, 10, 11, 21, 18]]
theorem checkedRing5613_6449 : ReverseStar.ringCheck adjRow5613 orders5613_6449 = true := by decide +kernel
noncomputable def orders5614_6450 : Rules.Star.Rows := [[2, 3, 18, 17, 16, 15, 14, 19], [9, 20, 19, 13, 15], [8, 9, 14, 13, 16], [6, 7, 8, 15, 13, 17], [5, 6, 16, 13, 18], [3, 4, 5, 17, 13], [1, 2, 13, 14, 20, 22, 21], [9, 10, 11, 22, 19, 14], [0, 1, 19, 22, 12], [11, 12, 21, 19, 20]]
theorem checkedRing5614_6450 : ReverseStar.ringCheck adjRow5614 orders5614_6450 = true := by decide +kernel
noncomputable def orders5615_6451 : Rules.Star.Rows := [[7, 8, 16, 17, 18, 19, 14, 15], [4, 5, 15, 13, 19], [5, 6, 7, 13, 14], [8, 9, 22, 20, 17, 13], [0, 1, 18, 13, 16, 20, 12], [1, 21, 19, 13, 17], [3, 4, 14, 13, 18, 21], [11, 12, 17, 16, 22], [1, 2, 3, 19, 18], [9, 10, 11, 20, 16]]
theorem checkedRing5615_6451 : ReverseStar.ringCheck adjRow5615 orders5615_6451 = true := by decide +kernel
noncomputable def orders5616_6452 : Rules.Star.Rows := [[8, 9, 10, 16, 15, 14, 17], [6, 17, 13, 15, 18, 19, 20, 21], [0, 18, 14, 13, 16, 12], [10, 11, 12, 15, 13], [6, 7, 8, 13, 14], [0, 22, 19, 14, 15], [2, 20, 14, 18, 22], [2, 3, 4, 21, 14, 19], [4, 5, 6, 14, 20], [0, 1, 2, 19, 18]]
theorem checkedRing5616_6452 : ReverseStar.ringCheck adjRow5616 orders5616_6452 = true := by decide +kernel
noncomputable def orders5617_6453 : Rules.Star.Rows := [[3, 4, 14, 16, 15, 20, 21, 19], [4, 5, 17, 16, 13], [10, 20, 13, 16, 18], [7, 8, 18, 15, 13, 14, 17], [5, 6, 7, 16, 14], [8, 9, 10, 15, 16], [1, 2, 3, 13, 21], [10, 11, 22, 21, 13, 15], [0, 1, 19, 13, 20, 22], [0, 21, 20, 11, 12]]
theorem checkedRing5617_6453 : ReverseStar.ringCheck adjRow5617 orders5617_6453 = true := by decide +kernel
noncomputable def orders5618_6454 : Rules.Star.Rows := [[4, 5, 6, 17, 18, 14, 15, 16], [12, 15, 13, 18, 20], [12, 19, 16, 13, 14], [3, 4, 13, 15, 19, 21], [6, 7, 8, 18, 13], [8, 9, 22, 20, 14, 13, 17], [0, 1, 21, 16, 15, 12], [11, 12, 14, 18, 22], [1, 2, 3, 16, 19], [9, 10, 11, 20, 18]]
theorem checkedRing5618_6454 : ReverseStar.ringCheck adjRow5618 orders5618_6454 = true := by decide +kernel
noncomputable def orders5619_6455 : Rules.Star.Rows := [[9, 10, 19, 18, 17, 16, 15, 14], [7, 8, 9, 13, 15], [6, 7, 14, 13, 16], [4, 5, 6, 15, 13, 17, 20], [2, 20, 16, 13, 18], [1, 2, 17, 13, 19, 21], [10, 22, 21, 18, 13], [2, 3, 4, 16, 17], [0, 1, 18, 19, 22, 12], [10, 11, 12, 21, 19]]
theorem checkedRing5619_6455 : ReverseStar.ringCheck adjRow5619 orders5619_6455 = true := by decide +kernel
noncomputable def orders5620_6456 : Rules.Star.Rows := [[0, 12, 15, 14, 16, 21, 22], [9, 19, 18, 17, 16, 13, 15, 10], [10, 14, 13, 12, 11], [4, 21, 13, 14, 17], [4, 16, 14, 18, 5], [5, 17, 14, 19, 20], [7, 20, 18, 14, 9, 8], [5, 18, 19, 7, 6], [2, 22, 13, 16, 4, 3], [0, 13, 21, 2, 1]]
theorem checkedRing5620_6456 : ReverseStar.ringCheck adjRow5620 orders5620_6456 = true := by decide +kernel
noncomputable def orders5621_6457 : Rules.Star.Rows := [[12, 14, 15, 16, 17, 18, 19, 20], [0, 1, 15, 13, 12], [1, 2, 16, 13, 14], [2, 3, 17, 13, 15], [3, 4, 21, 18, 13, 16], [6, 7, 8, 19, 13, 17, 21], [8, 9, 22, 20, 13, 18], [11, 12, 13, 19, 22], [4, 5, 6, 18, 17], [9, 10, 11, 20, 19]]
theorem checkedRing5621_6457 : ReverseStar.ringCheck adjRow5621 orders5621_6457 = true := by decide +kernel
noncomputable def orders5622_6458 : Rules.Star.Rows := [[1, 2, 3, 18, 17, 16, 15, 14], [1, 13, 15, 19, 21], [10, 11, 19, 14, 13, 16], [9, 10, 15, 13, 17, 20], [5, 6, 22, 20, 16, 13, 18], [3, 4, 5, 17, 13], [11, 12, 21, 14, 15], [8, 9, 16, 17, 22], [0, 1, 14, 19, 12], [6, 7, 8, 20, 17]]
theorem checkedRing5622_6458 : ReverseStar.ringCheck adjRow5622 orders5622_6458 = true := by decide +kernel
noncomputable def orders5623_6459 : Rules.Star.Rows := [[3, 4, 17, 16, 15, 14, 19, 18], [10, 22, 19, 13, 15], [10, 14, 13, 16, 20], [8, 20, 15, 13, 17, 21], [4, 5, 6, 21, 16, 13], [1, 2, 3, 13, 19], [0, 1, 18, 13, 14, 22, 12], [8, 9, 10, 15, 16], [6, 7, 8, 16, 17], [10, 11, 12, 19, 14]]
theorem checkedRing5623_6459 : ReverseStar.ringCheck adjRow5623 orders5623_6459 = true := by decide +kernel
noncomputable def orders5625_6460 : Rules.Star.Rows := [[8, 9, 10, 16, 15, 14, 17], [6, 17, 13, 15, 18, 19, 20, 21], [0, 18, 14, 13, 16, 12], [10, 11, 12, 15, 13], [6, 7, 8, 13, 14], [0, 1, 19, 14, 15], [1, 22, 20, 14, 18], [3, 4, 21, 14, 19, 22], [4, 5, 6, 14, 20], [1, 2, 3, 20, 19]]
theorem checkedRing5625_6460 : ReverseStar.ringCheck adjRow5625 orders5625_6460 = true := by decide +kernel
noncomputable def orders5626_6461 : Rules.Star.Rows := [[10, 11, 14, 15, 16, 17, 18, 19], [11, 12, 20, 15, 13], [1, 2, 16, 13, 14, 20], [2, 21, 17, 13, 15], [4, 5, 6, 18, 13, 16, 21], [6, 7, 22, 19, 13, 17], [9, 10, 13, 18, 22], [0, 1, 15, 14, 12], [2, 3, 4, 17, 16], [7, 8, 9, 19, 18]]
theorem checkedRing5626_6461 : ReverseStar.ringCheck adjRow5626 orders5626_6461 = true := by decide +kernel
noncomputable def orders5627_6462 : Rules.Star.Rows := [[2, 3, 17, 16, 15, 14, 19, 18], [8, 9, 19, 13, 15], [7, 8, 14, 13, 16], [7, 15, 13, 17, 20], [3, 4, 5, 20, 16, 13], [1, 2, 13, 19, 21], [9, 10, 22, 21, 18, 13, 14], [5, 6, 7, 16, 17], [0, 1, 18, 19, 22, 12], [10, 11, 12, 21, 19]]
theorem checkedRing5627_6462 : ReverseStar.ringCheck adjRow5627 orders5627_6462 = true := by decide +kernel
noncomputable def orders5628_6463 : Rules.Star.Rows := [[7, 8, 9, 17, 18, 14, 15, 16], [4, 15, 13, 18, 21], [4, 5, 16, 13, 14], [5, 6, 7, 13, 15], [9, 19, 22, 20, 18, 13], [1, 2, 21, 14, 13, 17, 20], [9, 10, 11, 22, 17], [0, 1, 18, 17, 22, 12], [2, 3, 4, 14, 18], [11, 12, 20, 17, 19]]
theorem checkedRing5628_6463 : ReverseStar.ringCheck adjRow5628 orders5628_6463 = true := by decide +kernel
noncomputable def orders5629_6464 : Rules.Star.Rows := [[0, 1, 2, 19, 17, 14, 15], [10, 16, 15, 13, 17, 18, 20, 21], [0, 13, 14, 16, 12], [10, 11, 12, 15, 14], [4, 18, 14, 13, 19], [4, 5, 20, 14, 17], [2, 3, 4, 17, 13], [5, 6, 22, 21, 14, 18], [8, 9, 10, 14, 20, 22], [6, 7, 8, 21, 20]]
theorem checkedRing5629_6464 : ReverseStar.ringCheck adjRow5629 orders5629_6464 = true := by decide +kernel
noncomputable def orders5630_6465 : Rules.Star.Rows := [[6, 7, 8, 17, 16, 14, 15], [0, 22, 21, 19, 15, 13, 16, 18], [5, 6, 13, 14, 19, 20], [10, 11, 18, 14, 13, 17], [8, 9, 10, 16, 13], [0, 14, 16, 11, 12], [3, 20, 15, 14, 21], [3, 4, 5, 15, 19], [2, 3, 19, 14, 22], [0, 1, 2, 21, 14]]
theorem checkedRing5630_6465 : ReverseStar.ringCheck adjRow5630 orders5630_6465 = true := by decide +kernel
noncomputable def orders5631_6466 : Rules.Star.Rows := [[3, 4, 15, 14, 17, 19, 20], [8, 22, 21, 18, 17, 13, 15, 16], [4, 5, 6, 16, 14, 13], [6, 7, 8, 14, 15], [0, 19, 13, 14, 18], [0, 17, 14, 21, 12], [0, 1, 20, 13, 17], [1, 2, 3, 13, 19], [10, 11, 12, 18, 14, 22], [8, 9, 10, 21, 14]]
theorem checkedRing5631_6466 : ReverseStar.ringCheck adjRow5631 orders5631_6466 = true := by decide +kernel
end DFlat.Cartwheel.Cover
