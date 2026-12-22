import ReverseStar
import AdjProbeRows89
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders5713_6527 : Rules.Star.Rows := [[0, 16, 15, 7, 21, 20], [7, 14, 16, 17, 9, 8], [0, 13, 19, 18, 17, 15, 14], [9, 15, 16, 18, 10], [10, 17, 16, 19, 11], [11, 18, 16, 13, 12], [0, 14, 21, 22, 23, 24, 2, 1], [6, 22, 20, 14, 7], [5, 23, 20, 21, 6], [4, 24, 20, 22, 5], [2, 20, 23, 4, 3]]
theorem checkedRing5713_6527 : ReverseStar.ringCheck adjRow5713 orders5713_6527 = true := by decide +kernel
noncomputable def orders5738_6528 : Rules.Star.Rows := [[4, 5, 6, 18, 14, 15, 16, 17], [10, 11, 20, 15, 13, 18, 19], [13, 14, 20, 21, 16], [2, 17, 13, 15, 21], [2, 3, 4, 13, 16], [6, 7, 8, 19, 14, 13], [8, 9, 10, 14, 18], [0, 21, 15, 14, 11, 12], [0, 1, 2, 16, 15, 20]]
theorem checkedRing5738_6528 : ReverseStar.ringCheck adjRow5738 orders5738_6528 = true := by decide +kernel
noncomputable def orders5746_6529 : Rules.Star.Rows := [[6, 7, 8, 14, 15, 16, 17, 18], [8, 9, 19, 15, 13], [13, 14, 19, 21, 20, 16], [1, 2, 3, 17, 13, 15, 20], [3, 4, 18, 13, 16], [4, 5, 6, 13, 17], [9, 10, 21, 15, 14], [0, 1, 16, 15, 21, 12], [10, 11, 12, 20, 15, 19]]
theorem checkedRing5746_6529 : ReverseStar.ringCheck adjRow5746 orders5746_6529 = true := by decide +kernel
noncomputable def orders5747_6530 : Rules.Star.Rows := [[7, 8, 9, 15, 22, 21], [9, 10, 11, 16, 22, 14], [11, 12, 13, 22, 15], [1, 2, 3, 19, 20, 21, 22, 18], [0, 1, 17, 22, 13], [3, 4, 5, 20, 17], [5, 6, 21, 17, 19], [6, 7, 14, 22, 17, 20], [13, 18, 17, 21, 14, 15, 16]]
theorem checkedRing5747_6530 : ReverseStar.ringCheck adjRow5747 orders5747_6530 = true := by decide +kernel
noncomputable def orders5749_6531 : Rules.Star.Rows := [[8, 9, 10, 16, 15, 14, 17, 18], [4, 5, 17, 13, 15, 19, 21], [12, 20, 19, 14, 13, 16], [10, 11, 12, 15, 13], [5, 6, 18, 13, 14], [6, 7, 8, 13, 17], [14, 15, 20, 22, 21], [0, 22, 19, 15, 12], [2, 3, 4, 14, 19, 22], [0, 1, 2, 21, 19, 20]]
theorem checkedRing5749_6531 : ReverseStar.ringCheck adjRow5749 orders5749_6531 = true := by decide +kernel
noncomputable def orders5696_6532 : Rules.Star.Rows := [[2, 18, 17, 16, 15, 9, 20, 19], [7, 8, 9, 14, 16], [6, 7, 15, 14, 17], [5, 6, 16, 14, 18, 21], [2, 3, 21, 17, 14], [1, 2, 14, 20, 22, 24, 23], [9, 10, 22, 19, 14], [3, 4, 5, 17, 18], [10, 11, 24, 19, 20], [0, 1, 19, 24, 13], [11, 12, 13, 23, 19, 22]]
theorem checkedRing5696_6532 : ReverseStar.ringCheck adjRow5696 orders5696_6532 = true := by decide +kernel
noncomputable def orders5697_6533 : Rules.Star.Rows := [[2, 18, 17, 16, 15, 10, 20, 19], [8, 9, 10, 14, 16], [7, 8, 15, 14, 17], [7, 16, 14, 18, 21], [2, 3, 4, 23, 21, 17, 14], [1, 2, 14, 20, 22], [10, 11, 24, 22, 19, 14], [6, 7, 17, 18, 23], [0, 1, 19, 20, 24, 13], [4, 5, 6, 21, 18], [11, 12, 13, 22, 20]]
theorem checkedRing5697_6533 : ReverseStar.ringCheck adjRow5697 orders5697_6533 = true := by decide +kernel
noncomputable def orders5698_6534 : Rules.Star.Rows := [[3, 15, 16, 17, 9, 18, 19, 20], [1, 16, 14, 3, 2], [1, 21, 17, 14, 15], [9, 14, 16, 21, 23, 24, 10], [8, 22, 19, 14, 9], [5, 20, 14, 18, 22, 6], [3, 14, 19, 5, 4], [0, 13, 23, 17, 16, 1], [6, 19, 18, 8, 7], [12, 24, 17, 21, 13], [10, 17, 23, 12, 11]]
theorem checkedRing5698_6534 : ReverseStar.ringCheck adjRow5698 orders5698_6534 = true := by decide +kernel
noncomputable def orders5699_6535 : Rules.Star.Rows := [[3, 17, 16, 15, 20, 8, 19, 18], [13, 23, 20, 14, 16], [13, 15, 14, 17, 21], [1, 21, 16, 14, 3, 2], [3, 14, 19, 22, 5, 4], [7, 22, 18, 14, 8], [8, 14, 15, 23, 24, 10, 9], [0, 13, 16, 17, 1], [5, 18, 19, 7, 6], [12, 24, 20, 15, 13], [10, 20, 23, 12, 11]]
theorem checkedRing5699_6535 : ReverseStar.ringCheck adjRow5699 orders5699_6535 = true := by decide +kernel
noncomputable def orders5700_6536 : Rules.Star.Rows := [[6, 15, 16, 17, 18, 10, 19, 20], [4, 16, 14, 6, 5], [3, 17, 14, 15, 4], [3, 21, 18, 14, 16], [10, 14, 17, 21, 23, 24, 11], [9, 22, 20, 14, 10], [6, 14, 19, 22, 7], [1, 23, 18, 17, 3, 2], [7, 20, 19, 9, 8], [0, 13, 24, 18, 21, 1], [11, 18, 23, 13, 12]]
theorem checkedRing5700_6536 : ReverseStar.ringCheck adjRow5700 orders5700_6536 = true := by decide +kernel
noncomputable def orders5701_6537 : Rules.Star.Rows := [[4, 15, 16, 17, 18, 9, 19, 20], [2, 16, 14, 4, 3], [1, 17, 14, 15, 2], [1, 21, 18, 14, 16], [9, 14, 17, 21, 23, 24, 10], [8, 22, 20, 14, 9], [4, 14, 19, 22, 6, 5], [0, 13, 23, 18, 17, 1], [6, 20, 19, 8, 7], [12, 24, 18, 21, 13], [10, 18, 23, 12, 11]]
theorem checkedRing5701_6537 : ReverseStar.ringCheck adjRow5701 orders5701_6537 = true := by decide +kernel
noncomputable def orders5702_6538 : Rules.Star.Rows := [[5, 15, 16, 17, 18, 9, 19, 20], [3, 16, 14, 5, 4], [3, 21, 17, 14, 15], [11, 18, 14, 16, 21, 23, 24], [9, 14, 17, 11, 10], [8, 22, 20, 14, 9], [5, 14, 19, 22, 6], [1, 23, 17, 16, 3, 2], [6, 20, 19, 8, 7], [0, 13, 24, 17, 21, 1], [11, 17, 23, 13, 12]]
theorem checkedRing5702_6538 : ReverseStar.ringCheck adjRow5702 orders5702_6538 = true := by decide +kernel
noncomputable def orders5703_6539 : Rules.Star.Rows := [[3, 16, 15, 7, 20, 19, 18, 17], [6, 7, 14, 16, 21], [3, 4, 21, 15, 14], [1, 2, 3, 14, 18], [1, 17, 14, 19, 22, 23], [9, 10, 24, 22, 18, 14, 20], [7, 8, 9, 19, 14], [4, 5, 6, 15, 16], [12, 13, 23, 18, 19, 24], [0, 1, 18, 22, 13], [10, 11, 12, 22, 19]]
theorem checkedRing5703_6539 : ReverseStar.ringCheck adjRow5703 orders5703_6539 = true := by decide +kernel
noncomputable def orders5704_6540 : Rules.Star.Rows := [[3, 16, 15, 7, 20, 19, 18, 17], [6, 7, 14, 16, 21], [3, 4, 21, 15, 14], [1, 2, 3, 14, 18, 22], [13, 22, 17, 14, 19], [12, 13, 18, 14, 20, 23], [7, 8, 9, 24, 23, 19, 14], [4, 5, 6, 15, 16], [0, 1, 17, 18, 13], [11, 12, 19, 20, 24], [9, 10, 11, 23, 20]]
theorem checkedRing5704_6540 : ReverseStar.ringCheck adjRow5704 orders5704_6540 = true := by decide +kernel
noncomputable def orders5705_6541 : Rules.Star.Rows := [[3, 15, 16, 17, 8, 18, 19, 20], [3, 4, 5, 16, 14], [5, 6, 17, 14, 15], [6, 7, 8, 14, 16], [8, 9, 10, 24, 21, 19, 14], [13, 22, 20, 14, 18, 21], [3, 14, 19, 22, 23], [12, 13, 19, 18, 24], [0, 1, 23, 20, 19, 13], [1, 2, 3, 20, 22], [10, 11, 12, 21, 18]]
theorem checkedRing5705_6541 : ReverseStar.ringCheck adjRow5705 orders5705_6541 = true := by decide +kernel
noncomputable def orders5706_6542 : Rules.Star.Rows := [[5, 17, 16, 15, 20, 11, 19, 18], [1, 23, 20, 14, 16], [1, 15, 14, 17, 21], [3, 21, 16, 14, 5, 4], [5, 14, 19, 22, 24, 7, 6], [10, 22, 18, 14, 11], [11, 14, 15, 23, 13, 12], [1, 16, 17, 3, 2], [9, 24, 18, 19, 10], [0, 13, 20, 15, 1], [7, 18, 22, 9, 8]]
theorem checkedRing5706_6542 : ReverseStar.ringCheck adjRow5706 orders5706_6542 = true := by decide +kernel
noncomputable def orders5707_6543 : Rules.Star.Rows := [[7, 15, 16, 17, 12, 18, 19, 20], [7, 8, 9, 16, 14], [9, 10, 17, 14, 15], [10, 11, 12, 14, 16], [12, 13, 21, 19, 14], [1, 2, 22, 20, 14, 18, 21], [7, 14, 19, 22, 24, 23], [0, 1, 19, 18, 13], [2, 3, 4, 24, 20, 19], [5, 6, 7, 20, 24], [4, 5, 23, 20, 22]]
theorem checkedRing5707_6543 : ReverseStar.ringCheck adjRow5707 orders5707_6543 = true := by decide +kernel
noncomputable def orders5709_6544 : Rules.Star.Rows := [[3, 15, 16, 17, 18, 8, 19, 20], [1, 16, 14, 3, 2], [1, 21, 17, 14, 15], [10, 18, 14, 16, 21, 23, 24], [8, 14, 17, 10, 9], [7, 22, 20, 14, 8], [3, 14, 19, 22, 5, 4], [0, 13, 23, 17, 16, 1], [5, 20, 19, 7, 6], [12, 24, 17, 21, 13], [10, 17, 23, 12, 11]]
theorem checkedRing5709_6544 : ReverseStar.ringCheck adjRow5709 orders5709_6544 = true := by decide +kernel
noncomputable def orders5711_6545 : Rules.Star.Rows := [[3, 17, 16, 15, 20, 8, 19, 18], [13, 23, 20, 14, 16], [13, 15, 14, 17, 21], [1, 21, 16, 14, 3, 2], [3, 14, 19, 22, 4], [6, 22, 18, 14, 8, 7], [8, 14, 15, 23, 24, 10, 9], [0, 13, 16, 17, 1], [4, 18, 19, 6, 5], [12, 24, 20, 15, 13], [10, 20, 23, 12, 11]]
theorem checkedRing5711_6545 : ReverseStar.ringCheck adjRow5711 orders5711_6545 = true := by decide +kernel
noncomputable def orders5712_6546 : Rules.Star.Rows := [[4, 16, 15, 8, 18, 20, 21, 19], [7, 8, 14, 16, 17], [4, 5, 17, 15, 14], [5, 6, 7, 15, 16], [8, 9, 10, 20, 14], [2, 3, 4, 14, 21], [10, 11, 22, 21, 14, 18], [2, 19, 14, 20, 22, 24, 23], [11, 12, 24, 21, 20], [0, 1, 2, 21, 24], [0, 23, 21, 22, 12, 13]]
theorem checkedRing5712_6546 : ReverseStar.ringCheck adjRow5712 orders5712_6546 = true := by decide +kernel
noncomputable def orders5714_6547 : Rules.Star.Rows := [[5, 15, 16, 17, 18, 11, 19, 20], [3, 16, 14, 5, 4], [2, 17, 14, 15, 3], [2, 21, 18, 14, 16], [11, 14, 17, 21, 23, 13, 12], [9, 22, 20, 14, 11, 10], [5, 14, 19, 22, 24, 6], [1, 23, 18, 17, 2], [8, 24, 20, 19, 9], [0, 13, 18, 21, 1], [6, 20, 22, 8, 7]]
theorem checkedRing5714_6547 : ReverseStar.ringCheck adjRow5714 orders5714_6547 = true := by decide +kernel
noncomputable def orders5716_6548 : Rules.Star.Rows := [[2, 18, 17, 16, 15, 9, 20, 19], [7, 8, 9, 14, 16], [6, 7, 15, 14, 17], [5, 6, 16, 14, 18, 21], [2, 3, 21, 17, 14], [1, 2, 14, 20, 22], [9, 10, 24, 23, 22, 19, 14], [3, 4, 5, 17, 18], [0, 1, 19, 20, 23, 13], [12, 13, 22, 20, 24], [10, 11, 12, 23, 20]]
theorem checkedRing5716_6548 : ReverseStar.ringCheck adjRow5716 orders5716_6548 = true := by decide +kernel
noncomputable def orders5717_6549 : Rules.Star.Rows := [[7, 8, 9, 15, 18, 21, 22], [3, 18, 14, 9, 16, 17, 19, 20], [9, 10, 11, 23, 17, 15], [0, 19, 15, 16, 23, 24], [3, 4, 21, 14, 15], [0, 1, 20, 15, 17], [1, 2, 3, 15, 19], [4, 5, 22, 14, 18], [5, 6, 7, 14, 21], [11, 12, 24, 17, 16], [0, 17, 23, 12, 13]]
theorem checkedRing5717_6549 : ReverseStar.ringCheck adjRow5717 orders5717_6549 = true := by decide +kernel
noncomputable def orders5718_6550 : Rules.Star.Rows := [[0, 15, 16, 10, 21, 20, 19, 18], [0, 13, 17, 16, 14], [10, 14, 15, 17, 11], [11, 16, 15, 13, 12], [0, 14, 19, 24, 2, 1], [4, 24, 18, 14, 20, 23], [6, 23, 19, 14, 21, 22, 7], [9, 22, 20, 14, 10], [7, 20, 21, 9, 8], [4, 19, 20, 6, 5], [2, 18, 19, 4, 3]]
theorem checkedRing5718_6550 : ReverseStar.ringCheck adjRow5718 orders5718_6550 = true := by decide +kernel
noncomputable def orders5719_6551 : Rules.Star.Rows := [[5, 16, 15, 9, 23, 22, 18, 19], [8, 9, 14, 16, 17], [5, 6, 17, 15, 14], [6, 7, 8, 15, 16], [0, 1, 20, 21, 19, 14, 22], [4, 5, 14, 18, 21], [1, 2, 3, 21, 18], [3, 4, 19, 18, 20], [0, 18, 14, 23, 24, 13], [9, 10, 11, 24, 22, 14], [11, 12, 13, 22, 23]]
theorem checkedRing5719_6551 : ReverseStar.ringCheck adjRow5719 orders5719_6551 = true := by decide +kernel
noncomputable def orders5720_6552 : Rules.Star.Rows := [[3, 4, 5, 22, 21, 18, 15], [3, 14, 18, 9, 16, 17, 19, 20], [9, 10, 11, 23, 17, 15], [0, 19, 15, 16, 23, 24], [8, 9, 15, 14, 21], [0, 1, 20, 15, 17], [1, 2, 3, 15, 19], [7, 8, 18, 14, 22], [5, 6, 7, 21, 14], [11, 12, 24, 17, 16], [0, 17, 23, 12, 13]]
theorem checkedRing5720_6552 : ReverseStar.ringCheck adjRow5720 orders5720_6552 = true := by decide +kernel
noncomputable def orders5721_6553 : Rules.Star.Rows := [[3, 18, 17, 16, 15, 10, 20, 19], [8, 9, 10, 14, 16], [7, 8, 15, 14, 17], [6, 7, 16, 14, 18, 21], [3, 4, 21, 17, 14], [2, 3, 14, 20, 22], [10, 11, 24, 23, 22, 19, 14], [4, 5, 6, 17, 18], [1, 2, 19, 20, 23], [0, 1, 22, 20, 24, 13], [11, 12, 13, 23, 20]]
theorem checkedRing5721_6553 : ReverseStar.ringCheck adjRow5721 orders5721_6553 = true := by decide +kernel
noncomputable def orders5722_6554 : Rules.Star.Rows := [[3, 18, 17, 16, 15, 11, 20, 19], [9, 10, 11, 14, 16], [8, 9, 15, 14, 17], [8, 16, 14, 18, 21], [3, 4, 5, 24, 21, 17, 14], [1, 2, 3, 14, 20, 22], [11, 23, 22, 19, 14], [7, 8, 17, 18, 24], [0, 1, 19, 20, 23, 13], [11, 12, 13, 22, 20], [5, 6, 7, 21, 18]]
theorem checkedRing5722_6554 : ReverseStar.ringCheck adjRow5722 orders5722_6554 = true := by decide +kernel
noncomputable def orders5723_6555 : Rules.Star.Rows := [[2, 18, 17, 16, 15, 9, 20, 19], [7, 8, 9, 14, 16], [6, 7, 15, 14, 17], [6, 16, 14, 18, 21], [2, 3, 4, 21, 17, 14], [1, 2, 14, 20, 22, 24, 23], [9, 10, 22, 19, 14], [4, 5, 6, 17, 18], [10, 11, 12, 24, 19, 20], [0, 1, 19, 24, 13], [12, 13, 23, 19, 22]]
theorem checkedRing5723_6555 : ReverseStar.ringCheck adjRow5723 orders5723_6555 = true := by decide +kernel
noncomputable def orders5724_6556 : Rules.Star.Rows := [[7, 15, 16, 17, 12, 18, 19, 20], [7, 8, 9, 16, 14], [9, 10, 17, 14, 15], [10, 11, 12, 14, 16], [12, 13, 23, 21, 19, 14], [3, 24, 22, 20, 14, 18, 21], [6, 7, 14, 19, 22], [1, 2, 3, 19, 18, 23], [5, 6, 20, 19, 24], [0, 1, 21, 18, 13], [3, 4, 5, 22, 19]]
theorem checkedRing5724_6556 : ReverseStar.ringCheck adjRow5724 orders5724_6556 = true := by decide +kernel
noncomputable def orders5725_6557 : Rules.Star.Rows := [[3, 18, 17, 12, 16, 15, 20, 19], [10, 23, 20, 14, 16], [10, 15, 14, 12, 11], [12, 14, 18, 21, 13], [1, 21, 17, 14, 3, 2], [3, 14, 20, 22, 5, 4], [7, 22, 19, 14, 15, 23, 24], [0, 13, 17, 18, 1], [5, 19, 20, 7, 6], [9, 24, 20, 15, 10], [7, 20, 23, 9, 8]]
theorem checkedRing5725_6557 : ReverseStar.ringCheck adjRow5725 orders5725_6557 = true := by decide +kernel
noncomputable def orders5726_6558 : Rules.Star.Rows := [[2, 16, 15, 12, 20, 19, 18, 17], [12, 14, 16, 21, 13], [1, 21, 15, 14, 2], [2, 14, 18, 4, 3], [4, 17, 14, 19, 22, 5], [7, 22, 18, 14, 20, 23, 24], [10, 23, 19, 14, 12, 11], [0, 13, 15, 16, 1], [5, 18, 19, 7, 6], [9, 24, 19, 20, 10], [7, 19, 23, 9, 8]]
theorem checkedRing5726_6558 : ReverseStar.ringCheck adjRow5726 orders5726_6558 = true := by decide +kernel
noncomputable def orders5727_6559 : Rules.Star.Rows := [[2, 15, 16, 17, 8, 18, 19, 20], [2, 3, 21, 16, 14], [5, 6, 17, 14, 15, 21], [6, 7, 8, 14, 16], [8, 9, 10, 24, 22, 19, 14], [13, 23, 20, 14, 18, 22], [1, 2, 14, 19, 23], [3, 4, 5, 16, 15], [12, 13, 19, 18, 24], [0, 1, 20, 19, 13], [10, 11, 12, 22, 18]]
theorem checkedRing5727_6559 : ReverseStar.ringCheck adjRow5727 orders5727_6559 = true := by decide +kernel
noncomputable def orders5729_6560 : Rules.Star.Rows := [[2, 15, 16, 17, 18, 10, 19, 20], [2, 3, 4, 16, 14], [4, 5, 17, 14, 15], [5, 21, 18, 14, 16], [8, 9, 10, 14, 17, 21, 23], [10, 11, 24, 22, 20, 14], [1, 2, 14, 19, 22], [5, 6, 23, 18, 17], [0, 1, 20, 19, 24, 13], [6, 7, 8, 18, 21], [11, 12, 13, 22, 19]]
theorem checkedRing5729_6560 : ReverseStar.ringCheck adjRow5729 orders5729_6560 = true := by decide +kernel
noncomputable def orders5731_6561 : Rules.Star.Rows := [[4, 16, 15, 8, 20, 19, 18, 17], [7, 8, 14, 16, 21], [4, 5, 21, 15, 14], [3, 4, 14, 18, 22], [13, 24, 22, 17, 14, 19], [13, 18, 14, 20, 23], [8, 9, 10, 25, 23, 19, 14], [5, 6, 7, 15, 16], [1, 2, 3, 17, 18, 24], [12, 13, 19, 20, 25], [0, 1, 22, 18, 13], [10, 11, 12, 23, 20]]
theorem checkedRing5731_6561 : ReverseStar.ringCheck adjRow5731 orders5731_6561 = true := by decide +kernel
noncomputable def orders5733_6562 : Rules.Star.Rows := [[2, 18, 17, 12, 16, 15, 20, 19], [10, 23, 20, 14, 16], [10, 15, 14, 12, 11], [12, 14, 18, 21, 13], [1, 21, 17, 14, 2], [2, 14, 20, 22, 24, 3], [7, 22, 19, 14, 15, 23, 25], [0, 13, 17, 18, 1], [5, 24, 19, 20, 7, 6], [9, 25, 20, 15, 10], [3, 19, 22, 5, 4], [7, 20, 23, 9, 8]]
theorem checkedRing5733_6562 : ReverseStar.ringCheck adjRow5733 orders5733_6562 = true := by decide +kernel
noncomputable def orders5734_6563 : Rules.Star.Rows := [[0, 15, 22, 20, 5, 17, 16, 21], [0, 19, 25, 22, 14], [3, 18, 21, 14, 17], [3, 16, 14, 5, 4], [1, 21, 16, 3, 2], [0, 13, 12, 25, 15], [5, 14, 22, 23, 24], [0, 14, 16, 18, 1], [9, 23, 20, 14, 15, 25, 10], [7, 24, 20, 22, 9, 8], [5, 20, 23, 7, 6], [10, 22, 15, 19, 12, 11]]
theorem checkedRing5734_6563 : ReverseStar.ringCheck adjRow5734 orders5734_6563 = true := by decide +kernel
noncomputable def orders5735_6564 : Rules.Star.Rows := [[4, 16, 15, 8, 20, 19, 18, 17], [7, 8, 14, 16, 21], [4, 5, 21, 15, 14], [3, 4, 14, 18, 22], [1, 22, 17, 14, 19, 23], [10, 25, 24, 23, 18, 14, 20], [8, 9, 10, 19, 14], [5, 6, 7, 15, 16], [1, 2, 3, 17, 18], [0, 1, 18, 19, 24, 13], [12, 13, 23, 19, 25], [10, 11, 12, 24, 19]]
theorem checkedRing5735_6564 : ReverseStar.ringCheck adjRow5735 orders5735_6564 = true := by decide +kernel
noncomputable def orders5736_6565 : Rules.Star.Rows := [[2, 19, 18, 6, 17, 16, 15, 20], [10, 23, 20, 14, 16], [10, 15, 14, 17, 21], [6, 7, 8, 21, 16, 14], [5, 6, 14, 19, 22], [2, 3, 22, 18, 14], [1, 2, 14, 15, 23, 25, 24], [8, 9, 10, 16, 17], [3, 4, 5, 18, 19], [10, 11, 12, 25, 20, 15], [0, 1, 20, 25, 13], [12, 13, 24, 20, 23]]
theorem checkedRing5736_6565 : ReverseStar.ringCheck adjRow5736 orders5736_6565 = true := by decide +kernel
noncomputable def orders5737_6566 : Rules.Star.Rows := [[4, 5, 6, 21, 17], [3, 4, 16, 19, 23, 22, 18], [4, 17, 20, 19, 15], [4, 14, 21, 25, 24, 10, 20, 16], [1, 2, 3, 15, 22], [11, 12, 23, 15, 16, 20], [10, 11, 19, 16, 17], [6, 7, 25, 17, 14], [0, 1, 18, 15, 23, 13], [12, 13, 22, 15, 19], [8, 9, 10, 17, 25], [7, 8, 24, 17, 21]]
theorem checkedRing5737_6566 : ReverseStar.ringCheck adjRow5737 orders5737_6566 = true := by decide +kernel
noncomputable def orders5739_6567 : Rules.Star.Rows := [[3, 4, 5, 18, 19, 16, 14, 15], [0, 1, 15, 13, 16, 20, 17], [1, 2, 3, 13, 14], [13, 19, 21, 20, 14], [0, 14, 20, 11, 12], [5, 6, 7, 19, 13], [7, 8, 21, 16, 13, 18], [10, 11, 17, 14, 16, 21], [8, 9, 10, 20, 16, 19]]
theorem checkedRing5739_6567 : ReverseStar.ringCheck adjRow5739 orders5739_6567 = true := by decide +kernel
noncomputable def orders5740_6568 : Rules.Star.Rows := [[1, 2, 3, 16, 17, 18, 14, 15], [13, 18, 21, 19, 15], [0, 1, 13, 14, 19, 12], [3, 4, 5, 20, 17, 13], [7, 18, 13, 16, 20], [7, 8, 9, 21, 14, 13, 17], [11, 12, 15, 14, 21], [5, 6, 7, 17, 16], [9, 10, 11, 19, 14, 18]]
theorem checkedRing5740_6568 : ReverseStar.ringCheck adjRow5740 orders5740_6568 = true := by decide +kernel
noncomputable def orders5741_6569 : Rules.Star.Rows := [[5, 6, 7, 18, 17, 16, 15, 14], [3, 4, 5, 13, 15], [2, 3, 14, 13, 16], [1, 2, 15, 13, 17, 19], [13, 18, 20, 19, 16], [7, 8, 9, 21, 20, 17, 13], [0, 1, 16, 17, 20, 12], [11, 12, 19, 17, 18, 21], [9, 10, 11, 20, 18]]
theorem checkedRing5741_6569 : ReverseStar.ringCheck adjRow5741 orders5741_6569 = true := by decide +kernel
noncomputable def orders5742_6570 : Rules.Star.Rows := [[7, 8, 19, 18, 17, 14, 15, 16], [2, 3, 4, 15, 13, 17, 21], [4, 5, 16, 13, 14], [5, 6, 7, 13, 15], [13, 18, 20, 21, 14], [10, 11, 20, 17, 13, 19], [8, 9, 10, 18, 13], [0, 21, 17, 18, 11, 12], [0, 1, 2, 14, 17, 20]]
theorem checkedRing5742_6570 : ReverseStar.ringCheck adjRow5742 orders5742_6570 = true := by decide +kernel
noncomputable def orders5743_6571 : Rules.Star.Rows := [[5, 6, 7, 15, 18, 14, 19], [0, 1, 21, 20, 19, 13, 18, 16], [7, 8, 9, 17, 18, 13], [0, 14, 18, 17, 11, 12], [9, 10, 11, 16, 18, 15], [13, 15, 17, 16, 14], [4, 5, 13, 14, 20], [3, 4, 19, 14, 21], [1, 2, 3, 20, 14]]
theorem checkedRing5743_6571 : ReverseStar.ringCheck adjRow5743 orders5743_6571 = true := by decide +kernel
noncomputable def orders5744_6572 : Rules.Star.Rows := [[1, 2, 3, 14, 15, 16, 17, 18], [3, 4, 5, 15, 13], [5, 6, 16, 13, 14], [6, 7, 8, 19, 17, 13, 15], [13, 16, 19, 21, 20, 18], [0, 1, 13, 17, 20, 12], [8, 9, 21, 17, 16], [11, 12, 18, 17, 21], [9, 10, 11, 20, 17, 19]]
theorem checkedRing5744_6572 : ReverseStar.ringCheck adjRow5744 orders5744_6572 = true := by decide +kernel
noncomputable def orders5745_6573 : Rules.Star.Rows := [[4, 5, 6, 18, 17, 16, 15, 14], [2, 3, 4, 13, 15], [1, 2, 14, 13, 16, 19], [11, 12, 19, 15, 13, 17, 20], [13, 18, 21, 20, 16], [6, 7, 8, 21, 17, 13], [0, 1, 15, 16, 12], [10, 11, 16, 17, 21], [8, 9, 10, 20, 17, 18]]
theorem checkedRing5745_6573 : ReverseStar.ringCheck adjRow5745 orders5745_6573 = true := by decide +kernel
noncomputable def orders5750_6574 : Rules.Star.Rows := [[5, 6, 17, 16, 15, 14, 20, 21], [0, 20, 13, 15, 19, 11, 12], [13, 16, 18, 19, 14], [8, 18, 15, 13, 17], [6, 7, 8, 16, 13], [8, 9, 19, 15, 16], [9, 10, 11, 14, 15, 18], [0, 1, 22, 21, 13, 14], [3, 4, 5, 13, 20, 22], [1, 2, 3, 21, 20]]
theorem checkedRing5750_6574 : ReverseStar.ringCheck adjRow5750 orders5750_6574 = true := by decide +kernel
noncomputable def orders5751_6575 : Rules.Star.Rows := [[0, 12, 11, 17, 16, 15, 14], [0, 13, 15, 18, 19, 20, 2, 1], [8, 18, 14, 13, 16], [8, 15, 13, 17, 9], [9, 16, 13, 11, 10], [7, 22, 19, 14, 15, 8], [14, 18, 22, 21, 20], [2, 14, 19, 21, 4, 3], [4, 20, 19, 22, 6, 5], [6, 21, 19, 18, 7]]
theorem checkedRing5751_6575 : ReverseStar.ringCheck adjRow5751 orders5751_6575 = true := by decide +kernel
noncomputable def orders5752_6576 : Rules.Star.Rows := [[0, 1, 2, 22, 15, 14, 21], [13, 15, 16, 17, 18, 19, 20, 21], [4, 5, 16, 14, 13, 22], [5, 6, 7, 17, 14, 15], [7, 8, 18, 14, 16], [8, 9, 19, 14, 17], [9, 10, 20, 14, 18], [10, 11, 21, 14, 19], [0, 13, 14, 20, 11, 12], [2, 3, 4, 15, 13]]
theorem checkedRing5752_6576 : ReverseStar.ringCheck adjRow5752 orders5752_6576 = true := by decide +kernel
noncomputable def orders5753_6577 : Rules.Star.Rows := [[0, 1, 2, 17, 15, 14, 18, 19], [8, 9, 18, 13, 15, 16, 22], [13, 17, 21, 16, 14], [6, 22, 14, 15, 21], [2, 3, 4, 21, 15, 13], [9, 10, 20, 19, 13, 14], [0, 13, 18, 20, 12], [10, 11, 12, 19, 18], [4, 5, 6, 16, 15, 17], [6, 7, 8, 14, 16]]
theorem checkedRing5753_6577 : ReverseStar.ringCheck adjRow5753 orders5753_6577 = true := by decide +kernel
noncomputable def orders5754_6578 : Rules.Star.Rows := [[5, 6, 7, 16, 17, 18, 14, 15], [13, 18, 21, 19, 15], [4, 5, 13, 14, 19], [7, 8, 22, 20, 17, 13], [11, 12, 18, 13, 16, 20], [0, 1, 21, 14, 13, 17, 12], [3, 4, 15, 14, 21], [10, 11, 17, 16, 22], [1, 2, 3, 19, 14, 18], [8, 9, 10, 20, 16]]
theorem checkedRing5754_6578 : ReverseStar.ringCheck adjRow5754 orders5754_6578 = true := by decide +kernel
noncomputable def orders5755_6579 : Rules.Star.Rows := [[2, 3, 4, 15, 14, 18, 17, 16], [13, 15, 19, 21, 18], [4, 5, 19, 14, 13], [1, 2, 13, 17, 20], [10, 22, 20, 16, 13, 18], [8, 9, 10, 17, 13, 14, 21], [5, 6, 21, 14, 15], [0, 1, 16, 17, 22, 12], [6, 7, 8, 18, 14, 19], [10, 11, 12, 20, 17]]
theorem checkedRing5755_6579 : ReverseStar.ringCheck adjRow5755 orders5755_6579 = true := by decide +kernel
noncomputable def orders5756_6580 : Rules.Star.Rows := [[7, 8, 9, 15, 14, 16, 18], [13, 15, 17, 20, 21, 22, 19, 16], [9, 10, 11, 17, 14, 13], [4, 5, 18, 13, 14, 19], [11, 12, 20, 14, 15], [5, 6, 7, 13, 16], [3, 4, 16, 14, 22], [0, 21, 14, 17, 12], [0, 1, 22, 14, 20], [1, 2, 3, 19, 14, 21]]
theorem checkedRing5756_6580 : ReverseStar.ringCheck adjRow5756 orders5756_6580 = true := by decide +kernel
noncomputable def orders5757_6581 : Rules.Star.Rows := [[0, 1, 15, 14, 18, 19, 21], [6, 7, 8, 22, 18, 13, 15, 16], [1, 2, 17, 16, 14, 13], [4, 5, 6, 14, 15, 17], [2, 3, 4, 16, 15], [13, 14, 22, 20, 19], [11, 21, 13, 18, 20], [10, 11, 19, 18, 22], [0, 13, 19, 11, 12], [8, 9, 10, 20, 18, 14]]
theorem checkedRing5757_6581 : ReverseStar.ringCheck adjRow5757 orders5757_6581 = true := by decide +kernel
noncomputable def orders5758_6582 : Rules.Star.Rows := [[2, 3, 4, 21, 15, 14, 16, 22], [13, 15, 17, 20, 19, 18, 16], [6, 7, 17, 14, 13, 21], [0, 22, 13, 14, 18, 12], [7, 8, 9, 20, 14, 15], [11, 12, 16, 14, 19], [10, 11, 18, 14, 20], [9, 10, 19, 14, 17], [4, 5, 6, 15, 13], [0, 1, 2, 13, 16]]
theorem checkedRing5758_6582 : ReverseStar.ringCheck adjRow5758 orders5758_6582 = true := by decide +kernel
noncomputable def orders5759_6583 : Rules.Star.Rows := [[0, 1, 14, 15, 16, 17, 18, 12], [1, 2, 3, 19, 15, 13], [13, 14, 19, 20, 16], [6, 7, 17, 13, 15, 20], [7, 8, 22, 21, 18, 13, 16], [11, 12, 13, 17, 21], [3, 4, 5, 20, 15, 14], [5, 6, 16, 15, 19], [10, 11, 18, 17, 22], [8, 9, 10, 21, 17]]
theorem checkedRing5759_6583 : ReverseStar.ringCheck adjRow5759 orders5759_6583 = true := by decide +kernel
end DFlat.Cartwheel.Cover
