import ReverseStar
import AdjProbeRows10
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders640_526 : Rules.Star.Rows := [[8, 9, 10, 22, 15], [7, 8, 14, 22, 17], [3, 4, 5, 17, 22, 18], [5, 6, 7, 15, 22, 16], [1, 2, 3, 16, 22, 19, 20], [10, 11, 21, 20, 18, 22], [1, 18, 19, 21, 23], [11, 12, 13, 23, 20, 19], [10, 19, 18, 16, 17, 15, 14], [0, 1, 20, 21, 13]]
theorem checkedRing640_526 : ReverseStar.ringCheck adjRow640 orders640_526 = true := by decide +kernel
noncomputable def orders641_527 : Rules.Star.Rows := [[5, 6, 7, 17, 15, 16], [9, 20, 19, 16, 14, 17], [4, 5, 14, 15, 19], [7, 8, 9, 15, 14], [3, 19, 22, 23, 21], [3, 4, 16, 15, 20, 22, 18], [9, 10, 11, 22, 19, 15], [1, 2, 3, 18, 23], [11, 12, 13, 23, 18, 19, 20], [0, 1, 21, 18, 22, 13]]
theorem checkedRing641_527 : ReverseStar.ringCheck adjRow641 orders641_527 = true := by decide +kernel
noncomputable def orders642_528 : Rules.Star.Rows := [[5, 6, 7, 18, 15, 16], [9, 10, 17, 16, 14, 18], [4, 5, 14, 15, 17, 21, 19], [10, 11, 12, 21, 16, 15], [7, 8, 9, 15, 14], [4, 16, 21, 22, 20], [2, 3, 4, 19, 22], [12, 13, 23, 22, 19, 16, 17], [1, 2, 20, 19, 21, 23], [0, 1, 22, 21, 13]]
theorem checkedRing642_528 : ReverseStar.ringCheck adjRow642 orders642_528 = true := by decide +kernel
noncomputable def orders643_529 : Rules.Star.Rows := [[4, 5, 6, 18, 19, 20], [9, 10, 11, 23, 17, 16], [8, 9, 15, 17, 22, 20, 19], [13, 21, 22, 16, 15, 23], [6, 7, 8, 19, 14], [8, 16, 20, 14, 18], [3, 4, 14, 19, 16, 22], [0, 1, 22, 17, 13], [1, 2, 3, 20, 16, 17, 21], [11, 12, 13, 17, 15]]
theorem checkedRing643_529 : ReverseStar.ringCheck adjRow643 orders643_529 = true := by decide +kernel
noncomputable def orders644_530 : Rules.Star.Rows := [[10, 15, 17, 16, 20, 18], [8, 17, 14, 10, 9], [4, 20, 14, 17, 6, 5], [6, 16, 14, 15, 8, 7], [10, 14, 20, 22, 11], [3, 21, 23, 22, 20], [3, 19, 22, 18, 14, 16, 4], [1, 23, 19, 3, 2], [11, 18, 20, 19, 23, 13, 12], [0, 13, 22, 19, 21, 1]]
theorem checkedRing644_530 : ReverseStar.ringCheck adjRow644 orders644_530 = true := by decide +kernel
noncomputable def orders645_531 : Rules.Star.Rows := [[5, 6, 15, 21, 16, 17], [6, 7, 8, 22, 21, 14], [10, 11, 18, 20, 17, 14, 21], [4, 5, 14, 16, 20, 19], [11, 12, 13, 23, 20, 16], [2, 3, 4, 17, 20], [1, 2, 19, 17, 16, 18, 23], [10, 16, 14, 15, 22], [8, 9, 10, 21, 15], [0, 1, 20, 18, 13]]
theorem checkedRing645_531 : ReverseStar.ringCheck adjRow645 orders645_531 = true := by decide +kernel
noncomputable def orders646_532 : Rules.Star.Rows := [[5, 6, 21, 20, 22, 15], [3, 4, 5, 14, 22, 17, 16], [1, 2, 3, 15, 17, 23], [10, 19, 18, 23, 16, 15, 22], [12, 13, 23, 17, 19], [10, 11, 12, 18, 17], [8, 9, 22, 14, 21], [6, 7, 8, 20, 14], [9, 10, 17, 15, 14, 20], [0, 1, 16, 17, 18, 13]]
theorem checkedRing646_532 : ReverseStar.ringCheck adjRow646 orders646_532 = true := by decide +kernel
noncomputable def orders647_533 : Rules.Star.Rows := [[10, 11, 12, 21, 19, 20, 15], [8, 9, 10, 14, 20], [7, 8, 20, 18, 17], [5, 6, 7, 16, 18], [4, 5, 17, 16, 20, 19], [3, 4, 18, 20, 14, 21, 22], [8, 15, 14, 19, 18, 16], [12, 13, 23, 22, 19, 14], [1, 2, 3, 19, 21, 23], [0, 1, 22, 21, 13]]
theorem checkedRing647_533 : ReverseStar.ringCheck adjRow647 orders647_533 = true := by decide +kernel
noncomputable def orders648_534 : Rules.Star.Rows := [[7, 8, 18, 16, 17], [10, 11, 19, 20, 16, 18], [5, 17, 14, 18, 15, 20], [5, 6, 7, 14, 16], [8, 9, 10, 15, 16, 14], [11, 12, 21, 22, 20, 15], [3, 4, 5, 16, 15, 19, 22], [12, 13, 23, 22, 19], [1, 2, 3, 20, 19, 21, 23], [0, 1, 22, 21, 13]]
theorem checkedRing648_534 : ReverseStar.ringCheck adjRow648 orders648_534 = true := by decide +kernel
noncomputable def orders649_535 : Rules.Star.Rows := [[5, 6, 18, 19, 17, 15, 16], [11, 12, 13, 21, 16, 14, 17], [4, 5, 14, 15, 21, 20], [9, 10, 11, 15, 14, 19], [6, 7, 8, 19, 14], [8, 9, 17, 14, 18], [2, 3, 4, 16, 21, 23], [13, 22, 23, 20, 16, 15], [0, 1, 23, 21, 13], [1, 2, 20, 21, 22]]
theorem checkedRing649_535 : ReverseStar.ringCheck adjRow649 orders649_535 = true := by decide +kernel
noncomputable def orders650_536 : Rules.Star.Rows := [[4, 16, 15, 20, 17, 19], [6, 7, 20, 14, 16], [4, 5, 6, 15, 14], [9, 10, 11, 18, 19, 14, 20], [11, 12, 22, 19, 17], [3, 4, 14, 17, 18, 22, 21], [7, 8, 9, 17, 14, 15], [1, 2, 3, 19, 22, 23], [12, 13, 23, 21, 19, 18], [0, 1, 21, 22, 13]]
theorem checkedRing650_536 : ReverseStar.ringCheck adjRow650 orders650_536 = true := by decide +kernel
noncomputable def orders651_537 : Rules.Star.Rows := [[10, 11, 18, 16, 17, 15], [8, 9, 10, 14, 17], [5, 6, 17, 14, 18, 19], [6, 7, 8, 15, 14, 16], [11, 12, 20, 21, 19, 16, 14], [4, 5, 16, 18, 21], [12, 13, 23, 22, 21, 18], [2, 3, 4, 19, 18, 20, 22], [1, 2, 21, 20, 23], [0, 1, 22, 20, 13]]
theorem checkedRing651_537 : ReverseStar.ringCheck adjRow651 orders651_537 = true := by decide +kernel
noncomputable def orders652_538 : Rules.Star.Rows := [[7, 8, 9, 16, 15], [6, 7, 14, 16, 17, 19], [9, 10, 17, 15, 14], [10, 11, 12, 23, 19, 15, 16], [4, 5, 6, 19, 22, 21], [6, 15, 17, 23, 20, 22, 18], [0, 1, 22, 19, 23, 13], [2, 3, 4, 18, 22], [1, 2, 21, 18, 19, 20], [12, 13, 20, 19, 17]]
theorem checkedRing652_538 : ReverseStar.ringCheck adjRow652 orders652_538 = true := by decide +kernel
noncomputable def orders653_539 : Rules.Star.Rows := [[11, 16, 22, 15, 18, 17], [6, 7, 18, 14, 22, 21, 20], [11, 12, 13, 23, 22, 14], [9, 10, 11, 14, 18], [7, 8, 9, 17, 14, 15], [3, 4, 5, 20, 21], [5, 6, 15, 21, 19], [2, 3, 19, 20, 15, 22], [1, 2, 21, 15, 14, 16, 23], [0, 1, 22, 16, 13]]
theorem checkedRing653_539 : ReverseStar.ringCheck adjRow653 orders653_539 = true := by decide +kernel
noncomputable def orders654_540 : Rules.Star.Rows := [[3, 16, 15, 20, 21, 23, 19], [5, 6, 7, 20, 14, 16], [3, 4, 5, 15, 14], [9, 10, 11, 18, 22], [11, 12, 21, 22, 17], [1, 2, 3, 14, 23], [7, 8, 22, 21, 14, 15], [12, 13, 23, 14, 20, 22, 18], [8, 9, 17, 18, 21, 20], [0, 1, 19, 14, 21, 13]]
theorem checkedRing654_540 : ReverseStar.ringCheck adjRow654 orders654_540 = true := by decide +kernel
noncomputable def orders655_541 : Rules.Star.Rows := [[3, 4, 5, 21, 20, 16], [11, 12, 17, 16, 20, 22], [2, 3, 14, 20, 15, 17, 18], [12, 13, 23, 18, 16, 15], [1, 2, 16, 17, 23], [7, 8, 9, 20, 21], [9, 22, 15, 16, 14, 21, 19], [5, 6, 7, 19, 20, 14], [9, 10, 11, 15, 20], [0, 1, 18, 17, 13]]
theorem checkedRing655_541 : ReverseStar.ringCheck adjRow655 orders655_541 = true := by decide +kernel
noncomputable def orders656_542 : Rules.Star.Rows := [[1, 16, 20, 15, 17, 23, 19], [8, 9, 10, 17, 14, 20], [1, 2, 3, 21, 20, 14], [10, 11, 12, 23, 14, 15], [6, 7, 20, 21, 22], [0, 1, 14, 23, 13], [7, 8, 15, 14, 16, 21, 18], [3, 4, 22, 18, 20, 16], [4, 5, 6, 18, 21], [12, 13, 19, 14, 17]]
theorem checkedRing656_542 : ReverseStar.ringCheck adjRow656 orders656_542 = true := by decide +kernel
noncomputable def orders657_543 : Rules.Star.Rows := [[1, 2, 20, 15, 23], [12, 13, 23, 14, 20, 16], [10, 11, 12, 15, 20, 21], [4, 5, 6, 18, 22], [6, 7, 19, 22, 17], [7, 8, 9, 21, 22, 18], [2, 3, 22, 21, 16, 15, 14], [9, 10, 16, 20, 22, 19], [3, 4, 17, 18, 19, 21, 20], [0, 1, 14, 15, 13]]
theorem checkedRing657_543 : ReverseStar.ringCheck adjRow657 orders657_543 = true := by decide +kernel
noncomputable def orders658_544 : Rules.Star.Rows := [[1, 2, 21, 19, 23], [9, 10, 22, 21, 16, 17], [4, 5, 18, 17, 15, 21, 20], [7, 8, 9, 15, 16, 18], [5, 6, 7, 17, 16], [12, 13, 23, 14, 21, 22], [2, 3, 4, 16, 21], [2, 20, 16, 15, 22, 19, 14], [10, 11, 12, 19, 21, 15], [0, 1, 14, 19, 13]]
theorem checkedRing658_544 : ReverseStar.ringCheck adjRow658 orders658_544 = true := by decide +kernel
noncomputable def orders659_545 : Rules.Star.Rows := [[2, 3, 4, 15, 22, 21, 17], [4, 5, 6, 22, 14], [11, 12, 13, 19, 17, 21], [1, 2, 14, 21, 16, 19], [10, 11, 21, 20, 23], [0, 1, 17, 16, 13], [7, 8, 23, 18, 21, 22], [11, 16, 17, 14, 22, 20, 18], [6, 7, 20, 21, 14, 15], [8, 9, 10, 18, 20]]
theorem checkedRing659_545 : ReverseStar.ringCheck adjRow659 orders659_545 = true := by decide +kernel
noncomputable def orders660_546 : Rules.Star.Rows := [[9, 10, 22, 15, 16, 21], [2, 19, 16, 14, 22, 18, 20], [6, 7, 21, 14, 15, 19, 17], [4, 5, 6, 16, 19], [12, 13, 23, 20, 15, 22], [2, 3, 4, 17, 16, 15], [1, 2, 15, 18, 23], [7, 8, 9, 14, 16], [10, 11, 12, 18, 15, 14], [0, 1, 20, 18, 13]]
theorem checkedRing660_546 : ReverseStar.ringCheck adjRow660 orders660_546 = true := by decide +kernel
noncomputable def orders661_547 : Rules.Star.Rows := [[9, 16, 20, 17, 15, 19], [5, 6, 7, 19, 14, 17], [9, 10, 11, 18, 21, 20, 14], [3, 4, 5, 15, 14, 20], [11, 12, 13, 23, 22, 21, 16], [7, 8, 9, 14, 15], [2, 3, 17, 14, 16, 21], [2, 20, 16, 18, 22], [1, 2, 21, 18, 23], [0, 1, 22, 18, 13]]
theorem checkedRing661_547 : ReverseStar.ringCheck adjRow661 orders661_547 = true := by decide +kernel
noncomputable def orders662_548 : Rules.Star.Rows := [[10, 15, 22, 16, 18], [8, 20, 22, 14, 10, 9], [3, 17, 19, 18, 14, 22, 4], [1, 23, 19, 16, 3, 2], [10, 14, 16, 19, 12, 11], [12, 18, 16, 17, 23, 13], [7, 21, 22, 15, 8], [5, 22, 20, 7, 6], [4, 16, 14, 15, 20, 21, 5], [0, 13, 19, 17, 1]]
theorem checkedRing662_548 : ReverseStar.ringCheck adjRow662 orders662_548 = true := by decide +kernel
noncomputable def orders663_549 : Rules.Star.Rows := [[4, 16, 15, 20, 17, 18, 19], [6, 7, 20, 14, 16], [4, 5, 6, 15, 14], [9, 10, 18, 14, 20], [10, 11, 12, 22, 19, 14, 17], [3, 4, 14, 18, 22, 21], [7, 8, 9, 17, 14, 15], [1, 2, 3, 19, 22, 23], [12, 13, 23, 21, 19, 18], [0, 1, 21, 22, 13]]
theorem checkedRing663_549 : ReverseStar.ringCheck adjRow663 orders663_549 = true := by decide +kernel
noncomputable def orders664_550 : Rules.Star.Rows := [[8, 9, 15, 18, 17, 16], [9, 10, 11, 18, 14], [6, 7, 8, 14, 17], [5, 6, 16, 14, 18, 21], [11, 12, 19, 21, 17, 14, 15], [12, 13, 23, 22, 20, 21, 18], [2, 3, 4, 21, 19, 22], [4, 5, 17, 18, 19, 20], [1, 2, 20, 19, 23], [0, 1, 22, 19, 13]]
theorem checkedRing664_550 : ReverseStar.ringCheck adjRow664 orders664_550 = true := by decide +kernel
noncomputable def orders665_551 : Rules.Star.Rows := [[2, 3, 4, 20, 15, 21], [9, 18, 21, 14, 20, 16, 22], [5, 6, 7, 22, 15, 20], [10, 11, 12, 19, 18], [9, 10, 17, 19, 23, 21, 15], [12, 13, 23, 18, 17], [4, 5, 16, 15, 14], [1, 2, 14, 15, 18, 23], [7, 8, 9, 15, 16], [0, 1, 21, 18, 19, 13]]
theorem checkedRing665_551 : ReverseStar.ringCheck adjRow665 orders665_551 = true := by decide +kernel
noncomputable def orders666_552 : Rules.Star.Rows := [[8, 9, 10, 16, 19, 15], [6, 7, 8, 14, 19], [10, 11, 12, 21, 17, 19, 14], [4, 18, 19, 16, 21, 20], [4, 5, 6, 19, 17], [6, 15, 14, 16, 17, 18], [2, 3, 4, 17, 21, 22], [12, 13, 23, 22, 20, 17, 16], [1, 2, 20, 21, 23], [0, 1, 22, 21, 13]]
theorem checkedRing666_552 : ReverseStar.ringCheck adjRow666 orders666_552 = true := by decide +kernel
noncomputable def orders667_553 : Rules.Star.Rows := [[3, 4, 18, 20, 23, 21], [8, 9, 10, 22, 19], [11, 12, 13, 20, 19, 22], [6, 7, 8, 19, 18], [4, 5, 6, 17, 19, 20, 14], [8, 15, 22, 16, 20, 18, 17], [13, 23, 14, 18, 19, 16], [1, 2, 3, 14, 23], [10, 11, 16, 19, 15], [0, 1, 21, 14, 20, 13]]
theorem checkedRing667_553 : ReverseStar.ringCheck adjRow667 orders667_553 = true := by decide +kernel
noncomputable def orders668_554 : Rules.Star.Rows := [[9, 10, 19, 21, 16, 22], [5, 6, 7, 22, 16, 18], [2, 17, 18, 15, 22, 14, 21], [2, 3, 4, 18, 16], [4, 5, 15, 16, 17], [10, 11, 20, 21, 14], [11, 12, 13, 23, 21, 19], [1, 2, 16, 14, 19, 20, 23], [7, 8, 9, 14, 16, 15], [0, 1, 21, 20, 13]]
theorem checkedRing668_554 : ReverseStar.ringCheck adjRow668 orders668_554 = true := by decide +kernel
noncomputable def orders669_555 : Rules.Star.Rows := [[1, 2, 3, 18, 19, 21, 23], [4, 5, 6, 22, 19, 18], [11, 12, 13, 23, 21, 17], [10, 11, 16, 21, 20], [3, 4, 15, 19, 14], [8, 21, 14, 18, 15, 22], [8, 9, 10, 17, 21], [8, 20, 17, 16, 23, 14, 19], [6, 7, 8, 19, 15], [0, 1, 14, 21, 16, 13]]
theorem checkedRing669_555 : ReverseStar.ringCheck adjRow669 orders669_555 = true := by decide +kernel
noncomputable def orders670_556 : Rules.Star.Rows := [[11, 12, 21, 18, 17, 16], [8, 9, 10, 16, 17, 19], [10, 11, 14, 17, 15], [6, 19, 15, 16, 14, 18], [4, 5, 6, 17, 14, 21, 20], [6, 7, 8, 15, 17], [2, 3, 4, 18, 21, 22], [12, 13, 23, 22, 20, 18, 14], [1, 2, 20, 21, 23], [0, 1, 22, 21, 13]]
theorem checkedRing670_556 : ReverseStar.ringCheck adjRow670 orders670_556 = true := by decide +kernel
noncomputable def orders671_557 : Rules.Star.Rows := [[7, 15, 16, 18, 19, 17], [7, 8, 9, 16, 14], [9, 10, 11, 18, 14, 15], [5, 6, 7, 14, 19], [11, 12, 21, 19, 14, 16], [4, 5, 17, 14, 18, 21, 20], [2, 3, 4, 19, 21, 22], [12, 13, 23, 22, 20, 19, 18], [1, 2, 20, 21, 23], [0, 1, 22, 21, 13]]
theorem checkedRing671_557 : ReverseStar.ringCheck adjRow671 orders671_557 = true := by decide +kernel
noncomputable def orders672_558 : Rules.Star.Rows := [[9, 10, 11, 16, 15], [7, 8, 9, 14, 16, 18], [11, 17, 19, 18, 15, 14], [11, 12, 20, 19, 16], [5, 6, 7, 15, 16, 19], [4, 5, 18, 16, 17, 20, 21], [12, 13, 23, 22, 21, 19, 17], [2, 3, 4, 19, 20, 22], [1, 2, 21, 20, 23], [0, 1, 22, 20, 13]]
theorem checkedRing672_558 : ReverseStar.ringCheck adjRow672 orders672_558 = true := by decide +kernel
noncomputable def orders673_559 : Rules.Star.Rows := [[9, 16, 17, 15, 22, 19], [1, 2, 20, 23, 22, 14, 17], [9, 10, 11, 18, 17, 14], [1, 15, 14, 16, 18, 21], [11, 12, 13, 21, 17, 16], [7, 8, 9, 14, 22], [2, 3, 4, 23, 15], [0, 1, 17, 18, 13], [5, 6, 7, 19, 14, 15, 23], [4, 5, 22, 15, 20]]
theorem checkedRing673_559 : ReverseStar.ringCheck adjRow673 orders673_559 = true := by decide +kernel
noncomputable def orders674_560 : Rules.Star.Rows := [[5, 6, 7, 15, 22, 16], [7, 8, 17, 22, 14], [3, 4, 5, 14, 22], [8, 9, 19, 18, 22, 15], [2, 3, 22, 17, 19, 20, 21], [9, 10, 11, 20, 18, 17], [11, 12, 13, 23, 21, 18, 19], [1, 2, 18, 20, 23], [3, 16, 14, 15, 17, 18], [0, 1, 21, 20, 13]]
theorem checkedRing674_560 : ReverseStar.ringCheck adjRow674 orders674_560 = true := by decide +kernel
noncomputable def orders675_561 : Rules.Star.Rows := [[2, 3, 16, 22, 19, 20, 21], [7, 8, 9, 22, 16, 17], [3, 18, 17, 15, 22, 14], [5, 6, 7, 15, 16, 18], [3, 4, 5, 17, 16], [10, 11, 20, 14, 22], [11, 12, 13, 23, 21, 14, 19], [1, 2, 14, 20, 23], [9, 10, 19, 14, 16, 15], [0, 1, 21, 20, 13]]
theorem checkedRing675_561 : ReverseStar.ringCheck adjRow675 orders675_561 = true := by decide +kernel
noncomputable def orders676_562 : Rules.Star.Rows := [[6, 7, 8, 18, 16], [2, 3, 17, 18, 20, 22], [4, 5, 6, 14, 18, 17], [3, 4, 16, 18, 15], [8, 9, 20, 15, 17, 16, 14], [10, 11, 12, 21, 20], [9, 10, 19, 21, 22, 15, 18], [12, 13, 23, 22, 20, 19], [1, 2, 15, 20, 21, 23], [0, 1, 22, 21, 13]]
theorem checkedRing676_562 : ReverseStar.ringCheck adjRow676 orders676_562 = true := by decide +kernel
noncomputable def orders677_563 : Rules.Star.Rows := [[4, 5, 6, 20, 18], [10, 11, 16, 17, 19, 20, 22], [11, 12, 13, 23, 17, 15], [1, 2, 19, 15, 16, 23], [2, 3, 4, 14, 20, 19], [2, 18, 20, 15, 17], [6, 21, 22, 15, 19, 18, 14], [6, 7, 8, 22, 20], [8, 9, 10, 15, 20, 21], [0, 1, 17, 16, 13]]
theorem checkedRing677_563 : ReverseStar.ringCheck adjRow677 orders677_563 = true := by decide +kernel
noncomputable def orders678_564 : Rules.Star.Rows := [[3, 4, 20, 15, 17, 19, 22], [9, 23, 17, 14, 20, 16, 18], [5, 6, 7, 18, 15, 20], [11, 12, 19, 14, 15, 23], [7, 8, 9, 15, 16], [12, 13, 21, 22, 14, 17], [4, 5, 16, 15, 14], [0, 1, 22, 19, 13], [1, 2, 3, 14, 19, 21], [9, 10, 11, 17, 15]]
theorem checkedRing678_564 : ReverseStar.ringCheck adjRow678 orders678_564 = true := by decide +kernel
noncomputable def orders679_565 : Rules.Star.Rows := [[11, 12, 13, 15, 20, 21], [0, 1, 20, 14, 13], [2, 3, 19, 17, 21, 20], [9, 21, 16, 19, 18, 22, 23], [4, 5, 22, 17, 19], [3, 4, 18, 17, 16], [1, 2, 16, 21, 14, 15], [9, 10, 11, 14, 20, 16, 17], [5, 6, 7, 23, 17, 18], [7, 8, 9, 17, 22]]
theorem checkedRing679_565 : ReverseStar.ringCheck adjRow679 orders679_565 = true := by decide +kernel
noncomputable def orders680_566 : Rules.Star.Rows := [[11, 12, 13, 23, 18, 20], [5, 21, 22, 16, 20, 19], [9, 10, 20, 15, 22], [2, 3, 4, 19, 18], [1, 2, 17, 19, 20, 14, 23], [4, 5, 15, 20, 18, 17], [10, 11, 14, 18, 19, 15, 16], [5, 6, 7, 22, 15], [7, 8, 9, 16, 15, 21], [0, 1, 18, 14, 13]]
theorem checkedRing680_566 : ReverseStar.ringCheck adjRow680 orders680_566 = true := by decide +kernel
noncomputable def orders681_567 : Rules.Star.Rows := [[4, 5, 6, 22, 18, 16], [8, 9, 10, 17, 20, 19, 18], [3, 4, 14, 18, 19], [10, 11, 12, 20, 15], [8, 15, 19, 16, 14, 22], [3, 16, 18, 15, 20, 23, 21], [12, 13, 23, 19, 15, 17], [1, 2, 3, 19, 23], [6, 7, 8, 18, 14], [0, 1, 21, 19, 20, 13]]
theorem checkedRing681_567 : ReverseStar.ringCheck adjRow681 orders681_567 = true := by decide +kernel
noncomputable def orders682_568 : Rules.Star.Rows := [[5, 6, 7, 21, 22], [1, 2, 16, 18, 19, 20, 23], [2, 3, 22, 21, 17, 18, 15], [8, 9, 10, 18, 16, 21], [10, 19, 15, 16, 17], [10, 11, 20, 15, 18], [11, 12, 13, 23, 15, 19], [7, 8, 17, 16, 22, 14], [3, 4, 5, 14, 21, 16], [0, 1, 15, 20, 13]]
theorem checkedRing682_568 : ReverseStar.ringCheck adjRow682 orders682_568 = true := by decide +kernel
noncomputable def orders683_569 : Rules.Star.Rows := [[8, 9, 10, 18, 16, 15], [7, 8, 14, 16, 17], [12, 22, 19, 17, 15, 14, 18], [6, 7, 15, 16, 19], [10, 11, 12, 16, 14], [4, 5, 6, 17, 16, 22, 20], [3, 4, 19, 22, 23, 21], [1, 2, 3, 20, 23], [12, 13, 23, 20, 19, 16], [0, 1, 21, 20, 22, 13]]
theorem checkedRing683_569 : ReverseStar.ringCheck adjRow683 orders683_569 = true := by decide +kernel
noncomputable def orders684_570 : Rules.Star.Rows := [[11, 19, 15, 16, 17, 20, 23], [7, 16, 14, 19, 9, 8], [6, 17, 14, 15, 7], [4, 18, 20, 14, 16, 6, 5], [3, 22, 21, 20, 17, 4], [9, 15, 14, 11, 10], [13, 23, 14, 17, 18, 21], [0, 13, 20, 18, 22, 1], [1, 21, 18, 3, 2], [11, 14, 20, 13, 12]]
theorem checkedRing684_570 : ReverseStar.ringCheck adjRow684 orders684_570 = true := by decide +kernel
noncomputable def orders685_571 : Rules.Star.Rows := [[11, 20, 22, 19, 18, 21, 23], [1, 2, 22, 20, 16, 17], [11, 12, 13, 17, 15, 20], [0, 1, 15, 16, 13], [5, 6, 7, 21, 14, 19], [4, 5, 18, 14, 22], [11, 16, 15, 22, 14], [7, 8, 9, 23, 14, 18], [2, 3, 4, 19, 14, 20, 15], [9, 10, 11, 14, 21]]
theorem checkedRing685_571 : ReverseStar.ringCheck adjRow685 orders685_571 = true := by decide +kernel
noncomputable def orders686_572 : Rules.Star.Rows := [[4, 5, 17, 15, 22, 18, 16], [7, 8, 9, 22, 14, 17], [3, 4, 14, 18, 19, 20], [5, 6, 7, 15, 14], [10, 11, 21, 19, 16, 14, 22], [1, 20, 16, 18, 21, 23], [1, 2, 3, 16, 19], [11, 12, 13, 23, 19, 18], [9, 10, 18, 14, 15], [0, 1, 19, 21, 13]]
theorem checkedRing686_572 : ReverseStar.ringCheck adjRow686 orders686_572 = true := by decide +kernel
noncomputable def orders687_573 : Rules.Star.Rows := [[10, 11, 21, 18, 15, 16, 22], [3, 17, 16, 14, 18, 19], [7, 8, 22, 14, 15, 17, 20], [3, 4, 5, 20, 16, 15], [1, 19, 15, 14, 21, 23], [1, 2, 3, 15, 18], [5, 6, 7, 16, 17], [11, 12, 13, 23, 18, 14], [8, 9, 10, 14, 16], [0, 1, 18, 21, 13]]
theorem checkedRing687_573 : ReverseStar.ringCheck adjRow687 orders687_573 = true := by decide +kernel
noncomputable def orders688_574 : Rules.Star.Rows := [[3, 16, 15, 18, 17, 21], [7, 8, 20, 18, 14, 16, 19], [3, 4, 5, 19, 15, 14], [13, 23, 21, 14, 18, 22], [10, 11, 22, 17, 14, 15, 20], [5, 6, 7, 15, 16], [8, 9, 10, 18, 15], [1, 2, 3, 14, 17, 23], [11, 12, 13, 17, 18], [0, 1, 21, 17, 13]]
theorem checkedRing688_574 : ReverseStar.ringCheck adjRow688 orders688_574 = true := by decide +kernel
noncomputable def orders689_575 : Rules.Star.Rows := [[1, 2, 3, 16, 22], [10, 11, 12, 20, 19], [3, 18, 20, 21, 22, 14], [5, 6, 7, 23, 19, 18], [3, 4, 5, 17, 19, 20, 16], [9, 10, 15, 20, 18, 17, 23], [12, 21, 16, 18, 19, 15], [12, 13, 22, 16, 20], [0, 1, 14, 16, 21, 13], [7, 8, 9, 19, 17]]
theorem checkedRing689_575 : ReverseStar.ringCheck adjRow689 orders689_575 = true := by decide +kernel
noncomputable def orders690_576 : Rules.Star.Rows := [[9, 10, 11, 16, 15], [7, 8, 9, 14, 16, 18], [11, 17, 19, 18, 15, 14], [11, 12, 22, 19, 16], [5, 6, 7, 15, 16, 19], [4, 5, 18, 16, 17, 22, 20], [3, 4, 19, 22, 21], [1, 2, 3, 20, 22, 23], [12, 13, 23, 21, 20, 19, 17], [0, 1, 21, 22, 13]]
theorem checkedRing690_576 : ReverseStar.ringCheck adjRow690 orders690_576 = true := by decide +kernel
noncomputable def orders691_577 : Rules.Star.Rows := [[4, 5, 6, 21, 15, 17], [10, 11, 16, 17, 14, 21, 22], [11, 18, 19, 20, 23, 17, 15], [3, 4, 14, 15, 16, 23], [11, 12, 13, 19, 16], [0, 1, 20, 16, 18, 13], [1, 2, 23, 16, 19], [6, 7, 8, 22, 15, 14], [8, 9, 10, 15, 21], [2, 3, 17, 16, 20]]
theorem checkedRing691_577 : ReverseStar.ringCheck adjRow691 orders691_577 = true := by decide +kernel
noncomputable def orders692_578 : Rules.Star.Rows := [[11, 12, 13, 15, 16], [0, 1, 21, 16, 14, 13], [10, 11, 14, 15, 21, 19, 18], [4, 5, 6, 22, 18, 20], [10, 16, 19, 20, 17, 22, 23], [2, 3, 20, 18, 16, 21], [3, 4, 17, 18, 19], [1, 2, 19, 16, 15], [6, 7, 8, 23, 18, 17], [8, 9, 10, 18, 22]]
theorem checkedRing692_578 : ReverseStar.ringCheck adjRow692 orders692_578 = true := by decide +kernel
noncomputable def orders693_579 : Rules.Star.Rows := [[14, 17, 16, 21, 20, 23, 22], [7, 21, 15, 17, 12, 19, 18], [12, 16, 15, 14, 13], [7, 16, 19, 24, 9, 8], [11, 24, 18, 16, 12], [3, 23, 15, 21, 5, 4], [5, 20, 15, 16, 7, 6], [0, 14, 15, 23, 1], [1, 22, 15, 20, 3, 2], [9, 18, 19, 11, 10]]
theorem checkedRing693_579 : ReverseStar.ringCheck adjRow693 orders693_579 = true := by decide +kernel
noncomputable def orders694_580 : Rules.Star.Rows := [[5, 6, 7, 24, 17, 16], [5, 15, 17, 10, 18, 19, 21], [9, 10, 16, 15, 24], [10, 11, 12, 22, 19, 16], [14, 23, 20, 21, 16, 18, 22], [1, 2, 3, 21, 19, 23], [3, 4, 5, 16, 19, 20], [12, 13, 14, 19, 18], [0, 1, 20, 19, 14], [7, 8, 9, 17, 15]]
theorem checkedRing694_580 : ReverseStar.ringCheck adjRow694 orders694_580 = true := by decide +kernel
noncomputable def orders695_581 : Rules.Star.Rows := [[3, 4, 5, 16, 20], [5, 6, 23, 18, 20, 15], [11, 12, 13, 19, 21], [8, 9, 10, 20, 16, 23], [13, 14, 24, 21, 17], [3, 15, 16, 18, 10, 21, 22], [10, 11, 17, 19, 24, 22, 20], [1, 2, 3, 20, 21, 24], [6, 7, 8, 18, 16], [0, 1, 22, 21, 19, 14]]
theorem checkedRing695_581 : ReverseStar.ringCheck adjRow695 orders695_581 = true := by decide +kernel
noncomputable def orders696_582 : Rules.Star.Rows := [[8, 9, 17, 16, 20, 24, 23], [11, 12, 20, 15, 17], [9, 10, 11, 16, 15], [3, 4, 5, 19, 22], [5, 6, 21, 23, 22, 18], [12, 13, 14, 24, 15, 16], [6, 7, 8, 23, 19], [1, 2, 3, 18, 19, 23], [1, 22, 19, 21, 8, 15, 24], [0, 1, 23, 15, 20, 14]]
theorem checkedRing696_582 : ReverseStar.ringCheck adjRow696 orders696_582 = true := by decide +kernel
noncomputable def orders697_583 : Rules.Star.Rows := [[14, 15, 18, 16, 20, 17], [3, 4, 5, 15, 13, 17], [5, 6, 18, 13, 14], [8, 22, 19, 20, 13, 18], [1, 2, 3, 14, 13, 20, 23], [6, 7, 8, 16, 13, 15], [11, 20, 16, 22, 21], [11, 12, 23, 17, 13, 16, 19], [9, 10, 11, 19, 22], [8, 9, 21, 19, 16], [0, 1, 17, 20, 12]]
theorem checkedRing697_583 : ReverseStar.ringCheck adjRow697 orders697_583 = true := by decide +kernel
noncomputable def orders698_584 : Rules.Star.Rows := [[2, 3, 4, 19, 18, 22], [6, 7, 8, 15, 20], [8, 9, 10, 16, 21, 20, 14], [10, 11, 12, 23, 21, 15], [1, 22, 18, 20, 21], [13, 19, 20, 17, 22], [4, 5, 6, 20, 18, 13], [6, 14, 15, 21, 17, 18, 19], [1, 17, 20, 15, 16, 23], [1, 2, 13, 18, 17], [0, 1, 21, 16, 12]]
theorem checkedRing698_584 : ReverseStar.ringCheck adjRow698 orders698_584 = true := by decide +kernel
noncomputable def orders699_585 : Rules.Star.Rows := [[5, 6, 7, 14, 16, 18], [7, 8, 15, 16, 13], [8, 9, 19, 17, 16, 14], [2, 3, 18, 13, 14, 15, 17], [1, 2, 16, 15, 19, 20, 21], [3, 4, 5, 13, 16], [9, 10, 23, 20, 17, 15], [17, 19, 23, 22, 21], [0, 1, 17, 20, 22, 12], [11, 12, 21, 20, 23], [10, 11, 22, 20, 19]]
theorem checkedRing699_585 : ReverseStar.ringCheck adjRow699 orders699_585 = true := by decide +kernel
noncomputable def orders700_586 : Rules.Star.Rows := [[14, 17, 23, 16, 22], [7, 8, 9, 17, 13, 22], [0, 1, 18, 22, 16, 12], [11, 12, 15, 22, 13, 23], [9, 10, 23, 13, 14], [1, 2, 20, 19, 21, 22, 15], [4, 5, 6, 21, 18, 20], [2, 3, 4, 19, 18], [6, 7, 22, 18, 19], [7, 14, 13, 16, 15, 18, 21], [10, 11, 16, 13, 17]]
theorem checkedRing700_586 : ReverseStar.ringCheck adjRow700 orders700_586 = true := by decide +kernel
noncomputable def orders701_587 : Rules.Star.Rows := [[4, 5, 6, 20, 16, 19], [11, 12, 23, 21, 22, 19, 18], [9, 18, 19, 16, 17], [13, 20, 17, 15, 19], [8, 9, 15, 16, 20], [9, 10, 11, 14, 19, 15], [4, 13, 16, 15, 18, 14, 22], [6, 7, 8, 17, 16, 13], [1, 2, 3, 22, 14, 23], [3, 4, 19, 14, 21], [0, 1, 21, 14, 12]]
theorem checkedRing701_587 : ReverseStar.ringCheck adjRow701 orders701_587 = true := by decide +kernel
noncomputable def orders702_588 : Rules.Star.Rows := [[6, 7, 19, 15, 17, 20], [12, 13, 17, 14, 19, 18, 16], [10, 11, 12, 15, 18], [13, 24, 23, 22, 20, 14, 15], [8, 9, 10, 16, 15, 19], [7, 8, 18, 15, 14], [4, 5, 6, 14, 17, 22], [2, 3, 4, 22, 23], [4, 20, 17, 23, 21], [1, 2, 21, 22, 17, 24], [0, 1, 23, 17, 13]]
theorem checkedRing702_588 : ReverseStar.ringCheck adjRow702 orders702_588 = true := by decide +kernel
noncomputable def orders703_589 : Rules.Star.Rows := [[11, 12, 13, 17, 18, 23], [7, 8, 9, 16, 22], [9, 10, 11, 23, 22, 15], [0, 1, 18, 14, 13], [1, 2, 20, 23, 14, 17], [3, 4, 24, 21, 20], [2, 3, 19, 21, 22, 23, 18], [6, 22, 20, 19, 24], [6, 7, 15, 16, 23, 20, 21], [11, 14, 18, 20, 22, 16], [4, 5, 6, 21, 19]]
theorem checkedRing703_589 : ReverseStar.ringCheck adjRow703 orders703_589 = true := by decide +kernel
end DFlat.Cartwheel.Cover
