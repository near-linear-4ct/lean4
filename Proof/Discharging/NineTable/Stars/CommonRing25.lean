import ReverseStar
import AdjProbeRows25
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders1600_2519 : Rules.Star.Rows := [[9, 10, 15, 14, 12], [8, 9, 11, 14, 13], [6, 7, 8, 12, 14], [4, 5, 6, 13, 12, 11, 15, 17], [10, 18, 17, 14, 11], [1, 2, 3, 17, 18], [3, 4, 14, 15, 18, 16], [0, 1, 16, 17, 15, 10]]
theorem checkedRing1600_2519 : ReverseStar.ringCheck adjRow1600 orders1600_2519 = true := by decide +kernel
noncomputable def orders1612_2520 : Rules.Star.Rows := [[7, 13, 16, 15, 17], [5, 16, 12, 7, 6], [8, 17, 15, 10, 9], [3, 18, 19, 10, 14, 17, 12, 16], [3, 15, 12, 13, 5, 4], [7, 12, 15, 14, 8], [1, 20, 19, 15, 3, 2], [10, 15, 18, 20, 11], [0, 11, 19, 18, 1]]
theorem checkedRing1612_2520 : ReverseStar.ringCheck adjRow1612 orders1612_2520 = true := by decide +kernel
noncomputable def orders1616_2521 : Rules.Star.Rows := [[4, 5, 13, 16, 19], [5, 6, 7, 16, 12], [1, 2, 15, 17, 20], [2, 18, 16, 9, 17, 14], [7, 8, 9, 15, 18, 19, 12, 13], [9, 10, 11, 20, 14, 15], [2, 3, 19, 16, 15], [3, 4, 12, 16, 18], [0, 1, 14, 17, 11]]
theorem checkedRing1616_2521 : ReverseStar.ringCheck adjRow1616 orders1616_2521 = true := by decide +kernel
noncomputable def orders1617_2522 : Rules.Star.Rows := [[3, 4, 17, 18, 13], [2, 3, 12, 18, 14], [1, 2, 13, 18, 20], [4, 5, 6, 16, 19, 17], [6, 7, 8, 19, 15], [4, 15, 19, 9, 18, 12], [9, 10, 11, 20, 14, 13, 12, 17], [8, 9, 17, 15, 16], [0, 1, 14, 18, 11]]
theorem checkedRing1617_2522 : ReverseStar.ringCheck adjRow1617 orders1617_2522 = true := by decide +kernel
noncomputable def orders1619_2523 : Rules.Star.Rows := [[6, 14, 13, 11, 20, 19, 18, 17], [10, 11, 12, 14, 15], [6, 7, 8, 15, 13, 12], [8, 9, 10, 13, 14], [3, 4, 5, 17, 18], [5, 6, 12, 18, 16], [2, 3, 16, 17, 12, 19], [1, 2, 18, 12, 20], [0, 1, 19, 12, 11]]
theorem checkedRing1619_2523 : ReverseStar.ringCheck adjRow1619 orders1619_2523 = true := by decide +kernel
noncomputable def orders1601_2524 : Rules.Star.Rows := [[7, 8, 15, 14, 13], [3, 4, 5, 13, 14], [5, 6, 7, 11, 14, 12], [3, 12, 13, 11, 15, 16], [8, 9, 10, 18, 17, 16, 14, 11], [2, 3, 14, 15, 17], [1, 2, 16, 15, 18], [0, 1, 17, 15, 10]]
theorem checkedRing1601_2524 : ReverseStar.ringCheck adjRow1601 orders1601_2524 = true := by decide +kernel
noncomputable def orders1602_2525 : Rules.Star.Rows := [[1, 17, 14, 13, 16, 12, 15, 18], [7, 8, 15, 11, 16], [4, 5, 16, 11, 14], [3, 4, 13, 11, 17], [8, 9, 10, 18, 11, 12], [5, 6, 7, 12, 11, 13], [1, 2, 3, 14, 11], [0, 1, 11, 15, 10]]
theorem checkedRing1602_2525 : ReverseStar.ringCheck adjRow1602 orders1602_2525 = true := by decide +kernel
noncomputable def orders1603_2526 : Rules.Star.Rows := [[4, 5, 6, 14, 13], [7, 8, 9, 18, 13, 14], [4, 11, 14, 12, 18, 17, 15, 16], [6, 7, 12, 13, 11], [1, 2, 16, 13, 17], [2, 3, 4, 13, 15], [0, 1, 15, 13, 18, 10], [9, 10, 17, 13, 12]]
theorem checkedRing1603_2526 : ReverseStar.ringCheck adjRow1603 orders1603_2526 = true := by decide +kernel
noncomputable def orders1604_2527 : Rules.Star.Rows := [[5, 6, 12, 14, 13], [6, 7, 8, 17, 14, 11], [4, 5, 11, 14, 15], [10, 18, 16, 15, 13, 11, 12, 17], [3, 4, 13, 14, 16], [1, 2, 3, 15, 14, 18], [8, 9, 10, 14, 12], [0, 1, 16, 14, 10]]
theorem checkedRing1604_2527 : ReverseStar.ringCheck adjRow1604 orders1604_2527 = true := by decide +kernel
noncomputable def orders1605_2528 : Rules.Star.Rows := [[7, 8, 9, 14, 15], [4, 17, 15, 14, 11, 19, 18, 16], [9, 10, 11, 13, 15, 12], [6, 7, 12, 14, 13, 17], [2, 3, 4, 13, 18], [4, 5, 6, 15, 13], [1, 2, 16, 13, 19], [0, 1, 18, 13, 11]]
theorem checkedRing1605_2528 : ReverseStar.ringCheck adjRow1605 orders1605_2528 = true := by decide +kernel
noncomputable def orders1606_2529 : Rules.Star.Rows := [[4, 5, 17, 16, 18], [7, 8, 9, 13, 14, 19, 18, 16], [9, 10, 15, 14, 12], [1, 2, 19, 12, 13, 15], [0, 1, 14, 13, 10], [7, 12, 18, 11, 17], [5, 6, 7, 16, 11], [3, 4, 11, 16, 12, 19], [2, 3, 18, 12, 14]]
theorem checkedRing1606_2529 : ReverseStar.ringCheck adjRow1606 orders1606_2529 = true := by decide +kernel
noncomputable def orders1607_2530 : Rules.Star.Rows := [[3, 4, 12, 18, 13, 19], [4, 5, 17, 18, 11], [7, 8, 14, 15, 16, 19, 11, 18], [8, 9, 10, 15, 13], [0, 1, 16, 13, 14, 10], [1, 2, 19, 13, 15], [5, 6, 7, 18, 12], [7, 13, 11, 12, 17], [2, 3, 11, 13, 16]]
theorem checkedRing1607_2530 : ReverseStar.ringCheck adjRow1607 orders1607_2530 = true := by decide +kernel
noncomputable def orders1608_2531 : Rules.Star.Rows := [[5, 6, 7, 12, 14], [7, 8, 13, 14, 11], [8, 9, 15, 16, 17, 19, 14, 12], [4, 5, 11, 12, 13, 19], [9, 10, 18, 16, 13], [1, 2, 17, 13, 15, 18], [2, 3, 19, 13, 16], [0, 1, 16, 15, 10], [3, 4, 14, 13, 17]]
theorem checkedRing1608_2531 : ReverseStar.ringCheck adjRow1608 orders1608_2531 = true := by decide +kernel
noncomputable def orders1609_2532 : Rules.Star.Rows := [[7, 8, 9, 18, 13], [5, 6, 7, 13, 16, 14], [1, 15, 16, 12, 7, 11, 18, 19], [3, 4, 5, 12, 16, 17], [1, 2, 17, 16, 13], [12, 13, 15, 17, 14], [2, 3, 14, 16, 15], [9, 10, 19, 13, 11], [0, 1, 13, 18, 10]]
theorem checkedRing1609_2532 : ReverseStar.ringCheck adjRow1609 orders1609_2532 = true := by decide +kernel
noncomputable def orders1610_2533 : Rules.Star.Rows := [[1, 2, 3, 14, 16, 13], [5, 6, 7, 13, 16, 17], [1, 11, 16, 12, 7, 15, 18, 19], [3, 4, 17, 16, 11], [7, 8, 9, 18, 13], [11, 14, 17, 12, 13], [4, 5, 12, 16, 14], [9, 10, 19, 13, 15], [0, 1, 13, 18, 10]]
theorem checkedRing1610_2533 : ReverseStar.ringCheck adjRow1610 orders1610_2533 = true := by decide +kernel
noncomputable def orders1611_2534 : Rules.Star.Rows := [[4, 13, 18, 11, 20, 16, 15, 17], [3, 19, 18, 12, 4], [6, 15, 16, 8, 7], [6, 17, 12, 16, 14], [8, 14, 15, 12, 20, 9], [4, 12, 15, 6, 5], [0, 11, 12, 13, 19, 1], [1, 18, 13, 3, 2], [9, 16, 12, 11, 10]]
theorem checkedRing1611_2534 : ReverseStar.ringCheck adjRow1611 orders1611_2534 = true := by decide +kernel
noncomputable def orders1613_2535 : Rules.Star.Rows := [[1, 2, 20, 17, 14], [0, 1, 14, 19, 11], [1, 12, 17, 19, 13], [4, 5, 6, 16, 18, 17], [6, 7, 8, 18, 15], [4, 15, 18, 9, 19, 14, 12, 20], [8, 9, 17, 15, 16], [9, 10, 11, 13, 14, 17], [2, 3, 4, 17, 12]]
theorem checkedRing1613_2535 : ReverseStar.ringCheck adjRow1613 orders1613_2535 = true := by decide +kernel
noncomputable def orders1614_2536 : Rules.Star.Rows := [[3, 4, 5, 17, 16, 19], [7, 8, 9, 15, 14], [1, 19, 16, 7, 13, 15, 18, 20], [9, 10, 18, 14, 13], [7, 14, 19, 12, 17], [5, 6, 7, 16, 12], [10, 11, 20, 14, 15], [1, 2, 3, 12, 16, 14], [0, 1, 14, 18, 11]]
theorem checkedRing1614_2536 : ReverseStar.ringCheck adjRow1614 orders1614_2536 = true := by decide +kernel
noncomputable def orders1615_2537 : Rules.Star.Rows := [[10, 11, 20, 19, 13, 18], [7, 8, 18, 12, 19, 17], [1, 2, 15, 16, 19], [2, 3, 4, 16, 14], [4, 5, 19, 14, 15], [5, 6, 7, 13, 19], [8, 9, 10, 12, 13], [1, 14, 16, 5, 17, 13, 12, 20], [0, 1, 19, 12, 11]]
theorem checkedRing1615_2537 : ReverseStar.ringCheck adjRow1615 orders1615_2537 = true := by decide +kernel
noncomputable def orders1618_2538 : Rules.Star.Rows := [[1, 15, 13, 7, 14, 19, 18, 20], [5, 6, 7, 12, 15, 16], [7, 8, 9, 19, 12], [1, 2, 17, 16, 13, 12], [4, 5, 13, 15, 17], [2, 3, 4, 16, 15], [10, 11, 20, 12, 19], [9, 10, 18, 12, 14], [0, 1, 12, 18, 11]]
theorem checkedRing1618_2538 : ReverseStar.ringCheck adjRow1618 orders1618_2538 = true := by decide +kernel
noncomputable def orders1620_2539 : Rules.Star.Rows := [[5, 6, 7, 16, 14], [10, 11, 14, 16, 15], [5, 12, 16, 13, 11, 20, 18, 19], [8, 9, 10, 13, 16], [7, 8, 15, 13, 14, 12], [2, 3, 4, 19, 18], [1, 2, 17, 19, 14, 20], [4, 5, 14, 18, 17], [0, 1, 18, 14, 11]]
theorem checkedRing1620_2539 : ReverseStar.ringCheck adjRow1620 orders1620_2539 = true := by decide +kernel
noncomputable def orders1621_2540 : Rules.Star.Rows := [[3, 4, 5, 16, 17], [7, 8, 9, 15, 14], [6, 7, 13, 15, 18], [9, 10, 19, 18, 14, 13], [5, 6, 18, 17, 12], [1, 2, 3, 12, 16, 18], [1, 17, 16, 6, 14, 15, 19, 20], [10, 11, 20, 18, 15], [0, 1, 18, 19, 11]]
theorem checkedRing1621_2540 : ReverseStar.ringCheck adjRow1621 orders1621_2540 = true := by decide +kernel
noncomputable def orders1622_2541 : Rules.Star.Rows := [[6, 7, 8, 17, 13, 14], [10, 11, 15, 14, 12, 17], [5, 6, 12, 13, 15], [5, 14, 13, 11, 20, 19, 18, 16], [3, 4, 5, 15, 18], [8, 9, 10, 13, 12], [2, 3, 16, 15, 19], [1, 2, 18, 15, 20], [0, 1, 19, 15, 11]]
theorem checkedRing1622_2541 : ReverseStar.ringCheck adjRow1622 orders1622_2541 = true := by decide +kernel
noncomputable def orders1623_2542 : Rules.Star.Rows := [[3, 17, 15, 7, 14, 13, 12, 19], [11, 13, 18, 20, 19], [9, 18, 12, 11, 14], [7, 8, 9, 13, 11], [6, 7, 11, 17, 16], [4, 5, 6, 15, 17], [3, 4, 16, 15, 11], [9, 10, 20, 12, 13], [1, 2, 3, 11, 12, 20], [0, 1, 19, 12, 18, 10]]
theorem checkedRing1623_2542 : ReverseStar.ringCheck adjRow1623 orders1623_2542 = true := by decide +kernel
noncomputable def orders1624_2543 : Rules.Star.Rows := [[9, 10, 12, 13, 14], [6, 13, 11, 10, 20, 19, 15, 16], [6, 7, 14, 11, 12], [7, 8, 9, 11, 13], [12, 19, 18, 17, 16], [4, 5, 6, 12, 15, 17], [3, 4, 16, 15, 18], [2, 3, 17, 15, 19], [1, 2, 18, 15, 12, 20], [0, 1, 19, 12, 10]]
theorem checkedRing1624_2543 : ReverseStar.ringCheck adjRow1624 orders1624_2543 = true := by decide +kernel
noncomputable def orders1625_2544 : Rules.Star.Rows := [[9, 10, 12, 13, 14], [6, 13, 11, 10, 20, 19, 16, 15], [6, 7, 14, 11, 12], [7, 8, 9, 11, 13], [5, 6, 12, 16, 18], [12, 19, 17, 18, 15], [2, 3, 4, 18, 16, 19], [4, 5, 15, 16, 17], [1, 2, 17, 16, 12, 20], [0, 1, 19, 12, 10]]
theorem checkedRing1625_2544 : ReverseStar.ringCheck adjRow1625 orders1625_2544 = true := by decide +kernel
noncomputable def orders1626_2545 : Rules.Star.Rows := [[5, 6, 7, 20, 15], [0, 1, 16, 18, 14, 11], [11, 13, 18, 17, 19], [4, 5, 12, 20, 17], [1, 2, 3, 18, 13], [4, 15, 20, 8, 21, 19, 14, 18], [3, 4, 17, 14, 13, 16], [10, 11, 14, 17, 21], [7, 8, 17, 15, 12], [8, 9, 10, 19, 17]]
theorem checkedRing1626_2545 : ReverseStar.ringCheck adjRow1626 orders1626_2545 = true := by decide +kernel
noncomputable def orders1627_2546 : Rules.Star.Rows := [[1, 2, 16, 17, 18], [4, 5, 6, 15, 14, 13], [3, 4, 12, 14, 16], [12, 15, 17, 16, 13], [6, 7, 8, 17, 14, 12], [2, 3, 13, 14, 17, 11], [8, 9, 10, 18, 11, 16, 14, 15], [0, 1, 11, 17, 10]]
theorem checkedRing1627_2546 : ReverseStar.ringCheck adjRow1627 orders1627_2546 = true := by decide +kernel
noncomputable def orders1628_2547 : Rules.Star.Rows := [[7, 8, 15, 12, 13], [11, 15, 16, 14, 13], [5, 6, 7, 11, 12, 14], [3, 4, 5, 13, 12, 16], [8, 9, 10, 18, 17, 16, 12, 11], [2, 3, 14, 12, 15, 17], [1, 2, 16, 15, 18], [0, 1, 17, 15, 10]]
theorem checkedRing1628_2547 : ReverseStar.ringCheck adjRow1628 orders1628_2547 = true := by decide +kernel
noncomputable def orders1629_2548 : Rules.Star.Rows := [[6, 7, 13, 12, 15], [11, 13, 14, 17, 15], [7, 8, 9, 14, 12, 11], [9, 10, 18, 17, 12, 13], [5, 6, 11, 12, 17, 16], [3, 4, 5, 15, 17], [1, 2, 3, 16, 15, 12, 14, 18], [0, 1, 17, 14, 10]]
theorem checkedRing1629_2548 : ReverseStar.ringCheck adjRow1629 orders1629_2548 = true := by decide +kernel
noncomputable def orders1630_2549 : Rules.Star.Rows := [[9, 14, 13, 16, 15], [5, 16, 12, 14, 7, 6], [7, 13, 12, 9, 8], [9, 12, 16, 18, 10], [3, 17, 18, 15, 12, 13, 5, 4], [1, 19, 18, 16, 3, 2], [10, 15, 16, 17, 19, 11], [0, 11, 18, 17, 1]]
theorem checkedRing1630_2549 : ReverseStar.ringCheck adjRow1630 orders1630_2549 = true := by decide +kernel
noncomputable def orders1631_2550 : Rules.Star.Rows := [[4, 5, 6, 19, 13, 16], [8, 14, 16, 12, 19], [8, 9, 15, 16, 13], [9, 10, 11, 17, 16, 14], [3, 4, 12, 13, 14, 15, 17, 18], [0, 1, 18, 16, 15, 11], [1, 2, 3, 16, 17], [6, 7, 8, 13, 12]]
theorem checkedRing1631_2550 : ReverseStar.ringCheck adjRow1631 orders1631_2550 = true := by decide +kernel
noncomputable def orders1632_2551 : Rules.Star.Rows := [[9, 10, 11, 19, 16, 14], [1, 2, 15, 18, 14, 16], [7, 8, 9, 12, 16, 13, 18, 17], [2, 3, 4, 18, 13], [1, 13, 14, 12, 19], [5, 6, 7, 14, 18], [4, 5, 17, 14, 13, 15], [0, 1, 16, 12, 11]]
theorem checkedRing1632_2551 : ReverseStar.ringCheck adjRow1632 orders1632_2551 = true := by decide +kernel
noncomputable def orders1633_2552 : Rules.Star.Rows := [[10, 14, 13, 16, 15], [7, 17, 16, 12, 14, 8], [8, 13, 12, 10, 9], [10, 12, 16, 18, 19, 11], [3, 18, 15, 12, 13, 17, 5, 4], [5, 16, 13, 7, 6], [1, 19, 15, 16, 3, 2], [0, 11, 15, 18, 1]]
theorem checkedRing1633_2552 : ReverseStar.ringCheck adjRow1633 orders1633_2552 = true := by decide +kernel
noncomputable def orders1634_2553 : Rules.Star.Rows := [[5, 6, 7, 17, 18], [7, 8, 9, 16, 14, 17], [1, 2, 3, 18, 17, 13, 16, 19], [9, 10, 11, 19, 16], [9, 15, 19, 14, 13], [7, 13, 14, 18, 12], [3, 4, 5, 12, 17, 14], [0, 1, 14, 16, 15, 11]]
theorem checkedRing1634_2553 : ReverseStar.ringCheck adjRow1634 orders1634_2553 = true := by decide +kernel
noncomputable def orders1635_2554 : Rules.Star.Rows := [[9, 10, 11, 19, 18, 14], [2, 3, 4, 16, 18], [7, 8, 9, 12, 18, 15], [7, 14, 18, 16, 17], [4, 5, 17, 15, 18, 13], [5, 6, 7, 15, 16], [1, 2, 13, 16, 15, 14, 12, 19], [0, 1, 18, 12, 11]]
theorem checkedRing1635_2554 : ReverseStar.ringCheck adjRow1635 orders1635_2554 = true := by decide +kernel
noncomputable def orders1636_2555 : Rules.Star.Rows := [[6, 7, 8, 18, 16, 14], [1, 16, 18, 15, 19], [5, 6, 12, 16, 17], [9, 10, 11, 19, 13, 18], [1, 2, 3, 17, 14, 12, 18, 13], [3, 4, 5, 14, 16], [8, 9, 15, 13, 16, 12], [0, 1, 13, 15, 11]]
theorem checkedRing1636_2555 : ReverseStar.ringCheck adjRow1636 orders1636_2555 = true := by decide +kernel
noncomputable def orders1637_2556 : Rules.Star.Rows := [[6, 7, 8, 18, 15], [9, 10, 11, 19, 15, 18], [4, 5, 15, 16, 17], [5, 6, 12, 18, 13, 19, 16, 14], [1, 2, 17, 14, 15, 19], [2, 3, 4, 14, 16], [8, 9, 13, 15, 12], [0, 1, 16, 15, 13, 11]]
theorem checkedRing1637_2556 : ReverseStar.ringCheck adjRow1637 orders1637_2556 = true := by decide +kernel
noncomputable def orders1638_2557 : Rules.Star.Rows := [[4, 5, 6, 18, 13], [2, 3, 4, 12, 18, 17, 15, 14], [1, 2, 13, 15, 16, 19], [8, 9, 16, 14, 13, 17], [9, 10, 11, 19, 14, 15], [7, 8, 15, 13, 18], [6, 7, 17, 13, 12], [0, 1, 14, 16, 11]]
theorem checkedRing1638_2557 : ReverseStar.ringCheck adjRow1638 orders1638_2557 = true := by decide +kernel
noncomputable def orders1639_2558 : Rules.Star.Rows := [[5, 6, 7, 18, 13, 14], [3, 14, 12, 18, 16, 15], [3, 4, 5, 12, 13], [2, 3, 13, 16, 17], [9, 10, 11, 19, 17, 15, 13, 18], [1, 2, 15, 16, 19], [7, 8, 9, 16, 13, 12], [0, 1, 17, 16, 11]]
theorem checkedRing1639_2558 : ReverseStar.ringCheck adjRow1639 orders1639_2558 = true := by decide +kernel
noncomputable def orders1640_2559 : Rules.Star.Rows := [[4, 5, 6, 14, 13], [3, 4, 12, 14, 15, 16, 18, 17], [6, 7, 15, 13, 12], [7, 8, 16, 13, 14], [8, 9, 10, 18, 13, 15], [1, 2, 3, 13, 18, 19], [10, 11, 19, 17, 13, 16], [0, 1, 17, 18, 11]]
theorem checkedRing1640_2559 : ReverseStar.ringCheck adjRow1640 orders1640_2559 = true := by decide +kernel
noncomputable def orders1641_2560 : Rules.Star.Rows := [[5, 13, 17, 14, 15, 19, 16, 18], [5, 6, 7, 17, 12], [8, 9, 15, 12, 17], [9, 10, 11, 19, 12, 14], [1, 2, 3, 18, 12, 19], [7, 8, 14, 12, 13], [3, 4, 5, 12, 16], [0, 1, 16, 12, 15, 11]]
theorem checkedRing1641_2560 : ReverseStar.ringCheck adjRow1641 orders1641_2560 = true := by decide +kernel
noncomputable def orders1642_2561 : Rules.Star.Rows := [[8, 9, 13, 15, 14, 18], [9, 10, 11, 19, 15, 12], [5, 6, 18, 12, 15, 17], [1, 2, 16, 17, 14, 12, 13, 19], [2, 3, 4, 17, 15], [4, 5, 14, 15, 16], [6, 7, 8, 12, 14], [0, 1, 15, 13, 11]]
theorem checkedRing1642_2561 : ReverseStar.ringCheck adjRow1642 orders1642_2561 = true := by decide +kernel
noncomputable def orders1643_2562 : Rules.Star.Rows := [[5, 6, 7, 14, 13], [3, 4, 5, 12, 14, 16, 15, 17], [7, 8, 16, 13, 12], [11, 19, 17, 13, 16, 18], [8, 9, 18, 15, 13, 14], [1, 2, 3, 13, 15, 19], [9, 10, 11, 15, 16], [0, 1, 17, 15, 11]]
theorem checkedRing1643_2562 : ReverseStar.ringCheck adjRow1643 orders1643_2562 = true := by decide +kernel
noncomputable def orders1644_2563 : Rules.Star.Rows := [[7, 8, 15, 18, 13], [5, 6, 7, 12, 18], [1, 16, 18, 15, 17, 19], [8, 9, 17, 14, 18, 12], [1, 2, 3, 18, 14], [9, 10, 11, 19, 14, 15], [3, 4, 5, 13, 12, 15, 14, 16], [0, 1, 14, 17, 11]]
theorem checkedRing1644_2563 : ReverseStar.ringCheck adjRow1644 orders1644_2563 = true := by decide +kernel
noncomputable def orders1645_2564 : Rules.Star.Rows := [[10, 11, 16, 15, 13], [8, 9, 10, 12, 15], [3, 4, 18, 15, 16, 17], [6, 7, 8, 13, 12, 16, 14, 18], [11, 19, 17, 14, 15, 12], [1, 2, 3, 14, 16, 19], [4, 5, 6, 15, 14], [0, 1, 17, 16, 11]]
theorem checkedRing1645_2564 : ReverseStar.ringCheck adjRow1645 orders1645_2564 = true := by decide +kernel
noncomputable def orders1646_2565 : Rules.Star.Rows := [[9, 10, 18, 16, 15], [4, 5, 6, 14, 16], [6, 7, 15, 16, 13], [7, 8, 9, 12, 16, 14], [3, 4, 13, 14, 15, 12, 18, 17], [1, 2, 3, 16, 18, 19], [10, 11, 19, 17, 16, 12], [0, 1, 17, 18, 11]]
theorem checkedRing1646_2565 : ReverseStar.ringCheck adjRow1646 orders1646_2565 = true := by decide +kernel
noncomputable def orders1647_2566 : Rules.Star.Rows := [[8, 9, 14, 15, 13], [6, 7, 8, 12, 15, 17], [9, 10, 11, 19, 18, 16, 15, 12], [4, 17, 13, 12, 14, 16], [2, 3, 4, 15, 14, 18], [4, 5, 6, 13, 15], [1, 2, 16, 14, 19], [0, 1, 18, 14, 11]]
theorem checkedRing1647_2566 : ReverseStar.ringCheck adjRow1647 orders1647_2566 = true := by decide +kernel
noncomputable def orders1648_2567 : Rules.Star.Rows := [[6, 7, 8, 13, 14], [8, 18, 15, 16, 14, 12], [5, 6, 12, 13, 16, 17], [10, 11, 19, 16, 13, 18], [1, 2, 3, 17, 14, 13, 15, 19], [3, 4, 5, 14, 16], [8, 9, 10, 15, 13], [0, 1, 16, 15, 11]]
theorem checkedRing1648_2567 : ReverseStar.ringCheck adjRow1648 orders1648_2567 = true := by decide +kernel
noncomputable def orders1649_2568 : Rules.Star.Rows := [[0, 1, 18, 16, 11], [5, 6, 17, 18, 14], [3, 4, 5, 13, 18, 19], [7, 8, 9, 16, 18, 17], [9, 10, 11, 12, 18, 15], [6, 7, 15, 18, 13], [1, 19, 14, 13, 17, 15, 16, 12], [1, 2, 3, 14, 18]]
theorem checkedRing1649_2568 : ReverseStar.ringCheck adjRow1649 orders1649_2568 = true := by decide +kernel
noncomputable def orders1650_2569 : Rules.Star.Rows := [[1, 2, 3, 12, 18, 14, 13, 19], [3, 4, 5, 17, 18, 11], [11, 14, 16, 15, 19], [7, 16, 13, 11, 18], [8, 9, 10, 19, 13, 16], [7, 8, 15, 13, 14], [5, 6, 7, 18, 12], [7, 14, 11, 12, 17], [0, 1, 11, 13, 15, 10]]
theorem checkedRing1650_2569 : ReverseStar.ringCheck adjRow1650 orders1650_2569 = true := by decide +kernel
noncomputable def orders1651_2570 : Rules.Star.Rows := [[2, 3, 4, 15, 13, 17, 16, 18], [5, 6, 14, 13, 15], [11, 15, 12, 14, 17], [6, 7, 8, 17, 13, 12], [4, 5, 12, 13, 11], [9, 10, 19, 18, 11, 17], [8, 9, 16, 11, 13, 14], [1, 2, 11, 16, 19], [0, 1, 18, 16, 10]]
theorem checkedRing1651_2570 : ReverseStar.ringCheck adjRow1651 orders1651_2570 = true := by decide +kernel
noncomputable def orders1652_2571 : Rules.Star.Rows := [[6, 7, 12, 13, 14], [7, 8, 15, 13, 11], [11, 12, 15, 17, 14], [4, 5, 6, 11, 13, 17], [8, 9, 16, 17, 13, 12], [9, 10, 19, 18, 17, 15], [2, 3, 4, 14, 13, 15, 16, 18], [1, 2, 17, 16, 19], [0, 1, 18, 16, 10]]
theorem checkedRing1652_2571 : ReverseStar.ringCheck adjRow1652 orders1652_2571 = true := by decide +kernel
noncomputable def orders1653_2572 : Rules.Star.Rows := [[15, 16, 19, 17, 18], [5, 6, 7, 13, 14], [7, 8, 16, 14, 12], [4, 5, 12, 13, 16, 15], [4, 14, 16, 11, 18], [8, 9, 10, 19, 11, 15, 14, 13], [1, 2, 3, 18, 11, 19], [3, 4, 15, 11, 17], [0, 1, 17, 11, 16, 10]]
theorem checkedRing1653_2572 : ReverseStar.ringCheck adjRow1653 orders1653_2572 = true := by decide +kernel
noncomputable def orders1654_2573 : Rules.Star.Rows := [[5, 6, 7, 18, 17, 16], [8, 15, 13, 17, 18], [1, 2, 14, 16, 17, 12, 15, 19], [2, 3, 4, 16, 13], [8, 9, 10, 19, 13, 12], [4, 5, 11, 17, 13, 14], [11, 18, 12, 13, 16], [7, 8, 12, 17, 11], [0, 1, 13, 15, 10]]
theorem checkedRing1654_2573 : ReverseStar.ringCheck adjRow1654 orders1654_2573 = true := by decide +kernel
noncomputable def orders1655_2574 : Rules.Star.Rows := [[8, 9, 10, 19, 15], [13, 16, 18, 17, 15], [2, 16, 12, 15, 14], [1, 2, 13, 15, 19], [7, 8, 11, 19, 14, 13, 12, 17], [2, 3, 18, 12, 13], [5, 6, 7, 15, 12, 18], [3, 4, 5, 17, 12, 16], [0, 1, 14, 15, 11, 10]]
theorem checkedRing1655_2574 : ReverseStar.ringCheck adjRow1655 orders1655_2574 = true := by decide +kernel
noncomputable def orders1656_2575 : Rules.Star.Rows := [[7, 8, 12, 13, 19, 17, 15, 18], [8, 9, 10, 13, 11], [0, 1, 19, 11, 12, 10], [3, 4, 16, 15, 17], [11, 17, 14, 16, 18], [4, 5, 18, 15, 14], [2, 3, 14, 15, 11, 19], [5, 6, 7, 11, 15, 16], [1, 2, 17, 11, 13]]
theorem checkedRing1656_2575 : ReverseStar.ringCheck adjRow1656 orders1656_2575 = true := by decide +kernel
noncomputable def orders1657_2576 : Rules.Star.Rows := [[7, 8, 15, 16, 19, 13, 12, 18], [11, 13, 14, 17, 18], [2, 3, 14, 12, 11, 19], [3, 4, 5, 17, 12, 13], [8, 9, 10, 16, 11], [0, 1, 19, 11, 15, 10], [5, 6, 18, 12, 14], [6, 7, 11, 12, 17], [1, 2, 13, 11, 16]]
theorem checkedRing1657_2576 : ReverseStar.ringCheck adjRow1657 orders1657_2576 = true := by decide +kernel
noncomputable def orders1658_2577 : Rules.Star.Rows := [[9, 16, 17, 13, 20], [6, 7, 20, 12, 17, 14], [4, 5, 6, 13, 17], [1, 2, 17, 16, 19, 18], [9, 19, 15, 17, 12], [2, 3, 4, 14, 13, 12, 16, 15], [0, 1, 15, 19, 11], [9, 10, 11, 18, 15, 16], [7, 8, 9, 12, 13]]
theorem checkedRing1658_2577 : ReverseStar.ringCheck adjRow1658 orders1658_2577 = true := by decide +kernel
noncomputable def orders1659_2578 : Rules.Star.Rows := [[6, 13, 14, 19, 18], [6, 7, 15, 16, 14, 12], [1, 2, 19, 12, 13, 16, 17, 20], [7, 8, 9, 16, 13], [9, 17, 14, 13, 15], [9, 10, 11, 20, 14, 16], [4, 5, 6, 12, 19], [2, 3, 4, 18, 12, 14], [0, 1, 14, 17, 11]]
theorem checkedRing1659_2578 : ReverseStar.ringCheck adjRow1659 orders1659_2578 = true := by decide +kernel
noncomputable def orders1660_2579 : Rules.Star.Rows := [[11, 13, 14, 15, 20], [11, 18, 19, 16, 14, 12], [4, 5, 6, 17, 15, 12, 13, 16], [8, 9, 20, 12, 14, 17], [3, 4, 14, 13, 19], [6, 7, 8, 15, 14], [0, 1, 19, 13, 11], [1, 2, 3, 16, 13, 18], [9, 10, 11, 12, 15]]
theorem checkedRing1660_2579 : ReverseStar.ringCheck adjRow1660 orders1660_2579 = true := by decide +kernel
noncomputable def orders1661_2580 : Rules.Star.Rows := [[5, 6, 7, 16, 17], [0, 1, 19, 14, 11], [9, 10, 11, 13, 19, 15], [9, 14, 19, 16, 20], [7, 20, 15, 19, 17, 12], [4, 5, 12, 16, 19, 18], [2, 3, 4, 17, 19], [1, 2, 18, 17, 16, 15, 14, 13], [7, 8, 9, 15, 16]]
theorem checkedRing1661_2580 : ReverseStar.ringCheck adjRow1661 orders1661_2580 = true := by decide +kernel
noncomputable def orders1662_2581 : Rules.Star.Rows := [[4, 5, 17, 16, 19], [7, 8, 9, 14, 15, 18, 19, 16], [9, 10, 11, 20, 15, 13], [1, 18, 13, 14, 20], [7, 13, 19, 12, 17], [5, 6, 7, 16, 12], [1, 2, 3, 19, 13, 15], [3, 4, 12, 16, 13, 18], [0, 1, 15, 14, 11]]
theorem checkedRing1662_2581 : ReverseStar.ringCheck adjRow1662 orders1662_2581 = true := by decide +kernel
noncomputable def orders1663_2582 : Rules.Star.Rows := [[1, 13, 18, 17, 20], [1, 2, 3, 15, 14, 19, 18, 12], [6, 7, 19, 13, 15, 16], [3, 4, 16, 14, 13], [4, 5, 6, 14, 15], [9, 10, 11, 20, 12, 18], [8, 9, 17, 12, 13, 19], [7, 8, 18, 13, 14], [0, 1, 12, 17, 11]]
theorem checkedRing1663_2582 : ReverseStar.ringCheck adjRow1663 orders1663_2582 = true := by decide +kernel
end DFlat.Cartwheel.Cover
