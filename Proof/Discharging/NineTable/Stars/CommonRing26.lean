import ReverseStar
import AdjProbeRows26
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders1664_2583 : Rules.Star.Rows := [[3, 4, 14, 13, 17, 20, 15, 16], [6, 7, 17, 12, 14], [4, 5, 6, 13, 12], [10, 11, 18, 16, 12, 20], [3, 12, 15, 18, 19], [7, 8, 9, 20, 12, 13], [0, 1, 19, 16, 15, 11], [1, 2, 3, 16, 18], [9, 10, 15, 12, 17]]
theorem checkedRing1664_2583 : ReverseStar.ringCheck adjRow1664 orders1664_2583 = true := by decide +kernel
noncomputable def orders1665_2584 : Rules.Star.Rows := [[7, 8, 16, 13, 19], [1, 2, 20, 15, 19, 12, 16, 17], [0, 1, 17, 18, 11], [4, 5, 6, 19, 13, 20], [8, 9, 18, 17, 13, 12], [1, 13, 16, 18, 14], [9, 10, 11, 14, 17, 16], [6, 7, 12, 13, 15], [2, 3, 4, 15, 13]]
theorem checkedRing1665_2584 : ReverseStar.ringCheck adjRow1665 orders1665_2584 = true := by decide +kernel
noncomputable def orders1666_2585 : Rules.Star.Rows := [[2, 3, 17, 16, 19, 20], [7, 8, 9, 14, 19], [9, 10, 11, 15, 19, 13], [0, 1, 20, 19, 14, 11], [6, 19, 12, 17, 18], [3, 4, 18, 16, 12], [4, 5, 6, 16, 17], [6, 7, 13, 14, 15, 20, 12, 16], [1, 2, 12, 19, 15]]
theorem checkedRing1666_2585 : ReverseStar.ringCheck adjRow1666 orders1666_2585 = true := by decide +kernel
noncomputable def orders1667_2586 : Rules.Star.Rows := [[8, 9, 17, 16, 15, 14, 13, 18], [4, 5, 19, 18, 12, 14], [3, 4, 13, 12, 15], [2, 3, 14, 12, 16], [1, 2, 15, 12, 17, 20], [9, 10, 11, 20, 16, 12], [7, 8, 12, 13, 19], [5, 6, 7, 18, 13], [0, 1, 16, 17, 11]]
theorem checkedRing1667_2586 : ReverseStar.ringCheck adjRow1667 orders1667_2586 = true := by decide +kernel
noncomputable def orders1668_2587 : Rules.Star.Rows := [[7, 8, 16, 14, 13], [5, 6, 7, 12, 14], [4, 5, 13, 12, 16, 20, 18, 15], [3, 4, 14, 18, 19, 17], [8, 9, 20, 14, 12], [1, 2, 3, 15, 19], [11, 19, 15, 14, 20], [0, 1, 17, 15, 18, 11], [9, 10, 11, 18, 14, 16]]
theorem checkedRing1668_2587 : ReverseStar.ringCheck adjRow1668 orders1668_2587 = true := by decide +kernel
noncomputable def orders1669_2588 : Rules.Star.Rows := [[9, 14, 17, 19, 18], [1, 19, 17, 3, 2], [7, 15, 17, 12, 9, 8], [6, 16, 17, 14, 7], [4, 17, 15, 6, 5], [3, 13, 19, 12, 14, 15, 16, 4], [9, 12, 19, 20, 11, 10], [1, 20, 18, 12, 17, 13], [0, 11, 18, 19, 1]]
theorem checkedRing1669_2588 : ReverseStar.ringCheck adjRow1669 orders1669_2588 = true := by decide +kernel
noncomputable def orders1670_2589 : Rules.Star.Rows := [[10, 11, 17, 14, 15], [7, 8, 15, 14, 19], [4, 5, 19, 13, 15, 12, 17, 16], [8, 9, 10, 12, 14, 13], [3, 4, 14, 17, 18], [11, 20, 18, 16, 14, 12], [1, 2, 3, 16, 17, 20], [5, 6, 7, 13, 14], [0, 1, 18, 17, 11]]
theorem checkedRing1670_2589 : ReverseStar.ringCheck adjRow1670 orders1670_2589 = true := by decide +kernel
noncomputable def orders1671_2590 : Rules.Star.Rows := [[5, 6, 7, 13, 16], [7, 8, 18, 19, 17, 15, 16, 12], [9, 10, 11, 20, 19, 18], [2, 3, 16, 13, 17], [3, 4, 5, 12, 13, 15], [1, 2, 15, 13, 19], [8, 9, 14, 19, 13], [1, 17, 13, 18, 14, 20], [0, 1, 19, 14, 11]]
theorem checkedRing1671_2590 : ReverseStar.ringCheck adjRow1671 orders1671_2590 = true := by decide +kernel
noncomputable def orders1672_2591 : Rules.Star.Rows := [[9, 10, 11, 14, 16], [11, 12, 15, 16, 13], [7, 16, 14, 12, 21, 19, 20, 17], [7, 8, 9, 13, 14, 15], [5, 6, 7, 15, 20], [2, 3, 4, 20, 19], [1, 2, 18, 20, 15, 21], [4, 5, 17, 15, 19, 18], [0, 1, 19, 15, 12]]
theorem checkedRing1672_2591 : ReverseStar.ringCheck adjRow1672 orders1672_2591 = true := by decide +kernel
noncomputable def orders1673_2592 : Rules.Star.Rows := [[9, 10, 11, 16, 15], [7, 8, 15, 16, 18], [8, 9, 13, 16, 14], [5, 18, 14, 15, 13, 11, 20, 17], [3, 4, 5, 16, 20, 19], [5, 6, 7, 14, 16], [1, 2, 3, 17, 20, 21], [11, 12, 21, 19, 17, 16], [0, 1, 19, 20, 12]]
theorem checkedRing1673_2592 : ReverseStar.ringCheck adjRow1673 orders1673_2592 = true := by decide +kernel
noncomputable def orders1674_2593 : Rules.Star.Rows := [[5, 6, 7, 15, 13], [5, 12, 15, 16, 11, 19, 17, 18], [7, 8, 9, 16, 15], [7, 14, 16, 13, 12], [9, 10, 11, 13, 15, 14], [13, 19, 21, 20, 18], [3, 4, 5, 13, 17, 20], [0, 1, 21, 17, 13, 11], [2, 3, 18, 17, 21], [1, 2, 20, 17, 19]]
theorem checkedRing1674_2593 : ReverseStar.ringCheck adjRow1674 orders1674_2593 = true := by decide +kernel
noncomputable def orders1675_2594 : Rules.Star.Rows := [[10, 16, 17, 15, 19], [4, 14, 18, 6, 5], [3, 17, 18, 13, 4], [12, 17, 20, 21, 19], [8, 17, 12, 10, 9], [3, 20, 15, 12, 16, 8, 18, 14], [6, 13, 14, 17, 8, 7], [10, 12, 15, 21, 11], [1, 21, 15, 17, 3, 2], [0, 11, 19, 15, 20, 1]]
theorem checkedRing1675_2594 : ReverseStar.ringCheck adjRow1675 orders1675_2594 = true := by decide +kernel
noncomputable def orders1676_2595 : Rules.Star.Rows := [[1, 2, 16, 15, 21], [16, 18, 17, 20, 19], [2, 3, 4, 18, 16], [9, 10, 11, 21, 12, 16], [2, 14, 18, 13, 19, 9, 15, 12], [4, 5, 20, 13, 18], [4, 17, 13, 16, 14], [7, 8, 9, 16, 13, 20], [5, 6, 7, 19, 13, 17], [0, 1, 12, 15, 11]]
theorem checkedRing1676_2595 : ReverseStar.ringCheck adjRow1676 orders1676_2595 = true := by decide +kernel
noncomputable def orders1677_2596 : Rules.Star.Rows := [[9, 10, 11, 14, 17], [4, 5, 19, 16, 18], [11, 21, 20, 15, 17, 12], [3, 18, 17, 14, 20], [7, 17, 18, 13, 19], [7, 8, 9, 12, 14, 15, 18, 16], [3, 4, 13, 16, 17, 15], [5, 6, 7, 16, 13], [1, 2, 3, 15, 14, 21], [0, 1, 20, 14, 11]]
theorem checkedRing1677_2596 : ReverseStar.ringCheck adjRow1677 orders1677_2596 = true := by decide +kernel
noncomputable def orders1678_2597 : Rules.Star.Rows := [[1, 2, 21, 19, 20], [0, 1, 20, 16, 18, 11], [5, 6, 7, 17, 20], [8, 9, 18, 16, 17], [13, 20, 17, 15, 18], [7, 8, 15, 16, 20, 14], [9, 10, 11, 13, 16, 15], [4, 5, 20, 12, 21], [1, 12, 19, 5, 14, 17, 16, 13], [2, 3, 4, 19, 12]]
theorem checkedRing1678_2597 : ReverseStar.ringCheck adjRow1678 orders1678_2597 = true := by decide +kernel
noncomputable def orders1679_2598 : Rules.Star.Rows := [[6, 15, 14, 11, 21, 18, 16, 17], [8, 9, 10, 14, 15], [10, 11, 12, 15, 13], [6, 7, 8, 13, 14, 12], [12, 18, 20, 19, 17], [4, 5, 6, 12, 16, 19], [1, 2, 20, 16, 12, 21], [3, 4, 17, 16, 20], [2, 3, 19, 16, 18], [0, 1, 18, 12, 11]]
theorem checkedRing1679_2598 : ReverseStar.ringCheck adjRow1679 orders1679_2598 = true := by decide +kernel
noncomputable def orders1680_2599 : Rules.Star.Rows := [[6, 7, 8, 18, 17, 15], [4, 16, 17, 18, 21, 11, 19, 14], [3, 4, 13, 19, 20], [5, 6, 12, 17, 16], [4, 5, 15, 17, 13], [12, 18, 13, 16, 15], [8, 9, 21, 13, 17, 12], [0, 1, 20, 14, 13, 11], [1, 2, 3, 14, 19], [9, 10, 11, 13, 18]]
theorem checkedRing1680_2599 : ReverseStar.ringCheck adjRow1680 orders1680_2599 = true := by decide +kernel
noncomputable def orders1681_2600 : Rules.Star.Rows := [[6, 7, 17, 16, 15], [5, 15, 16, 14, 11, 21, 20, 19], [9, 10, 11, 13, 16, 17], [5, 6, 12, 16, 13], [12, 17, 14, 13, 15], [7, 8, 9, 14, 16, 12], [2, 3, 4, 19, 20], [4, 5, 13, 20, 18], [1, 2, 18, 19, 13, 21], [0, 1, 20, 13, 11]]
theorem checkedRing1681_2600 : ReverseStar.ringCheck adjRow1681 orders1681_2600 = true := by decide +kernel
noncomputable def orders1682_2601 : Rules.Star.Rows := [[6, 15, 14, 11, 19, 18, 16, 17], [8, 9, 10, 14, 15], [10, 11, 12, 15, 13], [6, 7, 8, 13, 14, 12], [3, 4, 17, 12, 18, 20], [4, 5, 6, 12, 16], [12, 19, 21, 20, 16], [0, 1, 21, 18, 12, 11], [2, 3, 16, 18, 21], [1, 2, 20, 18, 19]]
theorem checkedRing1682_2601 : ReverseStar.ringCheck adjRow1682 orders1682_2601 = true := by decide +kernel
noncomputable def orders1683_2602 : Rules.Star.Rows := [[5, 6, 7, 15, 16], [8, 9, 10, 14, 15], [10, 11, 16, 15, 13], [7, 8, 13, 14, 16, 12], [5, 12, 15, 14, 11, 19, 17, 18], [16, 19, 21, 20, 18], [3, 4, 5, 16, 17, 20], [0, 1, 21, 17, 16, 11], [2, 3, 18, 17, 21], [1, 2, 20, 17, 19]]
theorem checkedRing1683_2602 : ReverseStar.ringCheck adjRow1683 orders1683_2602 = true := by decide +kernel
noncomputable def orders1684_2603 : Rules.Star.Rows := [[6, 7, 8, 20, 16], [9, 10, 11, 21, 19, 15], [1, 2, 18, 19, 21], [3, 17, 16, 20, 9, 13, 19, 18], [5, 6, 12, 20, 15, 17], [3, 4, 5, 16, 15], [2, 3, 15, 19, 14], [13, 21, 14, 18, 15], [8, 9, 15, 16, 12], [0, 1, 14, 19, 13, 11]]
theorem checkedRing1684_2603 : ReverseStar.ringCheck adjRow1684 orders1684_2603 = true := by decide +kernel
noncomputable def orders1685_2604 : Rules.Star.Rows := [[8, 9, 16, 15, 18], [5, 6, 7, 19, 21], [11, 17, 18, 13, 16], [9, 10, 11, 15, 13], [11, 12, 22, 20, 18, 15], [3, 21, 19, 8, 13, 15, 17, 20], [7, 8, 18, 21, 14], [1, 2, 3, 18, 17, 22], [3, 4, 5, 14, 19, 18], [0, 1, 20, 17, 12]]
theorem checkedRing1685_2604 : ReverseStar.ringCheck adjRow1685 orders1685_2604 = true := by decide +kernel
noncomputable def orders1686_2605 : Rules.Star.Rows := [[6, 7, 18, 19, 22], [0, 1, 20, 15, 12], [10, 11, 12, 14, 20, 21], [7, 8, 9, 21, 18], [1, 2, 3, 18, 20], [3, 19, 13, 7, 16, 21, 20, 17], [3, 4, 22, 13, 18], [1, 17, 18, 21, 15, 14], [9, 10, 15, 20, 18, 16], [4, 5, 6, 13, 19]]
theorem checkedRing1686_2605 : ReverseStar.ringCheck adjRow1686 orders1686_2605 = true := by decide +kernel
noncomputable def orders1687_2606 : Rules.Star.Rows := [[9, 10, 11, 19, 16, 14], [7, 8, 9, 13, 16], [6, 16, 19, 12, 22, 21, 20, 17], [6, 7, 14, 13, 19, 15], [5, 6, 15, 20, 18], [3, 4, 5, 17, 20], [11, 12, 15, 16, 13], [2, 3, 18, 17, 15, 21], [1, 2, 20, 15, 22], [0, 1, 21, 15, 12]]
theorem checkedRing1687_2606 : ReverseStar.ringCheck adjRow1687 orders1687_2606 = true := by decide +kernel
noncomputable def orders1688_2607 : Rules.Star.Rows := [[1, 19, 21, 7, 15, 14, 16, 22], [4, 16, 13, 15, 5], [5, 14, 13, 7, 6], [3, 22, 13, 14, 4], [9, 20, 21, 18, 11, 10], [11, 17, 21, 19, 12], [0, 12, 18, 21, 13, 1], [7, 21, 17, 9, 8], [7, 13, 19, 18, 17, 20], [1, 13, 16, 3, 2]]
theorem checkedRing1688_2607 : ReverseStar.ringCheck adjRow1688 orders1688_2607 = true := by decide +kernel
noncomputable def orders1689_2608 : Rules.Star.Rows := [[9, 17, 15, 16, 21], [1, 2, 23, 22, 17], [5, 6, 16, 13, 17, 22], [6, 7, 21, 13, 15], [1, 14, 22, 15, 13, 9, 18, 20], [9, 10, 19, 20, 17], [10, 11, 12, 20, 18], [0, 1, 17, 18, 19, 12], [7, 8, 9, 13, 16], [4, 5, 15, 17, 14, 23], [2, 3, 4, 22, 14]]
theorem checkedRing1689_2608 : ReverseStar.ringCheck adjRow1689 orders1689_2608 = true := by decide +kernel
noncomputable def orders1690_2609 : Rules.Star.Rows := [[7, 8, 16, 18, 19], [0, 1, 18, 17, 12], [3, 4, 5, 19, 18, 20], [8, 9, 10, 17, 18, 13], [10, 11, 12, 14, 18, 16], [1, 20, 15, 19, 13, 16, 17, 14], [5, 6, 7, 13, 18, 15], [1, 2, 3, 15, 18]]
theorem checkedRing1690_2609 : ReverseStar.ringCheck adjRow1690 orders1690_2609 = true := by decide +kernel
noncomputable def orders1691_2610 : Rules.Star.Rows := [[4, 14, 13, 12, 16], [11, 13, 15, 18, 16], [11, 14, 17, 15, 12], [4, 5, 6, 17, 13, 11], [8, 9, 10, 19, 18, 12, 13, 17], [2, 3, 4, 11, 12, 18], [6, 7, 8, 15, 13, 14], [1, 2, 16, 12, 15, 19], [0, 1, 18, 15, 10]]
theorem checkedRing1691_2610 : ReverseStar.ringCheck adjRow1691 orders1691_2610 = true := by decide +kernel
noncomputable def orders1692_2611 : Rules.Star.Rows := [[8, 9, 10, 17, 13], [6, 7, 8, 12, 17, 15, 16, 14], [4, 5, 6, 13, 16], [13, 17, 20, 18, 19, 16], [3, 4, 14, 13, 15, 19], [10, 20, 15, 13, 12], [0, 1, 19, 15, 20, 11], [1, 2, 3, 16, 15, 18], [10, 11, 18, 15, 17]]
theorem checkedRing1692_2611 : ReverseStar.ringCheck adjRow1692 orders1692_2611 = true := by decide +kernel
noncomputable def orders1693_2612 : Rules.Star.Rows := [[5, 6, 7, 16, 14, 13], [4, 5, 12, 14, 17], [12, 16, 15, 17, 13], [9, 10, 11, 20, 19, 17, 14, 16], [7, 8, 9, 15, 14, 12], [3, 4, 13, 14, 15, 19], [1, 2, 3, 19, 20], [3, 17, 15, 20, 18], [0, 1, 18, 19, 15, 11]]
theorem checkedRing1693_2612 : ReverseStar.ringCheck adjRow1693 orders1693_2612 = true := by decide +kernel
noncomputable def orders1694_2613 : Rules.Star.Rows := [[3, 4, 5, 13, 14, 18], [5, 6, 7, 16, 14, 12], [12, 13, 16, 15, 17, 18], [9, 10, 11, 20, 19, 17, 14, 16], [7, 8, 9, 15, 14, 13], [2, 18, 14, 15, 19], [2, 3, 12, 14, 17], [1, 2, 17, 15, 20], [0, 1, 19, 15, 11]]
theorem checkedRing1694_2613 : ReverseStar.ringCheck adjRow1694 orders1694_2613 = true := by decide +kernel
noncomputable def orders1695_2614 : Rules.Star.Rows := [[9, 10, 11, 20, 13, 17, 14, 19], [1, 2, 17, 12, 20], [12, 17, 15, 16, 18, 19], [3, 4, 16, 14, 17], [4, 5, 18, 14, 15], [2, 3, 15, 14, 12, 13], [5, 6, 7, 19, 14, 16], [7, 8, 9, 12, 14, 18], [0, 1, 13, 12, 11]]
theorem checkedRing1695_2614 : ReverseStar.ringCheck adjRow1695 orders1695_2614 = true := by decide +kernel
noncomputable def orders1696_2615 : Rules.Star.Rows := [[6, 7, 19, 13, 18], [12, 19, 14, 16, 15, 18], [9, 10, 11, 20, 17, 16, 13, 19], [3, 4, 5, 18, 13, 16], [2, 3, 15, 13, 14, 17], [1, 2, 16, 14, 20], [5, 6, 12, 13, 15], [7, 8, 9, 14, 13, 12], [0, 1, 17, 14, 11]]
theorem checkedRing1696_2615 : ReverseStar.ringCheck adjRow1696 orders1696_2615 = true := by decide +kernel
noncomputable def orders1697_2616 : Rules.Star.Rows := [[8, 9, 16, 15, 13, 18], [3, 4, 5, 19, 18, 12, 15, 14], [2, 3, 13, 15, 20], [12, 16, 17, 20, 14, 13], [9, 10, 11, 17, 15, 12], [0, 1, 20, 15, 16, 11], [7, 8, 12, 13, 19], [5, 6, 7, 18, 13], [1, 2, 14, 15, 17]]
theorem checkedRing1697_2616 : ReverseStar.ringCheck adjRow1697 orders1697_2616 = true := by decide +kernel
noncomputable def orders1698_2617 : Rules.Star.Rows := [[8, 9, 10, 15, 14, 16], [4, 5, 6, 16, 14, 18], [12, 15, 18, 13, 16], [10, 11, 20, 19, 17, 18, 14, 12], [6, 7, 8, 12, 14, 13], [2, 3, 4, 18, 15, 19], [4, 13, 14, 15, 17], [1, 2, 17, 15, 20], [0, 1, 19, 15, 11]]
theorem checkedRing1698_2617 : ReverseStar.ringCheck adjRow1698 orders1698_2617 = true := by decide +kernel
noncomputable def orders1699_2618 : Rules.Star.Rows := [[7, 8, 9, 17, 19, 14, 16, 18], [3, 4, 5, 18, 16, 15], [2, 15, 16, 12, 19], [2, 3, 13, 16, 14], [12, 14, 15, 13, 18], [9, 10, 11, 20, 19, 12], [5, 6, 7, 12, 16, 13], [1, 2, 14, 12, 17, 20], [0, 1, 19, 17, 11]]
theorem checkedRing1699_2618 : ReverseStar.ringCheck adjRow1699 orders1699_2618 = true := by decide +kernel
noncomputable def orders1700_2619 : Rules.Star.Rows := [[8, 9, 18, 19, 14, 13], [6, 7, 8, 12, 14], [4, 5, 6, 13, 12, 19, 15, 16], [1, 2, 16, 14, 19, 20], [2, 3, 4, 14, 15], [10, 11, 20, 19, 18], [9, 10, 17, 19, 12], [12, 18, 17, 20, 15, 14], [0, 1, 15, 19, 17, 11]]
theorem checkedRing1700_2619 : ReverseStar.ringCheck adjRow1700 orders1700_2619 = true := by decide +kernel
noncomputable def orders1701_2620 : Rules.Star.Rows := [[1, 2, 19, 17, 13, 20], [9, 10, 11, 20, 12, 17], [4, 5, 18, 16, 15], [3, 4, 14, 16, 19], [14, 18, 17, 19, 15], [7, 8, 9, 13, 12, 19, 16, 18], [5, 6, 7, 17, 16, 14], [2, 3, 15, 16, 17, 12], [0, 1, 12, 13, 11]]
theorem checkedRing1701_2620 : ReverseStar.ringCheck adjRow1701 orders1701_2620 = true := by decide +kernel
noncomputable def orders1702_2621 : Rules.Star.Rows := [[2, 3, 17, 16, 13, 14], [7, 8, 9, 15, 14, 12, 16, 18], [1, 2, 12, 13, 15, 20], [9, 10, 11, 20, 14, 13], [12, 17, 19, 18, 13], [3, 4, 5, 19, 16, 12], [6, 7, 13, 16, 19], [5, 6, 18, 16, 17], [0, 1, 14, 15, 11]]
theorem checkedRing1702_2621 : ReverseStar.ringCheck adjRow1702 orders1702_2621 = true := by decide +kernel
noncomputable def orders1703_2622 : Rules.Star.Rows := [[13, 14, 16, 15, 17], [9, 14, 12, 17, 10], [7, 16, 12, 13, 9, 8], [3, 18, 20, 17, 12, 16, 19, 4], [6, 19, 15, 12, 14, 7], [10, 13, 12, 15, 20, 11], [1, 20, 15, 3, 2], [4, 15, 16, 6, 5], [0, 11, 17, 15, 18, 1]]
theorem checkedRing1703_2622 : ReverseStar.ringCheck adjRow1703 orders1703_2622 = true := by decide +kernel
noncomputable def orders1704_2623 : Rules.Star.Rows := [[10, 11, 20, 13, 16, 17], [12, 20, 18, 14, 16], [3, 15, 16, 13, 18], [3, 4, 5, 19, 16, 14], [7, 8, 17, 12, 13, 14, 15, 19], [8, 9, 10, 12, 16], [1, 2, 3, 14, 13, 20], [5, 6, 7, 16, 15], [0, 1, 18, 13, 12, 11]]
theorem checkedRing1704_2623 : ReverseStar.ringCheck adjRow1704 orders1704_2623 = true := by decide +kernel
noncomputable def orders1705_2624 : Rules.Star.Rows := [[13, 14, 15, 16, 17], [5, 14, 12, 17, 19], [5, 6, 15, 12, 13], [6, 7, 8, 16, 12, 14], [8, 9, 10, 17, 12, 15], [10, 11, 20, 18, 19, 13, 12, 16], [1, 2, 3, 19, 17, 20], [3, 4, 5, 13, 17, 18], [0, 1, 18, 17, 11]]
theorem checkedRing1705_2624 : ReverseStar.ringCheck adjRow1705 orders1705_2624 = true := by decide +kernel
noncomputable def orders1706_2625 : Rules.Star.Rows := [[5, 6, 15, 14, 16, 19], [7, 8, 17, 14, 15], [12, 15, 13, 17, 16], [6, 7, 13, 14, 12], [10, 11, 20, 18, 19, 12, 14, 17], [8, 9, 10, 16, 14, 13], [1, 2, 3, 19, 16, 20], [3, 4, 5, 12, 16, 18], [0, 1, 18, 16, 11]]
theorem checkedRing1706_2625 : ReverseStar.ringCheck adjRow1706 orders1706_2625 = true := by decide +kernel
noncomputable def orders1707_2626 : Rules.Star.Rows := [[4, 5, 19, 16, 18], [7, 8, 9, 15, 17], [1, 2, 18, 16, 17, 20], [9, 10, 11, 20, 17, 13], [12, 19, 17, 14, 18], [6, 7, 13, 15, 20, 14, 16, 19], [2, 3, 4, 12, 16, 14], [5, 6, 17, 16, 12], [0, 1, 14, 17, 15, 11]]
theorem checkedRing1707_2626 : ReverseStar.ringCheck adjRow1707 orders1707_2626 = true := by decide +kernel
noncomputable def orders1708_2627 : Rules.Star.Rows := [[6, 7, 19, 20, 15, 17], [9, 10, 18, 16, 15, 20], [2, 3, 4, 17, 13, 20, 14, 16], [1, 2, 15, 14, 18, 21], [4, 5, 6, 13, 15], [10, 11, 12, 21, 16, 14], [7, 8, 9, 20, 13], [9, 14, 15, 13, 19], [0, 1, 16, 18, 12]]
theorem checkedRing1708_2627 : ReverseStar.ringCheck adjRow1708 orders1708_2627 = true := by decide +kernel
noncomputable def orders1709_2628 : Rules.Star.Rows := [[4, 5, 6, 17, 14], [2, 3, 4, 13, 17, 16], [8, 9, 10, 18, 19, 16, 17, 20], [1, 2, 14, 17, 15, 19], [6, 20, 15, 16, 14, 13], [10, 11, 12, 21, 19, 15], [1, 16, 15, 18, 21], [6, 7, 8, 15, 17], [0, 1, 19, 18, 12]]
theorem checkedRing1709_2628 : ReverseStar.ringCheck adjRow1709 orders1709_2628 = true := by decide +kernel
noncomputable def orders1710_2629 : Rules.Star.Rows := [[12, 19, 20, 17, 16, 14, 18, 21], [8, 18, 13, 16, 15], [6, 7, 8, 14, 16], [5, 6, 15, 14, 13, 17], [3, 4, 5, 16, 13, 20], [8, 9, 10, 21, 13, 14], [0, 1, 20, 13, 12], [1, 2, 3, 17, 13, 19], [10, 11, 12, 13, 18]]
theorem checkedRing1710_2629 : ReverseStar.ringCheck adjRow1710 orders1710_2629 = true := by decide +kernel
noncomputable def orders1711_2630 : Rules.Star.Rows := [[5, 6, 7, 16, 15, 14], [5, 13, 15, 18, 21, 19, 20, 17], [9, 18, 14, 13, 16], [7, 8, 9, 15, 13], [3, 4, 5, 14, 20], [9, 10, 11, 21, 14, 15], [0, 1, 20, 14, 21, 12], [1, 2, 3, 17, 14, 19], [11, 12, 19, 14, 18]]
theorem checkedRing1711_2630 : ReverseStar.ringCheck adjRow1711 orders1711_2630 = true := by decide +kernel
noncomputable def orders1712_2631 : Rules.Star.Rows := [[6, 19, 20, 17, 16, 21], [0, 1, 17, 15, 12], [10, 11, 12, 14, 17, 18], [2, 3, 4, 21, 13, 17], [1, 2, 16, 13, 20, 18, 15, 14], [8, 9, 10, 15, 17, 20], [6, 7, 8, 20, 13], [8, 18, 17, 13, 19], [4, 5, 6, 13, 16]]
theorem checkedRing1712_2631 : ReverseStar.ringCheck adjRow1712 orders1712_2631 = true := by decide +kernel
noncomputable def orders1713_2632 : Rules.Star.Rows := [[7, 8, 9, 20, 18, 16], [11, 12, 21, 15, 18, 20], [1, 2, 18, 14, 21], [7, 13, 18, 19, 17], [5, 6, 7, 16, 19], [2, 3, 19, 16, 13, 20, 14, 15], [3, 4, 5, 17, 16, 18], [9, 10, 11, 14, 18, 13], [0, 1, 15, 14, 12]]
theorem checkedRing1713_2632 : ReverseStar.ringCheck adjRow1713 orders1713_2632 = true := by decide +kernel
noncomputable def orders1714_2633 : Rules.Star.Rows := [[8, 9, 10, 16, 14], [7, 8, 13, 16, 15], [5, 6, 7, 14, 16, 17], [10, 11, 12, 19, 17, 15, 14, 13], [4, 5, 15, 16, 19, 18], [2, 3, 4, 17, 19, 20], [12, 21, 20, 18, 17, 16], [1, 2, 18, 19, 21], [0, 1, 20, 19, 12]]
theorem checkedRing1714_2633 : ReverseStar.ringCheck adjRow1714 orders1714_2633 = true := by decide +kernel
noncomputable def orders1715_2634 : Rules.Star.Rows := [[11, 12, 20, 18, 14, 17], [8, 9, 17, 13, 18, 19, 15, 16], [4, 5, 21, 16, 14, 19], [7, 8, 14, 15, 21], [9, 10, 11, 13, 14], [1, 2, 19, 14, 13, 20], [2, 3, 4, 15, 14, 18], [0, 1, 18, 13, 12], [5, 6, 7, 16, 15]]
theorem checkedRing1715_2634 : ReverseStar.ringCheck adjRow1715 orders1715_2634 = true := by decide +kernel
noncomputable def orders1716_2635 : Rules.Star.Rows := [[1, 2, 17, 14, 20, 21], [9, 10, 20, 13, 17, 18, 15, 16], [5, 6, 19, 16, 14, 18], [8, 9, 14, 15, 19], [2, 3, 18, 14, 13], [3, 4, 5, 15, 14, 17], [6, 7, 8, 16, 15], [10, 11, 12, 21, 13, 14], [0, 1, 13, 20, 12]]
theorem checkedRing1716_2635 : ReverseStar.ringCheck adjRow1716 orders1716_2635 = true := by decide +kernel
noncomputable def orders1717_2636 : Rules.Star.Rows := [[6, 7, 8, 15, 16], [1, 2, 18, 19, 20, 21], [8, 9, 19, 16, 13], [5, 6, 13, 15, 19, 17], [4, 5, 16, 19, 18], [2, 3, 4, 17, 19, 14], [9, 10, 20, 14, 18, 17, 16, 15], [10, 11, 12, 21, 14, 19], [0, 1, 14, 20, 12]]
theorem checkedRing1717_2636 : ReverseStar.ringCheck adjRow1717 orders1717_2636 = true := by decide +kernel
noncomputable def orders1718_2637 : Rules.Star.Rows := [[5, 6, 7, 20, 16, 14], [4, 5, 13, 16, 15], [2, 3, 4, 14, 16], [2, 15, 14, 13, 20, 19, 17, 18], [11, 12, 21, 18, 16, 19], [1, 2, 16, 17, 21], [9, 10, 11, 17, 16, 20], [7, 8, 9, 19, 16, 13], [0, 1, 18, 17, 12]]
theorem checkedRing1718_2637 : ReverseStar.ringCheck adjRow1718 orders1718_2637 = true := by decide +kernel
noncomputable def orders1719_2638 : Rules.Star.Rows := [[7, 8, 9, 16, 14], [5, 6, 7, 13, 16, 15, 18, 17], [10, 11, 18, 14, 16], [9, 10, 15, 14, 13], [5, 14, 18, 21, 19, 20], [11, 12, 21, 17, 14, 15], [1, 2, 3, 20, 17, 21], [3, 4, 5, 17, 19], [0, 1, 19, 17, 18, 12]]
theorem checkedRing1719_2638 : ReverseStar.ringCheck adjRow1719 orders1719_2638 = true := by decide +kernel
noncomputable def orders1720_2639 : Rules.Star.Rows := [[8, 9, 18, 17, 16, 15, 14, 20], [4, 5, 6, 20, 13, 15], [3, 4, 14, 13, 16, 19], [12, 21, 19, 15, 13, 17], [11, 12, 16, 13, 18], [9, 10, 11, 17, 13], [1, 2, 3, 15, 16, 21], [6, 7, 8, 13, 14], [0, 1, 19, 16, 12]]
theorem checkedRing1720_2639 : ReverseStar.ringCheck adjRow1720 orders1720_2639 = true := by decide +kernel
noncomputable def orders1721_2640 : Rules.Star.Rows := [[5, 6, 7, 15, 18, 20], [9, 10, 11, 17, 15], [7, 8, 9, 14, 17, 16, 18, 13], [12, 21, 19, 18, 15, 17], [11, 12, 16, 15, 14], [3, 20, 13, 15, 16, 19], [1, 2, 3, 18, 16, 21], [3, 4, 5, 13, 18], [0, 1, 19, 16, 12]]
theorem checkedRing1721_2640 : ReverseStar.ringCheck adjRow1721 orders1721_2640 = true := by decide +kernel
noncomputable def orders1722_2641 : Rules.Star.Rows := [[8, 9, 14, 17, 20], [9, 10, 11, 16, 17, 13], [12, 21, 19, 18, 17, 16], [11, 12, 15, 17, 14], [5, 6, 20, 13, 14, 16, 15, 18], [3, 4, 5, 17, 15, 19], [1, 2, 3, 18, 15, 21], [6, 7, 8, 13, 17], [0, 1, 19, 15, 12]]
theorem checkedRing1722_2641 : ReverseStar.ringCheck adjRow1722 orders1722_2641 = true := by decide +kernel
noncomputable def orders1723_2642 : Rules.Star.Rows := [[3, 4, 5, 17, 14, 18, 15, 16], [7, 8, 18, 13, 17], [10, 11, 19, 16, 13, 18], [3, 13, 15, 19, 21, 20], [5, 6, 7, 14, 13], [8, 9, 10, 15, 13, 14], [11, 12, 21, 16, 15], [1, 2, 3, 16, 21], [0, 1, 20, 16, 19, 12]]
theorem checkedRing1723_2642 : ReverseStar.ringCheck adjRow1723 orders1723_2642 = true := by decide +kernel
noncomputable def orders1724_2643 : Rules.Star.Rows := [[3, 4, 5, 17, 14, 16, 15, 18], [7, 8, 20, 16, 13, 17], [12, 21, 18, 13, 16, 19], [10, 19, 15, 13, 14, 20], [5, 6, 7, 14, 13], [1, 2, 3, 13, 15, 21], [10, 11, 12, 15, 16], [8, 9, 10, 16, 14], [0, 1, 18, 15, 12]]
theorem checkedRing1724_2643 : ReverseStar.ringCheck adjRow1724 orders1724_2643 = true := by decide +kernel
noncomputable def orders1725_2644 : Rules.Star.Rows := [[1, 2, 19, 20, 15, 21], [8, 9, 10, 20, 18], [10, 11, 12, 21, 13, 20], [5, 6, 18, 20, 17], [4, 5, 16, 20, 19], [6, 7, 8, 14, 20, 16], [2, 3, 4, 17, 20, 13], [10, 15, 13, 19, 17, 16, 18, 14], [0, 1, 13, 15, 12]]
theorem checkedRing1725_2644 : ReverseStar.ringCheck adjRow1725 orders1725_2644 = true := by decide +kernel
noncomputable def orders1726_2645 : Rules.Star.Rows := [[16, 18, 17, 19, 20], [9, 15, 14, 21, 11, 10], [1, 21, 13, 15, 17], [8, 19, 17, 14, 13, 9], [5, 18, 12, 20, 7, 6], [1, 14, 15, 19, 12, 18, 3, 2], [3, 17, 12, 16, 5, 4], [8, 20, 12, 17, 15], [7, 16, 12, 19, 8], [0, 11, 13, 14, 1]]
theorem checkedRing1726_2645 : ReverseStar.ringCheck adjRow1726 orders1726_2645 = true := by decide +kernel
noncomputable def orders1727_2646 : Rules.Star.Rows := [[6, 7, 17, 18, 15, 14], [3, 4, 5, 14, 15, 16], [5, 6, 12, 15, 13], [12, 18, 16, 13, 14], [1, 2, 3, 13, 15, 18], [7, 8, 19, 20, 18, 12], [0, 1, 16, 15, 12, 17, 20, 11], [8, 9, 21, 20, 17], [11, 18, 17, 19, 21], [9, 10, 11, 20, 19]]
theorem checkedRing1727_2646 : ReverseStar.ringCheck adjRow1727 orders1727_2646 = true := by decide +kernel
end DFlat.Cartwheel.Cover
