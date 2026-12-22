import ReverseStar
import AdjProbeRows27
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders1773_2647 : Rules.Star.Rows := [[6, 7, 13, 16, 15], [8, 9, 10, 17, 14, 16, 13], [7, 8, 12, 16, 11], [1, 2, 16, 12, 17], [4, 5, 6, 11, 16], [2, 3, 4, 15, 11, 13, 12, 14], [0, 1, 14, 12, 10]]
theorem checkedRing1773_2647 : ReverseStar.ringCheck adjRow1773 orders1773_2647 = true := by decide +kernel
noncomputable def orders1774_2648 : Rules.Star.Rows := [[8, 9, 10, 18, 16, 14, 17, 15], [5, 6, 7, 15, 17], [1, 2, 3, 14, 16], [3, 4, 5, 17, 11, 16, 13], [7, 8, 11, 17, 12], [1, 13, 14, 11, 18], [5, 12, 15, 11, 14], [0, 1, 16, 11, 10]]
theorem checkedRing1774_2648 : ReverseStar.ringCheck adjRow1774 orders1774_2648 = true := by decide +kernel
noncomputable def orders1775_2649 : Rules.Star.Rows := [[4, 5, 6, 17, 14], [8, 9, 10, 18, 16, 14, 17, 15], [1, 2, 3, 14, 16], [3, 4, 11, 17, 12, 16, 13], [6, 7, 8, 12, 17], [1, 13, 14, 12, 18], [6, 15, 12, 14, 11], [0, 1, 16, 12, 10]]
theorem checkedRing1775_2649 : ReverseStar.ringCheck adjRow1775 orders1775_2649 = true := by decide +kernel
noncomputable def orders1776_2650 : Rules.Star.Rows := [[6, 7, 8, 12, 13], [8, 9, 17, 14, 15, 13, 11], [5, 6, 11, 12, 15], [1, 2, 3, 16, 15, 12, 17, 18], [5, 13, 12, 14, 16], [3, 4, 5, 15, 14], [9, 10, 18, 14, 12], [0, 1, 14, 17, 10]]
theorem checkedRing1776_2650 : ReverseStar.ringCheck adjRow1776 orders1776_2650 = true := by decide +kernel
noncomputable def orders1784_2651 : Rules.Star.Rows := [[5, 6, 7, 16, 17], [13, 14, 18, 15, 17], [8, 9, 10, 14, 12, 17, 16], [0, 1, 18, 12, 13, 10], [2, 3, 17, 12, 18], [7, 8, 13, 17, 11], [3, 4, 5, 11, 16, 13, 12, 15], [1, 2, 15, 12, 14]]
theorem checkedRing1784_2651 : ReverseStar.ringCheck adjRow1784 orders1784_2651 = true := by decide +kernel
noncomputable def orders1785_2652 : Rules.Star.Rows := [[5, 6, 7, 15, 17], [1, 2, 3, 14, 16], [3, 4, 5, 17, 18, 16, 13], [7, 8, 9, 18, 17, 12], [1, 13, 14, 18, 19], [5, 12, 15, 18, 14], [9, 10, 11, 19, 16, 14, 17, 15], [0, 1, 16, 18, 11]]
theorem checkedRing1785_2652 : ReverseStar.ringCheck adjRow1785 orders1785_2652 = true := by decide +kernel
noncomputable def orders1788_2653 : Rules.Star.Rows := [[9, 10, 11, 19, 18, 17, 15, 13], [8, 9, 12, 15, 14], [6, 7, 8, 13, 15], [4, 5, 6, 14, 13, 12, 17], [2, 3, 4, 17, 18], [4, 15, 12, 18, 16], [1, 2, 16, 17, 12, 19], [0, 1, 18, 12, 11]]
theorem checkedRing1788_2653 : ReverseStar.ringCheck adjRow1788 orders1788_2653 = true := by decide +kernel
noncomputable def orders1790_2654 : Rules.Star.Rows := [[1, 13, 16, 17, 15, 19], [1, 2, 3, 16, 12], [6, 7, 8, 18, 17], [9, 10, 11, 19, 12, 17, 18], [3, 4, 17, 12, 13], [4, 5, 6, 14, 18, 15, 12, 16], [8, 9, 15, 17, 14], [0, 1, 12, 15, 11]]
theorem checkedRing1790_2654 : ReverseStar.ringCheck adjRow1790 orders1790_2654 = true := by decide +kernel
noncomputable def orders1783_2655 : Rules.Star.Rows := [[8, 9, 10, 18, 13, 15, 17, 12], [6, 7, 8, 11, 17, 16], [1, 2, 15, 11, 18], [4, 5, 16, 17, 15], [2, 3, 4, 14, 17, 11, 13], [5, 6, 12, 17, 14], [11, 15, 14, 16, 12], [0, 1, 13, 11, 10]]
theorem checkedRing1783_2655 : ReverseStar.ringCheck adjRow1783 orders1783_2655 = true := by decide +kernel
noncomputable def orders1786_2656 : Rules.Star.Rows := [[7, 8, 13, 14, 18, 15, 16], [8, 9, 10, 14, 12], [10, 17, 18, 12, 13], [3, 4, 5, 16, 12, 18], [5, 6, 7, 12, 15], [10, 11, 19, 18, 14], [1, 2, 3, 15, 12, 14, 17, 19], [0, 1, 18, 17, 11]]
theorem checkedRing1786_2656 : ReverseStar.ringCheck adjRow1786 orders1786_2656 = true := by decide +kernel
noncomputable def orders1787_2657 : Rules.Star.Rows := [[8, 9, 14, 15, 18], [4, 5, 6, 17, 18, 15], [9, 10, 11, 19, 16, 15, 12], [2, 3, 4, 13, 18, 12, 14, 16], [1, 2, 15, 14, 19], [6, 7, 8, 18, 13], [8, 12, 15, 13, 17], [0, 1, 16, 14, 11]]
theorem checkedRing1787_2657 : ReverseStar.ringCheck adjRow1787 orders1787_2657 = true := by decide +kernel
noncomputable def orders1789_2658 : Rules.Star.Rows := [[7, 8, 9, 15, 14, 16, 13], [6, 7, 12, 16, 17], [1, 16, 12, 15, 19], [9, 10, 11, 19, 14, 12], [1, 2, 3, 18, 17, 13, 12, 14], [5, 6, 13, 16, 18], [3, 4, 5, 17, 16], [0, 1, 14, 15, 11]]
theorem checkedRing1789_2658 : ReverseStar.ringCheck adjRow1789 orders1789_2658 = true := by decide +kernel
noncomputable def orders1791_2659 : Rules.Star.Rows := [[8, 14, 13, 15, 16], [3, 15, 12, 14, 18, 5, 4], [7, 18, 13, 12, 8], [1, 19, 17, 16, 12, 13, 3, 2], [8, 12, 15, 17, 10, 9], [10, 16, 15, 19, 11], [5, 13, 14, 7, 6], [0, 11, 17, 15, 1]]
theorem checkedRing1791_2659 : ReverseStar.ringCheck adjRow1791 orders1791_2659 = true := by decide +kernel
noncomputable def orders1728_2660 : Rules.Star.Rows := [[8, 9, 10, 15, 14], [3, 4, 5, 16, 15, 18, 17, 20], [6, 7, 8, 12, 15, 16], [10, 18, 13, 16, 14, 12], [5, 6, 14, 15, 13], [13, 18, 19, 21, 20], [10, 19, 17, 13, 15], [10, 11, 21, 17, 18], [1, 2, 3, 13, 17, 21], [0, 1, 20, 17, 19, 11]]
theorem checkedRing1728_2660 : ReverseStar.ringCheck adjRow1728 orders1728_2660 = true := by decide +kernel
noncomputable def orders1729_2661 : Rules.Star.Rows := [[6, 16, 15, 19, 13, 20], [2, 3, 4, 20, 12, 19], [9, 17, 19, 15, 18], [12, 16, 18, 14, 19], [6, 7, 8, 18, 15, 12], [9, 10, 11, 21, 19, 14], [8, 9, 14, 15, 16], [1, 2, 13, 12, 15, 14, 17, 21], [4, 5, 6, 12, 13], [0, 1, 19, 17, 11]]
theorem checkedRing1729_2661 : ReverseStar.ringCheck adjRow1729 orders1729_2661 = true := by decide +kernel
noncomputable def orders1730_2662 : Rules.Star.Rows := [[3, 4, 14, 15, 17, 18, 19, 21], [4, 5, 6, 20, 15, 13], [8, 17, 13, 14, 20], [10, 11, 12, 22, 19, 18], [8, 9, 10, 18, 13, 15], [10, 16, 19, 13, 17], [1, 21, 13, 18, 16, 22], [6, 7, 8, 15, 14], [1, 2, 3, 13, 19], [0, 1, 19, 16, 12]]
theorem checkedRing1730_2662 : ReverseStar.ringCheck adjRow1730 orders1730_2662 = true := by decide +kernel
noncomputable def orders1731_2663 : Rules.Star.Rows := [[3, 4, 20, 17, 16], [8, 9, 10, 21, 15, 18], [1, 19, 18, 14, 21, 22], [2, 3, 13, 17, 18, 19], [6, 18, 16, 13, 20], [6, 7, 8, 14, 15, 19, 16, 17], [1, 2, 16, 18, 15], [4, 5, 6, 17, 13], [10, 11, 12, 22, 15, 14], [0, 1, 15, 21, 12]]
theorem checkedRing1731_2663 : ReverseStar.ringCheck adjRow1731 orders1731_2663 = true := by decide +kernel
noncomputable def orders1732_2664 : Rules.Star.Rows := [[7, 8, 9, 20, 14], [6, 7, 13, 20, 21], [9, 10, 17, 22, 19, 16, 21, 20], [4, 5, 21, 15, 19, 18], [10, 11, 12, 22, 15], [2, 3, 4, 16, 19], [1, 2, 18, 16, 15, 22], [9, 15, 21, 14, 13], [5, 6, 14, 20, 15, 16], [0, 1, 19, 15, 17, 12]]
theorem checkedRing1732_2664 : ReverseStar.ringCheck adjRow1732 orders1732_2664 = true := by decide +kernel
noncomputable def orders1733_2665 : Rules.Star.Rows := [[9, 10, 15, 19, 18, 17, 16, 14], [8, 9, 13, 16, 22], [10, 11, 12, 19, 13], [5, 6, 22, 14, 13, 17], [3, 4, 5, 16, 13, 18], [3, 17, 13, 19, 21], [12, 20, 21, 18, 13, 15], [0, 1, 21, 19, 12], [1, 2, 3, 18, 19, 20], [6, 7, 8, 14, 16]]
theorem checkedRing1733_2665 : ReverseStar.ringCheck adjRow1733 orders1733_2665 = true := by decide +kernel
noncomputable def orders1734_2666 : Rules.Star.Rows := [[10, 11, 18, 19, 14, 15, 16, 17], [4, 5, 15, 13, 19], [5, 6, 16, 13, 14], [6, 7, 22, 17, 13, 15], [9, 10, 13, 16, 22], [11, 12, 20, 21, 19, 13], [3, 4, 14, 13, 18, 21], [0, 1, 21, 18, 12], [1, 2, 3, 19, 18, 20], [7, 8, 9, 17, 16]]
theorem checkedRing1734_2666 : ReverseStar.ringCheck adjRow1734 orders1734_2666 = true := by decide +kernel
noncomputable def orders1735_2667 : Rules.Star.Rows := [[3, 4, 22, 21, 18, 17], [1, 16, 18, 15, 20, 19], [8, 9, 10, 20, 14, 18], [1, 2, 17, 18, 14], [2, 3, 13, 18, 16], [7, 8, 15, 14, 16, 17, 13, 21], [0, 1, 14, 20, 12], [10, 11, 12, 19, 14, 15], [6, 7, 18, 13, 22], [4, 5, 6, 21, 13]]
theorem checkedRing1735_2667 : ReverseStar.ringCheck adjRow1735 orders1735_2667 = true := by decide +kernel
noncomputable def orders1736_2668 : Rules.Star.Rows := [[3, 4, 5, 15, 19, 20], [8, 9, 10, 15, 16], [5, 17, 16, 14, 10, 18, 19, 13], [7, 8, 14, 15, 17], [5, 6, 7, 16, 15], [10, 11, 21, 19, 15], [13, 15, 18, 21, 22, 20], [1, 2, 3, 13, 19, 22], [11, 12, 22, 19, 18], [0, 1, 20, 19, 21, 12]]
theorem checkedRing1736_2668 : ReverseStar.ringCheck adjRow1736 orders1736_2668 = true := by decide +kernel
noncomputable def orders1737_2669 : Rules.Star.Rows := [[3, 15, 17, 19, 9, 18, 21, 20], [5, 6, 7, 19, 17, 16], [3, 4, 16, 17, 13], [4, 5, 14, 17, 15], [13, 15, 16, 14, 19], [9, 10, 11, 21, 13], [7, 8, 9, 13, 17, 14], [1, 2, 3, 13, 21, 22], [11, 12, 22, 20, 13, 18], [0, 1, 20, 21, 12]]
theorem checkedRing1737_2669 : ReverseStar.ringCheck adjRow1737 orders1737_2669 = true := by decide +kernel
noncomputable def orders1738_2670 : Rules.Star.Rows := [[6, 7, 8, 21, 18], [1, 2, 3, 19, 17], [3, 4, 5, 18, 19], [1, 15, 19, 20, 22, 23], [5, 6, 14, 21, 19, 16], [3, 16, 18, 21, 9, 20, 17, 15], [9, 10, 11, 22, 17, 19], [8, 9, 19, 18, 14], [11, 12, 13, 23, 17, 20], [0, 1, 17, 22, 13]]
theorem checkedRing1738_2670 : ReverseStar.ringCheck adjRow1738 orders1738_2670 = true := by decide +kernel
noncomputable def orders1739_2671 : Rules.Star.Rows := [[9, 10, 11, 21, 15], [8, 9, 14, 21, 16], [7, 8, 15, 21, 22], [11, 19, 23, 20, 18, 21], [3, 4, 5, 21, 17, 20], [11, 12, 13, 23, 17], [1, 2, 3, 18, 17, 23], [5, 22, 16, 15, 14, 11, 17, 18], [5, 6, 7, 16, 21], [0, 1, 20, 17, 19, 13]]
theorem checkedRing1739_2671 : ReverseStar.ringCheck adjRow1739 orders1739_2671 = true := by decide +kernel
noncomputable def orders1740_2672 : Rules.Star.Rows := [[7, 8, 9, 13, 15, 16], [9, 10, 11, 21, 15, 12], [15, 21, 22, 20, 16], [12, 13, 21, 14, 16], [3, 19, 18, 7, 12, 15, 14, 20], [4, 5, 6, 18, 19], [6, 7, 16, 19, 17], [3, 4, 17, 18, 16], [1, 2, 3, 16, 14, 22], [11, 22, 14, 15, 13], [0, 1, 20, 14, 21, 11]]
theorem checkedRing1740_2672 : ReverseStar.ringCheck adjRow1740 orders1740_2672 = true := by decide +kernel
noncomputable def orders1741_2673 : Rules.Star.Rows := [[13, 17, 21, 22, 20], [9, 17, 12, 20, 10], [7, 18, 15, 17, 9, 8], [14, 18, 16, 19, 17], [4, 19, 15, 18, 5], [3, 21, 12, 13, 9, 14, 15, 19], [5, 16, 15, 14, 7, 6], [3, 17, 15, 16, 4], [10, 13, 12, 22, 11], [1, 22, 12, 17, 3, 2], [0, 11, 20, 12, 21, 1]]
theorem checkedRing1741_2673 : ReverseStar.ringCheck adjRow1741 orders1741_2673 = true := by decide +kernel
noncomputable def orders1742_2674 : Rules.Star.Rows := [[9, 10, 22, 14, 15], [0, 1, 17, 14, 22, 11], [12, 22, 13, 17, 15], [7, 8, 9, 12, 14, 17], [5, 6, 7, 17, 20, 21], [1, 18, 20, 16, 7, 15, 14, 13], [1, 2, 19, 20, 17], [2, 3, 21, 20, 18], [16, 17, 18, 19, 21], [3, 4, 5, 16, 20, 19], [10, 11, 13, 14, 12]]
theorem checkedRing1742_2674 : ReverseStar.ringCheck adjRow1742 orders1742_2674 = true := by decide +kernel
noncomputable def orders1743_2675 : Rules.Star.Rows := [[7, 8, 16, 15, 18], [3, 17, 15, 16, 9, 19, 14, 21], [13, 19, 20, 22, 21], [12, 16, 13, 17, 18], [8, 9, 13, 15, 12], [3, 4, 5, 18, 15, 13], [5, 6, 7, 12, 15, 17], [9, 10, 20, 14, 13], [10, 11, 22, 14, 19], [1, 2, 3, 13, 14, 22], [0, 1, 21, 14, 20, 11]]
theorem checkedRing1743_2675 : ReverseStar.ringCheck adjRow1743 orders1743_2675 = true := by decide +kernel
noncomputable def orders1744_2676 : Rules.Star.Rows := [[0, 1, 16, 20, 22, 12], [7, 8, 9, 18, 19], [3, 4, 23, 17, 19], [1, 2, 21, 20, 13], [6, 7, 19, 15, 23], [9, 10, 22, 20, 19, 14], [3, 15, 17, 7, 14, 18, 20, 21], [13, 16, 21, 19, 18, 22], [2, 3, 19, 20, 16], [10, 11, 12, 13, 20, 18], [4, 5, 6, 17, 15]]
theorem checkedRing1744_2676 : ReverseStar.ringCheck adjRow1744 orders1744_2676 = true := by decide +kernel
noncomputable def orders1745_2677 : Rules.Star.Rows := [[8, 9, 10, 20, 14, 17], [13, 20, 21, 19, 15, 17], [4, 5, 6, 16, 17, 14, 19, 18], [6, 7, 8, 17, 15], [8, 13, 14, 15, 16], [2, 3, 4, 15, 19], [1, 2, 18, 15, 14, 21], [10, 11, 12, 21, 14, 13], [0, 1, 19, 14, 20, 12]]
theorem checkedRing1745_2677 : ReverseStar.ringCheck adjRow1745 orders1745_2677 = true := by decide +kernel
noncomputable def orders1746_2678 : Rules.Star.Rows := [[10, 14, 18, 16, 20], [9, 17, 18, 13, 10], [3, 19, 16, 18, 5, 4], [13, 18, 15, 19, 21, 20], [7, 18, 14, 9, 8], [5, 15, 16, 13, 14, 17, 7, 6], [1, 21, 16, 15, 3, 2], [10, 13, 16, 21, 12, 11], [0, 12, 20, 16, 19, 1]]
theorem checkedRing1746_2678 : ReverseStar.ringCheck adjRow1746 orders1746_2678 = true := by decide +kernel
noncomputable def orders1747_2679 : Rules.Star.Rows := [[8, 9, 10, 15, 14], [6, 7, 8, 13, 15, 17, 16, 18], [10, 11, 17, 14, 13], [14, 17, 21, 19, 20, 18], [11, 12, 21, 16, 14, 15], [4, 5, 6, 14, 16, 20], [1, 2, 3, 20, 16, 21], [3, 4, 18, 16, 19], [0, 1, 19, 16, 17, 12]]
theorem checkedRing1747_2679 : ReverseStar.ringCheck adjRow1747 orders1747_2679 = true := by decide +kernel
noncomputable def orders1748_2680 : Rules.Star.Rows := [[6, 7, 8, 18, 17], [15, 20, 21, 19, 16, 17], [9, 10, 20, 14, 17, 18], [3, 4, 17, 14, 19], [4, 5, 6, 13, 18, 15, 14, 16], [8, 9, 15, 17, 13], [1, 2, 3, 16, 14, 21], [10, 11, 12, 21, 14, 15], [0, 1, 19, 14, 20, 12]]
theorem checkedRing1748_2680 : ReverseStar.ringCheck adjRow1748 orders1748_2680 = true := by decide +kernel
noncomputable def orders1749_2681 : Rules.Star.Rows := [[10, 11, 12, 21, 14, 19], [1, 2, 20, 19, 13, 21], [5, 6, 17, 16, 18], [15, 17, 19, 20, 18], [6, 7, 8, 19, 16, 15], [3, 4, 5, 15, 16, 20], [8, 9, 10, 13, 14, 20, 16, 17], [2, 3, 18, 16, 19, 14], [0, 1, 14, 13, 12]]
theorem checkedRing1749_2681 : ReverseStar.ringCheck adjRow1749 orders1749_2681 = true := by decide +kernel
noncomputable def orders1750_2682 : Rules.Star.Rows := [[5, 6, 7, 22, 15, 17], [9, 10, 16, 17, 14, 22], [10, 11, 12, 20, 17, 15], [5, 14, 15, 16, 20, 21, 18, 19], [1, 2, 3, 19, 17, 21], [3, 4, 5, 17, 18], [12, 13, 21, 17, 16], [0, 1, 18, 17, 20, 13], [7, 8, 9, 15, 14]]
theorem checkedRing1750_2682 : ReverseStar.ringCheck adjRow1750 orders1750_2682 = true := by decide +kernel
noncomputable def orders1751_2683 : Rules.Star.Rows := [[5, 6, 7, 18, 15, 16, 13, 14], [12, 16, 19, 20, 17, 14], [3, 4, 5, 12, 13, 17], [9, 10, 21, 16, 12, 18], [12, 15, 21, 19, 13], [1, 2, 3, 14, 13, 20], [7, 8, 9, 15, 12], [11, 20, 13, 16, 21], [0, 1, 17, 13, 19, 11], [10, 11, 19, 16, 15]]
theorem checkedRing1751_2683 : ReverseStar.ringCheck adjRow1751 orders1751_2683 = true := by decide +kernel
noncomputable def orders1752_2684 : Rules.Star.Rows := [[7, 8, 9, 19, 14, 17], [4, 5, 6, 15, 16, 18], [12, 19, 16, 15, 17], [6, 17, 14, 16, 13], [13, 15, 14, 19, 20, 18], [6, 7, 12, 14, 15], [2, 3, 4, 13, 16, 20], [9, 10, 11, 21, 20, 16, 14, 12], [1, 2, 18, 16, 19, 21], [0, 1, 20, 19, 11]]
theorem checkedRing1752_2684 : ReverseStar.ringCheck adjRow1752 orders1752_2684 = true := by decide +kernel
noncomputable def orders1753_2685 : Rules.Star.Rows := [[1, 2, 14, 16, 21], [2, 3, 4, 15, 16, 13], [4, 5, 6, 18, 16, 14], [13, 14, 15, 18, 17, 21], [8, 9, 10, 19, 20, 21, 16, 18], [6, 7, 8, 17, 16, 15], [10, 11, 12, 22, 20, 17], [1, 21, 17, 19, 22], [1, 13, 16, 17, 20], [0, 1, 20, 19, 12]]
theorem checkedRing1753_2685 : ReverseStar.ringCheck adjRow1753 orders1753_2685 = true := by decide +kernel
noncomputable def orders1754_2686 : Rules.Star.Rows := [[7, 8, 9, 17, 18, 15, 16, 19], [1, 2, 3, 16, 15, 21], [13, 18, 20, 21, 14, 16], [3, 22, 19, 13, 15, 14], [9, 10, 11, 18, 13], [11, 20, 15, 13, 17], [5, 6, 7, 13, 16, 22], [11, 12, 21, 15, 18], [0, 1, 14, 15, 20, 12], [3, 4, 5, 19, 16]]
theorem checkedRing1754_2686 : ReverseStar.ringCheck adjRow1754 orders1754_2686 = true := by decide +kernel
noncomputable def orders1755_2687 : Rules.Star.Rows := [[2, 3, 4, 20, 16, 14, 19, 21], [10, 11, 19, 13, 16, 15], [8, 9, 10, 14, 16, 17], [13, 20, 18, 17, 15, 14], [6, 7, 8, 15, 16, 18], [5, 6, 17, 16, 20], [11, 12, 22, 21, 13, 14], [4, 5, 18, 16, 13], [1, 2, 13, 19, 22], [0, 1, 21, 19, 12]]
theorem checkedRing1755_2687 : ReverseStar.ringCheck adjRow1755 orders1755_2687 = true := by decide +kernel
noncomputable def orders1756_2688 : Rules.Star.Rows := [[9, 10, 11, 17, 15, 16, 18, 14], [8, 9, 13, 18, 20], [13, 17, 21, 22, 19, 16], [4, 5, 18, 13, 15, 19], [11, 12, 21, 15, 13], [5, 6, 20, 14, 13, 16], [2, 3, 4, 16, 15, 22], [6, 7, 8, 14, 18], [0, 1, 22, 15, 17, 12], [1, 2, 19, 15, 21]]
theorem checkedRing1756_2688 : ReverseStar.ringCheck adjRow1756 orders1756_2688 = true := by decide +kernel
noncomputable def orders1757_2689 : Rules.Star.Rows := [[14, 16, 15, 20, 22, 21], [6, 7, 17, 16, 13, 21, 19, 18], [10, 11, 12, 20, 13, 16], [9, 10, 15, 13, 14, 17], [7, 8, 9, 16, 14], [4, 5, 6, 14, 19], [2, 3, 4, 18, 14, 21], [0, 1, 22, 13, 15, 12], [2, 19, 14, 13, 22], [1, 2, 21, 13, 20]]
theorem checkedRing1757_2689 : ReverseStar.ringCheck adjRow1757 orders1757_2689 = true := by decide +kernel
noncomputable def orders1758_2690 : Rules.Star.Rows := [[10, 11, 12, 22, 18, 17], [7, 8, 9, 17, 15, 19], [14, 17, 16, 20, 19], [4, 5, 20, 15, 17, 21], [9, 10, 13, 18, 21, 16, 15, 14], [1, 2, 21, 17, 13, 22], [6, 7, 14, 15, 20], [5, 6, 19, 15, 16], [2, 3, 4, 16, 17, 18], [0, 1, 18, 13, 12]]
theorem checkedRing1758_2690 : ReverseStar.ringCheck adjRow1758 orders1758_2690 = true := by decide +kernel
noncomputable def orders1759_2691 : Rules.Star.Rows := [[5, 6, 19, 18, 17], [11, 12, 22, 19, 15, 16], [7, 8, 9, 16, 14, 19], [9, 10, 11, 14, 15], [4, 5, 13, 18, 20], [13, 19, 21, 20, 17], [6, 7, 15, 14, 22, 21, 18, 13], [2, 3, 4, 17, 18, 21], [1, 2, 20, 18, 19, 22], [0, 1, 21, 19, 14, 12]]
theorem checkedRing1759_2691 : ReverseStar.ringCheck adjRow1759 orders1759_2691 = true := by decide +kernel
noncomputable def orders1760_2692 : Rules.Star.Rows := [[7, 8, 9, 18, 15, 14], [5, 6, 7, 13, 15], [4, 5, 14, 13, 18, 17, 16, 20], [15, 17, 22, 21, 19, 20], [10, 11, 22, 16, 15, 18], [9, 10, 17, 15, 13], [1, 2, 20, 16, 21], [2, 3, 4, 15, 16, 19], [0, 1, 19, 16, 22, 12], [11, 12, 21, 16, 17]]
theorem checkedRing1760_2692 : ReverseStar.ringCheck adjRow1760 orders1760_2692 = true := by decide +kernel
noncomputable def orders1761_2693 : Rules.Star.Rows := [[9, 10, 18, 16, 14, 20], [3, 4, 17, 21, 20, 13, 16, 15], [2, 3, 14, 16, 19], [13, 18, 22, 19, 15, 14], [4, 5, 6, 21, 14], [10, 11, 12, 22, 16, 13], [1, 2, 15, 16, 22], [8, 9, 13, 14, 21], [6, 7, 8, 20, 14, 17], [0, 1, 19, 16, 18, 12]]
theorem checkedRing1761_2693 : ReverseStar.ringCheck adjRow1761 orders1761_2693 = true := by decide +kernel
noncomputable def orders1762_2694 : Rules.Star.Rows := [[1, 16, 18, 15, 23], [11, 12, 13, 23, 14, 18], [1, 2, 3, 17, 18, 14], [3, 4, 20, 18, 16], [11, 15, 14, 16, 17, 20, 22, 21], [7, 8, 9, 21, 22], [4, 5, 6, 22, 18, 17], [9, 10, 11, 18, 22, 19], [6, 7, 19, 21, 18, 20], [0, 1, 14, 15, 13]]
theorem checkedRing1762_2694 : ReverseStar.ringCheck adjRow1762 orders1762_2694 = true := by decide +kernel
noncomputable def orders1763_2695 : Rules.Star.Rows := [[12, 13, 23, 21, 17, 15], [10, 11, 12, 14, 17, 16], [9, 10, 15, 17, 18, 22], [2, 3, 19, 18, 16, 15, 14, 21], [7, 22, 16, 17, 19, 20], [3, 4, 5, 20, 18, 17], [5, 6, 7, 18, 19], [1, 2, 17, 14, 23], [7, 8, 9, 16, 18], [0, 1, 21, 14, 13]]
theorem checkedRing1763_2695 : ReverseStar.ringCheck adjRow1763 orders1763_2695 = true := by decide +kernel
noncomputable def orders1764_2696 : Rules.Star.Rows := [[12, 13, 21, 20, 18, 15], [11, 12, 14, 18, 17], [8, 9, 17, 18, 23], [9, 10, 11, 15, 18, 16], [5, 6, 23, 16, 17, 15, 14, 20], [3, 4, 5, 20, 22], [5, 18, 14, 21, 22, 19], [0, 1, 22, 20, 14, 13], [1, 2, 3, 19, 20, 21], [6, 7, 8, 16, 18]]
theorem checkedRing1764_2696 : ReverseStar.ringCheck adjRow1764 orders1764_2696 = true := by decide +kernel
noncomputable def orders1765_2697 : Rules.Star.Rows := [[15, 17, 16, 21, 20], [0, 1, 18, 22, 12], [2, 19, 17, 13, 20, 10, 22, 18], [6, 21, 13, 17, 23], [13, 15, 19, 23, 16], [1, 2, 15, 22, 14], [2, 3, 4, 23, 17, 15], [8, 9, 10, 15, 13, 21], [6, 7, 8, 20, 13, 16], [10, 11, 12, 14, 18, 15], [4, 5, 6, 16, 17, 19]]
theorem checkedRing1765_2697 : ReverseStar.ringCheck adjRow1765 orders1765_2697 = true := by decide +kernel
noncomputable def orders1766_2698 : Rules.Star.Rows := [[16, 17, 19, 20, 18], [15, 18, 22, 23, 21], [10, 18, 14, 21, 11], [8, 17, 13, 18, 10, 9], [6, 19, 13, 16, 8, 7], [3, 22, 14, 15, 10, 16, 13, 20], [4, 20, 13, 17, 6, 5], [3, 18, 13, 19, 4], [11, 15, 14, 23, 12], [1, 23, 14, 18, 3, 2], [0, 12, 21, 14, 22, 1]]
theorem checkedRing1766_2698 : ReverseStar.ringCheck adjRow1766 orders1766_2698 = true := by decide +kernel
noncomputable def orders1767_2699 : Rules.Star.Rows := [[8, 9, 10, 22, 15], [7, 8, 14, 22, 23], [10, 11, 21, 18, 20, 17, 23, 22], [5, 6, 23, 16, 20, 19], [1, 2, 20, 16, 21, 24], [3, 4, 5, 17, 20], [2, 3, 19, 17, 16, 18], [11, 12, 13, 24, 18, 16], [10, 16, 23, 15, 14], [6, 7, 15, 22, 16, 17], [0, 1, 18, 21, 13]]
theorem checkedRing1767_2699 : ReverseStar.ringCheck adjRow1767 orders1767_2699 = true := by decide +kernel
noncomputable def orders1768_2700 : Rules.Star.Rows := [[10, 11, 23, 16, 21, 15], [8, 9, 10, 14, 21], [14, 23, 22, 24, 19, 21], [5, 6, 7, 18, 20], [7, 8, 21, 20, 17], [1, 2, 3, 21, 16, 24], [3, 4, 5, 17, 18, 21], [3, 20, 18, 8, 15, 14, 16, 19], [12, 13, 24, 16, 23], [11, 12, 22, 16, 14], [0, 1, 19, 16, 22, 13]]
theorem checkedRing1768_2700 : ReverseStar.ringCheck adjRow1768 orders1768_2700 = true := by decide +kernel
noncomputable def orders1769_2701 : Rules.Star.Rows := [[15, 23, 22, 16, 21, 24], [0, 13, 23, 14, 24, 1], [3, 21, 14, 22, 9, 18, 19, 20], [6, 19, 18, 8, 7], [8, 17, 19, 16, 9], [5, 20, 16, 18, 17, 6], [3, 16, 19, 5, 4], [2, 24, 14, 16, 3], [9, 16, 14, 23, 11, 10], [11, 22, 14, 15, 13, 12], [1, 15, 14, 21, 2]]
theorem checkedRing1769_2701 : ReverseStar.ringCheck adjRow1769 orders1769_2701 = true := by decide +kernel
noncomputable def orders1770_2702 : Rules.Star.Rows := [[8, 9, 15, 18, 19], [3, 4, 5, 16, 19, 18, 17, 20], [9, 10, 21, 17, 18, 13], [5, 6, 7, 19, 14], [14, 18, 15, 21, 22, 20], [13, 15, 17, 14, 19], [7, 8, 13, 18, 14, 16], [1, 2, 3, 14, 17, 22], [10, 11, 12, 22, 17, 15], [0, 1, 20, 17, 21, 12]]
theorem checkedRing1770_2702 : ReverseStar.ringCheck adjRow1770 orders1770_2702 = true := by decide +kernel
noncomputable def orders1771_2703 : Rules.Star.Rows := [[4, 5, 6, 23, 17, 16], [3, 4, 15, 17, 18, 21, 20, 19], [8, 9, 18, 16, 15, 23], [9, 10, 11, 21, 16, 17], [1, 2, 3, 16, 20, 24], [14, 24, 19, 16, 21, 22], [11, 12, 22, 20, 16, 18], [12, 13, 14, 20, 21], [6, 7, 8, 17, 15], [0, 1, 19, 20, 14]]
theorem checkedRing1771_2703 : ReverseStar.ringCheck adjRow1771 orders1771_2703 = true := by decide +kernel
noncomputable def orders1772_2704 : Rules.Star.Rows := [[11, 12, 23, 16, 19], [3, 4, 22, 18, 19], [14, 23, 25, 24, 19], [9, 10, 11, 19, 18, 21], [15, 22, 20, 21, 17, 19], [3, 15, 18, 17, 11, 14, 16, 24], [5, 6, 7, 21, 18, 22], [7, 8, 9, 17, 18, 20], [4, 5, 20, 18, 15], [12, 13, 25, 16, 14], [1, 2, 3, 19, 16, 25], [0, 1, 24, 16, 23, 13]]
theorem checkedRing1772_2704 : ReverseStar.ringCheck adjRow1772 orders1772_2704 = true := by decide +kernel
noncomputable def orders1777_2705 : Rules.Star.Rows := [[6, 7, 8, 14, 12], [4, 5, 6, 11, 14, 13, 17], [1, 2, 17, 12, 14, 16, 15, 18], [8, 16, 13, 12, 11], [9, 10, 18, 13, 16], [8, 9, 15, 13, 14], [2, 3, 4, 12, 13], [0, 1, 13, 15, 10]]
theorem checkedRing1777_2705 : ReverseStar.ringCheck adjRow1777 orders1777_2705 = true := by decide +kernel
noncomputable def orders1778_2706 : Rules.Star.Rows := [[8, 9, 15, 13, 12], [6, 7, 8, 11, 13], [5, 6, 12, 11, 15, 14, 17], [1, 2, 3, 17, 13, 15, 16, 18], [9, 16, 14, 13, 11], [9, 10, 18, 14, 15], [3, 4, 5, 13, 14], [0, 1, 14, 16, 10]]
theorem checkedRing1778_2706 : ReverseStar.ringCheck adjRow1778 orders1778_2706 = true := by decide +kernel
noncomputable def orders1779_2707 : Rules.Star.Rows := [[0, 1, 18, 13, 10], [4, 5, 6, 14, 17], [8, 9, 10, 11, 18, 15, 14], [6, 7, 8, 13, 15, 16, 17, 12], [2, 16, 14, 13, 18], [2, 3, 17, 14, 15], [3, 4, 12, 14, 16], [1, 2, 15, 13, 11]]
theorem checkedRing1779_2707 : ReverseStar.ringCheck adjRow1779 orders1779_2707 = true := by decide +kernel
noncomputable def orders1780_2708 : Rules.Star.Rows := [[2, 14, 17, 18, 13, 6, 15, 19], [6, 12, 18, 8, 7], [1, 20, 17, 12, 2], [5, 16, 19, 12, 6], [3, 19, 15, 5, 4], [9, 18, 12, 14, 20, 11, 10], [8, 13, 12, 17, 9], [2, 12, 15, 16, 3], [0, 11, 17, 14, 1]]
theorem checkedRing1780_2708 : ReverseStar.ringCheck adjRow1780 orders1780_2708 = true := by decide +kernel
noncomputable def orders1781_2709 : Rules.Star.Rows := [[0, 1, 19, 17, 11], [3, 20, 16, 15, 14, 9, 17, 18], [7, 8, 9, 13, 15], [6, 7, 14, 13, 16], [5, 6, 15, 13, 20], [9, 10, 11, 12, 19, 18, 13], [2, 3, 13, 17, 19], [1, 2, 18, 17, 12], [3, 4, 5, 16, 13]]
theorem checkedRing1781_2709 : ReverseStar.ringCheck adjRow1781 orders1781_2709 = true := by decide +kernel
noncomputable def orders1782_2710 : Rules.Star.Rows := [[3, 18, 16, 13, 14, 7, 20, 19], [9, 14, 12, 16, 10], [7, 12, 13, 9, 8], [0, 11, 17, 18, 1], [10, 13, 12, 18, 17], [10, 16, 18, 15, 11], [1, 15, 17, 16, 12, 3, 2], [3, 12, 20, 21, 4], [6, 21, 19, 12, 7], [4, 19, 20, 6, 5]]
theorem checkedRing1782_2710 : ReverseStar.ringCheck adjRow1782 orders1782_2710 = true := by decide +kernel
end DFlat.Cartwheel.Cover
