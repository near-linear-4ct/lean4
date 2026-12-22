import ReverseStar
import AdjProbeRows28
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders1792_2711 : Rules.Star.Rows := [[8, 9, 17, 15, 13], [7, 8, 12, 15, 14], [5, 6, 7, 13, 15], [4, 5, 14, 13, 12, 17, 16], [2, 3, 4, 15, 17, 18], [9, 10, 11, 19, 18, 16, 15, 12], [1, 2, 16, 17, 19], [0, 1, 18, 17, 11]]
theorem checkedRing1792_2711 : ReverseStar.ringCheck adjRow1792 orders1792_2711 = true := by decide +kernel
noncomputable def orders1793_2712 : Rules.Star.Rows := [[6, 7, 14, 13, 15], [9, 10, 11, 19, 16, 15, 12, 14], [7, 8, 9, 13, 12], [5, 6, 12, 13, 16, 18], [1, 2, 17, 18, 15, 13, 19], [2, 3, 4, 18, 16], [4, 5, 15, 16, 17], [0, 1, 16, 13, 11]]
theorem checkedRing1793_2712 : ReverseStar.ringCheck adjRow1793 orders1793_2712 = true := by decide +kernel
noncomputable def orders1794_2713 : Rules.Star.Rows := [[7, 8, 16, 13, 14], [3, 4, 5, 14, 12, 16, 15], [5, 6, 7, 12, 13], [1, 2, 3, 13, 16, 18, 17, 19], [8, 9, 18, 15, 13, 12], [10, 11, 19, 15, 18], [9, 10, 17, 15, 16], [0, 1, 15, 17, 11]]
theorem checkedRing1794_2713 : ReverseStar.ringCheck adjRow1794 orders1794_2713 = true := by decide +kernel
noncomputable def orders1795_2714 : Rules.Star.Rows := [[9, 10, 11, 19, 14, 13, 18, 17], [2, 3, 18, 12, 14], [1, 2, 13, 12, 19], [4, 5, 6, 16, 18], [6, 7, 17, 18, 15], [7, 8, 9, 12, 18, 16], [3, 4, 15, 16, 17, 12, 13], [0, 1, 14, 12, 11]]
theorem checkedRing1795_2714 : ReverseStar.ringCheck adjRow1795 orders1795_2714 = true := by decide +kernel
noncomputable def orders1796_2715 : Rules.Star.Rows := [[5, 6, 7, 15, 16, 13, 14], [10, 11, 19, 18, 17, 14, 12, 16], [3, 4, 5, 12, 13, 17], [7, 8, 9, 16, 12], [9, 10, 13, 12, 15], [2, 3, 14, 13, 18], [1, 2, 17, 13, 19], [0, 1, 18, 13, 11]]
theorem checkedRing1796_2715 : ReverseStar.ringCheck adjRow1796 orders1796_2715 = true := by decide +kernel
noncomputable def orders1798_2716 : Rules.Star.Rows := [[6, 7, 8, 13, 14], [8, 9, 16, 14, 12], [5, 6, 12, 13, 16, 17, 18, 15], [3, 4, 5, 14, 18], [9, 10, 17, 14, 13], [10, 11, 19, 18, 14, 16], [1, 2, 3, 15, 14, 17, 19], [0, 1, 18, 17, 11]]
theorem checkedRing1798_2716 : ReverseStar.ringCheck adjRow1798 orders1798_2716 = true := by decide +kernel
noncomputable def orders1799_2717 : Rules.Star.Rows := [[2, 3, 14, 17, 15], [5, 6, 7, 18, 14], [3, 4, 5, 13, 18, 17, 12], [1, 2, 12, 17, 19], [8, 9, 10, 17, 18], [10, 11, 19, 15, 12, 14, 18, 16], [7, 8, 16, 17, 14, 13], [0, 1, 15, 17, 11]]
theorem checkedRing1799_2717 : ReverseStar.ringCheck adjRow1799 orders1799_2717 = true := by decide +kernel
noncomputable def orders1802_2718 : Rules.Star.Rows := [[4, 5, 6, 16, 15], [1, 2, 17, 13, 19], [8, 9, 10, 19, 12, 17, 14, 16], [13, 17, 18, 15, 16], [3, 4, 11, 16, 14, 18], [6, 7, 8, 13, 14, 15, 11], [2, 18, 14, 13, 12], [2, 3, 15, 14, 17], [0, 1, 12, 13, 10]]
theorem checkedRing1802_2718 : ReverseStar.ringCheck adjRow1802 orders1802_2718 = true := by decide +kernel
noncomputable def orders1812_2719 : Rules.Star.Rows := [[9, 10, 11, 20, 14, 19], [8, 19, 14, 18, 16], [1, 17, 18, 13, 19, 12, 20], [2, 3, 4, 18, 17], [6, 7, 8, 13, 18], [1, 2, 15, 18, 14], [4, 5, 6, 16, 13, 14, 17, 15], [8, 9, 12, 14, 13], [0, 1, 14, 12, 11]]
theorem checkedRing1812_2719 : ReverseStar.ringCheck adjRow1812 orders1812_2719 = true := by decide +kernel
noncomputable def orders1815_2720 : Rules.Star.Rows := [[5, 15, 14, 13, 19], [1, 2, 3, 19, 12, 14, 17, 20], [9, 10, 17, 13, 12, 15, 16], [5, 6, 18, 16, 14, 12], [8, 9, 14, 15, 18], [10, 11, 20, 13, 14], [6, 7, 8, 16, 15], [3, 4, 5, 12, 13], [0, 1, 13, 17, 11]]
theorem checkedRing1815_2720 : ReverseStar.ringCheck adjRow1815 orders1815_2720 = true := by decide +kernel
noncomputable def orders1817_2721 : Rules.Star.Rows := [[2, 3, 19, 15, 17], [0, 1, 17, 16, 11], [9, 16, 17, 15, 20], [6, 7, 20, 14, 17, 12, 19, 18], [9, 10, 11, 13, 17, 14], [1, 2, 12, 15, 14, 16, 13], [4, 5, 6, 15, 19], [3, 4, 18, 15, 12], [7, 8, 9, 14, 15]]
theorem checkedRing1817_2721 : ReverseStar.ringCheck adjRow1817 orders1817_2721 = true := by decide +kernel
noncomputable def orders1818_2722 : Rules.Star.Rows := [[7, 8, 20, 14, 13], [5, 6, 7, 12, 14, 17], [10, 19, 15, 17, 13, 12, 20], [1, 2, 3, 16, 17, 14, 19, 18], [3, 4, 5, 17, 15], [5, 13, 14, 15, 16], [0, 1, 15, 19, 11], [10, 11, 18, 15, 14], [8, 9, 10, 14, 12]]
theorem checkedRing1818_2722 : ReverseStar.ringCheck adjRow1818 orders1818_2722 = true := by decide +kernel
noncomputable def orders1819_2723 : Rules.Star.Rows := [[6, 7, 8, 14, 13, 15, 16], [11, 20, 15, 12, 14, 18], [8, 9, 18, 13, 12], [1, 2, 3, 19, 16, 12, 13, 20], [6, 12, 15, 19, 17], [4, 5, 6, 16, 19], [9, 10, 11, 13, 14], [3, 4, 17, 16, 15], [0, 1, 15, 13, 11]]
theorem checkedRing1819_2723 : ReverseStar.ringCheck adjRow1819 orders1819_2723 = true := by decide +kernel
noncomputable def orders1833_2724 : Rules.Star.Rows := [[11, 13, 17, 15, 19], [0, 1, 16, 17, 12, 11], [4, 5, 6, 15, 17], [6, 7, 20, 18, 19, 12, 17, 14], [1, 2, 3, 17, 13], [3, 4, 14, 15, 12, 13, 16], [9, 10, 19, 15, 20], [10, 11, 12, 15, 18], [7, 8, 9, 18, 15]]
theorem checkedRing1833_2724 : ReverseStar.ringCheck adjRow1833 orders1833_2724 = true := by decide +kernel
noncomputable def orders1852_2725 : Rules.Star.Rows := [[13, 14, 18, 19, 15], [10, 17, 14, 12, 15], [1, 2, 3, 18, 12, 13, 17, 16], [9, 10, 13, 12, 19], [0, 1, 14, 17, 11], [10, 11, 16, 14, 13], [3, 20, 21, 7, 19, 12, 14], [7, 8, 9, 15, 12, 18], [3, 4, 22, 21, 18], [6, 7, 18, 20, 22], [4, 5, 6, 21, 20]]
theorem checkedRing1852_2725 : ReverseStar.ringCheck adjRow1852 orders1852_2725 = true := by decide +kernel
noncomputable def orders1797_2726 : Rules.Star.Rows := [[5, 6, 7, 14, 13, 15, 17], [9, 10, 15, 12, 14], [7, 8, 9, 13, 12], [10, 11, 19, 18, 16, 17, 12, 13], [2, 3, 4, 17, 15, 18], [4, 5, 12, 15, 16], [1, 2, 16, 15, 19], [0, 1, 18, 15, 11]]
theorem checkedRing1797_2726 : ReverseStar.ringCheck adjRow1797 orders1797_2726 = true := by decide +kernel
noncomputable def orders1800_2727 : Rules.Star.Rows := [[14, 16, 15, 18, 19], [3, 4, 5, 16, 14], [6, 7, 8, 15, 16], [2, 3, 12, 16, 11, 19], [8, 9, 10, 17, 18, 11, 16, 13], [5, 6, 13, 15, 11, 14, 12], [0, 1, 18, 15, 10], [1, 19, 11, 15, 17], [1, 2, 14, 11, 18]]
theorem checkedRing1800_2727 : ReverseStar.ringCheck adjRow1800 orders1800_2727 = true := by decide +kernel
noncomputable def orders1801_2728 : Rules.Star.Rows := [[1, 2, 3, 13, 14, 15, 16, 12], [0, 1, 11, 16, 10], [3, 4, 5, 14, 11], [5, 6, 19, 18, 15, 11, 13], [11, 14, 18, 17, 16], [9, 10, 12, 11, 15, 17], [8, 9, 16, 15, 18], [8, 17, 15, 14, 19], [6, 7, 8, 18, 14]]
theorem checkedRing1801_2728 : ReverseStar.ringCheck adjRow1801 orders1801_2728 = true := by decide +kernel
noncomputable def orders1803_2729 : Rules.Star.Rows := [[1, 2, 3, 13, 14, 16, 12], [0, 1, 11, 16, 19, 10], [3, 4, 5, 14, 11], [5, 6, 17, 18, 15, 16, 11, 13], [9, 19, 16, 14, 18], [11, 14, 15, 19, 12], [6, 7, 8, 18, 14], [8, 9, 15, 14, 17], [9, 10, 12, 16, 15]]
theorem checkedRing1803_2729 : ReverseStar.ringCheck adjRow1803 orders1803_2729 = true := by decide +kernel
noncomputable def orders1804_2730 : Rules.Star.Rows := [[1, 2, 19, 18, 16, 13, 12, 15], [8, 9, 10, 15, 11, 13, 14], [11, 16, 17, 14, 12], [7, 8, 12, 13, 17], [0, 1, 11, 12, 10], [5, 6, 17, 13, 11, 18], [6, 7, 14, 13, 16], [4, 5, 16, 11, 19], [2, 3, 4, 18, 11]]
theorem checkedRing1804_2730 : ReverseStar.ringCheck adjRow1804 orders1804_2730 = true := by decide +kernel
noncomputable def orders1805_2731 : Rules.Star.Rows := [[8, 9, 15, 17, 13, 19, 16, 14], [1, 2, 3, 19, 12, 17, 18], [7, 8, 12, 16, 20], [9, 10, 11, 17, 12], [4, 5, 20, 14, 12, 19], [11, 18, 13, 12, 15], [0, 1, 13, 17, 11], [3, 4, 16, 12, 13], [5, 6, 7, 14, 16]]
theorem checkedRing1805_2731 : ReverseStar.ringCheck adjRow1805 orders1805_2731 = true := by decide +kernel
noncomputable def orders1806_2732 : Rules.Star.Rows := [[7, 8, 9, 16, 17, 13, 14, 15], [1, 2, 3, 14, 12, 17, 19], [3, 4, 18, 15, 12, 13], [7, 12, 14, 18, 20], [9, 10, 11, 17, 12], [11, 19, 13, 12, 16], [4, 5, 20, 15, 14], [0, 1, 13, 17, 11], [5, 6, 7, 15, 18]]
theorem checkedRing1806_2732 : ReverseStar.ringCheck adjRow1806 orders1806_2732 = true := by decide +kernel
noncomputable def orders1807_2733 : Rules.Star.Rows := [[8, 9, 13, 15, 14, 19, 16, 17], [9, 10, 11, 15, 12], [1, 2, 3, 19, 12, 15, 18], [11, 18, 14, 12, 13], [5, 20, 17, 12, 19], [7, 8, 12, 16, 20], [0, 1, 14, 15, 11], [3, 4, 5, 16, 12, 14], [5, 6, 7, 17, 16]]
theorem checkedRing1807_2733 : ReverseStar.ringCheck adjRow1807 orders1807_2733 = true := by decide +kernel
noncomputable def orders1808_2734 : Rules.Star.Rows := [[4, 5, 6, 16, 13], [3, 4, 12, 16, 14, 20], [1, 20, 13, 16, 18], [7, 8, 9, 19, 16], [6, 7, 15, 19, 18, 14, 13, 12], [0, 1, 18, 19, 11], [1, 14, 16, 19, 17], [9, 10, 11, 17, 18, 16, 15], [1, 2, 3, 13, 14]]
theorem checkedRing1808_2734 : ReverseStar.ringCheck adjRow1808 orders1808_2734 = true := by decide +kernel
noncomputable def orders1809_2735 : Rules.Star.Rows := [[3, 4, 5, 16, 17, 14, 15, 13], [1, 2, 3, 12, 15, 19, 18], [10, 15, 12, 17, 20], [10, 19, 13, 12, 14], [5, 6, 7, 17, 12], [7, 8, 20, 14, 12, 16], [0, 1, 13, 19, 11], [10, 11, 18, 13, 15], [8, 9, 10, 14, 17]]
theorem checkedRing1809_2735 : ReverseStar.ringCheck adjRow1809 orders1809_2735 = true := by decide +kernel
noncomputable def orders1810_2736 : Rules.Star.Rows := [[1, 14, 16, 19, 20], [5, 6, 7, 16, 15], [1, 18, 15, 16, 12], [4, 5, 13, 16, 14, 18, 17], [7, 8, 9, 19, 12, 14, 15, 13], [2, 3, 4, 15, 18], [1, 2, 17, 15, 14], [9, 10, 11, 20, 12, 16], [0, 1, 12, 19, 11]]
theorem checkedRing1810_2736 : ReverseStar.ringCheck adjRow1810 orders1810_2736 = true := by decide +kernel
noncomputable def orders1811_2737 : Rules.Star.Rows := [[1, 19, 16, 13, 20], [9, 10, 11, 20, 12, 16, 15, 17], [2, 3, 4, 16, 19], [5, 6, 18, 17, 13, 16], [4, 5, 15, 13, 12, 19, 14], [8, 9, 13, 15, 18], [6, 7, 8, 17, 15], [1, 2, 14, 16, 12], [0, 1, 12, 13, 11]]
theorem checkedRing1811_2737 : ReverseStar.ringCheck adjRow1811 orders1811_2737 = true := by decide +kernel
noncomputable def orders1813_2738 : Rules.Star.Rows := [[9, 10, 11, 17, 15, 18], [3, 4, 19, 16, 14], [3, 13, 16, 15, 20], [1, 20, 14, 16, 18, 12, 17], [6, 7, 8, 18, 15, 14, 13, 19], [0, 1, 15, 12, 11], [8, 9, 12, 15, 16], [4, 5, 6, 16, 13], [1, 2, 3, 14, 15]]
theorem checkedRing1813_2738 : ReverseStar.ringCheck adjRow1813 orders1813_2738 = true := by decide +kernel
noncomputable def orders1814_2739 : Rules.Star.Rows := [[1, 2, 17, 13, 14, 15, 16, 20], [5, 6, 14, 12, 17, 18], [6, 7, 8, 19, 15, 12, 13], [10, 16, 12, 14, 19], [10, 11, 20, 12, 15], [2, 3, 18, 13, 12], [3, 4, 5, 13, 17], [8, 9, 10, 15, 14], [0, 1, 12, 16, 11]]
theorem checkedRing1814_2739 : ReverseStar.ringCheck adjRow1814 orders1814_2739 = true := by decide +kernel
noncomputable def orders1816_2740 : Rules.Star.Rows := [[1, 2, 3, 14, 13, 19, 18], [6, 7, 16, 15, 19, 12, 14, 17], [3, 4, 17, 13, 12], [10, 19, 13, 16, 20], [7, 8, 20, 15, 13], [4, 5, 6, 13, 14], [0, 1, 12, 19, 11], [10, 11, 18, 12, 13, 15], [8, 9, 10, 15, 16]]
theorem checkedRing1816_2740 : ReverseStar.ringCheck adjRow1816 orders1816_2740 = true := by decide +kernel
noncomputable def orders1820_2741 : Rules.Star.Rows := [[8, 9, 10, 16, 17, 15, 13, 14], [4, 5, 18, 14, 12, 15], [8, 12, 13, 18, 20], [3, 4, 13, 12, 17], [10, 11, 19, 17, 12], [1, 2, 3, 15, 12, 16, 19], [5, 6, 20, 14, 13], [0, 1, 17, 16, 11], [6, 7, 8, 14, 18]]
theorem checkedRing1820_2741 : ReverseStar.ringCheck adjRow1820 orders1820_2741 = true := by decide +kernel
noncomputable def orders1821_2742 : Rules.Star.Rows := [[5, 6, 16, 13, 20], [2, 3, 20, 12, 16, 15], [8, 9, 19, 15, 16], [1, 2, 13, 16, 14, 19, 18, 17], [6, 7, 8, 14, 15, 13, 12], [0, 1, 15, 18, 11], [10, 11, 17, 15, 19], [9, 10, 18, 15, 14], [3, 4, 5, 12, 13]]
theorem checkedRing1821_2742 : ReverseStar.ringCheck adjRow1821 orders1821_2742 = true := by decide +kernel
noncomputable def orders1822_2743 : Rules.Star.Rows := [[4, 5, 6, 13, 14], [6, 7, 19, 17, 18, 14, 12], [2, 3, 4, 12, 13, 18, 15, 16], [10, 11, 20, 16, 14, 18], [1, 2, 14, 15, 20], [9, 10, 18, 13, 19], [10, 15, 14, 13, 17], [7, 8, 9, 17, 13], [0, 1, 16, 15, 11]]
theorem checkedRing1822_2743 : ReverseStar.ringCheck adjRow1822 orders1822_2743 = true := by decide +kernel
noncomputable def orders1823_2744 : Rules.Star.Rows := [[9, 10, 14, 16, 17, 20, 18, 13], [8, 9, 12, 18, 15], [10, 11, 19, 16, 12], [6, 7, 8, 13, 18], [1, 2, 3, 17, 12, 14, 19], [3, 4, 20, 12, 16], [5, 6, 15, 13, 12, 20], [0, 1, 16, 14, 11], [4, 5, 18, 12, 17]]
theorem checkedRing1823_2744 : ReverseStar.ringCheck adjRow1823 orders1823_2744 = true := by decide +kernel
noncomputable def orders1824_2745 : Rules.Star.Rows := [[1, 2, 3, 16, 13, 19], [10, 11, 19, 12, 16, 14, 18, 20], [7, 18, 13, 16, 15], [6, 7, 14, 16, 17], [3, 4, 17, 15, 14, 13, 12], [4, 5, 6, 15, 16], [7, 8, 20, 13, 14], [0, 1, 12, 13, 11], [8, 9, 10, 13, 18]]
theorem checkedRing1824_2745 : ReverseStar.ringCheck adjRow1824 orders1824_2745 = true := by decide +kernel
noncomputable def orders1825_2746 : Rules.Star.Rows := [[4, 5, 6, 19, 18], [1, 2, 18, 14, 16, 15, 17, 20], [7, 16, 13, 18, 19], [8, 9, 17, 13, 16], [7, 8, 15, 13, 14], [9, 10, 11, 20, 13, 15], [2, 3, 4, 12, 19, 14, 13], [6, 7, 14, 18, 12], [0, 1, 13, 17, 11]]
theorem checkedRing1825_2746 : ReverseStar.ringCheck adjRow1825 orders1825_2746 = true := by decide +kernel
noncomputable def orders1826_2747 : Rules.Star.Rows := [[5, 6, 7, 13, 19], [7, 8, 14, 19, 12], [8, 16, 18, 19, 13], [9, 10, 11, 20, 18, 16], [8, 9, 15, 18, 14], [2, 3, 4, 19, 18], [1, 2, 17, 19, 14, 16, 15, 20], [4, 5, 12, 13, 14, 18, 17], [0, 1, 18, 15, 11]]
theorem checkedRing1826_2747 : ReverseStar.ringCheck adjRow1826 orders1826_2747 = true := by decide +kernel
noncomputable def orders1827_2748 : Rules.Star.Rows := [[10, 13, 16, 15, 17], [9, 14, 16, 12, 10], [7, 16, 13, 9, 8], [4, 18, 19, 20, 17, 12, 16, 5], [5, 15, 12, 13, 14, 7, 6], [10, 12, 15, 20, 11], [2, 19, 15, 4, 3], [1, 20, 15, 18, 2], [0, 11, 17, 15, 19, 1]]
theorem checkedRing1827_2748 : ReverseStar.ringCheck adjRow1827 orders1827_2748 = true := by decide +kernel
noncomputable def orders1828_2749 : Rules.Star.Rows := [[9, 15, 13, 18, 19], [1, 2, 16, 17, 18, 12, 15, 20], [6, 7, 8, 19, 18], [9, 10, 11, 20, 13, 12], [2, 3, 4, 17, 13], [4, 5, 18, 13, 16], [5, 6, 14, 19, 12, 13, 17], [8, 9, 12, 18, 14], [0, 1, 13, 15, 11]]
theorem checkedRing1828_2749 : ReverseStar.ringCheck adjRow1828 orders1828_2749 = true := by decide +kernel
noncomputable def orders1829_2750 : Rules.Star.Rows := [[3, 4, 15, 16, 19, 18, 14], [9, 10, 11, 17, 18], [2, 3, 12, 18, 20], [4, 5, 6, 16, 12], [6, 7, 19, 12, 15], [0, 1, 20, 18, 13, 11], [8, 9, 13, 17, 20, 14, 12, 19], [7, 8, 18, 12, 16], [1, 2, 14, 18, 17]]
theorem checkedRing1829_2750 : ReverseStar.ringCheck adjRow1829 orders1829_2750 = true := by decide +kernel
noncomputable def orders1830_2751 : Rules.Star.Rows := [[6, 7, 8, 17, 13], [4, 5, 6, 12, 17, 19, 18, 20], [10, 11, 16, 17, 15], [8, 9, 10, 14, 17], [0, 1, 19, 17, 14, 11], [8, 15, 14, 16, 19, 13, 12], [1, 2, 20, 13, 19], [1, 18, 13, 17, 16], [2, 3, 4, 13, 18]]
theorem checkedRing1830_2751 : ReverseStar.ringCheck adjRow1830 orders1830_2751 = true := by decide +kernel
noncomputable def orders1831_2752 : Rules.Star.Rows := [[5, 6, 7, 13, 19, 18, 17, 20], [7, 8, 15, 14, 16, 19, 12], [10, 11, 16, 13, 15], [8, 9, 10, 14, 13], [0, 1, 19, 13, 14, 11], [2, 3, 20, 12, 18], [1, 2, 17, 12, 19], [1, 18, 12, 13, 16], [3, 4, 5, 12, 17]]
theorem checkedRing1831_2752 : ReverseStar.ringCheck adjRow1831 orders1831_2752 = true := by decide +kernel
noncomputable def orders1832_2753 : Rules.Star.Rows := [[1, 2, 13, 16, 18], [2, 3, 4, 14, 16, 12], [4, 5, 15, 16, 13], [5, 6, 7, 20, 19, 17, 16, 14], [11, 18, 12, 13, 14, 15, 17], [10, 11, 16, 15, 19], [0, 1, 12, 16, 11], [9, 10, 17, 15, 20], [7, 8, 9, 19, 15]]
theorem checkedRing1832_2753 : ReverseStar.ringCheck adjRow1832 orders1832_2753 = true := by decide +kernel
noncomputable def orders1834_2754 : Rules.Star.Rows := [[10, 11, 14, 15, 17, 13, 16], [4, 5, 20, 18, 19, 16, 12, 17], [0, 1, 15, 12, 11], [1, 2, 3, 17, 12, 14], [9, 10, 12, 13, 19], [3, 4, 13, 12, 15], [7, 8, 19, 13, 20], [8, 9, 16, 13, 18], [5, 6, 7, 18, 13]]
theorem checkedRing1834_2754 : ReverseStar.ringCheck adjRow1834 orders1834_2754 = true := by decide +kernel
noncomputable def orders1835_2755 : Rules.Star.Rows := [[7, 8, 9, 15, 14], [2, 18, 16, 7, 13, 15, 19, 20], [9, 10, 19, 14, 13], [6, 7, 14, 18, 17], [4, 5, 6, 16, 18], [2, 3, 4, 17, 16, 14], [10, 11, 12, 21, 20, 14, 15], [1, 2, 14, 19, 21], [0, 1, 20, 19, 12]]
theorem checkedRing1835_2755 : ReverseStar.ringCheck adjRow1835 orders1835_2755 = true := by decide +kernel
noncomputable def orders1836_2756 : Rules.Star.Rows := [[10, 11, 17, 14, 15], [6, 7, 8, 15, 13, 17], [8, 9, 10, 13, 14], [4, 5, 6, 17, 18], [6, 14, 13, 11, 19, 20, 18, 16], [3, 4, 16, 17, 20], [11, 12, 21, 20, 17], [1, 2, 3, 18, 17, 19, 21], [0, 1, 20, 19, 12]]
theorem checkedRing1836_2756 : ReverseStar.ringCheck adjRow1836 orders1836_2756 = true := by decide +kernel
noncomputable def orders1837_2757 : Rules.Star.Rows := [[6, 7, 8, 19, 20], [1, 17, 20, 19, 9, 15, 18, 21], [9, 10, 11, 18, 14], [3, 4, 5, 20, 17], [1, 2, 3, 16, 20, 14], [11, 12, 21, 14, 15], [8, 9, 14, 20, 13], [5, 6, 13, 19, 14, 17, 16], [0, 1, 14, 18, 12]]
theorem checkedRing1837_2757 : ReverseStar.ringCheck adjRow1837 orders1837_2757 = true := by decide +kernel
noncomputable def orders1838_2758 : Rules.Star.Rows := [[6, 7, 8, 18, 21], [2, 3, 4, 19, 16], [1, 16, 19, 20, 15], [0, 1, 14, 20, 17, 11], [1, 2, 13, 19, 14], [9, 10, 11, 15, 20], [8, 20, 19, 21, 12], [4, 5, 21, 18, 20, 14, 16, 13], [8, 9, 17, 15, 14, 19, 18], [5, 6, 12, 18, 19]]
theorem checkedRing1838_2758 : ReverseStar.ringCheck adjRow1838 orders1838_2758 = true := by decide +kernel
noncomputable def orders1839_2759 : Rules.Star.Rows := [[10, 11, 21, 20, 16], [2, 3, 17, 14, 19], [13, 17, 18, 20, 19], [4, 5, 6, 18, 17], [8, 9, 10, 12, 20], [3, 4, 15, 18, 14, 13], [6, 7, 8, 20, 14, 17, 15], [1, 2, 13, 14, 20], [1, 19, 14, 18, 8, 16, 12, 21], [0, 1, 20, 12, 11]]
theorem checkedRing1839_2759 : ReverseStar.ringCheck adjRow1839 orders1839_2759 = true := by decide +kernel
noncomputable def orders1840_2760 : Rules.Star.Rows := [[3, 14, 21, 20, 19], [3, 4, 18, 21, 13], [11, 12, 22, 20, 17, 16], [9, 10, 11, 15, 17], [8, 9, 16, 15, 20], [4, 5, 6, 21, 14], [1, 2, 3, 13, 20], [1, 19, 13, 21, 8, 17, 15, 22], [6, 7, 8, 20, 13, 14, 18], [0, 1, 20, 15, 12]]
theorem checkedRing1840_2760 : ReverseStar.ringCheck adjRow1840 orders1840_2760 = true := by decide +kernel
noncomputable def orders1841_2761 : Rules.Star.Rows := [[10, 11, 21, 17, 16], [7, 8, 19, 16, 15], [7, 14, 16, 18, 22], [3, 18, 15, 14, 19, 10, 13, 17], [1, 2, 3, 16, 13, 21, 20], [3, 4, 5, 22, 15, 16], [8, 9, 10, 16, 14], [0, 1, 17, 21, 12], [11, 12, 20, 17, 13], [5, 6, 7, 15, 18]]
theorem checkedRing1841_2761 : ReverseStar.ringCheck adjRow1841 orders1841_2761 = true := by decide +kernel
noncomputable def orders1842_2762 : Rules.Star.Rows := [[0, 1, 18, 14, 12], [11, 12, 13, 18, 19], [3, 4, 5, 16, 20, 17], [5, 6, 21, 20, 15], [3, 15, 20, 18, 22], [1, 22, 17, 20, 9, 19, 14, 13], [9, 10, 11, 14, 18], [8, 9, 18, 17, 15, 16, 21], [6, 7, 8, 20, 16], [1, 2, 3, 17, 18]]
theorem checkedRing1842_2762 : ReverseStar.ringCheck adjRow1842 orders1842_2762 = true := by decide +kernel
noncomputable def orders1843_2763 : Rules.Star.Rows := [[10, 11, 12, 22, 21, 20], [1, 2, 3, 16, 15, 20, 21], [5, 6, 20, 14, 16], [3, 4, 5, 15, 14], [9, 10, 20, 18, 19], [6, 7, 19, 17, 20], [7, 8, 9, 17, 18], [6, 18, 17, 10, 13, 21, 14, 15], [1, 14, 20, 13, 22], [0, 1, 21, 13, 12]]
theorem checkedRing1843_2763 : ReverseStar.ringCheck adjRow1843 orders1843_2763 = true := by decide +kernel
noncomputable def orders1844_2764 : Rules.Star.Rows := [[4, 14, 20, 19, 12, 21, 18, 15], [2, 20, 13, 4, 3], [4, 13, 18, 17, 16, 6, 5], [6, 15, 17, 8, 7], [8, 16, 15, 18, 9], [9, 17, 15, 13, 21, 22], [0, 12, 13, 20, 1], [1, 19, 13, 14, 2], [11, 22, 18, 13, 12], [9, 18, 21, 11, 10]]
theorem checkedRing1844_2764 : ReverseStar.ringCheck adjRow1844 orders1844_2764 = true := by decide +kernel
noncomputable def orders1845_2765 : Rules.Star.Rows := [[5, 6, 14, 21, 15], [6, 7, 8, 21, 13], [5, 13, 21, 19, 18], [10, 11, 12, 22, 20, 19], [2, 3, 4, 18, 19], [4, 5, 15, 19, 17], [2, 17, 18, 15, 21, 10, 16, 20], [1, 2, 19, 16, 22], [8, 9, 10, 19, 15, 13, 14], [0, 1, 20, 16, 12]]
theorem checkedRing1845_2765 : ReverseStar.ringCheck adjRow1845 orders1845_2765 = true := by decide +kernel
noncomputable def orders1846_2766 : Rules.Star.Rows := [[1, 2, 3, 14, 15, 21, 20], [3, 19, 18, 17, 16, 10, 15, 13], [10, 11, 21, 13, 14], [9, 10, 14, 17, 22], [6, 7, 22, 16, 14, 18], [5, 6, 17, 14, 19], [3, 4, 5, 18, 14], [0, 1, 13, 21, 12], [11, 12, 20, 13, 15], [7, 8, 9, 16, 17]]
theorem checkedRing1846_2766 : ReverseStar.ringCheck adjRow1846 orders1846_2766 = true := by decide +kernel
noncomputable def orders1847_2767 : Rules.Star.Rows := [[8, 9, 10, 21, 14], [7, 8, 13, 21, 15], [7, 14, 21, 19, 18], [10, 11, 12, 22, 20, 21], [4, 5, 6, 18, 19], [6, 7, 15, 19, 17], [2, 3, 4, 17, 18, 15, 21], [1, 2, 21, 16, 22], [2, 19, 15, 14, 13, 10, 16, 20], [0, 1, 20, 16, 12]]
theorem checkedRing1847_2767 : ReverseStar.ringCheck adjRow1847 orders1847_2767 = true := by decide +kernel
noncomputable def orders1848_2768 : Rules.Star.Rows := [[0, 1, 22, 20, 21, 12], [5, 6, 15, 19, 16], [6, 7, 8, 19, 14], [4, 5, 14, 19, 17], [2, 3, 4, 16, 19], [9, 10, 11, 21, 20], [2, 17, 16, 14, 15, 8, 20, 22], [8, 9, 18, 21, 13, 22, 19], [11, 12, 13, 20, 18], [1, 2, 19, 20, 13]]
theorem checkedRing1848_2768 : ReverseStar.ringCheck adjRow1848 orders1848_2768 = true := by decide +kernel
noncomputable def orders1849_2769 : Rules.Star.Rows := [[10, 11, 12, 22, 15, 20], [2, 3, 4, 19, 21], [1, 2, 21, 16, 20, 13, 22], [8, 9, 20, 15, 21], [6, 7, 8, 21, 18], [5, 6, 17, 21, 19], [4, 5, 18, 21, 14], [9, 10, 13, 15, 16], [2, 14, 19, 18, 17, 8, 16, 15], [0, 1, 15, 13, 12]]
theorem checkedRing1849_2769 : ReverseStar.ringCheck adjRow1849 orders1849_2769 = true := by decide +kernel
noncomputable def orders1850_2770 : Rules.Star.Rows := [[9, 15, 17, 14, 21], [1, 22, 18, 14, 17, 3, 2], [12, 17, 13, 18, 21], [7, 17, 12, 9, 8], [3, 17, 19, 20, 4], [3, 13, 14, 12, 15, 7, 19, 16], [10, 21, 14, 13, 22, 11], [6, 20, 16, 17, 7], [4, 16, 19, 6, 5], [9, 12, 14, 18, 10], [0, 11, 18, 13, 1]]
theorem checkedRing1850_2770 : ReverseStar.ringCheck adjRow1850 orders1850_2770 = true := by decide +kernel
noncomputable def orders1851_2771 : Rules.Star.Rows := [[5, 6, 22, 18, 20], [3, 4, 5, 20, 19], [15, 19, 20, 21, 17], [1, 2, 19, 14, 17], [0, 1, 17, 21, 11], [1, 15, 14, 21, 16], [8, 9, 20, 12, 22], [2, 3, 13, 20, 14, 15], [5, 12, 18, 9, 21, 14, 19, 13], [9, 10, 11, 16, 17, 14, 20], [6, 7, 8, 18, 12]]
theorem checkedRing1851_2771 : ReverseStar.ringCheck adjRow1851 orders1851_2771 = true := by decide +kernel
noncomputable def orders1853_2772 : Rules.Star.Rows := [[8, 9, 10, 21, 19], [7, 8, 19, 18, 22], [3, 4, 19, 20, 17], [1, 2, 17, 20, 21, 16], [0, 1, 15, 21, 11], [2, 3, 14, 20, 15], [4, 5, 22, 13, 19], [4, 18, 13, 8, 12, 21, 20, 14], [14, 19, 21, 15, 17], [10, 11, 16, 15, 20, 19, 12], [5, 6, 7, 13, 18]]
theorem checkedRing1853_2772 : ReverseStar.ringCheck adjRow1853 orders1853_2772 = true := by decide +kernel
noncomputable def orders1854_2773 : Rules.Star.Rows := [[10, 11, 14, 20, 23], [7, 20, 13, 11, 15, 16, 18, 19], [11, 12, 17, 16, 14], [1, 2, 3, 18, 14, 15, 17], [0, 1, 16, 15, 12], [3, 4, 22, 19, 14, 16], [7, 14, 18, 22, 21], [7, 8, 23, 13, 14], [5, 6, 7, 19, 22], [4, 5, 21, 19, 18], [8, 9, 10, 13, 20]]
theorem checkedRing1854_2773 : ReverseStar.ringCheck adjRow1854 orders1854_2773 = true := by decide +kernel
noncomputable def orders1855_2774 : Rules.Star.Rows := [[0, 1, 14, 21, 12], [1, 2, 20, 15, 18, 21, 13], [9, 18, 14, 20, 16], [8, 9, 15, 20, 22], [5, 6, 20, 19, 23], [9, 10, 11, 21, 14, 15], [2, 3, 23, 17, 20], [2, 19, 17, 6, 22, 16, 15, 14], [11, 12, 13, 14, 18], [6, 7, 8, 16, 20], [3, 4, 5, 17, 19]]
theorem checkedRing1855_2774 : ReverseStar.ringCheck adjRow1855 orders1855_2774 = true := by decide +kernel
end DFlat.Cartwheel.Cover
