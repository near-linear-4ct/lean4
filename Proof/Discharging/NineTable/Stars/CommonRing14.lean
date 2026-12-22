import ReverseStar
import AdjProbeRows14
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders896_1761 : Rules.Star.Rows := [[13, 16, 21, 14, 22], [1, 2, 16, 12, 22], [8, 9, 17, 15, 22, 12, 21], [0, 1, 22, 14, 17, 11], [2, 3, 19, 18, 21, 12, 13], [9, 10, 11, 15, 14], [6, 21, 16, 19, 20], [3, 4, 20, 18, 16], [4, 5, 6, 18, 19], [6, 7, 8, 14, 12, 16, 18], [1, 13, 12, 14, 15]]
theorem checkedRing896_1761 : ReverseStar.ringCheck adjRow896 orders896_1761 = true := by decide +kernel
noncomputable def orders897_1762 : Rules.Star.Rows := [[2, 3, 4, 14, 22, 16], [4, 18, 19, 10, 17, 22, 13], [1, 16, 22, 17, 23], [1, 2, 13, 22, 15], [10, 11, 12, 23, 15, 22, 14], [4, 5, 21, 19, 14], [8, 9, 10, 14, 18, 21, 20], [6, 7, 8, 19, 21], [5, 6, 20, 19, 18], [13, 14, 17, 15, 16], [0, 1, 15, 17, 12]]
theorem checkedRing897_1762 : ReverseStar.ringCheck adjRow897 orders897_1762 = true := by decide +kernel
noncomputable def orders898_1763 : Rules.Star.Rows := [[4, 5, 6, 22, 21, 19, 18], [15, 16, 20, 18, 17], [1, 16, 14, 17, 23], [1, 2, 20, 14, 15], [10, 11, 12, 23, 15, 14, 18], [4, 13, 19, 10, 17, 14, 20], [9, 10, 18, 13, 21], [2, 3, 4, 18, 14, 16], [8, 9, 19, 13, 22], [6, 7, 8, 21, 13], [0, 1, 15, 17, 12]]
theorem checkedRing898_1763 : ReverseStar.ringCheck adjRow898 orders898_1763 = true := by decide +kernel
noncomputable def orders899_1764 : Rules.Star.Rows := [[4, 5, 6, 14, 19, 18, 20], [6, 21, 22, 10, 17, 19, 13], [7, 8, 9, 22, 21], [1, 18, 19, 17, 23], [10, 11, 12, 23, 16, 19, 14], [1, 2, 20, 13, 19, 16], [13, 14, 17, 16, 18], [2, 3, 4, 13, 18], [6, 7, 15, 22, 14], [9, 10, 14, 21, 15], [0, 1, 16, 17, 12]]
theorem checkedRing899_1764 : ReverseStar.ringCheck adjRow899 orders899_1764 = true := by decide +kernel
noncomputable def orders900_1765 : Rules.Star.Rows := [[3, 4, 5, 17, 15, 14, 19], [8, 9, 19, 13, 15], [7, 8, 14, 13, 17], [10, 11, 21, 20, 18], [5, 6, 7, 15, 13], [9, 10, 16, 20, 19], [3, 13, 14, 9, 18, 20, 22], [16, 21, 22, 19, 18], [11, 12, 23, 22, 20, 16], [1, 2, 3, 19, 20, 21, 23], [0, 1, 22, 21, 12]]
theorem checkedRing900_1765 : ReverseStar.ringCheck adjRow900 orders900_1765 = true := by decide +kernel
noncomputable def orders901_1766 : Rules.Star.Rows := [[8, 9, 14, 22, 15], [9, 10, 20, 22, 13], [7, 8, 13, 22, 19, 18], [10, 11, 12, 23, 17, 21, 20], [1, 2, 21, 16, 23], [5, 6, 7, 15, 19], [3, 4, 5, 18, 15, 22, 20], [3, 19, 22, 14, 10, 16, 21], [2, 3, 20, 16, 17], [13, 14, 20, 19, 15], [0, 1, 17, 16, 12]]
theorem checkedRing901_1766 : ReverseStar.ringCheck adjRow901 orders901_1766 = true := by decide +kernel
noncomputable def orders902_1767 : Rules.Star.Rows := [[12, 13, 24, 16, 18, 21], [4, 5, 6, 19, 22], [1, 20, 18, 14, 24], [1, 2, 3, 23, 20], [8, 9, 10, 21, 14, 16, 20], [6, 7, 8, 20, 23, 22, 15], [1, 17, 23, 19, 8, 18, 16], [10, 11, 12, 14, 18], [3, 4, 15, 19, 23], [3, 22, 19, 20, 17], [0, 1, 16, 14, 13]]
theorem checkedRing902_1767 : ReverseStar.ringCheck adjRow902 orders902_1767 = true := by decide +kernel
noncomputable def orders903_1768 : Rules.Star.Rows := [[4, 5, 18, 19, 21], [8, 9, 10, 20, 22], [5, 6, 7, 17, 18], [7, 22, 20, 18, 16], [5, 16, 17, 20, 12, 19, 14], [12, 13, 24, 23, 21, 14, 18], [10, 11, 12, 18, 17, 22, 15], [2, 3, 4, 14, 19, 23], [7, 8, 15, 20, 17], [1, 2, 21, 19, 24], [0, 1, 23, 19, 13]]
theorem checkedRing903_1768 : ReverseStar.ringCheck adjRow903 orders903_1768 = true := by decide +kernel
noncomputable def orders904_1769 : Rules.Star.Rows := [[8, 9, 10, 16, 21], [5, 20, 19, 16, 12, 17, 18], [10, 11, 12, 15, 19, 21, 14], [12, 13, 24, 22, 23, 18, 15], [4, 5, 15, 17, 23], [7, 21, 16, 15, 20], [5, 6, 7, 19, 15], [7, 8, 14, 16, 19], [1, 2, 3, 23, 17, 24], [3, 4, 18, 17, 22], [0, 1, 22, 17, 13]]
theorem checkedRing904_1769 : ReverseStar.ringCheck adjRow904 orders904_1769 = true := by decide +kernel
noncomputable def orders905_1770 : Rules.Star.Rows := [[2, 15, 22, 8, 23, 17, 20], [2, 3, 4, 19, 18, 22, 14], [12, 13, 24, 20, 21], [10, 21, 20, 14, 23], [6, 7, 22, 15, 19], [4, 5, 6, 18, 15], [1, 2, 14, 17, 21, 16, 24], [10, 11, 12, 16, 20, 17], [7, 8, 14, 15, 18], [8, 9, 10, 17, 14], [0, 1, 20, 16, 13]]
theorem checkedRing905_1770 : ReverseStar.ringCheck adjRow905 orders905_1770 = true := by decide +kernel
noncomputable def orders906_1771 : Rules.Star.Rows := [[4, 5, 17, 23, 21], [9, 10, 20, 18, 19, 16], [7, 8, 9, 15, 19], [5, 19, 18, 12, 22, 23, 14], [12, 17, 19, 15, 20], [5, 6, 7, 16, 15, 18, 17], [10, 11, 12, 18, 15], [2, 3, 4, 14, 23], [12, 13, 24, 23, 17], [1, 2, 21, 14, 17, 22, 24], [0, 1, 23, 22, 13]]
theorem checkedRing906_1771 : ReverseStar.ringCheck adjRow906 orders906_1771 = true := by decide +kernel
noncomputable def orders907_1772 : Rules.Star.Rows := [[1, 22, 23, 18, 24], [3, 4, 5, 20, 21], [7, 8, 17, 23, 22], [8, 9, 10, 23, 16], [11, 12, 13, 24, 14, 23], [1, 2, 21, 20, 22], [5, 6, 7, 22, 19, 21, 15], [2, 3, 15, 20, 19], [1, 19, 20, 7, 16, 23, 14], [10, 11, 18, 14, 22, 16, 17], [0, 1, 14, 18, 13]]
theorem checkedRing907_1772 : ReverseStar.ringCheck adjRow907 orders907_1772 = true := by decide +kernel
noncomputable def orders908_1773 : Rules.Star.Rows := [[0, 1, 23, 21, 13], [5, 6, 17, 16, 19, 20, 24], [8, 9, 18, 19, 15, 17], [6, 7, 8, 16, 15], [9, 10, 11, 19, 16], [11, 20, 15, 16, 18], [3, 24, 15, 19, 11, 21, 22], [11, 12, 13, 14, 23, 22, 20], [2, 3, 20, 21, 23], [1, 2, 22, 21, 14], [3, 4, 5, 15, 20]]
theorem checkedRing908_1773 : ReverseStar.ringCheck adjRow908 orders908_1773 = true := by decide +kernel
noncomputable def orders909_1774 : Rules.Star.Rows := [[6, 7, 22, 15, 21], [1, 2, 3, 20, 21, 14, 22], [7, 8, 17, 23, 22], [8, 9, 10, 23, 16], [11, 12, 13, 24, 19, 23], [1, 22, 23, 18, 24], [3, 4, 5, 21, 15], [5, 6, 14, 15, 20], [1, 15, 14, 7, 16, 23, 19], [10, 11, 18, 19, 22, 16, 17], [0, 1, 19, 18, 13]]
theorem checkedRing909_1774 : ReverseStar.ringCheck adjRow909 orders909_1774 = true := by decide +kernel
noncomputable def orders910_1775 : Rules.Star.Rows := [[3, 4, 5, 18, 15, 16, 20], [7, 8, 16, 14, 18], [8, 24, 19, 20, 14, 15], [1, 2, 3, 20, 21, 23, 22], [5, 6, 7, 15, 14], [10, 11, 20, 16, 24], [3, 14, 16, 19, 11, 21, 17], [11, 12, 23, 17, 20], [0, 1, 17, 23, 13], [12, 13, 22, 17, 21], [8, 9, 10, 19, 16]]
theorem checkedRing910_1775 : ReverseStar.ringCheck adjRow910 orders910_1775 = true := by decide +kernel
noncomputable def orders911_1776 : Rules.Star.Rows := [[3, 4, 5, 18, 15, 22, 20], [7, 8, 22, 14, 18], [1, 2, 23, 21, 17], [0, 1, 16, 21, 13], [5, 6, 7, 15, 14], [10, 11, 20, 22, 24], [3, 14, 22, 19, 11, 21, 23], [11, 12, 13, 17, 16, 23, 20], [8, 24, 19, 20, 14, 15], [2, 3, 20, 21, 16], [8, 9, 10, 19, 22]]
theorem checkedRing911_1776 : ReverseStar.ringCheck adjRow911 orders911_1776 = true := by decide +kernel
noncomputable def orders912_1777 : Rules.Star.Rows := [[11, 12, 22, 23, 20], [9, 10, 11, 20, 16], [8, 9, 15, 20, 17, 21], [3, 4, 18, 19, 21, 16, 20], [4, 5, 6, 19, 17], [6, 7, 21, 17, 18], [3, 17, 16, 15, 11, 14, 23], [7, 8, 16, 17, 19], [12, 13, 24, 23, 14], [1, 2, 3, 20, 14, 22, 24], [0, 1, 23, 22, 13]]
theorem checkedRing912_1777 : ReverseStar.ringCheck adjRow912 orders912_1777 = true := by decide +kernel
noncomputable def orders913_1778 : Rules.Star.Rows := [[5, 6, 7, 21, 18], [11, 12, 13, 24, 17, 16, 20], [2, 3, 20, 15, 17], [1, 2, 16, 15, 24], [5, 14, 21, 19, 23, 20, 22], [8, 9, 10, 23, 18, 21], [3, 22, 18, 23, 11, 15, 16], [7, 8, 19, 18, 14], [3, 4, 5, 18, 20], [10, 11, 20, 18, 19], [0, 1, 17, 15, 13]]
theorem checkedRing913_1778 : ReverseStar.ringCheck adjRow913 orders913_1778 = true := by decide +kernel
noncomputable def orders914_1779 : Rules.Star.Rows := [[6, 7, 8, 21, 20], [3, 4, 23, 20, 16], [3, 15, 20, 19, 11, 17, 22], [11, 12, 13, 24, 18, 22, 16], [1, 2, 22, 17, 24], [10, 11, 16, 20, 21], [6, 14, 21, 19, 16, 15, 23], [8, 9, 10, 19, 20, 14], [2, 3, 16, 17, 18], [4, 5, 6, 20, 15], [0, 1, 18, 17, 13]]
theorem checkedRing914_1779 : ReverseStar.ringCheck adjRow914 orders914_1779 = true := by decide +kernel
noncomputable def orders915_1780 : Rules.Star.Rows := [[11, 12, 13, 17, 16, 23, 21], [3, 4, 18, 22, 21], [1, 2, 23, 14, 17], [0, 1, 16, 14, 13], [4, 5, 6, 20, 22, 15], [10, 11, 21, 22, 24], [6, 7, 8, 22, 18], [3, 15, 22, 19, 11, 14, 23], [8, 24, 19, 21, 15, 18, 20], [2, 3, 21, 14, 16], [8, 9, 10, 19, 22]]
theorem checkedRing915_1780 : ReverseStar.ringCheck adjRow915 orders915_1780 = true := by decide +kernel
noncomputable def orders916_1781 : Rules.Star.Rows := [[10, 11, 12, 15, 19, 20], [12, 13, 24, 19, 14], [7, 8, 23, 22, 21], [2, 3, 4, 22, 18], [2, 17, 22, 23, 9, 20, 19], [1, 2, 18, 20, 14, 15, 24], [9, 10, 14, 19, 18], [5, 6, 7, 16, 22], [4, 5, 21, 16, 23, 18, 17], [8, 9, 18, 22, 16], [0, 1, 19, 15, 13]]
theorem checkedRing916_1781 : ReverseStar.ringCheck adjRow916 orders916_1781 = true := by decide +kernel
noncomputable def orders917_1782 : Rules.Star.Rows := [[2, 3, 17, 23, 15], [1, 2, 14, 23, 16], [0, 1, 15, 23, 13], [3, 18, 21, 10, 20, 23, 14], [3, 4, 24, 19, 22, 21, 17], [6, 7, 22, 18, 24], [10, 11, 12, 23, 17], [9, 10, 17, 18, 22], [7, 8, 9, 21, 18, 19], [12, 13, 16, 15, 14, 17, 20], [4, 5, 6, 19, 18]]
theorem checkedRing917_1782 : ReverseStar.ringCheck adjRow917 orders917_1782 = true := by decide +kernel
noncomputable def orders918_1783 : Rules.Star.Rows := [[10, 11, 12, 21, 20], [6, 7, 8, 22, 23], [0, 1, 24, 20, 21, 13], [2, 3, 19, 23, 18], [2, 17, 23, 22, 9, 20, 24], [3, 4, 5, 23, 17], [9, 10, 14, 21, 16, 24, 18], [12, 13, 16, 20, 14], [8, 9, 18, 23, 15], [5, 6, 15, 22, 18, 17, 19], [1, 2, 18, 20, 16]]
theorem checkedRing918_1783 : ReverseStar.ringCheck adjRow918 orders918_1783 = true := by decide +kernel
noncomputable def orders919_1784 : Rules.Star.Rows := [[7, 8, 9, 16, 18, 19], [4, 5, 17, 23, 21], [9, 10, 11, 18, 14], [5, 20, 18, 12, 22, 23, 15], [11, 12, 17, 20, 19, 14, 16], [6, 7, 14, 18, 20], [5, 6, 19, 18, 17], [2, 3, 4, 15, 23], [12, 13, 24, 23, 17], [1, 2, 21, 15, 17, 22, 24], [0, 1, 23, 22, 13]]
theorem checkedRing919_1784 : ReverseStar.ringCheck adjRow919 orders919_1784 = true := by decide +kernel
noncomputable def orders920_1785 : Rules.Star.Rows := [[14, 15, 17, 19, 16], [9, 15, 13, 16, 11, 10], [8, 18, 17, 13, 14, 9], [11, 14, 13, 19, 20, 21, 12], [4, 19, 13, 15, 18, 6, 5], [6, 17, 15, 8, 7], [2, 20, 16, 13, 17, 4, 3], [1, 21, 16, 19, 2], [0, 12, 16, 20, 1]]
theorem checkedRing920_1785 : ReverseStar.ringCheck adjRow920 orders920_1785 = true := by decide +kernel
noncomputable def orders921_1786 : Rules.Star.Rows := [[9, 10, 17, 21, 15, 20, 19], [7, 8, 19, 20, 16, 18], [1, 2, 3, 16, 20, 13, 21], [3, 4, 5, 18, 14, 20, 15], [10, 11, 12, 21, 13], [5, 6, 7, 14, 16], [8, 9, 13, 20, 14], [13, 15, 16, 14, 19], [0, 1, 15, 13, 17, 12]]
theorem checkedRing921_1786 : ReverseStar.ringCheck adjRow921 orders921_1786 = true := by decide +kernel
noncomputable def orders922_1787 : Rules.Star.Rows := [[2, 3, 4, 15, 18], [10, 11, 12, 21, 18, 16, 17], [4, 5, 19, 16, 18, 13], [14, 18, 15, 19, 17], [8, 9, 10, 14, 16, 19, 20], [1, 2, 13, 15, 16, 14, 21], [5, 6, 20, 17, 16, 15], [6, 7, 8, 17, 19], [0, 1, 18, 14, 12]]
theorem checkedRing922_1787 : ReverseStar.ringCheck adjRow922 orders922_1787 = true := by decide +kernel
noncomputable def orders923_1788 : Rules.Star.Rows := [[4, 5, 6, 19, 16, 17], [10, 11, 12, 21, 18], [8, 9, 10, 18, 19], [13, 19, 18, 20, 17], [3, 4, 13, 16, 20], [10, 14, 21, 20, 16, 19, 15], [6, 7, 8, 15, 18, 16, 13], [1, 2, 3, 17, 16, 18, 21], [0, 1, 20, 18, 14, 12]]
theorem checkedRing923_1788 : ReverseStar.ringCheck adjRow923 orders923_1788 = true := by decide +kernel
noncomputable def orders924_1789 : Rules.Star.Rows := [[9, 10, 11, 17, 21, 20], [3, 4, 5, 16, 19], [5, 6, 18, 19, 15], [11, 12, 13, 22, 21, 14], [6, 7, 8, 20, 21, 19, 16], [1, 2, 3, 15, 16, 18, 21], [8, 9, 14, 21, 18], [1, 19, 18, 20, 14, 17, 22], [0, 1, 21, 17, 13]]
theorem checkedRing924_1789 : ReverseStar.ringCheck adjRow924 orders924_1789 = true := by decide +kernel
noncomputable def orders925_1790 : Rules.Star.Rows := [[9, 10, 15, 20, 21, 19], [10, 11, 12, 20, 14], [4, 5, 6, 18, 17], [2, 3, 4, 16, 18, 19, 21], [6, 7, 19, 17, 16], [7, 8, 9, 14, 21, 17, 18], [12, 13, 22, 21, 14, 15], [1, 2, 17, 19, 14, 20, 22], [0, 1, 21, 20, 13]]
theorem checkedRing925_1790 : ReverseStar.ringCheck adjRow925 orders925_1790 = true := by decide +kernel
noncomputable def orders926_1791 : Rules.Star.Rows := [[4, 5, 6, 21, 15], [4, 14, 21, 17, 18, 20, 16], [2, 3, 4, 15, 20], [9, 10, 11, 18, 15, 21, 19], [11, 12, 13, 22, 20, 15, 17], [7, 8, 9, 17, 21], [1, 2, 16, 15, 18, 22], [6, 7, 19, 17, 15, 14], [0, 1, 20, 18, 13]]
theorem checkedRing926_1791 : ReverseStar.ringCheck adjRow926 orders926_1791 = true := by decide +kernel
noncomputable def orders927_1792 : Rules.Star.Rows := [[9, 10, 11, 16, 18], [5, 6, 7, 18, 17, 21], [11, 19, 22, 17, 18, 14], [3, 21, 15, 18, 16, 22, 20], [7, 8, 9, 14, 16, 17, 15], [11, 12, 13, 22, 16], [1, 2, 3, 17, 22], [3, 4, 5, 15, 17], [0, 1, 20, 17, 16, 19, 13]]
theorem checkedRing927_1792 : ReverseStar.ringCheck adjRow927 orders927_1792 = true := by decide +kernel
noncomputable def orders928_1793 : Rules.Star.Rows := [[1, 2, 3, 13, 16, 21, 15], [3, 4, 5, 16, 12], [7, 8, 9, 18, 17], [0, 1, 12, 21, 19, 18, 11], [5, 6, 20, 21, 12, 13], [6, 7, 14, 18, 19, 20], [9, 10, 11, 15, 19, 17, 14], [15, 21, 20, 17, 18], [6, 17, 19, 21, 16], [12, 16, 20, 19, 15]]
theorem checkedRing928_1793 : ReverseStar.ringCheck adjRow928 orders928_1793 = true := by decide +kernel
noncomputable def orders929_1794 : Rules.Star.Rows := [[13, 15, 16, 20, 21], [4, 15, 12, 21, 19], [0, 1, 17, 19, 21, 20, 11], [4, 5, 6, 16, 12, 13], [6, 7, 8, 18, 20, 12, 15], [1, 2, 3, 19, 14], [8, 9, 10, 20, 16], [3, 4, 13, 21, 14, 17], [10, 11, 14, 21, 12, 16, 18], [12, 20, 14, 19, 13]]
theorem checkedRing929_1794 : ReverseStar.ringCheck adjRow929 orders929_1794 = true := by decide +kernel
noncomputable def orders930_1795 : Rules.Star.Rows := [[8, 9, 10, 19, 18], [3, 16, 14, 17, 20], [13, 16, 15, 18, 17], [5, 6, 7, 18, 14, 16], [3, 4, 5, 15, 14, 13], [13, 14, 18, 19, 20], [7, 8, 12, 19, 17, 14, 15], [10, 11, 21, 20, 17, 18, 12], [1, 2, 3, 13, 17, 19, 21], [0, 1, 20, 19, 11]]
theorem checkedRing930_1795 : ReverseStar.ringCheck adjRow930 orders930_1795 = true := by decide +kernel
noncomputable def orders931_1796 : Rules.Star.Rows := [[9, 10, 11, 18, 20, 15], [7, 8, 9, 15, 21, 17], [3, 4, 5, 17, 19], [9, 12, 20, 21, 13], [1, 2, 3, 19, 18], [5, 6, 7, 13, 21, 19, 14], [0, 1, 16, 19, 20, 12, 11], [3, 14, 17, 21, 20, 18, 16], [12, 18, 19, 21, 15], [13, 15, 20, 19, 17]]
theorem checkedRing931_1796 : ReverseStar.ringCheck adjRow931 orders931_1796 = true := by decide +kernel
noncomputable def orders932_1797 : Rules.Star.Rows := [[3, 4, 5, 17, 19], [15, 21, 20, 19, 17, 16], [10, 11, 12, 22, 21, 14, 16], [8, 9, 10, 15, 14, 17, 18], [5, 6, 18, 16, 14, 19, 13], [6, 7, 8, 16, 17], [2, 3, 13, 17, 14, 20], [1, 2, 19, 14, 21], [1, 20, 14, 15, 22], [0, 1, 21, 15, 12]]
theorem checkedRing932_1797 : ReverseStar.ringCheck adjRow932 orders932_1797 = true := by decide +kernel
noncomputable def orders933_1798 : Rules.Star.Rows := [[6, 7, 8, 15, 21], [9, 10, 11, 17, 15], [8, 9, 14, 17, 16, 21, 13], [15, 17, 18, 19, 22, 21], [11, 12, 20, 18, 16, 15, 14], [1, 19, 16, 17, 20], [1, 2, 22, 16, 18], [0, 1, 18, 17, 12], [4, 5, 6, 13, 15, 16, 22], [2, 3, 4, 21, 16, 19]]
theorem checkedRing933_1798 : ReverseStar.ringCheck adjRow933 orders933_1798 = true := by decide +kernel
noncomputable def orders934_1799 : Rules.Star.Rows := [[2, 3, 4, 19, 18, 20, 15], [9, 10, 11, 16, 15, 20, 21], [1, 2, 13, 20, 14, 16, 22], [11, 12, 22, 15, 14], [6, 7, 21, 20, 18], [6, 17, 20, 13, 19], [4, 5, 6, 18, 13], [13, 18, 17, 21, 14, 15], [7, 8, 9, 14, 20, 17], [0, 1, 15, 16, 12]]
theorem checkedRing934_1799 : ReverseStar.ringCheck adjRow934 orders934_1799 = true := by decide +kernel
noncomputable def orders935_1800 : Rules.Star.Rows := [[9, 10, 19, 18, 14, 20], [13, 18, 17, 16, 20], [7, 8, 9, 20, 16], [5, 6, 7, 15, 20, 14, 17], [3, 4, 5, 16, 14, 18, 22], [1, 22, 17, 14, 13, 19, 21], [10, 11, 12, 21, 18, 13], [9, 13, 14, 16, 15], [0, 1, 18, 19, 12], [1, 2, 3, 17, 18]]
theorem checkedRing935_1800 : ReverseStar.ringCheck adjRow935 orders935_1800 = true := by decide +kernel
noncomputable def orders936_1801 : Rules.Star.Rows := [[3, 4, 5, 18, 19, 16], [6, 7, 8, 21, 19, 18], [8, 9, 10, 17, 21], [1, 2, 3, 13, 19, 21, 20], [10, 11, 12, 22, 20, 21, 15], [5, 6, 14, 19, 13], [13, 18, 14, 21, 16], [1, 16, 21, 17, 22], [8, 15, 17, 20, 16, 19, 14], [0, 1, 20, 17, 12]]
theorem checkedRing936_1801 : ReverseStar.ringCheck adjRow936 orders936_1801 = true := by decide +kernel
noncomputable def orders937_1802 : Rules.Star.Rows := [[6, 7, 8, 18, 19, 16, 14], [4, 5, 6, 13, 16], [3, 4, 16, 17, 20], [4, 14, 13, 19, 21, 17, 15], [15, 16, 21, 22, 20], [8, 9, 10, 19, 13], [10, 21, 16, 13, 18], [1, 2, 3, 15, 17, 22], [10, 11, 12, 22, 17, 16, 19], [0, 1, 20, 17, 21, 12]]
theorem checkedRing937_1802 : ReverseStar.ringCheck adjRow937 orders937_1802 = true := by decide +kernel
noncomputable def orders938_1803 : Rules.Star.Rows := [[7, 8, 20, 21, 18, 16], [10, 11, 12, 22, 15, 19], [1, 17, 19, 14, 22], [5, 6, 7, 13, 18], [1, 2, 3, 18, 21, 19, 15], [3, 4, 5, 16, 13, 21, 17], [9, 10, 14, 15, 17, 21, 20], [8, 9, 19, 21, 13], [13, 20, 19, 17, 18], [0, 1, 15, 14, 12]]
theorem checkedRing938_1803 : ReverseStar.ringCheck adjRow938 orders938_1803 = true := by decide +kernel
noncomputable def orders939_1804 : Rules.Star.Rows := [[9, 10, 11, 21, 14, 18], [13, 21, 15, 19, 18], [5, 6, 7, 19, 14, 21, 17], [3, 4, 17, 22, 20], [4, 5, 15, 21, 22, 16], [8, 9, 13, 14, 19], [7, 8, 18, 14, 15], [1, 2, 3, 16, 22], [11, 12, 22, 17, 15, 14, 13], [0, 1, 20, 16, 17, 21, 12]]
theorem checkedRing939_1804 : ReverseStar.ringCheck adjRow939 orders939_1804 = true := by decide +kernel
noncomputable def orders940_1805 : Rules.Star.Rows := [[1, 2, 15, 19, 22], [6, 7, 8, 21, 18, 16, 20], [2, 17, 18, 21, 19, 13], [3, 4, 20, 14, 18, 17], [2, 3, 16, 18, 15], [14, 21, 15, 17, 16], [10, 11, 12, 22, 13, 15, 21], [4, 5, 6, 14, 16], [8, 9, 10, 19, 15, 18, 14], [0, 1, 13, 19, 12]]
theorem checkedRing940_1805 : ReverseStar.ringCheck adjRow940 orders940_1805 = true := by decide +kernel
noncomputable def orders941_1806 : Rules.Star.Rows := [[8, 9, 17, 14, 15], [13, 17, 18, 16, 15], [7, 8, 13, 14, 16], [5, 6, 7, 15, 14, 18], [9, 10, 11, 20, 18, 14, 13], [4, 5, 16, 14, 17, 20, 19], [2, 3, 4, 18, 20, 21], [11, 12, 22, 21, 19, 18, 17], [1, 2, 19, 20, 22], [0, 1, 21, 20, 12]]
theorem checkedRing941_1806 : ReverseStar.ringCheck adjRow941 orders941_1806 = true := by decide +kernel
noncomputable def orders942_1807 : Rules.Star.Rows := [[7, 8, 9, 16, 21, 15], [4, 5, 15, 21, 20], [5, 6, 7, 13, 21, 14], [9, 10, 19, 18, 20, 21, 13], [1, 2, 18, 19, 22], [2, 3, 4, 20, 16, 19, 17], [10, 11, 12, 22, 17, 18, 16], [4, 14, 21, 16, 18], [13, 16, 20, 14, 15], [0, 1, 17, 19, 12]]
theorem checkedRing942_1807 : ReverseStar.ringCheck adjRow942 orders942_1807 = true := by decide +kernel
noncomputable def orders943_1808 : Rules.Star.Rows := [[0, 1, 22, 15, 20, 21, 12], [2, 3, 17, 15, 22], [13, 22, 14, 17, 16, 20], [6, 7, 8, 20, 15, 17, 18], [3, 4, 18, 16, 15, 14], [4, 5, 6, 16, 17], [9, 10, 11, 21, 20], [8, 9, 19, 21, 13, 15, 16], [11, 12, 13, 20, 19], [1, 2, 14, 15, 13]]
theorem checkedRing943_1808 : ReverseStar.ringCheck adjRow943 orders943_1808 = true := by decide +kernel
noncomputable def orders944_1809 : Rules.Star.Rows := [[7, 8, 15, 21, 18], [1, 19, 22, 20, 21, 16, 17], [8, 9, 10, 16, 21, 13], [10, 11, 12, 17, 14, 21, 15], [0, 1, 14, 16, 12], [6, 7, 13, 21, 20], [1, 2, 3, 22, 14], [4, 5, 6, 18, 21, 14, 22], [13, 15, 16, 14, 20, 18], [3, 4, 20, 14, 19]]
theorem checkedRing944_1809 : ReverseStar.ringCheck adjRow944 orders944_1809 = true := by decide +kernel
noncomputable def orders945_1810 : Rules.Star.Rows := [[7, 8, 9, 14, 15], [9, 10, 17, 15, 13], [7, 13, 14, 17, 16, 18, 19], [15, 17, 22, 21, 20, 18], [10, 11, 12, 22, 16, 15, 14], [3, 4, 5, 19, 15, 16, 20], [5, 6, 7, 15, 18], [2, 3, 18, 16, 21], [1, 2, 20, 16, 22], [0, 1, 21, 16, 17, 12]]
theorem checkedRing945_1810 : ReverseStar.ringCheck adjRow945 orders945_1810 = true := by decide +kernel
noncomputable def orders946_1811 : Rules.Star.Rows := [[10, 11, 20, 17, 14], [8, 9, 10, 13, 17, 18], [6, 7, 18, 17, 16], [4, 5, 6, 15, 17, 19], [13, 20, 19, 16, 15, 18, 14], [7, 8, 14, 17, 15], [2, 3, 4, 16, 17, 20, 21], [11, 12, 22, 21, 19, 17, 13], [1, 2, 19, 20, 22], [0, 1, 21, 20, 12]]
theorem checkedRing946_1811 : ReverseStar.ringCheck adjRow946 orders946_1811 = true := by decide +kernel
noncomputable def orders947_1812 : Rules.Star.Rows := [[8, 9, 14, 16, 15], [9, 10, 18, 16, 13], [6, 7, 8, 13, 16, 17], [13, 14, 18, 19, 20, 17, 15], [4, 5, 6, 15, 16, 20], [10, 11, 19, 16, 14], [11, 12, 22, 21, 20, 16, 18], [2, 3, 4, 17, 16, 19, 21], [1, 2, 20, 19, 22], [0, 1, 21, 19, 12]]
theorem checkedRing947_1812 : ReverseStar.ringCheck adjRow947 orders947_1812 = true := by decide +kernel
noncomputable def orders948_1813 : Rules.Star.Rows := [[7, 8, 9, 16, 15], [10, 11, 12, 22, 17, 18], [6, 7, 13, 16, 20, 19, 21], [9, 10, 18, 20, 15, 13], [1, 2, 19, 20, 18, 14, 22], [10, 14, 17, 20, 16], [2, 3, 4, 21, 15, 20, 17], [15, 16, 18, 17, 19], [4, 5, 6, 15, 19], [0, 1, 17, 14, 12]]
theorem checkedRing948_1813 : ReverseStar.ringCheck adjRow948 orders948_1813 = true := by decide +kernel
noncomputable def orders949_1814 : Rules.Star.Rows := [[11, 12, 22, 14, 16, 18, 19], [3, 21, 17, 16, 13, 22, 20], [6, 7, 18, 16, 17], [13, 14, 17, 15, 18], [5, 6, 15, 16, 14, 21], [7, 8, 9, 19, 13, 16, 15], [9, 10, 11, 13, 18], [1, 2, 3, 14, 22], [3, 4, 5, 17, 14], [0, 1, 20, 14, 13, 12]]
theorem checkedRing949_1814 : ReverseStar.ringCheck adjRow949 orders949_1814 = true := by decide +kernel
noncomputable def orders950_1815 : Rules.Star.Rows := [[10, 17, 19, 22, 15, 20, 21], [8, 9, 21, 20, 16, 18], [2, 3, 4, 16, 20, 13, 22], [4, 5, 6, 18, 14, 20, 15], [10, 11, 12, 19, 13], [6, 7, 8, 14, 16], [0, 1, 22, 13, 17, 12], [13, 15, 16, 14, 21], [9, 10, 13, 20, 14], [1, 2, 15, 13, 19]]
theorem checkedRing950_1815 : ReverseStar.ringCheck adjRow950 orders950_1815 = true := by decide +kernel
noncomputable def orders951_1816 : Rules.Star.Rows := [[9, 10, 19, 15, 21], [7, 8, 21, 15, 17, 20], [13, 19, 16, 17, 14, 21], [1, 2, 18, 17, 15, 19, 22], [4, 5, 20, 14, 15, 16, 18], [2, 3, 4, 17, 16], [10, 11, 12, 22, 16, 15, 13], [5, 6, 7, 14, 17], [8, 9, 13, 15, 14], [0, 1, 16, 19, 12]]
theorem checkedRing951_1816 : ReverseStar.ringCheck adjRow951 orders951_1816 = true := by decide +kernel
noncomputable def orders952_1817 : Rules.Star.Rows := [[0, 1, 16, 20, 21, 12], [9, 10, 15, 20, 22], [10, 11, 21, 20, 14], [1, 2, 3, 18, 17, 20, 13], [5, 6, 19, 22, 20, 16, 18], [3, 4, 5, 17, 16], [6, 7, 8, 22, 17], [13, 16, 17, 22, 14, 15, 21], [11, 12, 13, 20, 15], [8, 9, 14, 20, 17, 19]]
theorem checkedRing952_1817 : ReverseStar.ringCheck adjRow952 orders952_1817 = true := by decide +kernel
noncomputable def orders953_1818 : Rules.Star.Rows := [[15, 16, 18, 17, 21, 20, 22], [6, 7, 8, 18, 16], [3, 4, 16, 13, 22, 19], [4, 5, 6, 14, 18, 13, 15], [9, 10, 21, 13, 18], [8, 9, 17, 13, 16, 14], [1, 2, 3, 15, 22], [11, 12, 22, 13, 21], [10, 11, 20, 13, 17], [0, 1, 19, 15, 13, 20, 12]]
theorem checkedRing953_1818 : ReverseStar.ringCheck adjRow953 orders953_1818 = true := by decide +kernel
noncomputable def orders954_1819 : Rules.Star.Rows := [[1, 2, 18, 17, 21, 14, 16], [10, 11, 12, 16, 13, 21, 22], [7, 8, 9, 22, 21, 19], [0, 1, 13, 14, 12], [4, 5, 20, 21, 13, 18], [2, 3, 4, 17, 13], [6, 7, 15, 21, 20], [5, 6, 19, 21, 17], [13, 17, 20, 19, 15, 22, 14], [9, 10, 14, 21, 15]]
theorem checkedRing954_1819 : ReverseStar.ringCheck adjRow954 orders954_1819 = true := by decide +kernel
noncomputable def orders955_1820 : Rules.Star.Rows := [[2, 3, 4, 14, 20, 21, 15], [4, 5, 6, 19, 20, 13], [1, 2, 13, 21, 17, 22], [8, 9, 10, 17, 21], [10, 11, 12, 22, 15, 21, 16], [7, 8, 21, 20, 19], [6, 7, 18, 20, 14], [13, 14, 19, 18, 21], [8, 16, 17, 15, 13, 20, 18], [0, 1, 15, 17, 12]]
theorem checkedRing955_1820 : ReverseStar.ringCheck adjRow955 orders955_1820 = true := by decide +kernel
noncomputable def orders956_1821 : Rules.Star.Rows := [[9, 10, 20, 14, 17, 16, 18], [1, 19, 17, 13, 20, 22], [2, 3, 4, 21, 16, 17, 19], [6, 7, 18, 13, 17, 15, 21], [13, 14, 19, 15, 16], [7, 8, 9, 13, 16], [1, 2, 15, 17, 14], [10, 11, 12, 22, 14, 13], [4, 5, 6, 16, 15], [0, 1, 14, 20, 12]]
theorem checkedRing956_1821 : ReverseStar.ringCheck adjRow956 orders956_1821 = true := by decide +kernel
noncomputable def orders957_1822 : Rules.Star.Rows := [[1, 2, 3, 15, 18, 22, 21], [3, 16, 17, 19, 20, 18, 14], [3, 4, 5, 17, 15], [5, 6, 19, 15, 16], [10, 11, 23, 22, 14, 15, 20], [6, 7, 8, 20, 15, 17], [8, 9, 10, 18, 15, 19], [0, 1, 14, 22, 13], [13, 21, 14, 18, 23], [11, 12, 13, 22, 18]]
theorem checkedRing957_1822 : ReverseStar.ringCheck adjRow957 orders957_1822 = true := by decide +kernel
noncomputable def orders958_1823 : Rules.Star.Rows := [[5, 6, 7, 22, 15], [4, 5, 14, 22, 21], [11, 12, 13, 23, 18, 17], [9, 10, 11, 16, 18], [8, 9, 17, 16, 23, 20, 22], [2, 3, 4, 21, 20], [1, 2, 19, 21, 22, 18, 23], [4, 15, 22, 20, 19], [7, 8, 18, 20, 21, 15, 14], [0, 1, 20, 18, 16, 13]]
theorem checkedRing958_1823 : ReverseStar.ringCheck adjRow958 orders958_1823 = true := by decide +kernel
noncomputable def orders959_1824 : Rules.Star.Rows := [[9, 10, 11, 18, 21], [1, 23, 19, 22, 21, 20], [7, 8, 9, 21, 22], [0, 1, 20, 18, 13], [11, 12, 13, 17, 20, 21, 14], [3, 4, 5, 22, 15, 23], [1, 15, 21, 18, 17], [9, 14, 18, 20, 15, 22, 16], [5, 6, 7, 16, 21, 15, 19], [1, 2, 3, 19, 15]]
theorem checkedRing959_1824 : ReverseStar.ringCheck adjRow959 orders959_1824 = true := by decide +kernel
end DFlat.Cartwheel.Cover
