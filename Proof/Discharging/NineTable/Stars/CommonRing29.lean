import ReverseStar
import AdjProbeRows29
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders1857_2775 : Rules.Star.Rows := [[13, 17, 14, 15, 18], [6, 7, 17, 12, 18], [9, 10, 11, 19, 16, 15, 12, 17], [2, 3, 4, 18, 12, 14, 16], [1, 2, 15, 14, 19], [7, 8, 9, 14, 12, 13], [4, 5, 6, 13, 12, 15], [0, 1, 16, 14, 11]]
theorem checkedRing1857_2775 : ReverseStar.ringCheck adjRow1857 orders1857_2775 = true := by decide +kernel
noncomputable def orders1859_2776 : Rules.Star.Rows := [[6, 7, 8, 17, 19, 18], [9, 10, 11, 20, 14, 16, 19, 17], [1, 15, 16, 13, 20], [1, 2, 3, 16, 14], [3, 4, 18, 19, 13, 14, 15], [8, 9, 13, 19, 12], [4, 5, 6, 12, 19, 16], [12, 17, 13, 16, 18], [0, 1, 14, 13, 11]]
theorem checkedRing1859_2776 : ReverseStar.ringCheck adjRow1859 orders1859_2776 = true := by decide +kernel
noncomputable def orders1860_2777 : Rules.Star.Rows := [[5, 6, 7, 13, 19, 17], [7, 8, 9, 14, 18, 19, 12], [9, 10, 11, 15, 18, 13], [0, 1, 18, 14, 11], [4, 17, 19, 18, 20], [4, 5, 12, 19, 16], [1, 2, 20, 16, 19, 13, 14, 15], [12, 13, 18, 16, 17], [2, 3, 4, 16, 18]]
theorem checkedRing1860_2777 : ReverseStar.ringCheck adjRow1860 orders1860_2777 = true := by decide +kernel
noncomputable def orders1861_2778 : Rules.Star.Rows := [[3, 4, 5, 14, 15, 17, 13], [1, 2, 3, 12, 17, 18], [5, 6, 20, 15, 12], [8, 9, 19, 16, 17, 12, 14, 20], [11, 18, 17, 15, 19], [12, 15, 16, 18, 13], [0, 1, 13, 17, 16, 11], [9, 10, 11, 16, 15], [6, 7, 8, 15, 14]]
theorem checkedRing1861_2778 : ReverseStar.ringCheck adjRow1861 orders1861_2778 = true := by decide +kernel
noncomputable def orders1863_2779 : Rules.Star.Rows := [[7, 8, 9, 14, 17, 15, 13, 19], [12, 15, 16, 18, 19], [9, 10, 11, 20, 17, 12], [1, 2, 3, 16, 13, 12, 17], [3, 4, 5, 18, 13, 15], [1, 15, 12, 14, 20], [5, 6, 19, 13, 16], [6, 7, 12, 13, 18], [0, 1, 17, 14, 11]]
theorem checkedRing1863_2779 : ReverseStar.ringCheck adjRow1863 orders1863_2779 = true := by decide +kernel
noncomputable def orders1864_2780 : Rules.Star.Rows := [[7, 8, 9, 13, 15, 14, 16], [9, 10, 11, 17, 15, 12], [2, 3, 4, 20, 16, 12, 15, 19], [12, 13, 17, 19, 14], [7, 12, 14, 20, 18], [0, 1, 19, 15, 13, 11], [5, 6, 7, 16, 20], [1, 2, 14, 15, 17], [4, 5, 18, 16, 14]]
theorem checkedRing1864_2780 : ReverseStar.ringCheck adjRow1864 orders1864_2780 = true := by decide +kernel
noncomputable def orders1868_2781 : Rules.Star.Rows := [[4, 5, 14, 16, 19, 20], [2, 20, 19, 15, 17], [5, 6, 7, 16, 12], [9, 10, 11, 18, 17, 13, 19, 16], [7, 8, 9, 15, 19, 12, 14], [1, 2, 13, 15, 18], [0, 1, 17, 15, 11], [12, 16, 15, 13, 20], [2, 3, 4, 12, 19, 13]]
theorem checkedRing1868_2781 : ReverseStar.ringCheck adjRow1868 orders1868_2781 = true := by decide +kernel
noncomputable def orders1869_2782 : Rules.Star.Rows := [[13, 16, 14, 19, 20], [2, 3, 17, 18, 15, 16, 12, 20], [9, 10, 11, 19, 12, 16], [6, 7, 16, 13, 18], [7, 8, 9, 14, 12, 13, 15], [3, 4, 5, 18, 13], [5, 6, 15, 13, 17], [0, 1, 20, 12, 14, 11], [1, 2, 13, 12, 19]]
theorem checkedRing1869_2782 : ReverseStar.ringCheck adjRow1869 orders1869_2782 = true := by decide +kernel
noncomputable def orders1882_2783 : Rules.Star.Rows := [[5, 16, 14, 15, 20], [10, 11, 18, 15, 13, 16, 17], [1, 2, 3, 20, 13, 14, 18, 21], [5, 6, 19, 17, 14, 13], [8, 9, 10, 14, 16, 19], [11, 12, 21, 15, 14], [6, 7, 8, 17, 16], [3, 4, 5, 13, 15], [0, 1, 15, 18, 12]]
theorem checkedRing1882_2783 : ReverseStar.ringCheck adjRow1882 orders1882_2783 = true := by decide +kernel
noncomputable def orders1886_2784 : Rules.Star.Rows := [[5, 6, 7, 20, 16, 14], [5, 13, 16, 15, 19], [1, 2, 3, 19, 14, 16, 18, 21], [11, 18, 15, 14, 13, 20, 17], [9, 10, 11, 16, 20], [11, 12, 21, 15, 16], [3, 4, 5, 14, 15], [7, 8, 9, 17, 16, 13], [0, 1, 15, 18, 12]]
theorem checkedRing1886_2784 : ReverseStar.ringCheck adjRow1886 orders1886_2784 = true := by decide +kernel
noncomputable def orders1894_2785 : Rules.Star.Rows := [[4, 5, 6, 16, 15, 17, 14], [4, 13, 17, 19, 18], [8, 9, 20, 17, 13, 16], [6, 7, 8, 15, 13], [11, 12, 21, 19, 14, 13, 15, 20], [2, 3, 4, 14, 19], [1, 2, 18, 14, 17, 21], [9, 10, 11, 17, 15], [0, 1, 19, 17, 12]]
theorem checkedRing1894_2785 : ReverseStar.ringCheck adjRow1894 orders1894_2785 = true := by decide +kernel
noncomputable def orders1897_2786 : Rules.Star.Rows := [[4, 5, 14, 20, 17, 15, 19], [5, 6, 7, 20, 13], [10, 11, 12, 21, 18, 19, 13, 17], [8, 9, 10, 17, 20], [10, 15, 13, 20, 16], [1, 2, 19, 15, 21], [2, 3, 4, 13, 15, 18], [7, 8, 16, 17, 13, 14], [0, 1, 18, 15, 12]]
theorem checkedRing1897_2786 : ReverseStar.ringCheck adjRow1897 orders1897_2786 = true := by decide +kernel
noncomputable def orders1900_2787 : Rules.Star.Rows := [[6, 7, 8, 16, 15, 14], [5, 6, 13, 15, 18], [1, 2, 17, 18, 14, 13, 16, 20], [8, 9, 10, 19, 20, 15, 13], [2, 3, 4, 18, 15], [4, 5, 14, 15, 17], [10, 11, 12, 21, 20, 16], [1, 15, 16, 19, 21], [0, 1, 20, 19, 12]]
theorem checkedRing1900_2787 : ReverseStar.ringCheck adjRow1900 orders1900_2787 = true := by decide +kernel
noncomputable def orders1914_2788 : Rules.Star.Rows := [[4, 17, 16, 15, 14, 19, 18], [9, 10, 19, 13, 15], [7, 8, 9, 14, 13, 16], [6, 7, 15, 13, 17], [4, 5, 6, 16, 13], [2, 3, 4, 13, 19, 20], [10, 11, 12, 21, 20, 18, 13, 14], [1, 2, 18, 19, 21], [0, 1, 20, 19, 12]]
theorem checkedRing1914_2788 : ReverseStar.ringCheck adjRow1914 orders1914_2788 = true := by decide +kernel
noncomputable def orders1915_2789 : Rules.Star.Rows := [[8, 9, 10, 18, 16, 14], [7, 8, 13, 16, 15], [5, 6, 7, 14, 16], [5, 15, 14, 13, 18, 17, 20], [1, 2, 3, 20, 16, 18, 19, 21], [10, 11, 19, 17, 16, 13], [11, 12, 21, 17, 18], [3, 4, 5, 16, 17], [0, 1, 17, 19, 12]]
theorem checkedRing1915_2789 : ReverseStar.ringCheck adjRow1915 orders1915_2789 = true := by decide +kernel
noncomputable def orders1916_2790 : Rules.Star.Rows := [[6, 7, 18, 16, 14], [4, 5, 6, 13, 16], [1, 2, 3, 16, 17, 20, 19, 21], [3, 4, 14, 13, 18, 17, 15], [9, 10, 20, 15, 16, 18], [7, 8, 9, 17, 16, 13], [11, 12, 21, 15, 20], [10, 11, 19, 15, 17], [0, 1, 15, 19, 12]]
theorem checkedRing1916_2790 : ReverseStar.ringCheck adjRow1916 orders1916_2790 = true := by decide +kernel
noncomputable def orders1917_2791 : Rules.Star.Rows := [[3, 4, 5, 15, 16], [10, 11, 12, 21, 19, 20, 16, 17], [5, 6, 18, 16, 13], [3, 13, 15, 18, 17, 14, 20], [8, 9, 10, 14, 16, 18], [6, 7, 8, 17, 16, 15], [1, 2, 20, 14, 21], [2, 3, 16, 14, 19], [0, 1, 19, 14, 12]]
theorem checkedRing1917_2791 : ReverseStar.ringCheck adjRow1917 orders1917_2791 = true := by decide +kernel
noncomputable def orders1919_2792 : Rules.Star.Rows := [[11, 12, 19, 15, 16, 17, 14], [9, 10, 11, 13, 17, 18], [1, 2, 16, 13, 19], [2, 3, 4, 17, 13, 15], [4, 5, 21, 20, 18, 14, 13, 16], [8, 9, 14, 17, 20], [0, 1, 15, 13, 12], [7, 8, 18, 17, 21], [5, 6, 7, 20, 17]]
theorem checkedRing1919_2792 : ReverseStar.ringCheck adjRow1919 orders1919_2792 = true := by decide +kernel
noncomputable def orders1856_2793 : Rules.Star.Rows := [[9, 10, 11, 19, 14, 15, 17, 13], [7, 8, 9, 12, 17, 16], [1, 2, 15, 12, 19], [2, 3, 4, 18, 17, 12, 14], [5, 6, 7, 13, 17, 18], [12, 15, 18, 16, 13], [4, 5, 16, 17, 15], [0, 1, 14, 12, 11]]
theorem checkedRing1856_2793 : ReverseStar.ringCheck adjRow1856 orders1856_2793 = true := by decide +kernel
noncomputable def orders1858_2794 : Rules.Star.Rows := [[8, 9, 10, 16, 19], [5, 6, 7, 19, 17], [2, 3, 4, 17, 18], [10, 11, 12, 20, 18, 17, 19, 13], [4, 5, 14, 19, 16, 18, 15], [1, 2, 15, 17, 16, 20], [7, 8, 13, 16, 17, 14], [0, 1, 18, 16, 12]]
theorem checkedRing1858_2794 : ReverseStar.ringCheck adjRow1858 orders1858_2794 = true := by decide +kernel
noncomputable def orders1862_2795 : Rules.Star.Rows := [[1, 2, 3, 16, 15, 18, 13], [1, 12, 18, 17, 20], [4, 5, 19, 15, 16], [12, 16, 14, 19, 18], [3, 4, 14, 15, 12], [9, 10, 11, 20, 13, 18], [7, 8, 9, 17, 13, 12, 15, 19], [5, 6, 7, 18, 15, 14], [0, 1, 13, 17, 11]]
theorem checkedRing1862_2795 : ReverseStar.ringCheck adjRow1862 orders1862_2795 = true := by decide +kernel
noncomputable def orders1865_2796 : Rules.Star.Rows := [[13, 15, 19, 20, 16], [4, 15, 12, 16, 5], [1, 18, 17, 15, 2], [2, 14, 17, 19, 12, 13, 4, 3], [5, 13, 12, 20, 6], [9, 19, 15, 14, 18, 11, 10], [0, 11, 17, 14, 1], [8, 20, 12, 15, 17, 9], [6, 16, 12, 19, 8, 7]]
theorem checkedRing1865_2796 : ReverseStar.ringCheck adjRow1865 orders1865_2796 = true := by decide +kernel
noncomputable def orders1866_2797 : Rules.Star.Rows := [[7, 8, 13, 18, 19], [8, 9, 15, 16, 18, 12], [4, 5, 6, 19, 18, 16], [9, 10, 11, 20, 17, 16, 13], [2, 3, 4, 14, 18, 13, 15, 17], [1, 2, 16, 15, 20], [12, 13, 16, 14, 19], [6, 7, 12, 18, 14], [0, 1, 17, 15, 11]]
theorem checkedRing1866_2797 : ReverseStar.ringCheck adjRow1866 orders1866_2797 = true := by decide +kernel
noncomputable def orders1867_2798 : Rules.Star.Rows := [[8, 9, 19, 18, 14], [2, 3, 4, 16, 18, 19, 15, 17], [6, 7, 8, 12, 18, 16], [9, 10, 11, 20, 17, 13, 19], [4, 5, 6, 14, 18, 13], [1, 2, 13, 15, 20], [12, 19, 13, 16, 14], [9, 15, 13, 18, 12], [0, 1, 17, 15, 11]]
theorem checkedRing1867_2798 : ReverseStar.ringCheck adjRow1867 orders1867_2798 = true := by decide +kernel
noncomputable def orders1870_2799 : Rules.Star.Rows := [[2, 3, 19, 17, 18, 13], [1, 2, 12, 18, 20], [5, 6, 7, 16, 15], [4, 5, 14, 16, 17, 19], [7, 8, 9, 18, 17, 15, 14], [12, 19, 15, 16, 18], [9, 10, 11, 20, 13, 12, 17, 16], [3, 4, 15, 17, 12], [0, 1, 13, 18, 11]]
theorem checkedRing1870_2799 : ReverseStar.ringCheck adjRow1870 orders1870_2799 = true := by decide +kernel
noncomputable def orders1871_2800 : Rules.Star.Rows := [[6, 7, 8, 15, 14, 13, 16], [12, 14, 17, 19, 16], [10, 11, 20, 18, 17, 13, 12, 15], [8, 9, 10, 14, 12], [4, 5, 6, 12, 13, 19], [2, 3, 19, 13, 14, 18], [1, 2, 17, 14, 20], [3, 4, 16, 13, 17], [0, 1, 18, 14, 11]]
theorem checkedRing1871_2800 : ReverseStar.ringCheck adjRow1871 orders1871_2800 = true := by decide +kernel
noncomputable def orders1872_2801 : Rules.Star.Rows := [[2, 3, 4, 13, 14, 18], [4, 5, 6, 15, 16, 14, 12], [10, 11, 20, 18, 12, 13, 16, 19], [6, 7, 17, 16, 13], [13, 15, 17, 19, 14], [7, 8, 19, 16, 15], [1, 2, 12, 14, 20], [8, 9, 10, 14, 16, 17], [0, 1, 18, 14, 11]]
theorem checkedRing1872_2801 : ReverseStar.ringCheck adjRow1872 orders1872_2801 = true := by decide +kernel
noncomputable def orders1873_2802 : Rules.Star.Rows := [[9, 10, 11, 15, 19, 16], [14, 16, 19, 17, 18], [6, 7, 16, 13, 18], [0, 1, 19, 12, 11], [7, 8, 9, 12, 19, 13, 14], [4, 5, 18, 13, 19, 20], [5, 6, 14, 13, 17], [1, 2, 20, 17, 13, 16, 12, 15], [2, 3, 4, 17, 19]]
theorem checkedRing1873_2802 : ReverseStar.ringCheck adjRow1873 orders1873_2802 = true := by decide +kernel
noncomputable def orders1874_2803 : Rules.Star.Rows := [[9, 10, 11, 20, 19, 17, 14, 13], [7, 8, 9, 12, 14], [6, 7, 13, 12, 17, 16, 15], [4, 5, 6, 14, 16], [3, 4, 15, 14, 17, 18], [12, 19, 18, 16, 14], [2, 3, 16, 17, 19], [1, 2, 18, 17, 12, 20], [0, 1, 19, 12, 11]]
theorem checkedRing1874_2803 : ReverseStar.ringCheck adjRow1874 orders1874_2803 = true := by decide +kernel
noncomputable def orders1875_2804 : Rules.Star.Rows := [[5, 17, 15, 19, 21], [10, 18, 15, 16, 20, 12, 11], [2, 16, 14, 18, 19, 13, 17, 3], [1, 20, 14, 15, 2], [3, 15, 13, 5, 4], [8, 19, 15, 14, 10, 9], [7, 21, 13, 15, 18, 8], [0, 12, 14, 16, 1], [5, 13, 19, 7, 6]]
theorem checkedRing1875_2804 : ReverseStar.ringCheck adjRow1875 orders1875_2804 = true := by decide +kernel
noncomputable def orders1876_2805 : Rules.Star.Rows := [[10, 11, 12, 16, 15], [1, 2, 3, 20, 15, 16, 19], [9, 10, 13, 16, 14, 20, 17, 18], [12, 19, 14, 15, 13], [5, 21, 18, 15, 20], [7, 8, 9, 15, 17, 21], [0, 1, 14, 16, 12], [3, 4, 5, 17, 15, 14], [5, 6, 7, 18, 17]]
theorem checkedRing1876_2805 : ReverseStar.ringCheck adjRow1876 orders1876_2805 = true := by decide +kernel
noncomputable def orders1877_2806 : Rules.Star.Rows := [[10, 16, 14, 15, 19, 20, 17, 18], [12, 21, 15, 13, 16], [1, 2, 3, 19, 13, 14, 21], [10, 11, 12, 14, 13], [6, 7, 8, 18, 13, 20], [8, 9, 10, 13, 17], [3, 4, 5, 20, 13, 15], [5, 6, 17, 13, 19], [0, 1, 15, 14, 12]]
theorem checkedRing1877_2806 : ReverseStar.ringCheck adjRow1877 orders1877_2806 = true := by decide +kernel
noncomputable def orders1878_2807 : Rules.Star.Rows := [[12, 16, 14, 17, 20], [9, 15, 18, 17, 13, 16, 10], [7, 18, 14, 9, 8], [10, 14, 13, 12, 11], [3, 19, 20, 13, 14, 18, 5, 4], [5, 17, 14, 15, 7, 6], [1, 21, 20, 17, 3, 2], [12, 13, 17, 19, 21], [0, 12, 20, 19, 1]]
theorem checkedRing1878_2807 : ReverseStar.ringCheck adjRow1878 orders1878_2807 = true := by decide +kernel
noncomputable def orders1879_2808 : Rules.Star.Rows := [[8, 9, 10, 14, 16], [10, 11, 17, 18, 15, 16, 13], [7, 16, 14, 18, 20], [7, 8, 13, 14, 15], [11, 12, 21, 19, 18, 14], [3, 4, 5, 20, 15, 14, 17, 19], [1, 2, 3, 18, 17, 21], [5, 6, 7, 15, 18], [0, 1, 19, 17, 12]]
theorem checkedRing1879_2808 : ReverseStar.ringCheck adjRow1879 orders1879_2808 = true := by decide +kernel
noncomputable def orders1880_2809 : Rules.Star.Rows := [[11, 12, 20, 16, 15, 19, 21], [6, 7, 8, 15, 16], [8, 19, 13, 16, 14], [5, 6, 14, 15, 13, 20, 17, 18], [1, 2, 3, 18, 16, 20], [3, 4, 5, 16, 17], [8, 9, 21, 13, 15], [0, 1, 17, 16, 13, 12], [9, 10, 11, 13, 19]]
theorem checkedRing1880_2809 : ReverseStar.ringCheck adjRow1880 orders1880_2809 = true := by decide +kernel
noncomputable def orders1881_2810 : Rules.Star.Rows := [[8, 14, 17, 16, 20], [8, 9, 10, 18, 19, 15, 17, 13], [1, 2, 17, 14, 19], [4, 5, 6, 20, 13, 17], [2, 3, 4, 16, 13, 14, 15], [10, 11, 12, 21, 19, 14], [1, 15, 14, 18, 21], [6, 7, 8, 13, 16], [0, 1, 19, 18, 12]]
theorem checkedRing1881_2810 : ReverseStar.ringCheck adjRow1881 orders1881_2810 = true := by decide +kernel
noncomputable def orders1883_2811 : Rules.Star.Rows := [[6, 7, 14, 16, 15], [7, 8, 9, 19, 20, 16, 13], [4, 5, 6, 13, 16], [3, 4, 15, 13, 14, 20, 17, 18], [11, 12, 21, 18, 16, 20], [1, 2, 3, 16, 17, 21], [9, 10, 11, 20, 14], [11, 17, 16, 14, 19], [0, 1, 18, 17, 12]]
theorem checkedRing1883_2811 : ReverseStar.ringCheck adjRow1883 orders1883_2811 = true := by decide +kernel
noncomputable def orders1884_2812 : Rules.Star.Rows := [[6, 7, 8, 19, 14], [4, 5, 6, 13, 19, 18, 20], [11, 12, 21, 17, 19, 16], [9, 10, 11, 15, 19], [1, 18, 19, 15, 21], [1, 2, 20, 14, 19, 17], [8, 9, 16, 15, 17, 18, 14, 13], [2, 3, 4, 14, 18], [0, 1, 17, 15, 12]]
theorem checkedRing1884_2812 : ReverseStar.ringCheck adjRow1884 orders1884_2812 = true := by decide +kernel
noncomputable def orders1885_2813 : Rules.Star.Rows := [[3, 4, 5, 16, 15, 18, 17, 14], [1, 2, 3, 13, 17, 20, 19], [7, 8, 21, 18, 13, 16], [5, 6, 7, 15, 13], [10, 11, 20, 14, 13, 18], [10, 17, 13, 15, 21], [0, 1, 14, 20, 12], [11, 12, 19, 14, 17], [8, 9, 10, 18, 15]]
theorem checkedRing1885_2813 : ReverseStar.ringCheck adjRow1885 orders1885_2813 = true := by decide +kernel
noncomputable def orders1887_2814 : Rules.Star.Rows := [[3, 4, 5, 16, 17], [1, 17, 16, 15, 21], [10, 11, 12, 21, 14, 16, 18], [5, 20, 19, 18, 15, 14, 17, 13], [1, 2, 3, 13, 16, 14], [9, 10, 15, 16, 19], [7, 8, 9, 18, 16, 20], [5, 6, 7, 19, 16], [0, 1, 14, 15, 12]]
theorem checkedRing1887_2814 : ReverseStar.ringCheck adjRow1887 orders1887_2814 = true := by decide +kernel
noncomputable def orders1888_2815 : Rules.Star.Rows := [[1, 2, 3, 16, 18, 20], [6, 7, 8, 18, 16, 15, 17], [3, 4, 17, 14, 16], [3, 15, 14, 18, 13], [4, 5, 6, 14, 15], [8, 9, 10, 19, 20, 13, 16, 14], [10, 11, 12, 21, 20, 18], [1, 13, 18, 19, 21], [0, 1, 20, 19, 12]]
theorem checkedRing1888_2815 : ReverseStar.ringCheck adjRow1888 orders1888_2815 = true := by decide +kernel
noncomputable def orders1889_2816 : Rules.Star.Rows := [[2, 3, 4, 14, 20, 16], [4, 5, 6, 20, 13], [9, 10, 11, 17, 16, 19], [1, 2, 13, 20, 19, 15, 17, 21], [11, 12, 21, 16, 15], [7, 8, 9, 19, 20], [9, 15, 16, 20, 18], [6, 7, 18, 19, 16, 13, 14], [0, 1, 16, 17, 12]]
theorem checkedRing1889_2816 : ReverseStar.ringCheck adjRow1889 orders1889_2816 = true := by decide +kernel
noncomputable def orders1890_2817 : Rules.Star.Rows := [[7, 8, 9, 20, 16, 14], [7, 13, 16, 15, 21], [3, 4, 5, 21, 14, 16, 18], [1, 18, 15, 14, 13, 20, 19, 17], [0, 1, 16, 19, 12], [1, 2, 3, 15, 16], [10, 11, 12, 17, 16, 20], [9, 10, 19, 16, 13], [5, 6, 7, 14, 15]]
theorem checkedRing1890_2817 : ReverseStar.ringCheck adjRow1890 orders1890_2817 = true := by decide +kernel
noncomputable def orders1891_2818 : Rules.Star.Rows := [[1, 14, 20, 15, 21], [1, 2, 3, 16, 20, 13], [10, 11, 12, 21, 13, 20], [3, 4, 17, 20, 14], [4, 5, 6, 19, 18, 20, 16], [8, 9, 20, 17, 19], [6, 7, 8, 18, 17], [9, 10, 15, 13, 14, 16, 17, 18], [0, 1, 13, 15, 12]]
theorem checkedRing1891_2818 : ReverseStar.ringCheck adjRow1891 orders1891_2818 = true := by decide +kernel
noncomputable def orders1892_2819 : Rules.Star.Rows := [[8, 9, 19, 17, 15, 16, 18, 14], [7, 8, 13, 18, 20], [1, 16, 13, 17, 21], [1, 2, 3, 18, 13, 15], [11, 12, 21, 15, 13, 19], [3, 4, 5, 20, 14, 13, 16], [9, 10, 11, 17, 13], [5, 6, 7, 14, 18], [0, 1, 15, 17, 12]]
theorem checkedRing1892_2819 : ReverseStar.ringCheck adjRow1892 orders1892_2819 = true := by decide +kernel
noncomputable def orders1893_2820 : Rules.Star.Rows := [[7, 8, 16, 15, 20], [3, 15, 16, 19, 17], [3, 4, 5, 20, 13, 16, 14], [8, 9, 10, 18, 19, 14, 15, 13], [1, 2, 3, 14, 19], [10, 11, 12, 21, 19, 16], [1, 17, 14, 16, 18, 21], [5, 6, 7, 13, 15], [0, 1, 19, 18, 12]]
theorem checkedRing1893_2820 : ReverseStar.ringCheck adjRow1893 orders1893_2820 = true := by decide +kernel
noncomputable def orders1895_2821 : Rules.Star.Rows := [[1, 2, 3, 16, 15, 20, 17], [5, 6, 7, 15, 16], [7, 20, 13, 16, 14], [3, 4, 5, 14, 15, 13], [1, 13, 20, 19, 21], [9, 10, 11, 19, 20], [11, 12, 21, 17, 20, 18], [7, 8, 9, 18, 19, 17, 13, 15], [0, 1, 17, 19, 12]]
theorem checkedRing1895_2821 : ReverseStar.ringCheck adjRow1895 orders1895_2821 = true := by decide +kernel
noncomputable def orders1896_2822 : Rules.Star.Rows := [[4, 5, 17, 16, 15, 14, 20], [10, 11, 12, 21, 19, 20, 13, 15], [8, 9, 10, 14, 13, 16], [7, 8, 15, 13, 17], [5, 6, 7, 16, 13], [2, 3, 4, 20, 19], [1, 2, 18, 20, 14, 21], [4, 13, 14, 19, 18], [0, 1, 19, 14, 12]]
theorem checkedRing1896_2822 : ReverseStar.ringCheck adjRow1896 orders1896_2822 = true := by decide +kernel
noncomputable def orders1898_2823 : Rules.Star.Rows := [[10, 11, 12, 18, 20, 17, 21], [1, 2, 3, 15, 16, 20], [3, 4, 5, 16, 14], [5, 17, 20, 14, 15], [5, 6, 7, 19, 21, 13, 20, 16], [0, 1, 20, 13, 12], [7, 8, 9, 21, 17], [1, 14, 16, 17, 13, 18], [9, 10, 13, 17, 19]]
theorem checkedRing1898_2823 : ReverseStar.ringCheck adjRow1898 orders1898_2823 = true := by decide +kernel
noncomputable def orders1899_2824 : Rules.Star.Rows := [[1, 2, 3, 14, 16, 19, 18, 20], [3, 4, 15, 16, 13], [4, 5, 6, 16, 14], [6, 7, 8, 19, 13, 14, 15], [10, 11, 12, 21, 20, 18], [9, 10, 17, 20, 13, 19], [8, 9, 18, 13, 16], [1, 13, 18, 17, 21], [0, 1, 20, 17, 12]]
theorem checkedRing1899_2824 : ReverseStar.ringCheck adjRow1899 orders1899_2824 = true := by decide +kernel
noncomputable def orders1901_2825 : Rules.Star.Rows := [[4, 5, 15, 14, 19], [11, 12, 21, 18, 19, 13, 15, 16], [5, 6, 7, 17, 16, 14, 13], [11, 14, 15, 17, 20], [7, 8, 9, 20, 16, 15], [1, 2, 19, 14, 21], [2, 3, 4, 13, 14, 18], [9, 10, 11, 16, 17], [0, 1, 18, 14, 12]]
theorem checkedRing1901_2825 : ReverseStar.ringCheck adjRow1901 orders1901_2825 = true := by decide +kernel
noncomputable def orders1902_2826 : Rules.Star.Rows := [[11, 12, 18, 21, 15, 16], [7, 8, 9, 16, 19], [2, 17, 20, 16, 13, 21], [9, 10, 11, 13, 15, 20, 19, 14], [2, 3, 4, 20, 15], [0, 1, 21, 13, 12], [6, 7, 14, 16, 20], [4, 5, 6, 19, 16, 15, 17], [1, 2, 15, 13, 18]]
theorem checkedRing1902_2826 : ReverseStar.ringCheck adjRow1902 orders1902_2826 = true := by decide +kernel
noncomputable def orders1903_2827 : Rules.Star.Rows := [[11, 12, 21, 19, 15, 17, 16, 18], [6, 7, 8, 16, 17], [2, 3, 4, 17, 13, 19], [8, 20, 18, 13, 17, 14], [4, 5, 6, 14, 16, 13, 15], [10, 11, 13, 16, 20], [1, 2, 15, 13, 21], [8, 9, 10, 18, 16], [0, 1, 19, 13, 12]]
theorem checkedRing1903_2827 : ReverseStar.ringCheck adjRow1903 orders1903_2827 = true := by decide +kernel
noncomputable def orders1904_2828 : Rules.Star.Rows := [[5, 6, 15, 16, 18], [1, 2, 16, 19, 21], [6, 7, 8, 17, 20, 16, 13], [2, 3, 18, 13, 15, 20, 19, 14], [8, 9, 10, 20, 15], [3, 4, 5, 13, 16], [11, 12, 21, 14, 16, 20], [10, 11, 19, 16, 15, 17], [0, 1, 14, 19, 12]]
theorem checkedRing1904_2828 : ReverseStar.ringCheck adjRow1904 orders1904_2828 = true := by decide +kernel
noncomputable def orders1905_2829 : Rules.Star.Rows := [[2, 3, 14, 16, 18, 17, 19, 20], [3, 4, 15, 16, 13], [4, 5, 6, 16, 14], [6, 7, 8, 18, 13, 14, 15], [9, 10, 11, 19, 13, 18], [8, 9, 17, 13, 16], [11, 12, 21, 20, 13, 17], [1, 2, 13, 19, 21], [0, 1, 20, 19, 12]]
theorem checkedRing1905_2829 : ReverseStar.ringCheck adjRow1905 orders1905_2829 = true := by decide +kernel
noncomputable def orders1906_2830 : Rules.Star.Rows := [[4, 5, 6, 21, 19, 18, 17], [9, 10, 16, 17, 18], [1, 2, 3, 17, 20], [10, 11, 12, 20, 17, 14], [3, 4, 13, 18, 14, 16, 20, 15], [9, 14, 17, 13, 19], [8, 9, 18, 13, 21], [0, 1, 15, 17, 16, 12], [6, 7, 8, 19, 13]]
theorem checkedRing1906_2830 : ReverseStar.ringCheck adjRow1906 orders1906_2830 = true := by decide +kernel
noncomputable def orders1907_2831 : Rules.Star.Rows := [[6, 7, 8, 16, 20], [2, 3, 21, 20, 16, 18], [10, 11, 12, 19, 17, 18, 16], [8, 9, 10, 15, 18, 14, 20, 13], [1, 2, 18, 15, 19], [2, 14, 16, 15, 17], [0, 1, 17, 15, 12], [5, 6, 13, 16, 14, 21], [3, 4, 5, 20, 14]]
theorem checkedRing1907_2831 : ReverseStar.ringCheck adjRow1907 orders1907_2831 = true := by decide +kernel
noncomputable def orders1908_2832 : Rules.Star.Rows := [[8, 15, 20, 17, 18], [10, 11, 12, 21, 20, 15], [8, 9, 10, 14, 20, 13], [5, 6, 7, 18, 17], [4, 5, 16, 18, 13, 20, 19], [7, 8, 13, 17, 16], [2, 3, 4, 17, 20], [1, 2, 19, 17, 13, 15, 14, 21], [0, 1, 20, 14, 12]]
theorem checkedRing1908_2832 : ReverseStar.ringCheck adjRow1908 orders1908_2832 = true := by decide +kernel
noncomputable def orders1909_2833 : Rules.Star.Rows := [[7, 8, 9, 20, 16], [11, 12, 21, 17, 15], [10, 11, 14, 17, 16, 20], [7, 13, 20, 15, 17, 19, 18], [1, 2, 3, 19, 16, 15, 14, 21], [5, 6, 7, 16, 19], [3, 4, 5, 18, 16, 17], [9, 10, 15, 16, 13], [0, 1, 17, 14, 12]]
theorem checkedRing1909_2833 : ReverseStar.ringCheck adjRow1909 orders1909_2833 = true := by decide +kernel
noncomputable def orders1910_2834 : Rules.Star.Rows := [[9, 10, 14, 16, 15], [10, 11, 18, 17, 16, 13], [7, 8, 9, 13, 16], [5, 6, 7, 15, 13, 14, 17], [4, 5, 16, 14, 18, 21, 20, 19], [11, 12, 21, 17, 14], [2, 3, 4, 17, 20], [1, 2, 19, 17, 21], [0, 1, 20, 17, 18, 12]]
theorem checkedRing1910_2834 : ReverseStar.ringCheck adjRow1910 orders1910_2834 = true := by decide +kernel
noncomputable def orders1911_2835 : Rules.Star.Rows := [[5, 6, 7, 19, 20], [1, 2, 18, 20, 16, 15, 17, 21], [9, 10, 11, 17, 14, 16], [8, 9, 15, 14, 20, 19], [11, 12, 21, 14, 15], [2, 3, 4, 20, 14], [7, 8, 16, 20, 13], [4, 5, 13, 19, 16, 14, 18], [0, 1, 14, 17, 12]]
theorem checkedRing1911_2835 : ReverseStar.ringCheck adjRow1911 orders1911_2835 = true := by decide +kernel
noncomputable def orders1912_2836 : Rules.Star.Rows := [[8, 9, 10, 15, 19], [1, 2, 17, 20, 21], [10, 11, 16, 19, 13], [11, 12, 21, 20, 19, 15], [2, 3, 18, 20, 14], [3, 4, 5, 20, 17], [6, 7, 8, 13, 15, 16, 20], [5, 6, 19, 16, 21, 14, 17, 18], [0, 1, 14, 20, 16, 12]]
theorem checkedRing1912_2836 : ReverseStar.ringCheck adjRow1912 orders1912_2836 = true := by decide +kernel
noncomputable def orders1913_2837 : Rules.Star.Rows := [[6, 7, 20, 15, 14], [4, 5, 6, 13, 15], [3, 4, 14, 13, 20, 19, 18], [11, 12, 21, 18, 17], [9, 10, 11, 16, 18, 19], [1, 2, 3, 15, 19, 17, 16, 21], [9, 17, 18, 15, 20], [7, 8, 9, 19, 15, 13], [0, 1, 18, 16, 12]]
theorem checkedRing1913_2837 : ReverseStar.ringCheck adjRow1913 orders1913_2837 = true := by decide +kernel
noncomputable def orders1918_2838 : Rules.Star.Rows := [[4, 5, 6, 15, 14, 17, 16, 19], [8, 9, 17, 13, 15], [6, 7, 8, 14, 13], [12, 20, 18, 19, 13, 17, 21], [9, 10, 21, 16, 13, 14], [1, 2, 19, 16, 20], [2, 3, 4, 13, 16, 18], [0, 1, 18, 16, 12], [10, 11, 12, 16, 17]]
theorem checkedRing1918_2838 : ReverseStar.ringCheck adjRow1918 orders1918_2838 = true := by decide +kernel
end DFlat.Cartwheel.Cover
