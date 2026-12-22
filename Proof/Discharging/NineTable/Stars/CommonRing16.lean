import ReverseStar
import AdjProbeRows16
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders1024_1889 : Rules.Star.Rows := [[7, 8, 9, 16, 18, 20, 15], [5, 6, 7, 14, 20, 19, 17], [9, 10, 11, 18, 14], [4, 5, 15, 19, 22], [11, 12, 20, 14, 16], [13, 23, 21, 22, 17, 15, 20], [12, 13, 19, 15, 14, 18], [1, 2, 3, 22, 19, 23], [3, 4, 17, 19, 21], [0, 1, 21, 19, 13]]
theorem checkedRing1024_1889 : ReverseStar.ringCheck adjRow1024 orders1024_1889 = true := by decide +kernel
noncomputable def orders1025_1890 : Rules.Star.Rows := [[8, 15, 16, 17, 20, 19, 18], [8, 9, 10, 21, 22, 16, 14], [13, 23, 17, 14, 15, 22], [1, 2, 3, 20, 14, 16, 23], [6, 7, 8, 14, 19], [5, 6, 18, 14, 20], [3, 4, 5, 19, 14, 17], [10, 11, 12, 22, 15], [12, 13, 16, 15, 21], [0, 1, 17, 16, 13]]
theorem checkedRing1025_1890 : ReverseStar.ringCheck adjRow1025 orders1025_1890 = true := by decide +kernel
noncomputable def orders1026_1891 : Rules.Star.Rows := [[9, 10, 11, 22, 20, 18, 15], [8, 9, 14, 18, 19], [4, 5, 6, 19, 18], [1, 2, 20, 22, 23], [4, 16, 19, 15, 14, 20, 21], [6, 7, 8, 15, 18, 16], [2, 21, 18, 14, 22, 17], [2, 3, 4, 18, 20], [11, 12, 13, 23, 17, 20, 14], [0, 1, 17, 22, 13]]
theorem checkedRing1026_1891 : ReverseStar.ringCheck adjRow1026 orders1026_1891 = true := by decide +kernel
noncomputable def orders1027_1892 : Rules.Star.Rows := [[9, 10, 11, 20, 16, 15, 21], [4, 22, 21, 14, 16, 18], [1, 17, 18, 15, 14, 20, 23], [1, 2, 3, 18, 16], [3, 4, 15, 16, 17], [5, 6, 7, 21, 22], [11, 12, 13, 23, 16, 14], [7, 8, 9, 14, 15, 22, 19], [4, 5, 19, 21, 15], [0, 1, 16, 20, 13]]
theorem checkedRing1027_1892 : ReverseStar.ringCheck adjRow1027 orders1027_1892 = true := by decide +kernel
noncomputable def orders1028_1893 : Rules.Star.Rows := [[7, 8, 9, 22, 15], [7, 14, 22, 18, 20, 16, 17], [4, 5, 17, 15, 20], [5, 6, 7, 15, 16], [2, 20, 15, 22, 19, 21], [11, 12, 13, 23, 21, 18, 22], [2, 3, 4, 16, 15, 18], [1, 2, 18, 19, 23], [9, 10, 11, 19, 18, 15, 14], [0, 1, 21, 19, 13]]
theorem checkedRing1028_1893 : ReverseStar.ringCheck adjRow1028 orders1028_1893 = true := by decide +kernel
noncomputable def orders1029_1894 : Rules.Star.Rows := [[0, 1, 23, 18, 19, 13], [1, 2, 3, 20, 16, 23], [8, 9, 18, 23, 15, 20, 22], [10, 11, 12, 19, 18], [9, 10, 17, 19, 14, 23, 16], [12, 13, 14, 18, 17], [3, 4, 5, 21, 22, 16, 15], [5, 6, 7, 22, 20], [7, 8, 16, 20, 21], [1, 15, 16, 18, 14]]
theorem checkedRing1029_1894 : ReverseStar.ringCheck adjRow1029 orders1029_1894 = true := by decide +kernel
noncomputable def orders1030_1895 : Rules.Star.Rows := [[12, 15, 19, 16, 17], [12, 13, 23, 22, 20, 19, 14], [6, 7, 21, 18, 17, 14, 19], [10, 11, 12, 14, 16, 18], [9, 10, 17, 16, 21], [4, 5, 6, 16, 14, 15, 20], [2, 3, 4, 19, 15, 22], [7, 8, 9, 18, 16], [1, 2, 20, 15, 23], [0, 1, 22, 15, 13]]
theorem checkedRing1030_1895 : ReverseStar.ringCheck adjRow1030 orders1030_1895 = true := by decide +kernel
noncomputable def orders1031_1896 : Rules.Star.Rows := [[4, 5, 6, 22, 21, 16], [10, 11, 12, 17, 18], [2, 3, 4, 14, 21, 18, 23], [12, 13, 19, 18, 15], [10, 15, 17, 19, 23, 16, 21], [0, 1, 23, 18, 17, 13], [7, 8, 9, 21, 22], [9, 10, 18, 16, 14, 22, 20], [6, 7, 20, 21, 14], [1, 2, 16, 18, 19]]
theorem checkedRing1031_1896 : ReverseStar.ringCheck adjRow1031 orders1031_1896 = true := by decide +kernel
noncomputable def orders1032_1897 : Rules.Star.Rows := [[3, 16, 15, 21, 18, 22, 20], [5, 6, 21, 14, 16], [3, 4, 5, 15, 14], [12, 13, 23, 20, 22, 19], [8, 9, 22, 14, 21], [10, 11, 12, 17, 22], [1, 2, 3, 14, 22, 17, 23], [6, 7, 8, 18, 14, 15], [9, 10, 19, 17, 20, 14, 18], [0, 1, 20, 17, 13]]
theorem checkedRing1032_1897 : ReverseStar.ringCheck adjRow1032 orders1032_1897 = true := by decide +kernel
noncomputable def orders1033_1898 : Rules.Star.Rows := [[7, 8, 22, 17, 15], [5, 6, 7, 14, 17, 16], [4, 5, 15, 17, 18], [2, 18, 16, 15, 14, 22, 21], [2, 3, 4, 16, 17], [11, 12, 13, 23, 21, 22, 20], [9, 10, 11, 19, 22], [1, 2, 17, 22, 19, 23], [8, 9, 20, 19, 21, 17, 14], [0, 1, 21, 19, 13]]
theorem checkedRing1033_1898 : ReverseStar.ringCheck adjRow1033 orders1033_1898 = true := by decide +kernel
noncomputable def orders1034_1899 : Rules.Star.Rows := [[13, 17, 18, 21, 20, 22, 23], [7, 16, 19, 9, 8], [6, 18, 19, 15, 7], [11, 19, 18, 14, 13, 12], [5, 21, 14, 17, 19, 16, 6], [9, 15, 16, 18, 17, 11, 10], [2, 22, 14, 21, 4, 3], [4, 20, 14, 18, 5], [1, 23, 14, 20, 2], [0, 13, 14, 22, 1]]
theorem checkedRing1034_1899 : ReverseStar.ringCheck adjRow1034 orders1034_1899 = true := by decide +kernel
noncomputable def orders1035_1900 : Rules.Star.Rows := [[2, 3, 22, 15, 23], [8, 9, 17, 23, 14, 22, 21], [10, 11, 12, 18, 17], [9, 10, 16, 18, 19, 23, 15], [12, 13, 19, 17, 16], [0, 1, 23, 17, 18, 13], [5, 6, 7, 21, 22], [7, 8, 15, 22, 20], [3, 4, 5, 20, 21, 15, 14], [1, 2, 14, 15, 17, 19]]
theorem checkedRing1035_1900 : ReverseStar.ringCheck adjRow1035 orders1035_1900 = true := by decide +kernel
noncomputable def orders1036_1901 : Rules.Star.Rows := [[6, 7, 8, 22, 15], [5, 6, 14, 22, 21], [12, 13, 23, 17, 19], [9, 10, 19, 16, 23, 20, 22], [1, 2, 3, 21, 20], [10, 11, 12, 16, 17], [1, 18, 21, 22, 17, 23], [3, 4, 5, 15, 22, 20, 18], [8, 9, 17, 20, 21, 15, 14], [0, 1, 20, 17, 16, 13]]
theorem checkedRing1036_1901 : ReverseStar.ringCheck adjRow1036 orders1036_1901 = true := by decide +kernel
noncomputable def orders1037_1902 : Rules.Star.Rows := [[1, 22, 21, 20, 15, 23], [9, 10, 16, 19, 23, 14, 20], [10, 11, 12, 19, 15], [4, 5, 6, 18, 21], [6, 7, 20, 21, 17], [12, 13, 23, 15, 16], [7, 8, 9, 15, 14, 21, 18], [3, 4, 17, 18, 20, 14, 22], [1, 2, 3, 21, 14], [0, 1, 14, 15, 19, 13]]
theorem checkedRing1037_1902 : ReverseStar.ringCheck adjRow1037 orders1037_1902 = true := by decide +kernel
noncomputable def orders1038_1903 : Rules.Star.Rows := [[6, 7, 15, 17, 19, 18, 21], [7, 8, 16, 17, 14], [8, 9, 10, 17, 15], [10, 11, 12, 19, 14, 15, 16], [13, 23, 22, 20, 21, 14, 19], [12, 13, 18, 14, 17], [2, 3, 4, 21, 18, 22], [4, 5, 6, 14, 18, 20], [1, 2, 20, 18, 23], [0, 1, 22, 18, 13]]
theorem checkedRing1038_1903 : ReverseStar.ringCheck adjRow1038 orders1038_1903 = true := by decide +kernel
noncomputable def orders1039_1904 : Rules.Star.Rows := [[8, 9, 10, 18, 16, 15], [7, 8, 14, 16, 17], [12, 21, 19, 17, 15, 14, 18], [6, 7, 15, 16, 19], [10, 11, 12, 16, 14], [4, 5, 6, 17, 16, 21, 20], [2, 3, 4, 19, 21, 22], [12, 13, 23, 22, 20, 19, 16], [1, 2, 20, 21, 23], [0, 1, 22, 21, 13]]
theorem checkedRing1039_1904 : ReverseStar.ringCheck adjRow1039 orders1039_1904 = true := by decide +kernel
noncomputable def orders1040_1905 : Rules.Star.Rows := [[6, 7, 8, 22, 16, 18], [1, 2, 3, 16, 21], [3, 17, 18, 14, 22, 21, 15], [3, 4, 5, 18, 16], [5, 6, 14, 16, 17], [10, 11, 20, 21, 22], [11, 12, 13, 23, 21, 19], [1, 15, 16, 22, 19, 20, 23], [8, 9, 10, 19, 21, 16, 14], [0, 1, 21, 20, 13]]
theorem checkedRing1040_1905 : ReverseStar.ringCheck adjRow1040 orders1040_1905 = true := by decide +kernel
noncomputable def orders1041_1906 : Rules.Star.Rows := [[8, 9, 10, 18, 19, 15, 16], [5, 6, 16, 14, 19], [6, 7, 8, 14, 15], [13, 22, 20, 21, 19, 18, 23], [10, 11, 23, 17, 19, 14], [4, 5, 15, 14, 18, 17, 21], [1, 2, 21, 17, 22], [2, 3, 4, 19, 17, 20], [0, 1, 20, 17, 13], [11, 12, 13, 17, 18]]
theorem checkedRing1041_1906 : ReverseStar.ringCheck adjRow1041 orders1041_1906 = true := by decide +kernel
noncomputable def orders1042_1907 : Rules.Star.Rows := [[8, 9, 22, 19, 21, 17, 15], [6, 7, 8, 14, 17, 16], [5, 6, 15, 17, 18], [2, 3, 18, 16, 15, 14, 21], [3, 4, 5, 16, 17], [12, 13, 23, 21, 14, 22, 20], [10, 11, 12, 19, 22], [1, 2, 17, 14, 19, 23], [9, 10, 20, 19, 14], [0, 1, 21, 19, 13]]
theorem checkedRing1042_1907 : ReverseStar.ringCheck adjRow1042 orders1042_1907 = true := by decide +kernel
noncomputable def orders1043_1908 : Rules.Star.Rows := [[6, 7, 8, 15, 19, 17], [8, 9, 10, 19, 14], [4, 5, 17, 19, 18, 21, 20], [5, 6, 14, 19, 16], [11, 12, 21, 16, 19], [10, 11, 18, 16, 17, 14, 15], [2, 3, 4, 16, 21, 22], [12, 13, 23, 22, 20, 16, 18], [1, 2, 20, 21, 23], [0, 1, 22, 21, 13]]
theorem checkedRing1043_1908 : ReverseStar.ringCheck adjRow1043 orders1043_1908 = true := by decide +kernel
noncomputable def orders1044_1909 : Rules.Star.Rows := [[9, 10, 11, 23, 17, 15, 18], [4, 16, 19, 18, 14, 17, 21], [4, 5, 6, 19, 15], [13, 22, 20, 21, 15, 14, 23], [8, 9, 14, 15, 19], [6, 7, 8, 18, 15, 16], [1, 2, 21, 17, 22], [2, 3, 4, 15, 17, 20], [0, 1, 20, 17, 13], [11, 12, 13, 17, 14]]
theorem checkedRing1044_1909 : ReverseStar.ringCheck adjRow1044 orders1044_1909 = true := by decide +kernel
noncomputable def orders1045_1910 : Rules.Star.Rows := [[12, 16, 15, 19, 17, 23], [8, 18, 19, 14, 16, 10, 9], [10, 15, 14, 12, 11], [3, 22, 21, 23, 14, 19, 4], [7, 20, 19, 15, 8], [4, 17, 14, 15, 18, 20, 5], [5, 19, 18, 7, 6], [0, 13, 23, 17, 22, 1], [1, 21, 17, 3, 2], [12, 14, 17, 21, 13]]
theorem checkedRing1045_1910 : ReverseStar.ringCheck adjRow1045 orders1045_1910 = true := by decide +kernel
noncomputable def orders1046_1911 : Rules.Star.Rows := [[6, 7, 8, 16, 17], [10, 11, 23, 18, 17, 16], [8, 9, 10, 15, 17, 14], [6, 14, 16, 15, 18, 21, 19], [13, 22, 20, 21, 17, 15, 23], [4, 5, 6, 17, 21], [1, 2, 21, 18, 22], [2, 3, 4, 19, 17, 18, 20], [0, 1, 20, 18, 13], [11, 12, 13, 18, 15]]
theorem checkedRing1046_1911 : ReverseStar.ringCheck adjRow1046 orders1046_1911 = true := by decide +kernel
noncomputable def orders1047_1912 : Rules.Star.Rows := [[4, 5, 16, 17, 19], [7, 8, 9, 21, 16, 22], [5, 22, 15, 21, 17, 14], [10, 11, 18, 19, 14, 16, 21], [11, 12, 13, 23, 20, 19, 17], [2, 3, 4, 14, 17, 18, 20], [1, 2, 19, 18, 23], [9, 10, 17, 16, 15], [5, 6, 7, 15, 16], [0, 1, 20, 18, 13]]
theorem checkedRing1047_1912 : ReverseStar.ringCheck adjRow1047 orders1047_1912 = true := by decide +kernel
noncomputable def orders1048_1913 : Rules.Star.Rows := [[6, 15, 22, 16, 21, 20, 19], [6, 7, 8, 22, 14], [9, 10, 11, 17, 21, 14, 22], [11, 12, 13, 23, 21, 16], [3, 4, 5, 19, 20], [5, 6, 14, 20, 18], [1, 2, 3, 18, 19, 14, 21], [1, 20, 14, 16, 17, 23], [8, 9, 16, 14, 15], [0, 1, 21, 17, 13]]
theorem checkedRing1048_1913 : ReverseStar.ringCheck adjRow1048 orders1048_1913 = true := by decide +kernel
noncomputable def orders1049_1914 : Rules.Star.Rows := [[4, 18, 19, 20, 21, 16, 22], [11, 19, 18, 17, 23, 13, 12], [6, 22, 14, 21, 8, 7], [1, 23, 15, 18, 2], [2, 17, 15, 19, 14, 4, 3], [10, 20, 14, 18, 15, 11], [9, 21, 14, 19, 10], [8, 16, 14, 20, 9], [4, 14, 16, 6, 5], [0, 13, 15, 17, 1]]
theorem checkedRing1049_1914 : ReverseStar.ringCheck adjRow1049 orders1049_1914 = true := by decide +kernel
noncomputable def orders1050_1915 : Rules.Star.Rows := [[5, 6, 7, 22, 15, 21], [3, 21, 14, 22, 18, 19], [12, 13, 23, 19, 18], [8, 9, 10, 20, 22], [11, 12, 16, 19, 15, 22, 20], [1, 2, 3, 15, 18, 16, 23], [10, 11, 18, 22, 17], [3, 4, 5, 14, 15], [7, 8, 17, 20, 18, 15, 14], [0, 1, 19, 16, 13]]
theorem checkedRing1050_1915 : ReverseStar.ringCheck adjRow1050 orders1050_1915 = true := by decide +kernel
noncomputable def orders1051_1916 : Rules.Star.Rows := [[10, 11, 19, 16, 15], [8, 9, 10, 14, 16], [7, 8, 15, 14, 19, 18, 17], [5, 6, 7, 16, 18], [4, 5, 17, 16, 19, 20], [11, 12, 22, 20, 18, 16, 14], [3, 4, 18, 19, 22, 23, 21], [1, 2, 3, 20, 23], [12, 13, 23, 20, 19], [0, 1, 21, 20, 22, 13]]
theorem checkedRing1051_1916 : ReverseStar.ringCheck adjRow1051 orders1051_1916 = true := by decide +kernel
noncomputable def orders1052_1917 : Rules.Star.Rows := [[6, 7, 8, 21, 16], [9, 10, 19, 17, 18, 16, 21], [4, 5, 6, 14, 21, 15, 18], [1, 23, 18, 15, 19, 20, 22], [3, 4, 16, 15, 17, 23], [10, 11, 20, 17, 15], [11, 12, 13, 22, 17, 19], [8, 9, 15, 16, 14], [0, 1, 17, 20, 13], [1, 2, 3, 18, 17]]
theorem checkedRing1052_1917 : ReverseStar.ringCheck adjRow1052 orders1052_1917 = true := by decide +kernel
noncomputable def orders1053_1918 : Rules.Star.Rows := [[4, 5, 6, 15, 22], [6, 7, 21, 22, 14], [1, 17, 21, 18, 20, 19, 23], [1, 2, 22, 21, 16], [8, 9, 20, 16, 21], [11, 12, 13, 23, 16, 20], [9, 10, 11, 19, 16, 18], [7, 8, 18, 16, 17, 22, 15], [2, 3, 4, 14, 15, 21, 17], [0, 1, 16, 19, 13]]
theorem checkedRing1053_1918 : ReverseStar.ringCheck adjRow1053 orders1053_1918 = true := by decide +kernel
noncomputable def orders1054_1919 : Rules.Star.Rows := [[1, 2, 21, 15, 23], [11, 12, 13, 23, 14, 21, 16], [10, 11, 15, 21, 18], [4, 5, 6, 19, 20], [9, 10, 16, 21, 20, 19, 22], [6, 7, 22, 18, 20, 17], [3, 4, 17, 19, 18, 21], [2, 3, 20, 18, 16, 15, 14], [7, 8, 9, 18, 19], [0, 1, 14, 15, 13]]
theorem checkedRing1054_1919 : ReverseStar.ringCheck adjRow1054 orders1054_1919 = true := by decide +kernel
noncomputable def orders1055_1920 : Rules.Star.Rows := [[0, 1, 19, 21, 13], [5, 6, 7, 23, 16, 18, 17], [9, 10, 18, 15, 23], [5, 15, 18, 19, 20], [10, 11, 21, 19, 17, 15, 16], [1, 22, 20, 17, 18, 21, 14], [3, 4, 5, 17, 19, 22], [11, 12, 13, 14, 19, 18], [1, 2, 3, 20, 19], [7, 8, 9, 16, 15]]
theorem checkedRing1055_1920 : ReverseStar.ringCheck adjRow1055 orders1055_1920 = true := by decide +kernel
noncomputable def orders1056_1921 : Rules.Star.Rows := [[9, 10, 23, 15, 16, 22], [2, 19, 16, 14, 23, 18, 21], [6, 7, 22, 14, 15, 19, 17], [4, 5, 6, 16, 19], [11, 12, 13, 20, 21, 15, 23], [2, 3, 4, 17, 16, 15], [0, 1, 21, 18, 13], [1, 2, 15, 18, 20], [7, 8, 9, 14, 16], [10, 11, 18, 15, 14]]
theorem checkedRing1056_1921 : ReverseStar.ringCheck adjRow1056 orders1056_1921 = true := by decide +kernel
noncomputable def orders1057_1922 : Rules.Star.Rows := [[7, 8, 18, 16, 17, 15, 20], [3, 4, 5, 20, 14, 17], [10, 19, 22, 21, 17, 14, 18], [3, 15, 14, 16, 21], [8, 9, 10, 16, 14], [10, 11, 12, 22, 16], [5, 6, 7, 14, 15], [1, 2, 3, 17, 16, 22, 23], [12, 13, 23, 21, 16, 19], [0, 1, 21, 22, 13]]
theorem checkedRing1057_1922 : ReverseStar.ringCheck adjRow1057 orders1057_1922 = true := by decide +kernel
noncomputable def orders1058_1923 : Rules.Star.Rows := [[8, 9, 15, 18, 17, 16], [9, 10, 11, 18, 14], [6, 7, 8, 14, 17], [5, 6, 16, 14, 18, 19, 20], [11, 12, 13, 19, 17, 14, 15], [13, 23, 21, 22, 20, 17, 18], [4, 5, 17, 19, 22], [1, 2, 3, 22, 19, 23], [3, 4, 20, 19, 21], [0, 1, 21, 19, 13]]
theorem checkedRing1058_1923 : ReverseStar.ringCheck adjRow1058 orders1058_1923 = true := by decide +kernel
noncomputable def orders1059_1924 : Rules.Star.Rows := [[8, 9, 20, 19, 16, 21, 15], [7, 8, 14, 21, 22], [1, 2, 21, 14, 19, 23], [4, 5, 6, 22, 21, 18], [2, 3, 4, 17, 21], [11, 12, 13, 23, 16, 14, 20], [9, 10, 11, 19, 14], [2, 18, 17, 22, 15, 14, 16], [6, 7, 15, 21, 17], [0, 1, 16, 19, 13]]
theorem checkedRing1059_1924 : ReverseStar.ringCheck adjRow1059 orders1059_1924 = true := by decide +kernel
noncomputable def orders1060_1925 : Rules.Star.Rows := [[9, 10, 11, 15, 16], [11, 19, 18, 20, 17, 16, 14], [7, 8, 9, 14, 15, 17], [6, 7, 16, 15, 20], [13, 23, 21, 22, 20, 15, 19], [11, 12, 13, 18, 15], [4, 5, 6, 17, 15, 18, 22], [1, 2, 3, 22, 18, 23], [3, 4, 20, 18, 21], [0, 1, 21, 18, 13]]
theorem checkedRing1060_1925 : ReverseStar.ringCheck adjRow1060 orders1060_1925 = true := by decide +kernel
noncomputable def orders1061_1926 : Rules.Star.Rows := [[8, 18, 19, 22, 21], [10, 20, 17, 23, 12, 11], [4, 19, 18, 6, 5], [1, 17, 20, 22, 19, 3, 2], [1, 23, 14, 20, 16], [6, 15, 19, 13, 8, 7], [3, 16, 22, 13, 18, 15, 4], [9, 21, 22, 16, 17, 14, 10], [8, 13, 22, 20, 9], [13, 19, 16, 20, 21], [0, 12, 14, 17, 1]]
theorem checkedRing1061_1926 : ReverseStar.ringCheck adjRow1061 orders1061_1926 = true := by decide +kernel
noncomputable def orders1062_1927 : Rules.Star.Rows := [[1, 2, 3, 21, 14, 23], [13, 21, 15, 16, 23], [7, 8, 9, 16, 14, 21, 19], [9, 10, 17, 22, 23, 14, 15], [10, 11, 12, 22, 16], [5, 6, 7, 19, 20], [7, 15, 21, 20, 18], [4, 5, 18, 19, 21], [3, 4, 20, 19, 15, 14, 13], [0, 1, 23, 16, 17, 12], [1, 13, 14, 16, 22]]
theorem checkedRing1062_1927 : ReverseStar.ringCheck adjRow1062 orders1062_1927 = true := by decide +kernel
noncomputable def orders1063_1928 : Rules.Star.Rows := [[14, 15, 23, 22, 21], [7, 8, 9, 15, 13, 21, 19], [9, 10, 16, 17, 23, 13, 14], [10, 11, 12, 17, 15], [0, 1, 23, 15, 16, 12], [5, 6, 7, 19, 20], [7, 14, 21, 20, 18], [4, 5, 18, 19, 21], [3, 4, 20, 19, 14, 13, 22], [2, 3, 21, 13, 23], [1, 2, 22, 13, 15, 17]]
theorem checkedRing1063_1928 : ReverseStar.ringCheck adjRow1063 orders1063_1928 = true := by decide +kernel
noncomputable def orders1064_1929 : Rules.Star.Rows := [[10, 11, 20, 15, 17, 14, 16], [13, 17, 18, 19, 16], [2, 3, 4, 17, 13, 20, 22], [8, 9, 10, 13, 14, 19, 21], [4, 18, 14, 13, 15], [4, 5, 19, 14, 17], [5, 6, 21, 16, 14, 18], [11, 12, 23, 22, 15, 13], [6, 7, 8, 16, 19], [1, 2, 15, 20, 23], [0, 1, 22, 20, 12]]
theorem checkedRing1064_1929 : ReverseStar.ringCheck adjRow1064 orders1064_1929 = true := by decide +kernel
noncomputable def orders1065_1930 : Rules.Star.Rows := [[3, 4, 14, 23, 21], [4, 18, 19, 22, 23, 13], [5, 16, 20, 19, 18], [5, 6, 7, 17, 20, 15], [7, 8, 9, 20, 16], [4, 5, 15, 19, 14], [14, 18, 15, 20, 22], [9, 10, 22, 19, 15, 16, 17], [1, 2, 3, 13, 23], [10, 11, 12, 23, 14, 19, 20], [0, 1, 21, 13, 14, 22, 12]]
theorem checkedRing1065_1930 : ReverseStar.ringCheck adjRow1065 orders1065_1930 = true := by decide +kernel
noncomputable def orders1066_1931 : Rules.Star.Rows := [[4, 15, 16, 19, 21, 20], [6, 7, 8, 17, 19, 16, 18], [4, 5, 18, 16, 13], [13, 15, 18, 14, 19], [8, 9, 10, 19, 14], [5, 6, 14, 16, 15], [10, 11, 21, 13, 16, 14, 17], [2, 3, 4, 13, 21, 22], [11, 12, 23, 22, 20, 13, 19], [1, 2, 20, 21, 23], [0, 1, 22, 21, 12]]
theorem checkedRing1066_1931 : ReverseStar.ringCheck adjRow1066 orders1066_1931 = true := by decide +kernel
noncomputable def orders1067_1932 : Rules.Star.Rows := [[10, 11, 20, 14, 19], [13, 20, 18, 16, 19], [11, 12, 23, 21, 22, 18, 20], [5, 6, 7, 17, 19, 14, 18], [7, 8, 9, 19, 16], [4, 5, 16, 14, 20, 15, 22], [9, 10, 13, 14, 16, 17], [11, 15, 18, 14, 13], [1, 2, 3, 22, 15, 23], [3, 4, 18, 15, 21], [0, 1, 21, 15, 12]]
theorem checkedRing1067_1932 : ReverseStar.ringCheck adjRow1067 orders1067_1932 = true := by decide +kernel
noncomputable def orders1068_1933 : Rules.Star.Rows := [[8, 9, 14, 16, 20], [9, 10, 15, 16, 13], [10, 11, 23, 17, 18, 16, 14], [13, 14, 15, 18, 20], [3, 4, 18, 15, 23, 21, 22], [4, 5, 19, 20, 16, 15, 17], [5, 6, 7, 20, 18], [7, 8, 13, 16, 18, 19], [0, 1, 22, 17, 23, 12], [1, 2, 3, 17, 21], [11, 12, 21, 17, 15]]
theorem checkedRing1068_1933 : ReverseStar.ringCheck adjRow1068 orders1068_1933 = true := by decide +kernel
noncomputable def orders1069_1934 : Rules.Star.Rows := [[4, 15, 14, 18, 16, 17, 20], [6, 7, 8, 18, 13, 15], [4, 5, 6, 14, 13], [9, 10, 11, 19, 17, 13, 18], [13, 16, 19, 22, 20], [8, 9, 16, 13, 14], [11, 12, 23, 21, 22, 17, 16], [3, 4, 13, 17, 22], [1, 2, 3, 22, 19, 23], [3, 20, 17, 19, 21], [0, 1, 21, 19, 12]]
theorem checkedRing1069_1934 : ReverseStar.ringCheck adjRow1069 orders1069_1934 = true := by decide +kernel
noncomputable def orders1070_1935 : Rules.Star.Rows := [[1, 16, 21, 20, 14, 15, 22], [8, 9, 10, 18, 15, 13, 20], [13, 14, 18, 23, 22], [1, 2, 3, 21, 13], [4, 5, 6, 19, 21], [10, 11, 23, 15, 14], [6, 7, 8, 20, 21, 17], [8, 14, 13, 21, 19], [3, 4, 17, 19, 20, 13, 16], [0, 1, 13, 15, 23, 12], [11, 12, 22, 15, 18]]
theorem checkedRing1070_1935 : ReverseStar.ringCheck adjRow1070 orders1070_1935 = true := by decide +kernel
noncomputable def orders1071_1936 : Rules.Star.Rows := [[17, 18, 22, 23, 21], [0, 12, 19, 16, 1], [4, 20, 19, 18, 17], [1, 14, 19, 20, 3, 2], [4, 15, 18, 13, 21, 6, 5], [10, 22, 13, 17, 15, 19, 11], [11, 18, 15, 20, 16, 14, 12], [3, 16, 19, 15, 4], [6, 17, 13, 23, 7], [8, 23, 13, 18, 10, 9], [7, 21, 13, 22, 8]]
theorem checkedRing1071_1936 : ReverseStar.ringCheck adjRow1071 orders1071_1936 = true := by decide +kernel
noncomputable def orders1072_1937 : Rules.Star.Rows := [[9, 10, 19, 14, 22], [4, 5, 21, 22, 13, 19, 16], [2, 3, 16, 17, 20], [3, 4, 14, 19, 18, 17, 15], [15, 16, 18, 23, 20], [10, 11, 12, 23, 17, 16, 19], [10, 18, 16, 14, 13], [1, 2, 15, 17, 23], [5, 6, 7, 22, 14], [7, 8, 9, 13, 14, 21], [0, 1, 20, 17, 18, 12]]
theorem checkedRing1072_1937 : ReverseStar.ringCheck adjRow1072 orders1072_1937 = true := by decide +kernel
noncomputable def orders1073_1938 : Rules.Star.Rows := [[10, 16, 15, 18, 19], [5, 22, 18, 14, 16, 17, 6], [8, 17, 15, 14, 10, 9], [6, 15, 16, 8, 7], [2, 23, 19, 14, 15, 22, 3], [10, 14, 18, 23, 20, 21, 11], [13, 21, 19, 23, 24], [11, 19, 20, 13, 12], [3, 18, 15, 5, 4], [1, 24, 20, 19, 18, 2], [0, 13, 20, 23, 1]]
theorem checkedRing1073_1938 : ReverseStar.ringCheck adjRow1073 orders1073_1938 = true := by decide +kernel
noncomputable def orders1074_1939 : Rules.Star.Rows := [[9, 10, 11, 17, 19, 18, 24], [4, 5, 6, 21, 20], [1, 2, 3, 19, 17, 23, 22], [11, 12, 23, 16, 19, 14], [6, 7, 24, 14, 19, 21], [3, 20, 21, 18, 14, 17, 16], [3, 4, 15, 21, 19], [6, 18, 19, 20, 15], [0, 1, 16, 23, 13], [12, 13, 22, 16, 17], [7, 8, 9, 14, 18]]
theorem checkedRing1074_1939 : ReverseStar.ringCheck adjRow1074 orders1074_1939 = true := by decide +kernel
noncomputable def orders1075_1940 : Rules.Star.Rows := [[12, 13, 23, 24, 21, 19, 20], [7, 16, 19, 18, 22], [7, 8, 17, 20, 19, 15], [8, 9, 10, 20, 16], [4, 5, 22, 15, 19], [4, 18, 15, 16, 20, 14, 21], [10, 11, 12, 14, 19, 16, 17], [2, 3, 4, 19, 14, 24], [5, 6, 7, 15, 18], [0, 1, 24, 14, 13], [1, 2, 21, 14, 23]]
theorem checkedRing1075_1940 : ReverseStar.ringCheck adjRow1075 orders1075_1940 = true := by decide +kernel
noncomputable def orders1076_1941 : Rules.Star.Rows := [[9, 10, 11, 16, 18], [2, 23, 21, 18, 19], [11, 22, 19, 18, 14], [7, 8, 9, 18, 21], [9, 14, 16, 19, 15, 21, 17], [1, 2, 15, 18, 16, 22, 24], [4, 5, 6, 21, 23], [6, 7, 17, 18, 15, 23, 20], [11, 12, 13, 24, 19, 16], [2, 3, 4, 20, 21, 15], [0, 1, 19, 22, 13]]
theorem checkedRing1076_1941 : ReverseStar.ringCheck adjRow1076 orders1076_1941 = true := by decide +kernel
noncomputable def orders1077_1942 : Rules.Star.Rows := [[1, 2, 17, 15, 16, 22, 24], [8, 9, 23, 16, 14, 17, 19], [11, 22, 14, 15, 23], [2, 18, 19, 15, 14], [2, 3, 4, 21, 19, 17], [7, 8, 15, 17, 18, 21, 20], [5, 6, 7, 19, 21], [4, 5, 20, 19, 18], [11, 12, 13, 24, 14, 16], [9, 10, 11, 16, 15], [0, 1, 14, 22, 13]]
theorem checkedRing1077_1942 : ReverseStar.ringCheck adjRow1077 orders1077_1942 = true := by decide +kernel
noncomputable def orders1078_1943 : Rules.Star.Rows := [[9, 10, 11, 23, 21, 16, 15], [8, 9, 14, 16, 18], [1, 24, 17, 18, 15, 14, 21], [3, 19, 18, 16, 24], [7, 8, 15, 16, 17, 19, 20], [3, 4, 5, 20, 18, 17], [5, 6, 7, 18, 19], [1, 16, 14, 23, 22], [0, 1, 21, 23, 13], [11, 12, 13, 22, 21, 14], [1, 2, 3, 17, 16]]
theorem checkedRing1078_1943 : ReverseStar.ringCheck adjRow1078 orders1078_1943 = true := by decide +kernel
noncomputable def orders1079_1944 : Rules.Star.Rows := [[3, 4, 5, 15, 18], [5, 16, 17, 18, 14], [5, 6, 7, 24, 17, 15], [9, 10, 23, 18, 15, 16, 24], [3, 14, 15, 17, 23, 19, 21], [0, 1, 21, 18, 23, 20, 13], [12, 13, 19, 23, 22], [1, 2, 3, 18, 19], [10, 11, 12, 20, 23], [10, 22, 20, 19, 18, 17], [7, 8, 9, 17, 16]]
theorem checkedRing1079_1944 : ReverseStar.ringCheck adjRow1079 orders1079_1944 = true := by decide +kernel
noncomputable def orders1080_1945 : Rules.Star.Rows := [[7, 8, 15, 22, 18], [8, 9, 23, 22, 14], [1, 2, 17, 23, 20, 21, 24], [2, 3, 4, 22, 23, 16], [5, 6, 7, 14, 22], [9, 10, 11, 20, 23], [11, 21, 16, 23, 19], [11, 12, 13, 24, 16, 20], [4, 5, 18, 14, 15, 23, 17], [9, 19, 20, 16, 17, 22, 15], [0, 1, 16, 21, 13]]
theorem checkedRing1080_1945 : ReverseStar.ringCheck adjRow1080 orders1080_1945 = true := by decide +kernel
noncomputable def orders1081_1946 : Rules.Star.Rows := [[1, 2, 3, 20, 18, 17, 23], [7, 8, 9, 16, 18, 19], [9, 10, 17, 18, 15], [10, 21, 22, 23, 14, 18, 16], [5, 19, 15, 16, 17, 14, 20], [5, 6, 7, 15, 18], [3, 4, 5, 18, 14], [10, 11, 24, 22, 17], [13, 23, 17, 21, 24], [0, 1, 14, 17, 22, 13], [11, 12, 13, 22, 21]]
theorem checkedRing1081_1946 : ReverseStar.ringCheck adjRow1081 orders1081_1946 = true := by decide +kernel
noncomputable def orders1082_1947 : Rules.Star.Rows := [[4, 20, 19, 21, 22], [9, 10, 11, 17, 18, 16], [7, 8, 9, 15, 18], [11, 12, 19, 18, 15], [6, 7, 16, 15, 17, 19, 20], [12, 23, 21, 14, 20, 18, 17], [4, 5, 6, 18, 19, 14], [1, 2, 22, 14, 19, 23, 24], [2, 3, 4, 14, 21], [12, 13, 24, 21, 19], [0, 1, 21, 23, 13]]
theorem checkedRing1082_1947 : ReverseStar.ringCheck adjRow1082 orders1082_1947 = true := by decide +kernel
noncomputable def orders1083_1948 : Rules.Star.Rows := [[11, 23, 15, 17, 24], [2, 20, 21, 17, 14, 23, 18], [3, 4, 5, 19, 20], [7, 8, 9, 24, 14, 15, 21], [1, 2, 15, 23, 22], [5, 6, 7, 21, 20, 16], [2, 3, 16, 19, 21, 15], [7, 17, 15, 20, 19], [0, 1, 18, 23, 13], [11, 12, 13, 22, 18, 15, 14], [9, 10, 11, 14, 17]]
theorem checkedRing1083_1948 : ReverseStar.ringCheck adjRow1083 orders1083_1948 = true := by decide +kernel
noncomputable def orders1084_1949 : Rules.Star.Rows := [[5, 6, 23, 16, 19, 20, 22], [2, 3, 17, 22, 20], [8, 9, 10, 19, 14, 23], [3, 4, 5, 22, 15], [10, 11, 21, 24, 19], [10, 18, 24, 20, 14, 16], [1, 2, 15, 22, 14, 19, 24], [11, 12, 13, 24, 18], [5, 14, 20, 15, 17], [6, 7, 8, 16, 14], [0, 1, 20, 19, 18, 21, 13]]
theorem checkedRing1084_1949 : ReverseStar.ringCheck adjRow1084 orders1084_1949 = true := by decide +kernel
noncomputable def orders1085_1950 : Rules.Star.Rows := [[12, 13, 24, 20, 15, 22], [9, 10, 22, 14, 20, 19, 21], [4, 5, 18, 23, 21, 19, 17], [2, 3, 4, 16, 19], [5, 6, 7, 23, 16], [1, 2, 17, 16, 21, 15, 20], [1, 19, 15, 14, 24], [9, 15, 19, 16, 23], [10, 11, 12, 14, 15], [7, 8, 9, 21, 16, 18], [0, 1, 20, 14, 13]]
theorem checkedRing1085_1950 : ReverseStar.ringCheck adjRow1085 orders1085_1950 = true := by decide +kernel
noncomputable def orders1086_1951 : Rules.Star.Rows := [[8, 9, 10, 18, 16], [10, 11, 23, 17, 18], [7, 8, 14, 18, 19], [3, 4, 20, 18, 15, 23, 21], [10, 15, 17, 20, 19, 16, 14], [5, 6, 7, 16, 18, 20], [4, 5, 19, 18, 17], [3, 17, 23, 24, 22], [1, 2, 3, 21, 24], [11, 12, 13, 24, 21, 17, 15], [0, 1, 22, 21, 23, 13]]
theorem checkedRing1086_1951 : ReverseStar.ringCheck adjRow1086 orders1086_1951 = true := by decide +kernel
noncomputable def orders1087_1952 : Rules.Star.Rows := [[8, 15, 17, 19, 18, 20], [8, 9, 10, 17, 14], [3, 4, 5, 21, 18], [10, 11, 19, 14, 15], [3, 16, 21, 20, 14, 19, 23], [11, 12, 22, 23, 18, 14, 17], [6, 7, 8, 14, 18, 21], [5, 6, 20, 18, 16], [12, 13, 24, 23, 19], [1, 2, 3, 18, 19, 22, 24], [0, 1, 23, 22, 13]]
theorem checkedRing1087_1952 : ReverseStar.ringCheck adjRow1087 orders1087_1952 = true := by decide +kernel
end DFlat.Cartwheel.Cover
