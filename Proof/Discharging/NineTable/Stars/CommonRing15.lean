import ReverseStar
import AdjProbeRows15
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders960_1825 : Rules.Star.Rows := [[11, 12, 13, 23, 15, 22, 21], [1, 20, 22, 14, 23], [3, 4, 19, 17, 22, 20], [7, 8, 9, 22, 16, 19, 18], [5, 6, 7, 17, 19], [4, 5, 18, 17, 16], [1, 2, 3, 16, 22, 15], [9, 10, 11, 14, 22], [9, 21, 14, 15, 20, 16, 17], [0, 1, 15, 14, 13]]
theorem checkedRing960_1825 : ReverseStar.ringCheck adjRow960 orders960_1825 = true := by decide +kernel
noncomputable def orders961_1826 : Rules.Star.Rows := [[8, 9, 10, 22, 16], [11, 18, 20, 21, 17, 16, 22], [6, 7, 8, 14, 22, 15, 17], [4, 5, 6, 16, 15, 21], [11, 12, 13, 23, 20, 15], [2, 3, 4, 21, 20], [1, 2, 19, 21, 15, 18, 23], [4, 17, 15, 20, 19], [10, 11, 15, 16, 14], [0, 1, 20, 18, 13]]
theorem checkedRing961_1826 : ReverseStar.ringCheck adjRow961 orders961_1826 = true := by decide +kernel
noncomputable def orders962_1827 : Rules.Star.Rows := [[8, 9, 18, 21, 22, 16, 15], [6, 7, 8, 14, 16], [5, 6, 15, 14, 22], [11, 12, 13, 23, 20, 21], [9, 10, 11, 21, 14], [1, 2, 3, 22, 21, 20], [1, 19, 21, 17, 23], [11, 17, 20, 19, 22, 14, 18], [3, 4, 5, 16, 14, 21, 19], [0, 1, 20, 17, 13]]
theorem checkedRing962_1827 : ReverseStar.ringCheck adjRow962 orders962_1827 = true := by decide +kernel
noncomputable def orders963_1828 : Rules.Star.Rows := [[1, 20, 16, 15, 22], [9, 21, 22, 14, 16, 11, 10], [11, 15, 14, 20, 13, 12], [7, 18, 19, 22, 21], [5, 19, 17, 7, 6], [3, 23, 22, 17, 18, 5, 4], [0, 13, 16, 14, 1], [7, 17, 22, 15, 9, 8], [1, 14, 15, 21, 17, 19, 23], [1, 22, 19, 3, 2]]
theorem checkedRing963_1828 : ReverseStar.ringCheck adjRow963 orders963_1828 = true := by decide +kernel
noncomputable def orders964_1829 : Rules.Star.Rows := [[9, 10, 20, 19, 18, 17, 21], [11, 12, 13, 23, 20], [6, 7, 8, 21, 17], [4, 5, 6, 16, 21, 14, 18], [4, 17, 14, 19, 22], [1, 2, 22, 18, 14, 20, 23], [10, 11, 15, 23, 19, 14], [8, 9, 14, 17, 16], [2, 3, 4, 18, 19], [0, 1, 19, 20, 15, 13]]
theorem checkedRing964_1829 : ReverseStar.ringCheck adjRow964 orders964_1829 = true := by decide +kernel
noncomputable def orders965_1830 : Rules.Star.Rows := [[5, 16, 18, 15, 19], [3, 19, 14, 18, 22, 23, 21], [5, 6, 7, 20, 17, 18, 14], [9, 10, 18, 16, 20], [10, 11, 22, 15, 14, 16, 17], [3, 4, 5, 14, 15], [7, 8, 9, 17, 16], [1, 2, 3, 15, 23], [11, 12, 13, 23, 15, 18], [0, 1, 21, 15, 22, 13]]
theorem checkedRing965_1830 : ReverseStar.ringCheck adjRow965 orders965_1830 = true := by decide +kernel
noncomputable def orders966_1831 : Rules.Star.Rows := [[4, 5, 6, 19, 18, 16], [1, 2, 3, 16, 17, 22, 21], [3, 4, 14, 18, 20, 17, 15], [12, 22, 15, 16, 20, 23], [8, 20, 16, 14, 19], [6, 7, 8, 18, 14], [8, 9, 10, 23, 17, 16, 18], [0, 1, 15, 22, 13], [12, 13, 21, 15, 17], [10, 11, 12, 17, 20]]
theorem checkedRing966_1831 : ReverseStar.ringCheck adjRow966 orders966_1831 = true := by decide +kernel
noncomputable def orders967_1832 : Rules.Star.Rows := [[0, 1, 19, 18, 13], [5, 22, 16, 21, 17, 20, 23], [7, 8, 9, 21, 15, 22], [10, 11, 18, 19, 20, 15, 21], [11, 12, 13, 14, 19, 17], [1, 20, 17, 18, 14], [1, 2, 3, 23, 15, 17, 19], [9, 10, 17, 15, 16], [5, 6, 7, 16, 15], [3, 4, 5, 15, 20]]
theorem checkedRing967_1832 : ReverseStar.ringCheck adjRow967 orders967_1832 = true := by decide +kernel
noncomputable def orders968_1833 : Rules.Star.Rows := [[7, 8, 19, 20, 18, 15], [5, 6, 7, 14, 18], [3, 4, 5, 18, 20, 22, 17], [3, 16, 22, 23, 21], [5, 15, 14, 20, 16], [8, 9, 10, 20, 14], [10, 11, 22, 16, 18, 14, 19], [1, 2, 3, 17, 23], [11, 12, 13, 23, 17, 16, 20], [0, 1, 21, 17, 22, 13]]
theorem checkedRing968_1833 : ReverseStar.ringCheck adjRow968 orders968_1833 = true := by decide +kernel
noncomputable def orders969_1834 : Rules.Star.Rows := [[10, 17, 15, 20, 23], [2, 3, 21, 20, 14, 17, 16], [1, 2, 15, 17, 18, 19], [10, 11, 12, 18, 16, 15, 14], [12, 13, 19, 16, 17], [0, 1, 16, 18, 13], [7, 8, 23, 14, 15, 21, 22], [3, 4, 5, 22, 20, 15], [5, 6, 7, 20, 21], [8, 9, 10, 14, 20]]
theorem checkedRing969_1834 : ReverseStar.ringCheck adjRow969 orders969_1834 = true := by decide +kernel
noncomputable def orders970_1835 : Rules.Star.Rows := [[7, 8, 9, 22, 19], [9, 10, 11, 20, 18, 17, 22], [3, 4, 21, 22, 17], [1, 2, 3, 16, 22, 15, 18], [1, 17, 15, 20, 23], [6, 7, 14, 22, 21], [11, 12, 13, 23, 18, 15], [4, 5, 6, 19, 22, 16], [9, 15, 17, 16, 21, 19, 14], [0, 1, 18, 20, 13]]
theorem checkedRing970_1835 : ReverseStar.ringCheck adjRow970 orders970_1835 = true := by decide +kernel
noncomputable def orders971_1836 : Rules.Star.Rows := [[7, 8, 16, 15, 20, 21, 22], [12, 13, 23, 20, 14, 16, 17], [8, 9, 10, 17, 15, 14], [10, 11, 12, 15, 16], [5, 6, 7, 22, 19], [3, 4, 5, 18, 22, 21], [1, 21, 14, 15, 23], [1, 2, 3, 19, 22, 14, 20], [7, 14, 21, 19, 18], [0, 1, 20, 15, 13]]
theorem checkedRing971_1836 : ReverseStar.ringCheck adjRow971 orders971_1836 = true := by decide +kernel
noncomputable def orders972_1837 : Rules.Star.Rows := [[8, 9, 23, 19, 17, 16, 20], [10, 11, 12, 19, 23], [1, 2, 3, 21, 20, 14, 17], [1, 16, 14, 19, 18], [0, 1, 17, 19, 13], [12, 13, 18, 17, 14, 23, 15], [7, 8, 14, 16, 21, 22], [3, 4, 5, 22, 20, 16], [5, 6, 7, 20, 21], [9, 10, 15, 19, 14]]
theorem checkedRing972_1837 : ReverseStar.ringCheck adjRow972 orders972_1837 = true := by decide +kernel
noncomputable def orders973_1838 : Rules.Star.Rows := [[6, 7, 8, 21, 15], [5, 6, 14, 21, 20], [10, 11, 12, 19, 18], [1, 22, 18, 19, 23], [9, 10, 16, 19, 17, 22, 21], [12, 13, 23, 17, 18, 16], [3, 4, 5, 15, 21, 22], [8, 9, 18, 22, 20, 15, 14], [1, 2, 3, 20, 21, 18, 17], [0, 1, 17, 19, 13]]
theorem checkedRing973_1838 : ReverseStar.ringCheck adjRow973 orders973_1838 = true := by decide +kernel
noncomputable def orders974_1839 : Rules.Star.Rows := [[10, 11, 12, 19, 18], [1, 2, 3, 22, 16, 18, 17], [8, 9, 18, 15, 22, 21], [1, 15, 18, 19, 23], [9, 10, 14, 19, 17, 15, 16], [12, 13, 23, 17, 18, 14], [5, 6, 7, 21, 22], [7, 8, 16, 22, 20], [3, 4, 5, 20, 21, 16, 15], [0, 1, 17, 19, 13]]
theorem checkedRing974_1839 : ReverseStar.ringCheck adjRow974 orders974_1839 = true := by decide +kernel
noncomputable def orders975_1840 : Rules.Star.Rows := [[5, 6, 7, 15, 22], [7, 16, 21, 22, 14], [7, 8, 9, 18, 23, 21, 15], [10, 11, 12, 19, 18], [9, 10, 17, 19, 20, 23, 16], [12, 13, 20, 18, 17], [0, 1, 23, 18, 19, 13], [1, 2, 3, 22, 15, 16, 23], [3, 4, 5, 14, 15, 21], [1, 21, 16, 18, 20]]
theorem checkedRing975_1840 : ReverseStar.ringCheck adjRow975 orders975_1840 = true := by decide +kernel
noncomputable def orders976_1841 : Rules.Star.Rows := [[12, 13, 23, 19, 21, 20, 22], [5, 6, 7, 21, 16, 18], [1, 2, 17, 18, 15, 21, 19], [2, 3, 4, 18, 16], [4, 5, 15, 16, 17], [1, 16, 21, 14, 23], [8, 9, 10, 22, 14, 21], [7, 8, 20, 14, 19, 16, 15], [10, 11, 12, 14, 20], [0, 1, 19, 14, 13]]
theorem checkedRing976_1841 : ReverseStar.ringCheck adjRow976 orders976_1841 = true := by decide +kernel
noncomputable def orders977_1842 : Rules.Star.Rows := [[9, 10, 18, 19, 15, 17, 22], [1, 2, 3, 17, 14, 19, 23], [4, 5, 6, 20, 17], [3, 4, 16, 20, 22, 14, 15], [10, 11, 12, 19, 14], [12, 13, 23, 15, 14, 18], [6, 7, 21, 22, 17, 16], [7, 8, 9, 22, 20], [9, 14, 17, 20, 21], [0, 1, 15, 19, 13]]
theorem checkedRing977_1842 : ReverseStar.ringCheck adjRow977 orders977_1842 = true := by decide +kernel
noncomputable def orders978_1843 : Rules.Star.Rows := [[5, 6, 7, 16, 15], [4, 5, 14, 16, 21, 17, 22], [7, 8, 9, 21, 15, 14], [10, 11, 20, 18, 22, 15, 21], [1, 2, 19, 22, 17, 20, 23], [2, 3, 4, 22, 18], [11, 12, 13, 23, 18, 17], [9, 10, 17, 15, 16], [4, 15, 17, 18, 19], [0, 1, 18, 20, 13]]
theorem checkedRing978_1843 : ReverseStar.ringCheck adjRow978 orders978_1843 = true := by decide +kernel
noncomputable def orders979_1844 : Rules.Star.Rows := [[5, 6, 7, 19, 17], [11, 12, 21, 22, 16, 17, 18], [4, 17, 15, 22, 20], [4, 5, 14, 19, 18, 15, 16], [9, 10, 11, 15, 17, 19], [7, 8, 9, 18, 17, 14], [2, 3, 4, 16, 22], [12, 13, 23, 22, 15], [1, 2, 20, 16, 15, 21, 23], [0, 1, 22, 21, 13]]
theorem checkedRing979_1844 : ReverseStar.ringCheck adjRow979 orders979_1844 = true := by decide +kernel
noncomputable def orders980_1845 : Rules.Star.Rows := [[7, 8, 9, 22, 15], [6, 7, 14, 22, 21], [0, 1, 20, 17, 13], [11, 12, 13, 16, 20, 18], [10, 11, 17, 20, 19, 22], [1, 2, 23, 21, 22, 18, 20], [1, 19, 18, 17, 16], [4, 5, 6, 15, 22, 19, 23], [9, 10, 18, 19, 21, 15, 14], [2, 3, 4, 21, 19]]
theorem checkedRing980_1845 : ReverseStar.ringCheck adjRow980 orders980_1845 = true := by decide +kernel
noncomputable def orders981_1846 : Rules.Star.Rows := [[9, 10, 11, 16, 20, 15, 22], [1, 2, 19, 21, 22, 14, 20], [11, 12, 13, 17, 20, 14], [0, 1, 20, 16, 13], [4, 5, 6, 21, 19, 23], [2, 23, 18, 21, 15], [1, 15, 14, 16, 17], [6, 7, 8, 22, 15, 19, 18], [8, 9, 14, 15, 21], [2, 3, 4, 18, 19]]
theorem checkedRing981_1846 : ReverseStar.ringCheck adjRow981 orders981_1846 = true := by decide +kernel
noncomputable def orders982_1847 : Rules.Star.Rows := [[11, 15, 18, 16, 17], [9, 18, 14, 11, 10], [5, 21, 17, 14, 18, 20, 6], [11, 14, 16, 21, 22, 19, 12], [8, 20, 16, 14, 15, 9], [12, 17, 22, 23, 13], [6, 16, 18, 8, 7], [3, 22, 17, 16, 5, 4], [1, 23, 19, 17, 21, 3, 2], [0, 13, 19, 22, 1]]
theorem checkedRing982_1847 : ReverseStar.ringCheck adjRow982 orders982_1847 = true := by decide +kernel
noncomputable def orders983_1848 : Rules.Star.Rows := [[9, 10, 11, 16, 17], [11, 12, 13, 23, 18, 16], [11, 15, 18, 19, 17, 14], [7, 8, 9, 14, 16, 19, 22], [1, 19, 16, 15, 23], [1, 2, 20, 22, 17, 16, 18], [2, 3, 21, 22, 19], [3, 4, 5, 22, 20], [5, 6, 7, 17, 19, 20, 21], [0, 1, 18, 15, 13]]
theorem checkedRing983_1848 : ReverseStar.ringCheck adjRow983 orders983_1848 = true := by decide +kernel
noncomputable def orders984_1849 : Rules.Star.Rows := [[3, 4, 17, 15, 22, 18, 23], [6, 7, 8, 21, 22, 14, 17], [11, 12, 13, 20, 19, 18], [4, 5, 6, 15, 14], [10, 11, 16, 19, 23, 14, 22], [1, 2, 23, 18, 16, 20], [0, 1, 19, 16, 13], [8, 9, 10, 22, 15], [10, 18, 14, 15, 21], [2, 3, 14, 18, 19]]
theorem checkedRing984_1849 : ReverseStar.ringCheck adjRow984 orders984_1849 = true := by decide +kernel
noncomputable def orders985_1850 : Rules.Star.Rows := [[3, 4, 19, 20, 23, 17, 18], [7, 8, 9, 20, 16], [6, 7, 15, 20, 19], [11, 12, 13, 21, 18, 14, 23], [3, 14, 17, 21, 22], [4, 5, 6, 16, 20, 14], [9, 10, 23, 14, 19, 16, 15], [0, 1, 22, 18, 17, 13], [1, 2, 3, 18, 21], [10, 11, 17, 14, 20]]
theorem checkedRing985_1850 : ReverseStar.ringCheck adjRow985 orders985_1850 = true := by decide +kernel
noncomputable def orders986_1851 : Rules.Star.Rows := [[9, 10, 11, 21, 22, 20, 16], [4, 5, 6, 17, 19], [7, 8, 9, 14, 20, 18], [6, 7, 18, 19, 15], [7, 16, 20, 19, 17], [2, 3, 4, 15, 17, 18, 20], [1, 2, 19, 18, 16, 14, 22], [11, 12, 13, 23, 22, 14], [1, 20, 14, 21, 23], [0, 1, 22, 21, 13]]
theorem checkedRing986_1851 : ReverseStar.ringCheck adjRow986 orders986_1851 = true := by decide +kernel
noncomputable def orders987_1852 : Rules.Star.Rows := [[11, 12, 13, 23, 15, 21, 19], [1, 2, 21, 14, 23], [8, 9, 10, 18, 22], [3, 4, 20, 19, 21], [10, 19, 20, 22, 16], [10, 11, 14, 21, 17, 20, 18], [4, 5, 6, 22, 18, 19, 17], [2, 3, 17, 19, 14, 15], [6, 7, 8, 16, 18, 20], [0, 1, 15, 14, 13]]
theorem checkedRing987_1852 : ReverseStar.ringCheck adjRow987 orders987_1852 = true := by decide +kernel
noncomputable def orders988_1853 : Rules.Star.Rows := [[10, 11, 12, 15, 16], [12, 22, 18, 16, 14], [9, 10, 14, 15, 18], [5, 6, 7, 18, 22, 19], [7, 8, 9, 16, 15, 22, 17], [4, 5, 17, 22, 23, 20], [3, 4, 19, 23, 21], [1, 2, 3, 20, 23], [12, 13, 23, 19, 17, 18, 15], [0, 1, 21, 20, 19, 22, 13]]
theorem checkedRing988_1853 : ReverseStar.ringCheck adjRow988 orders988_1853 = true := by decide +kernel
noncomputable def orders989_1854 : Rules.Star.Rows := [[10, 11, 19, 20, 16], [1, 2, 3, 18, 22], [8, 9, 10, 14, 20, 21, 23], [3, 4, 5, 21, 20], [3, 20, 19, 22, 15], [11, 12, 13, 22, 18, 20, 14], [3, 17, 21, 16, 14, 19, 18], [5, 6, 23, 16, 20, 17], [0, 1, 15, 18, 19, 13], [6, 7, 8, 16, 21]]
theorem checkedRing989_1854 : ReverseStar.ringCheck adjRow989 orders989_1854 = true := by decide +kernel
noncomputable def orders990_1855 : Rules.Star.Rows := [[8, 9, 10, 15, 18, 19], [10, 11, 12, 18, 14], [12, 22, 21, 17, 20, 19, 18], [3, 4, 5, 20, 16, 21], [12, 16, 19, 14, 15], [6, 7, 8, 14, 18, 16, 20], [5, 6, 19, 16, 17], [1, 2, 3, 17, 16, 22, 23], [12, 13, 23, 21, 16], [0, 1, 21, 22, 13]]
theorem checkedRing990_1855 : ReverseStar.ringCheck adjRow990 orders990_1855 = true := by decide +kernel
noncomputable def orders991_1856 : Rules.Star.Rows := [[12, 15, 16, 18, 17], [10, 16, 14, 12, 11], [9, 18, 14, 15, 10], [12, 14, 18, 20, 21, 22, 19], [7, 20, 17, 14, 16, 9, 8], [12, 17, 22, 23, 13], [5, 21, 17, 18, 7, 6], [3, 22, 17, 20, 5, 4], [1, 23, 19, 17, 21, 3, 2], [0, 13, 19, 22, 1]]
theorem checkedRing991_1856 : ReverseStar.ringCheck adjRow991 orders991_1856 = true := by decide +kernel
noncomputable def orders992_1857 : Rules.Star.Rows := [[9, 10, 11, 22, 21], [12, 13, 23, 16, 20, 22], [1, 2, 20, 15, 23], [6, 7, 21, 19, 18], [4, 5, 6, 17, 19], [3, 4, 18, 17, 21, 22, 20], [2, 3, 19, 22, 15, 16], [7, 8, 9, 14, 22, 19, 17], [11, 12, 15, 20, 19, 21, 14], [0, 1, 16, 15, 13]]
theorem checkedRing992_1857 : ReverseStar.ringCheck adjRow992 orders992_1857 = true := by decide +kernel
noncomputable def orders993_1858 : Rules.Star.Rows := [[7, 8, 9, 21, 20], [1, 2, 22, 16, 23], [11, 12, 13, 23, 15, 22, 21], [4, 5, 6, 18, 19], [6, 7, 20, 19, 17], [3, 4, 17, 18, 20, 22], [7, 14, 21, 22, 19, 18], [9, 10, 11, 16, 22, 20, 14], [2, 3, 19, 20, 21, 16, 15], [0, 1, 15, 16, 13]]
theorem checkedRing993_1858 : ReverseStar.ringCheck adjRow993 orders993_1858 = true := by decide +kernel
noncomputable def orders994_1859 : Rules.Star.Rows := [[5, 6, 7, 16, 18], [8, 9, 10, 21, 17, 18, 16], [7, 8, 15, 18, 14], [12, 22, 19, 20, 18, 15, 21], [5, 14, 16, 15, 17, 20], [1, 2, 3, 20, 17, 22, 23], [3, 4, 5, 18, 17, 19], [10, 11, 12, 17, 15], [12, 13, 23, 19, 17], [0, 1, 19, 22, 13]]
theorem checkedRing994_1859 : ReverseStar.ringCheck adjRow994 orders994_1859 = true := by decide +kernel
noncomputable def orders995_1860 : Rules.Star.Rows := [[8, 9, 19, 15, 17], [5, 6, 17, 14, 19, 18], [11, 12, 20, 18, 19], [6, 7, 8, 14, 15], [4, 5, 15, 19, 16, 20, 21], [9, 10, 11, 16, 18, 15, 14], [12, 13, 23, 22, 21, 18, 16], [2, 3, 4, 18, 20, 22], [1, 2, 21, 20, 23], [0, 1, 22, 20, 13]]
theorem checkedRing995_1860 : ReverseStar.ringCheck adjRow995 orders995_1860 = true := by decide +kernel
noncomputable def orders996_1861 : Rules.Star.Rows := [[3, 4, 16, 19, 23], [10, 11, 18, 16, 17, 22, 21], [4, 5, 17, 15, 18, 19, 14], [5, 6, 7, 22, 15, 16], [11, 12, 13, 20, 19, 16, 15], [1, 23, 14, 16, 18, 20], [0, 1, 19, 18, 13], [8, 9, 10, 15, 22], [7, 8, 21, 15, 17], [1, 2, 3, 14, 19]]
theorem checkedRing996_1861 : ReverseStar.ringCheck adjRow996 orders996_1861 = true := by decide +kernel
noncomputable def orders997_1862 : Rules.Star.Rows := [[5, 6, 7, 15, 22, 17, 16], [7, 8, 9, 22, 14], [4, 5, 14, 17, 18, 19, 21], [10, 11, 18, 16, 14, 22], [11, 12, 13, 20, 19, 16, 17], [1, 23, 21, 16, 18, 20], [0, 1, 19, 18, 13], [3, 4, 16, 19, 23], [9, 10, 17, 14, 15], [1, 2, 3, 21, 19]]
theorem checkedRing997_1862 : ReverseStar.ringCheck adjRow997 orders997_1862 = true := by decide +kernel
noncomputable def orders998_1863 : Rules.Star.Rows := [[10, 11, 12, 15, 16], [12, 13, 17, 16, 14], [8, 9, 10, 14, 15, 17, 20], [13, 23, 19, 20, 16, 15], [3, 4, 21, 22, 20, 19], [1, 2, 3, 18, 20, 17, 23], [7, 8, 16, 17, 19, 18, 22], [4, 5, 6, 22, 18], [6, 7, 20, 18, 21], [0, 1, 19, 17, 13]]
theorem checkedRing998_1863 : ReverseStar.ringCheck adjRow998 orders998_1863 = true := by decide +kernel
noncomputable def orders999_1864 : Rules.Star.Rows := [[3, 4, 5, 15, 16, 18, 17], [5, 6, 7, 16, 14], [7, 8, 22, 18, 14, 15], [1, 2, 3, 14, 18, 20, 23], [12, 20, 17, 14, 16, 22, 19], [11, 12, 18, 22, 21], [12, 13, 23, 17, 18], [9, 10, 11, 19, 22], [8, 9, 21, 19, 18, 16], [0, 1, 17, 20, 13]]
theorem checkedRing999_1864 : ReverseStar.ringCheck adjRow999 orders999_1864 = true := by decide +kernel
noncomputable def orders1000_1865 : Rules.Star.Rows := [[10, 11, 22, 20, 21, 16, 15], [8, 9, 10, 14, 16, 17], [3, 4, 18, 17, 15, 14, 21], [6, 7, 8, 15, 16, 18], [4, 5, 6, 17, 16], [1, 2, 20, 22, 23], [2, 21, 14, 22, 19], [2, 3, 16, 14, 20], [11, 12, 13, 23, 19, 20, 14], [0, 1, 19, 22, 13]]
theorem checkedRing1000_1865 : ReverseStar.ringCheck adjRow1000 orders1000_1865 = true := by decide +kernel
noncomputable def orders1001_1866 : Rules.Star.Rows := [[3, 4, 5, 17, 16, 15], [2, 3, 14, 16, 22, 20], [8, 9, 22, 15, 14, 17, 18], [5, 6, 18, 16, 14], [6, 7, 8, 16, 17], [11, 12, 13, 23, 21, 20, 22], [2, 15, 22, 19, 21], [1, 2, 20, 19, 23], [9, 10, 11, 19, 20, 15, 16], [0, 1, 21, 19, 13]]
theorem checkedRing1001_1866 : ReverseStar.ringCheck adjRow1001 orders1001_1866 = true := by decide +kernel
noncomputable def orders1002_1867 : Rules.Star.Rows := [[11, 12, 13, 23, 20, 15, 21], [2, 19, 21, 14, 20], [8, 9, 10, 21, 22, 18, 17], [6, 7, 8, 16, 18], [5, 6, 17, 16, 22], [2, 3, 4, 22, 21, 15], [1, 2, 15, 14, 23], [10, 11, 14, 15, 19, 22, 16], [4, 5, 18, 16, 21, 19], [0, 1, 20, 14, 13]]
theorem checkedRing1002_1867 : ReverseStar.ringCheck adjRow1002 orders1002_1867 = true := by decide +kernel
noncomputable def orders1003_1868 : Rules.Star.Rows := [[6, 7, 8, 17, 15, 22, 18], [10, 11, 22, 14, 17], [11, 12, 13, 23, 21, 18, 22], [8, 9, 10, 15, 14], [6, 14, 22, 16, 21, 19, 20], [2, 3, 4, 20, 18, 21], [4, 5, 6, 18, 19], [1, 2, 19, 18, 16, 23], [11, 16, 18, 14, 15], [0, 1, 21, 16, 13]]
theorem checkedRing1003_1868 : ReverseStar.ringCheck adjRow1003 orders1003_1868 = true := by decide +kernel
noncomputable def orders1004_1869 : Rules.Star.Rows := [[10, 11, 22, 16, 15], [8, 9, 10, 14, 16], [6, 7, 8, 15, 14, 22, 17], [5, 6, 16, 22, 20, 18, 19], [1, 23, 19, 17, 20, 21], [3, 4, 5, 17, 18, 23], [11, 12, 13, 21, 18, 17, 22], [0, 1, 18, 20, 13], [11, 20, 17, 16, 14], [1, 2, 3, 19, 18]]
theorem checkedRing1004_1869 : ReverseStar.ringCheck adjRow1004 orders1004_1869 = true := by decide +kernel
noncomputable def orders1005_1870 : Rules.Star.Rows := [[10, 11, 20, 19, 17], [11, 12, 13, 23, 22, 16, 20], [4, 5, 18, 19, 20, 15, 22], [8, 9, 10, 14, 19], [5, 6, 7, 19, 16], [7, 8, 17, 14, 20, 16, 18], [11, 15, 16, 19, 14], [1, 2, 3, 22, 23], [3, 4, 16, 15, 23, 21], [0, 1, 21, 22, 15, 13]]
theorem checkedRing1005_1870 : ReverseStar.ringCheck adjRow1005 orders1005_1870 = true := by decide +kernel
noncomputable def orders1006_1871 : Rules.Star.Rows := [[5, 6, 16, 18, 20, 19, 22], [8, 9, 10, 17, 16], [6, 7, 8, 15, 17, 18, 14], [10, 11, 18, 16, 15], [11, 20, 14, 16, 17], [3, 22, 14, 20, 23, 21], [11, 12, 13, 23, 19, 14, 18], [1, 2, 3, 19, 23], [3, 4, 5, 14, 19], [0, 1, 21, 19, 20, 13]]
theorem checkedRing1006_1871 : ReverseStar.ringCheck adjRow1006 orders1006_1871 = true := by decide +kernel
noncomputable def orders1007_1872 : Rules.Star.Rows := [[4, 5, 6, 15, 20, 21, 22], [6, 7, 8, 20, 14], [9, 10, 18, 17, 19, 22, 21], [12, 13, 23, 19, 16, 18], [10, 11, 12, 17, 16], [1, 2, 22, 16, 17, 23], [8, 9, 21, 14, 15], [9, 16, 22, 14, 20], [2, 3, 4, 14, 21, 16, 19], [0, 1, 19, 17, 13]]
theorem checkedRing1007_1872 : ReverseStar.ringCheck adjRow1007 orders1007_1872 = true := by decide +kernel
noncomputable def orders1008_1873 : Rules.Star.Rows := [[9, 10, 19, 22, 21, 16, 15], [7, 8, 9, 14, 16, 17], [2, 3, 18, 17, 15, 14, 21], [5, 6, 7, 15, 16, 18], [3, 4, 5, 17, 16], [10, 11, 12, 22, 14], [1, 2, 21, 22, 23], [2, 16, 14, 22, 20], [12, 13, 23, 20, 21, 14, 19], [0, 1, 20, 22, 13]]
theorem checkedRing1008_1873 : ReverseStar.ringCheck adjRow1008 orders1008_1873 = true := by decide +kernel
noncomputable def orders1009_1874 : Rules.Star.Rows := [[4, 5, 21, 15, 19], [2, 19, 14, 21, 22, 18, 16], [2, 15, 18, 17, 20], [11, 12, 13, 23, 20, 16, 18], [9, 10, 11, 17, 16, 15, 22], [2, 3, 4, 14, 15], [1, 2, 16, 17, 23], [5, 6, 7, 22, 15, 14], [7, 8, 9, 18, 15, 21], [0, 1, 20, 17, 13]]
theorem checkedRing1009_1874 : ReverseStar.ringCheck adjRow1009 orders1009_1874 = true := by decide +kernel
noncomputable def orders1010_1875 : Rules.Star.Rows := [[9, 10, 11, 16, 18, 15, 22], [2, 23, 19, 21, 22, 14, 18], [11, 12, 13, 17, 20, 18, 14], [0, 1, 20, 16, 13], [2, 15, 14, 16, 20], [4, 5, 6, 21, 15, 23], [1, 2, 18, 16, 17], [6, 7, 8, 22, 15, 19], [8, 9, 14, 15, 21], [2, 3, 4, 19, 15]]
theorem checkedRing1010_1875 : ReverseStar.ringCheck adjRow1010 orders1010_1875 = true := by decide +kernel
noncomputable def orders1011_1876 : Rules.Star.Rows := [[1, 16, 22, 15, 20, 19, 23], [8, 9, 10, 20, 14, 22], [1, 2, 21, 17, 18, 22, 14], [4, 5, 18, 16, 21], [5, 6, 22, 16, 17], [12, 13, 23, 14, 20], [10, 11, 12, 19, 14, 15], [2, 3, 4, 17, 16], [6, 7, 8, 15, 14, 16, 18], [0, 1, 14, 19, 13]]
theorem checkedRing1011_1876 : ReverseStar.ringCheck adjRow1011 orders1011_1876 = true := by decide +kernel
noncomputable def orders1012_1877 : Rules.Star.Rows := [[7, 8, 21, 22, 15], [5, 6, 7, 14, 22], [9, 10, 11, 20, 17, 22, 21], [4, 22, 16, 20, 18, 19], [1, 2, 19, 17, 20, 23], [2, 3, 4, 17, 18], [11, 12, 13, 23, 18, 17, 16], [8, 9, 16, 22, 14], [4, 5, 15, 14, 21, 16, 17], [0, 1, 18, 20, 13]]
theorem checkedRing1012_1877 : ReverseStar.ringCheck adjRow1012 orders1012_1877 = true := by decide +kernel
noncomputable def orders1013_1878 : Rules.Star.Rows := [[6, 7, 8, 17, 15], [5, 6, 14, 17, 18, 19, 16], [4, 5, 15, 19, 21, 20], [8, 9, 18, 15, 14], [9, 10, 19, 15, 17], [10, 11, 12, 21, 16, 15, 18], [2, 3, 4, 16, 21, 23], [12, 13, 22, 23, 20, 16, 19], [0, 1, 23, 21, 13], [1, 2, 20, 21, 22]]
theorem checkedRing1013_1878 : ReverseStar.ringCheck adjRow1013 orders1013_1878 = true := by decide +kernel
noncomputable def orders1014_1879 : Rules.Star.Rows := [[1, 16, 22, 15, 23], [8, 9, 20, 19, 23, 14, 22], [1, 2, 21, 17, 18, 22, 14], [4, 5, 18, 16, 21], [5, 6, 22, 16, 17], [11, 12, 13, 23, 15, 20], [9, 10, 11, 19, 15], [2, 3, 4, 17, 16], [6, 7, 8, 15, 14, 16, 18], [0, 1, 14, 15, 19, 13]]
theorem checkedRing1014_1879 : ReverseStar.ringCheck adjRow1014 orders1014_1879 = true := by decide +kernel
noncomputable def orders1015_1880 : Rules.Star.Rows := [[11, 12, 19, 21, 15, 16], [6, 7, 17, 16, 14, 21, 22], [9, 10, 11, 14, 15, 17], [7, 8, 9, 16, 15], [0, 1, 23, 19, 13], [12, 13, 18, 23, 20, 21, 14], [2, 3, 21, 19, 23], [3, 4, 22, 15, 14, 19, 20], [4, 5, 6, 15, 21], [1, 2, 20, 19, 18]]
theorem checkedRing1015_1880 : ReverseStar.ringCheck adjRow1015 orders1015_1880 = true := by decide +kernel
noncomputable def orders1016_1881 : Rules.Star.Rows := [[8, 9, 20, 16, 19], [1, 2, 17, 21, 22, 23], [6, 19, 14, 20, 21, 17, 18], [2, 3, 4, 18, 16, 21, 15], [4, 5, 6, 16, 17], [6, 7, 8, 14, 16], [9, 10, 21, 16, 14], [10, 11, 22, 15, 17, 16, 20], [11, 12, 13, 23, 15, 21], [0, 1, 15, 22, 13]]
theorem checkedRing1016_1881 : ReverseStar.ringCheck adjRow1016 orders1016_1881 = true := by decide +kernel
noncomputable def orders1017_1882 : Rules.Star.Rows := [[5, 6, 15, 22, 16, 21, 19], [6, 7, 8, 22, 14], [9, 10, 21, 14, 22], [11, 12, 13, 23, 20, 21], [2, 3, 4, 19, 20], [4, 5, 14, 21, 20, 18], [1, 2, 18, 19, 21, 17, 23], [10, 11, 17, 20, 19, 14, 16], [8, 9, 16, 14, 15], [0, 1, 20, 17, 13]]
theorem checkedRing1017_1882 : ReverseStar.ringCheck adjRow1017 orders1017_1882 = true := by decide +kernel
noncomputable def orders1018_1883 : Rules.Star.Rows := [[2, 3, 16, 20, 21], [8, 9, 10, 19, 16, 17, 22], [3, 18, 17, 15, 19, 20, 14], [5, 6, 22, 15, 16, 18], [3, 4, 5, 17, 16], [10, 11, 12, 20, 16, 15], [12, 13, 23, 21, 14, 16, 19], [1, 2, 14, 20, 23], [6, 7, 8, 15, 17], [0, 1, 21, 20, 13]]
theorem checkedRing1018_1883 : ReverseStar.ringCheck adjRow1018 orders1018_1883 = true := by decide +kernel
noncomputable def orders1019_1884 : Rules.Star.Rows := [[8, 9, 10, 20, 19], [4, 5, 6, 17, 18], [7, 8, 19, 18, 17], [6, 7, 16, 18, 15], [3, 4, 15, 17, 16, 19, 21], [8, 14, 20, 22, 21, 18, 16], [10, 11, 12, 22, 19, 14], [1, 2, 3, 18, 19, 22, 23], [12, 13, 23, 21, 19, 20], [0, 1, 21, 22, 13]]
theorem checkedRing1019_1884 : ReverseStar.ringCheck adjRow1019 orders1019_1884 = true := by decide +kernel
noncomputable def orders1020_1885 : Rules.Star.Rows := [[9, 10, 11, 19, 15, 17, 18], [2, 3, 17, 14, 19, 21], [3, 4, 5, 22, 18, 17], [3, 16, 18, 14, 15], [8, 9, 14, 17, 16, 22, 20], [11, 12, 13, 23, 21, 15, 14], [6, 7, 8, 18, 22], [1, 2, 15, 19, 23], [5, 6, 20, 18, 16], [0, 1, 21, 19, 13]]
theorem checkedRing1020_1885 : ReverseStar.ringCheck adjRow1020 orders1020_1885 = true := by decide +kernel
noncomputable def orders1021_1886 : Rules.Star.Rows := [[5, 19, 22, 21, 18, 17, 20], [8, 17, 16, 10, 9], [10, 15, 17, 18, 11], [7, 20, 14, 18, 16, 15, 8], [11, 16, 17, 14, 21, 12], [3, 22, 14, 5, 4], [5, 14, 17, 7, 6], [12, 18, 14, 22, 23, 13], [1, 23, 21, 14, 19, 3, 2], [0, 13, 21, 22, 1]]
theorem checkedRing1021_1886 : ReverseStar.ringCheck adjRow1021 orders1021_1886 = true := by decide +kernel
noncomputable def orders1022_1887 : Rules.Star.Rows := [[4, 5, 18, 19, 16, 21, 20], [10, 11, 16, 19, 17], [11, 12, 21, 14, 19, 15], [8, 9, 10, 15, 19], [5, 6, 7, 19, 14], [7, 8, 17, 15, 16, 14, 18], [2, 3, 4, 14, 21, 22], [12, 13, 23, 22, 20, 14, 16], [1, 2, 20, 21, 23], [0, 1, 22, 21, 13]]
theorem checkedRing1022_1887 : ReverseStar.ringCheck adjRow1022 orders1022_1887 = true := by decide +kernel
noncomputable def orders1023_1888 : Rules.Star.Rows := [[4, 5, 6, 20, 21, 22, 16], [10, 18, 17, 19, 23, 16, 22], [2, 3, 4, 14, 22, 15, 23], [12, 13, 19, 15, 18], [10, 11, 12, 17, 15], [0, 1, 23, 15, 17, 13], [6, 7, 8, 21, 14], [8, 9, 22, 14, 20], [9, 10, 15, 16, 14, 21], [1, 2, 16, 15, 19]]
theorem checkedRing1023_1888 : ReverseStar.ringCheck adjRow1023 orders1023_1888 = true := by decide +kernel
end DFlat.Cartwheel.Cover
