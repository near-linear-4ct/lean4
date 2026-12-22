import ReverseStar
import AdjProbeRows31
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders1992_2966 : Rules.Star.Rows := [[2, 3, 4, 14, 16, 18], [4, 5, 6, 16, 13], [6, 7, 8, 22, 21, 19, 20, 16], [6, 15, 20, 17, 18, 13, 14], [0, 1, 18, 16, 20, 12], [1, 2, 13, 16, 17], [11, 12, 20, 15, 21], [12, 17, 16, 15, 19], [10, 11, 19, 15, 22], [8, 9, 10, 21, 15]]
theorem checkedRing1992_2966 : ReverseStar.ringCheck adjRow1992 orders1992_2966 = true := by decide +kernel
noncomputable def orders1993_2967 : Rules.Star.Rows := [[7, 8, 14, 15, 19], [8, 9, 18, 15, 13], [4, 5, 19, 13, 14, 18, 17, 16], [3, 4, 15, 17, 22, 20, 21], [10, 11, 22, 16, 15, 18], [9, 10, 17, 15, 14], [5, 6, 7, 13, 15], [0, 1, 21, 16, 22, 12], [1, 2, 3, 16, 20], [11, 12, 20, 16, 17]]
theorem checkedRing1993_2967 : ReverseStar.ringCheck adjRow1993 orders1993_2967 = true := by decide +kernel
noncomputable def orders1994_2968 : Rules.Star.Rows := [[5, 6, 7, 14, 15], [7, 17, 16, 19, 18, 21, 15, 13], [3, 4, 5, 13, 14, 21, 20], [9, 10, 19, 14, 17], [7, 8, 9, 16, 14], [11, 12, 21, 14, 19], [10, 11, 18, 14, 16], [1, 2, 3, 15, 21, 22], [12, 22, 20, 15, 14, 18], [0, 1, 20, 21, 12]]
theorem checkedRing1994_2968 : ReverseStar.ringCheck adjRow1994 orders1994_2968 = true := by decide +kernel
noncomputable def orders1995_2969 : Rules.Star.Rows := [[7, 8, 19, 16, 14], [6, 7, 13, 16, 15], [4, 5, 6, 14, 16], [4, 15, 14, 13, 19, 17, 18, 21], [9, 10, 11, 18, 16, 19], [11, 12, 22, 20, 21, 16, 17], [8, 9, 17, 16, 13], [1, 2, 3, 21, 18, 22], [3, 4, 16, 18, 20], [0, 1, 20, 18, 12]]
theorem checkedRing1995_2969 : ReverseStar.ringCheck adjRow1995 orders1995_2969 = true := by decide +kernel
noncomputable def orders2000_2970 : Rules.Star.Rows := [[9, 10, 11, 17, 16, 22, 15], [7, 8, 9, 14, 22], [5, 6, 22, 14, 17, 18], [2, 20, 18, 16, 14, 11, 21, 19], [4, 5, 16, 17, 20], [1, 2, 17, 21, 23], [2, 3, 4, 18, 17], [11, 12, 13, 23, 19, 17], [6, 7, 15, 14, 16], [0, 1, 19, 21, 13]]
theorem checkedRing2000_2970 : ReverseStar.ringCheck adjRow2000 orders2000_2970 = true := by decide +kernel
noncomputable def orders2011_2971 : Rules.Star.Rows := [[6, 7, 15, 21, 18], [1, 2, 19, 17, 23], [7, 22, 16, 21, 13], [15, 22, 20, 19, 21], [10, 11, 12, 23, 14, 19], [4, 5, 6, 13, 21], [2, 21, 16, 20, 10, 17, 14], [8, 9, 10, 19, 16, 22], [2, 3, 4, 18, 13, 15, 16, 19], [7, 8, 20, 16, 15], [0, 1, 14, 17, 12]]
theorem checkedRing2011_2971 : ReverseStar.ringCheck adjRow2011 orders2011_2971 = true := by decide +kernel
noncomputable def orders2019_2972 : Rules.Star.Rows := [[14, 18, 20, 19, 22], [8, 18, 13, 22, 9], [3, 16, 21, 19, 4], [2, 17, 21, 15, 3], [1, 23, 21, 16, 2], [6, 20, 13, 14, 8, 7], [4, 15, 21, 10, 22, 13, 20], [4, 19, 13, 18, 6, 5], [10, 19, 15, 16, 17, 23, 12, 11], [9, 14, 13, 19, 10], [0, 12, 21, 17, 1]]
theorem checkedRing2019_2972 : ReverseStar.ringCheck adjRow2019 orders2019_2972 = true := by decide +kernel
noncomputable def orders2026_2973 : Rules.Star.Rows := [[0, 1, 21, 15, 23, 13], [3, 4, 16, 20, 23, 14, 21], [4, 18, 19, 11, 20, 15], [9, 10, 19, 18, 22], [4, 5, 6, 24, 22, 17, 19, 16], [10, 11, 16, 18, 17], [11, 12, 23, 15, 16], [1, 2, 3, 15, 14], [8, 9, 17, 18, 24], [12, 13, 14, 15, 20], [6, 7, 8, 22, 18]]
theorem checkedRing2026_2973 : ReverseStar.ringCheck adjRow2026 orders2026_2973 = true := by decide +kernel
noncomputable def orders2030_2974 : Rules.Star.Rows := [[7, 8, 15, 19, 14], [5, 6, 7, 13, 19, 17], [8, 9, 10, 20, 16, 18, 19, 13], [1, 18, 15, 20, 21], [3, 4, 5, 14, 19, 18], [1, 2, 3, 17, 19, 15, 16], [13, 15, 18, 17, 14], [10, 11, 12, 21, 16, 15], [0, 1, 16, 20, 12]]
theorem checkedRing2030_2974 : ReverseStar.ringCheck adjRow2030 orders2030_2974 = true := by decide +kernel
noncomputable def orders2034_2975 : Rules.Star.Rows := [[10, 11, 12, 21, 20, 16, 14, 17], [13, 16, 15, 19, 18, 17], [4, 5, 6, 19, 14, 16], [2, 3, 4, 15, 14, 13, 20], [9, 10, 13, 14, 18], [7, 8, 9, 17, 14, 19], [6, 7, 18, 14, 15], [1, 2, 16, 13, 21], [0, 1, 20, 13, 12]]
theorem checkedRing2034_2975 : ReverseStar.ringCheck adjRow2034 orders2034_2975 = true := by decide +kernel
noncomputable def orders2040_2976 : Rules.Star.Rows := [[2, 3, 16, 21, 19], [3, 4, 5, 18, 16], [3, 15, 18, 17, 20, 21, 14], [7, 8, 9, 20, 16, 18], [5, 6, 7, 17, 16, 15], [1, 2, 14, 21, 22], [9, 10, 11, 21, 16, 17], [11, 12, 13, 22, 19, 14, 16, 20], [0, 1, 19, 21, 13]]
theorem checkedRing2040_2976 : ReverseStar.ringCheck adjRow2040 orders2040_2976 = true := by decide +kernel
noncomputable def orders2041_2977 : Rules.Star.Rows := [[9, 10, 11, 15, 20, 19], [11, 12, 13, 22, 17, 16, 20, 14], [2, 3, 21, 20, 15, 17], [1, 2, 16, 15, 22], [5, 6, 7, 19, 20], [7, 8, 9, 14, 20, 18], [5, 18, 19, 14, 15, 16, 21], [3, 4, 5, 20, 16], [0, 1, 17, 15, 13]]
theorem checkedRing2041_2977 : ReverseStar.ringCheck adjRow2041 orders2041_2977 = true := by decide +kernel
noncomputable def orders2042_2978 : Rules.Star.Rows := [[2, 3, 17, 16, 20, 15], [1, 2, 14, 20, 22], [7, 18, 21, 20, 14, 17, 19], [3, 4, 5, 19, 16, 14], [7, 8, 9, 21, 16], [5, 6, 7, 16, 17], [11, 12, 13, 22, 15, 14, 16, 21], [9, 10, 11, 20, 16, 18], [0, 1, 15, 20, 13]]
theorem checkedRing2042_2978 : ReverseStar.ringCheck adjRow2042 orders2042_2978 = true := by decide +kernel
noncomputable def orders1984_2979 : Rules.Star.Rows := [[5, 6, 16, 19, 14], [3, 4, 5, 13, 19], [10, 17, 20, 16, 21], [6, 7, 22, 21, 15, 20, 19, 13], [10, 11, 12, 18, 20, 15], [0, 1, 20, 17, 12], [2, 3, 14, 13, 16, 20], [1, 2, 19, 16, 15, 17, 18], [9, 10, 15, 16, 22], [7, 8, 9, 21, 16]]
theorem checkedRing1984_2979 : ReverseStar.ringCheck adjRow1984 orders1984_2979 = true := by decide +kernel
noncomputable def orders1985_2980 : Rules.Star.Rows := [[1, 2, 21, 20, 16, 15, 14], [0, 1, 13, 15, 12], [10, 11, 12, 14, 13, 16], [9, 10, 15, 13, 20], [7, 8, 20, 18, 22], [4, 5, 22, 17, 20, 19], [3, 4, 18, 20, 21], [8, 9, 16, 13, 21, 19, 18, 17], [2, 3, 19, 20, 13], [5, 6, 7, 17, 18]]
theorem checkedRing1985_2980 : ReverseStar.ringCheck adjRow1985 orders1985_2980 = true := by decide +kernel
noncomputable def orders1986_2981 : Rules.Star.Rows := [[0, 1, 19, 14, 12], [11, 12, 13, 19, 15], [9, 10, 11, 14, 19, 20], [7, 8, 20, 17, 22], [4, 5, 22, 16, 20, 18], [3, 4, 17, 20, 21], [1, 2, 21, 20, 15, 14, 13], [8, 9, 15, 19, 21, 18, 17, 16], [2, 3, 18, 20, 19], [5, 6, 7, 16, 17]]
theorem checkedRing1986_2981 : ReverseStar.ringCheck adjRow1986 orders1986_2981 = true := by decide +kernel
noncomputable def orders1987_2982 : Rules.Star.Rows := [[3, 4, 14, 20, 15], [4, 5, 18, 20, 13], [2, 3, 13, 20, 16, 22], [10, 11, 12, 19, 22, 15, 20], [6, 7, 8, 21, 18], [5, 6, 17, 21, 20, 14], [0, 1, 22, 16, 12], [9, 10, 16, 15, 13, 14, 18, 21], [8, 9, 20, 18, 17], [1, 2, 15, 16, 19]]
theorem checkedRing1987_2982 : ReverseStar.ringCheck adjRow1987 orders1987_2982 = true := by decide +kernel
noncomputable def orders1988_2983 : Rules.Star.Rows := [[4, 5, 6, 16, 14, 17, 18, 15], [8, 9, 21, 19, 17, 13, 16], [3, 4, 13, 18, 20], [6, 7, 8, 14, 13], [12, 18, 13, 14, 19], [12, 22, 20, 15, 13, 17], [11, 12, 17, 14, 21], [1, 2, 3, 15, 18, 22], [9, 10, 11, 19, 14], [0, 1, 20, 18, 12]]
theorem checkedRing1988_2983 : ReverseStar.ringCheck adjRow1988 orders1988_2983 = true := by decide +kernel
noncomputable def orders1989_2984 : Rules.Star.Rows := [[3, 4, 16, 17, 19, 14, 15, 18], [12, 15, 13, 19, 21], [0, 1, 18, 13, 14, 12], [4, 5, 6, 17, 13], [6, 7, 22, 19, 13, 16], [1, 2, 3, 13, 15], [9, 20, 21, 14, 13, 17, 22], [9, 10, 11, 21, 19], [11, 12, 14, 19, 20], [7, 8, 9, 19, 17]]
theorem checkedRing1989_2984 : ReverseStar.ringCheck adjRow1989 orders1989_2984 = true := by decide +kernel
noncomputable def orders1990_2985 : Rules.Star.Rows := [[10, 11, 12, 22, 16, 18], [2, 3, 4, 15, 16], [4, 5, 17, 16, 14], [1, 2, 14, 15, 17, 18, 13, 22], [5, 21, 20, 19, 18, 16, 15], [10, 13, 16, 17, 19], [8, 9, 10, 18, 17, 20], [7, 8, 19, 17, 21], [5, 6, 7, 20, 17], [0, 1, 16, 13, 12]]
theorem checkedRing1990_2985 : ReverseStar.ringCheck adjRow1990 orders1990_2985 = true := by decide +kernel
noncomputable def orders1991_2986 : Rules.Star.Rows := [[3, 4, 5, 20, 21, 14, 16], [8, 9, 17, 18, 19, 16, 13, 21], [10, 11, 12, 22, 18, 17], [2, 3, 13, 14, 19], [9, 10, 15, 18, 14], [1, 19, 14, 17, 15, 22], [1, 2, 16, 14, 18], [5, 6, 7, 21, 13], [7, 8, 14, 13, 20], [0, 1, 18, 15, 12]]
theorem checkedRing1991_2986 : ReverseStar.ringCheck adjRow1991 orders1991_2986 = true := by decide +kernel
noncomputable def orders1996_2987 : Rules.Star.Rows := [[7, 8, 19, 16, 14], [6, 7, 13, 16, 15], [4, 5, 6, 14, 16], [4, 15, 14, 13, 19, 17, 18, 21], [10, 11, 18, 16, 19], [11, 12, 22, 20, 21, 16, 17], [8, 9, 10, 17, 16, 13], [1, 2, 3, 21, 18, 22], [3, 4, 16, 18, 20], [0, 1, 20, 18, 12]]
theorem checkedRing1996_2987 : ReverseStar.ringCheck adjRow1996 orders1996_2987 = true := by decide +kernel
noncomputable def orders1997_2988 : Rules.Star.Rows := [[1, 2, 3, 15, 16], [3, 19, 21, 16, 14], [1, 14, 15, 21, 10, 22, 20, 23], [7, 8, 9, 21, 18], [5, 6, 7, 17, 21, 19], [3, 4, 5, 18, 21, 15], [12, 13, 23, 16, 22], [9, 10, 16, 15, 19, 18, 17], [10, 11, 12, 20, 16], [0, 1, 16, 20, 13]]
theorem checkedRing1997_2988 : ReverseStar.ringCheck adjRow1997 orders1997_2988 = true := by decide +kernel
noncomputable def orders1998_2989 : Rules.Star.Rows := [[1, 2, 3, 20, 18, 19, 21], [9, 10, 11, 19, 16, 17], [6, 7, 17, 15, 19], [7, 8, 9, 15, 16], [5, 6, 19, 14, 20], [6, 16, 15, 11, 22, 21, 14, 18], [3, 4, 5, 18, 14], [1, 14, 19, 22, 23], [11, 12, 13, 23, 21, 19], [0, 1, 21, 22, 13]]
theorem checkedRing1998_2989 : ReverseStar.ringCheck adjRow1998 orders1998_2989 = true := by decide +kernel
noncomputable def orders1999_2990 : Rules.Star.Rows := [[4, 5, 6, 19, 18, 16], [8, 9, 10, 17, 22], [2, 3, 4, 14, 18, 22], [10, 11, 20, 22, 15], [8, 22, 16, 14, 19], [6, 7, 8, 18, 14], [11, 12, 13, 23, 21, 22, 17], [1, 2, 22, 20, 23], [2, 16, 18, 8, 15, 17, 20, 21], [0, 1, 21, 20, 13]]
theorem checkedRing1999_2990 : ReverseStar.ringCheck adjRow1999 orders1999_2990 = true := by decide +kernel
noncomputable def orders2001_2991 : Rules.Star.Rows := [[9, 10, 11, 18, 15, 16], [5, 6, 20, 16, 14, 18, 17], [8, 9, 14, 15, 20], [5, 15, 18, 13, 23, 22, 21, 19], [11, 12, 13, 17, 15, 14], [3, 4, 5, 17, 21], [6, 7, 8, 16, 15], [2, 3, 19, 17, 22], [1, 2, 21, 17, 23], [0, 1, 22, 17, 13]]
theorem checkedRing2001_2991 : ReverseStar.ringCheck adjRow2001 orders2001_2991 = true := by decide +kernel
noncomputable def orders2002_2992 : Rules.Star.Rows := [[1, 2, 3, 22, 18], [4, 5, 6, 20, 16], [4, 15, 20, 19, 9, 17, 18, 22], [9, 10, 11, 21, 18, 16], [1, 14, 22, 16, 17, 21, 23], [7, 8, 9, 16, 20], [6, 7, 19, 16, 15], [11, 12, 13, 23, 18, 17], [3, 4, 16, 18, 14], [0, 1, 18, 21, 13]]
theorem checkedRing2002_2992 : ReverseStar.ringCheck adjRow2002 orders2002_2992 = true := by decide +kernel
noncomputable def orders2003_2993 : Rules.Star.Rows := [[8, 9, 10, 17, 15], [7, 8, 14, 17, 16], [5, 6, 7, 15, 17], [5, 16, 15, 14, 10, 21, 19, 18], [3, 4, 5, 17, 19, 23], [1, 23, 18, 17, 21, 20, 22], [11, 12, 13, 22, 19, 21], [10, 11, 20, 19, 17], [0, 1, 19, 20, 13], [1, 2, 3, 18, 19]]
theorem checkedRing2003_2993 : ReverseStar.ringCheck adjRow2003 orders2003_2993 = true := by decide +kernel
noncomputable def orders2004_2994 : Rules.Star.Rows := [[10, 11, 17, 15, 16, 18, 19, 14], [4, 5, 6, 19, 18, 21], [10, 12, 19, 20, 22], [1, 2, 3, 16, 12, 17], [3, 21, 18, 12, 15], [0, 1, 15, 12, 11], [12, 16, 21, 13, 19], [6, 7, 20, 14, 12, 18, 13], [7, 8, 22, 14, 19], [3, 4, 13, 18, 16], [8, 9, 10, 14, 20]]
theorem checkedRing2004_2994 : ReverseStar.ringCheck adjRow2004 orders2004_2994 = true := by decide +kernel
noncomputable def orders2005_2995 : Rules.Star.Rows := [[10, 11, 12, 23, 16, 21], [5, 6, 15, 19, 18, 22], [6, 7, 8, 19, 14], [1, 2, 21, 13, 23], [2, 3, 4, 20, 21], [14, 19, 21, 20, 22], [8, 9, 10, 21, 18, 14, 15], [4, 22, 18, 21, 17], [2, 17, 20, 18, 19, 10, 13, 16], [4, 5, 14, 18, 20], [0, 1, 16, 13, 12]]
theorem checkedRing2005_2995 : ReverseStar.ringCheck adjRow2005 orders2005_2995 = true := by decide +kernel
noncomputable def orders2006_2996 : Rules.Star.Rows := [[3, 4, 5, 14, 16, 17, 20], [5, 6, 7, 16, 13], [18, 21, 23, 22, 20], [7, 8, 17, 13, 14], [8, 9, 20, 13, 16], [11, 21, 15, 20, 19], [9, 10, 11, 18, 20], [3, 13, 17, 9, 19, 18, 15, 22], [11, 12, 23, 15, 18], [1, 2, 3, 20, 15, 23], [0, 1, 22, 15, 21, 12]]
theorem checkedRing2006_2996 : ReverseStar.ringCheck adjRow2006 orders2006_2996 = true := by decide +kernel
noncomputable def orders2007_2997 : Rules.Star.Rows := [[5, 6, 22, 19, 15], [3, 4, 5, 15, 17], [5, 13, 19, 17, 14], [1, 2, 3, 17, 20, 23], [3, 14, 15, 19, 10, 18, 20, 16], [10, 11, 21, 20, 17], [8, 9, 10, 17, 15, 13, 22], [16, 17, 18, 21, 23], [11, 12, 23, 20, 18], [6, 7, 8, 19, 13], [0, 1, 16, 20, 21, 12]]
theorem checkedRing2007_2997 : ReverseStar.ringCheck adjRow2007 orders2007_2997 = true := by decide +kernel
noncomputable def orders2008_2998 : Rules.Star.Rows := [[11, 12, 15, 18, 14], [10, 11, 13, 18, 16], [0, 1, 20, 18, 13, 12], [8, 9, 10, 14, 18, 20], [6, 7, 8, 20, 21, 22, 23], [13, 15, 20, 16, 14], [1, 2, 3, 21, 20], [1, 19, 21, 17, 8, 16, 18, 15], [3, 22, 17, 20, 19], [3, 4, 23, 17, 21], [4, 5, 6, 17, 22]]
theorem checkedRing2008_2998 : ReverseStar.ringCheck adjRow2008 orders2008_2998 = true := by decide +kernel
noncomputable def orders2009_2999 : Rules.Star.Rows := [[9, 17, 20, 18, 23], [3, 15, 20, 19, 22], [3, 4, 16, 20, 14], [4, 5, 6, 20, 15], [9, 10, 11, 19, 20, 13], [6, 7, 23, 13, 20], [11, 12, 21, 22, 14, 20, 17], [6, 18, 13, 17, 19, 14, 15, 16], [0, 1, 22, 19, 12], [1, 2, 3, 14, 19, 21], [7, 8, 9, 13, 18]]
theorem checkedRing2009_2999 : ReverseStar.ringCheck adjRow2009 orders2009_2999 = true := by decide +kernel
noncomputable def orders2010_3000 : Rules.Star.Rows := [[7, 8, 9, 16, 20], [6, 20, 18, 22, 21], [11, 12, 23, 17, 19, 20, 16], [9, 10, 11, 15, 20, 13], [1, 2, 19, 15, 23], [2, 3, 22, 14, 20, 19], [2, 18, 20, 15, 17], [6, 7, 13, 16, 15, 19, 18, 14], [4, 5, 6, 14, 22], [3, 4, 21, 14, 18], [0, 1, 17, 15, 12]]
theorem checkedRing2010_3000 : ReverseStar.ringCheck adjRow2010 orders2010_3000 = true := by decide +kernel
noncomputable def orders2012_3001 : Rules.Star.Rows := [[5, 6, 23, 20, 14, 15], [3, 15, 13, 20, 9, 19, 18, 17], [3, 4, 5, 13, 14], [11, 12, 22, 17, 18, 21], [1, 2, 3, 14, 18, 16, 22], [14, 19, 21, 16, 17], [9, 10, 21, 18, 14], [8, 9, 14, 13, 23], [10, 11, 16, 18, 19], [0, 1, 17, 16, 12], [6, 7, 8, 20, 13]]
theorem checkedRing2012_3001 : ReverseStar.ringCheck adjRow2012 orders2012_3001 = true := by decide +kernel
noncomputable def orders2013_3002 : Rules.Star.Rows := [[3, 4, 14, 15, 16], [4, 5, 21, 19, 15, 13], [13, 14, 19, 22, 16], [2, 3, 13, 15, 22], [10, 11, 12, 23, 20, 22], [8, 9, 10, 22, 19], [7, 8, 18, 22, 15, 14, 21], [1, 2, 22, 17, 23], [5, 6, 7, 19, 14], [2, 16, 15, 19, 18, 10, 17, 20], [0, 1, 20, 17, 12]]
theorem checkedRing2013_3002 : ReverseStar.ringCheck adjRow2013 orders2013_3002 = true := by decide +kernel
noncomputable def orders2014_3003 : Rules.Star.Rows := [[9, 10, 23, 14, 20, 22], [13, 23, 21, 17, 20], [3, 4, 5, 16, 19], [5, 6, 18, 19, 15], [0, 1, 20, 14, 21, 12], [6, 7, 20, 19, 16], [1, 2, 3, 15, 16, 18, 20], [1, 19, 18, 7, 22, 13, 14, 17], [11, 12, 17, 14, 23], [7, 8, 9, 13, 20], [10, 11, 21, 14, 13]]
theorem checkedRing2014_3003 : ReverseStar.ringCheck adjRow2014 orders2014_3003 = true := by decide +kernel
noncomputable def orders2015_3004 : Rules.Star.Rows := [[8, 9, 20, 22, 21], [5, 6, 7, 21, 22], [9, 10, 11, 19, 20], [0, 1, 23, 18, 19, 12], [2, 3, 20, 18, 23], [16, 23, 17, 20, 19], [11, 12, 16, 18, 20, 15], [3, 22, 13, 9, 15, 19, 18, 17], [7, 8, 13, 22, 14], [3, 4, 5, 14, 21, 13, 20], [1, 2, 17, 18, 16]]
theorem checkedRing2015_3004 : ReverseStar.ringCheck adjRow2015 orders2015_3004 = true := by decide +kernel
noncomputable def orders2016_3005 : Rules.Star.Rows := [[4, 14, 16, 10, 17, 18, 19, 15], [4, 5, 6, 20, 21, 16, 13], [2, 3, 4, 13, 19], [9, 10, 13, 14, 21], [10, 11, 23, 18, 13], [13, 17, 23, 22, 19], [1, 2, 15, 13, 18, 22], [6, 7, 8, 21, 14], [8, 9, 16, 14, 20], [0, 1, 19, 18, 23, 12], [11, 12, 22, 18, 17]]
theorem checkedRing2016_3005 : ReverseStar.ringCheck adjRow2016 orders2016_3005 = true := by decide +kernel
noncomputable def orders2017_3006 : Rules.Star.Rows := [[14, 15, 22, 23, 19], [6, 16, 15, 13, 19, 12, 18, 17], [3, 22, 13, 14, 16, 4], [4, 15, 14, 6, 5], [6, 14, 18, 20, 21, 8, 7], [11, 20, 17, 14, 12], [0, 12, 14, 13, 23, 1], [10, 21, 17, 18, 11], [8, 17, 20, 10, 9], [2, 23, 13, 15, 3], [1, 19, 13, 22, 2]]
theorem checkedRing2017_3006 : ReverseStar.ringCheck adjRow2017 orders2017_3006 = true := by decide +kernel
noncomputable def orders2018_3007 : Rules.Star.Rows := [[0, 1, 15, 21, 12], [2, 19, 17, 18, 7, 22, 16, 15], [1, 2, 14, 16, 20, 21, 13], [14, 22, 23, 20, 15], [4, 5, 18, 14, 19], [5, 6, 7, 14, 17], [2, 3, 4, 17, 14], [10, 21, 15, 16, 23], [10, 11, 12, 13, 15, 20], [7, 8, 9, 23, 16, 14], [9, 10, 20, 16, 22]]
theorem checkedRing2018_3007 : ReverseStar.ringCheck adjRow2018 orders2018_3007 = true := by decide +kernel
noncomputable def orders2020_3008 : Rules.Star.Rows := [[7, 8, 9, 18, 23], [4, 5, 17, 21, 16], [2, 3, 4, 15, 21], [1, 21, 15, 5, 23, 18, 19, 20], [9, 19, 17, 23, 14], [9, 10, 11, 22, 20, 17, 18], [1, 17, 19, 22, 24], [1, 2, 16, 15, 17], [11, 12, 13, 24, 20, 19], [5, 6, 7, 14, 18, 17], [0, 1, 20, 22, 13]]
theorem checkedRing2020_3008 : ReverseStar.ringCheck adjRow2020 orders2020_3008 = true := by decide +kernel
noncomputable def orders2021_3009 : Rules.Star.Rows := [[10, 11, 12, 23, 21, 17], [2, 3, 22, 16, 20], [5, 6, 20, 15, 22], [9, 10, 14, 21, 20, 18], [8, 9, 17, 20, 19], [6, 7, 8, 18, 20], [2, 15, 16, 6, 19, 18, 17, 21], [1, 2, 20, 17, 14, 23, 24], [3, 4, 5, 16, 15], [12, 13, 24, 21, 14], [0, 1, 21, 23, 13]]
theorem checkedRing2021_3009 : ReverseStar.ringCheck adjRow2021 orders2021_3009 = true := by decide +kernel
noncomputable def orders2022_3010 : Rules.Star.Rows := [[6, 7, 19, 16, 21], [12, 13, 23, 24, 22, 16, 19], [4, 21, 14, 19, 15, 22], [9, 10, 20, 19, 18], [7, 8, 9, 17, 19], [7, 18, 17, 20, 12, 15, 16, 14], [10, 11, 12, 19, 17], [4, 5, 6, 14, 16], [2, 3, 4, 16, 15, 24], [0, 1, 24, 15, 13], [1, 2, 22, 15, 23]]
theorem checkedRing2022_3010 : ReverseStar.ringCheck adjRow2022 orders2022_3010 = true := by decide +kernel
noncomputable def orders2023_3011 : Rules.Star.Rows := [[2, 15, 16, 22, 17, 7, 20, 19], [1, 23, 21, 18, 16, 14, 2], [10, 22, 14, 15, 18], [7, 14, 22, 9, 8], [10, 16, 15, 21, 12, 11], [2, 14, 20, 24, 4, 3], [6, 24, 19, 14, 7], [12, 18, 15, 23, 13], [9, 17, 14, 16, 10], [0, 13, 21, 15, 1], [4, 19, 20, 6, 5]]
theorem checkedRing2023_3011 : ReverseStar.ringCheck adjRow2023 orders2023_3011 = true := by decide +kernel
noncomputable def orders2024_3012 : Rules.Star.Rows := [[11, 12, 20, 15, 24], [8, 9, 24, 14, 20, 16], [7, 8, 15, 20, 17], [5, 6, 7, 16, 20], [4, 5, 20, 19, 22], [12, 13, 23, 21, 22, 18, 20], [5, 17, 16, 15, 14, 12, 19, 18], [1, 2, 22, 19, 23], [2, 3, 4, 18, 19, 21], [0, 1, 21, 19, 13], [9, 10, 11, 14, 15]]
theorem checkedRing2024_3012 : ReverseStar.ringCheck adjRow2024 orders2024_3012 = true := by decide +kernel
noncomputable def orders2025_3013 : Rules.Star.Rows := [[9, 10, 11, 19, 21, 18], [7, 8, 9, 18, 16], [6, 7, 15, 18, 17], [5, 6, 16, 18, 20], [3, 20, 17, 16, 15, 9, 14, 21], [11, 12, 22, 21, 14], [3, 4, 5, 17, 18], [3, 18, 14, 19, 22, 24, 23], [12, 13, 24, 21, 19], [1, 2, 3, 21, 24], [0, 1, 23, 21, 22, 13]]
theorem checkedRing2025_3013 : ReverseStar.ringCheck adjRow2025 orders2025_3013 = true := by decide +kernel
noncomputable def orders2027_3014 : Rules.Star.Rows := [[5, 6, 22, 15, 24], [9, 10, 21, 18, 19], [2, 3, 24, 13, 22], [10, 11, 12, 23, 17, 21], [1, 2, 22, 18, 21, 16, 23], [14, 21, 17, 22, 19], [8, 9, 14, 18, 22, 20], [6, 7, 8, 19, 22], [10, 16, 17, 18, 14], [2, 15, 13, 6, 20, 19, 18, 17], [0, 1, 17, 16, 12], [3, 4, 5, 13, 15]]
theorem checkedRing2027_3014 : ReverseStar.ringCheck adjRow2027 orders2027_3014 = true := by decide +kernel
noncomputable def orders2028_3015 : Rules.Star.Rows := [[9, 10, 21, 17, 22], [6, 7, 8, 15, 19], [8, 9, 22, 19, 14], [3, 4, 5, 22, 23, 24], [1, 18, 23, 22, 13, 21, 20], [1, 2, 24, 23, 17], [5, 6, 14, 15, 22], [0, 1, 17, 21, 12], [10, 11, 12, 20, 17, 13], [5, 19, 15, 9, 13, 17, 23, 16], [16, 22, 17, 18, 24], [2, 3, 16, 23, 18]]
theorem checkedRing2028_3015 : ReverseStar.ringCheck adjRow2028 orders2028_3015 = true := by decide +kernel
noncomputable def orders2029_3016 : Rules.Star.Rows := [[1, 2, 3, 16, 15, 18, 20], [4, 5, 6, 19, 15, 16], [13, 16, 14, 19, 18], [3, 4, 14, 15, 13], [10, 11, 12, 21, 20, 18], [8, 9, 10, 17, 20, 13, 15, 19], [6, 7, 8, 18, 15, 14], [1, 13, 18, 17, 21], [0, 1, 20, 17, 12]]
theorem checkedRing2029_3016 : ReverseStar.ringCheck adjRow2029 orders2029_3016 = true := by decide +kernel
noncomputable def orders2031_3017 : Rules.Star.Rows := [[5, 6, 17, 18, 20], [10, 11, 12, 21, 16, 19, 18, 15], [8, 9, 10, 14, 18, 17], [1, 2, 19, 14, 21], [6, 7, 8, 15, 18, 13], [13, 17, 15, 14, 19, 20], [2, 3, 4, 20, 18, 14, 16], [4, 5, 13, 18, 19], [0, 1, 16, 14, 12]]
theorem checkedRing2031_3017 : ReverseStar.ringCheck adjRow2031 orders2031_3017 = true := by decide +kernel
noncomputable def orders2032_3018 : Rules.Star.Rows := [[10, 11, 12, 21, 15, 17, 14], [9, 10, 13, 17, 16], [13, 21, 19, 20, 17], [7, 8, 9, 14, 17], [5, 6, 7, 16, 14, 13, 15, 20], [2, 3, 4, 20, 19], [1, 2, 18, 20, 15, 21], [4, 5, 17, 15, 19, 18], [0, 1, 19, 15, 13, 12]]
theorem checkedRing2032_3018 : ReverseStar.ringCheck adjRow2032 orders2032_3018 = true := by decide +kernel
noncomputable def orders2033_3019 : Rules.Star.Rows := [[4, 5, 6, 19, 14, 17], [13, 19, 15, 20, 16, 17], [7, 8, 20, 14, 19], [10, 11, 12, 21, 18, 17, 14, 20], [2, 3, 4, 13, 14, 16, 18], [1, 2, 17, 16, 21], [6, 7, 15, 14, 13], [8, 9, 10, 16, 14, 15], [0, 1, 18, 16, 12]]
theorem checkedRing2033_3019 : ReverseStar.ringCheck adjRow2033 orders2033_3019 = true := by decide +kernel
noncomputable def orders2035_3020 : Rules.Star.Rows := [[4, 5, 20, 19, 18, 17, 16], [8, 9, 10, 18, 19, 15], [7, 8, 14, 19, 20], [2, 3, 4, 13, 17], [1, 2, 16, 13, 18, 21], [10, 11, 12, 21, 17, 13, 19, 14], [13, 20, 15, 14, 18], [5, 6, 7, 15, 19, 13], [0, 1, 17, 18, 12]]
theorem checkedRing2035_3020 : ReverseStar.ringCheck adjRow2035 orders2035_3020 = true := by decide +kernel
noncomputable def orders2036_3021 : Rules.Star.Rows := [[1, 2, 15, 16, 18, 21], [3, 4, 5, 20, 16, 15], [2, 3, 14, 16, 13], [13, 15, 14, 20, 18], [8, 9, 10, 18, 20, 19], [10, 11, 12, 21, 13, 16, 20, 17], [6, 7, 8, 17, 20], [5, 6, 19, 17, 18, 16, 14], [0, 1, 13, 18, 12]]
theorem checkedRing2036_3021 : ReverseStar.ringCheck adjRow2036 orders2036_3021 = true := by decide +kernel
noncomputable def orders2037_3022 : Rules.Star.Rows := [[1, 2, 3, 17, 14, 19], [11, 12, 19, 13, 17, 15, 20], [14, 17, 16, 21, 20], [7, 8, 21, 15, 17, 18], [3, 4, 5, 18, 16, 15, 14, 13], [5, 6, 7, 16, 17], [0, 1, 13, 14, 12], [10, 11, 14, 15, 21], [8, 9, 10, 20, 15, 16]]
theorem checkedRing2037_3022 : ReverseStar.ringCheck adjRow2037 orders2037_3022 = true := by decide +kernel
noncomputable def orders2038_3023 : Rules.Star.Rows := [[10, 11, 12, 15, 21], [12, 13, 22, 16, 21, 14], [1, 2, 17, 21, 15, 22], [2, 3, 4, 18, 21, 16], [4, 5, 6, 19, 20, 21, 17], [6, 7, 8, 20, 18], [8, 9, 21, 18, 19], [9, 10, 14, 15, 16, 17, 18, 20], [0, 1, 16, 15, 13]]
theorem checkedRing2038_3023 : ReverseStar.ringCheck adjRow2038 orders2038_3023 = true := by decide +kernel
noncomputable def orders2039_3024 : Rules.Star.Rows := [[8, 9, 10, 16, 17], [11, 19, 22, 20, 21, 18, 17, 16], [10, 11, 15, 17, 14], [6, 7, 8, 14, 16, 15, 18], [5, 6, 17, 15, 21], [11, 12, 13, 22, 15], [1, 2, 3, 21, 15, 22], [3, 4, 5, 18, 15, 20], [0, 1, 20, 15, 19, 13]]
theorem checkedRing2039_3024 : ReverseStar.ringCheck adjRow2039 orders2039_3024 = true := by decide +kernel
noncomputable def orders2043_3025 : Rules.Star.Rows := [[11, 12, 13, 22, 21, 19, 18, 16], [4, 5, 6, 17, 18], [10, 11, 14, 18, 20], [6, 7, 8, 20, 18, 15], [4, 15, 17, 20, 16, 14, 19], [2, 3, 4, 18, 14, 21], [8, 9, 10, 16, 18, 17], [1, 2, 19, 14, 22], [0, 1, 21, 14, 13]]
theorem checkedRing2043_3025 : ReverseStar.ringCheck adjRow2043 orders2043_3025 = true := by decide +kernel
noncomputable def orders2044_3026 : Rules.Star.Rows := [[3, 4, 5, 16, 17, 15, 18, 19], [10, 11, 21, 18, 14, 17, 20], [5, 6, 7, 17, 14], [7, 8, 20, 15, 14, 16], [13, 22, 19, 14, 15, 21], [1, 2, 3, 14, 18, 22], [8, 9, 10, 15, 17], [11, 12, 13, 18, 15], [0, 1, 19, 18, 13]]
theorem checkedRing2044_3026 : ReverseStar.ringCheck adjRow2044 orders2044_3026 = true := by decide +kernel
noncomputable def orders2045_3027 : Rules.Star.Rows := [[5, 6, 7, 18, 13], [4, 5, 12, 18, 15, 21], [1, 2, 20, 16, 17, 19], [13, 18, 16, 20, 21], [14, 20, 15, 18, 17], [9, 10, 11, 19, 14, 16, 18], [7, 8, 9, 17, 16, 15, 13, 12], [0, 1, 14, 17, 11], [2, 21, 15, 16, 14], [2, 3, 4, 13, 15, 20]]
theorem checkedRing2045_3027 : ReverseStar.ringCheck adjRow2045 orders2045_3027 = true := by decide +kernel
noncomputable def orders2046_3028 : Rules.Star.Rows := [[13, 14, 16, 17, 19], [10, 18, 14, 12, 19, 11], [7, 15, 16, 12, 13, 18, 8], [5, 16, 14, 7, 6], [3, 20, 17, 12, 14, 15, 5, 4], [12, 16, 20, 21, 19], [8, 14, 13, 10, 9], [11, 13, 12, 17, 21], [1, 21, 17, 16, 3, 2], [0, 11, 19, 17, 20, 1]]
theorem checkedRing2046_3028 : ReverseStar.ringCheck adjRow2046 orders2046_3028 = true := by decide +kernel
noncomputable def orders2047_3029 : Rules.Star.Rows := [[14, 15, 20, 19, 16], [1, 21, 15, 14, 17, 3, 2], [5, 17, 13, 15, 12, 16, 18, 6], [12, 14, 13, 21, 20], [8, 18, 14, 12, 19, 9], [3, 13, 14, 5, 4], [6, 14, 16, 8, 7], [9, 16, 12, 20, 11, 10], [11, 19, 12, 15, 21], [0, 11, 20, 15, 13, 1]]
theorem checkedRing2047_3029 : ReverseStar.ringCheck adjRow2047 orders2047_3029 = true := by decide +kernel
end DFlat.Cartwheel.Cover
