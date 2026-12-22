import ReverseStar
import AdjProbeRows62
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders3968_4979 : Rules.Star.Rows := [[2, 3, 4, 17, 14, 16, 15], [10, 11, 12, 16, 13, 17, 20], [0, 1, 2, 13, 16], [0, 15, 13, 14, 12], [4, 5, 18, 19, 20, 14, 13], [5, 6, 21, 19, 17], [17, 18, 21, 22, 20], [9, 10, 14, 17, 19, 22], [6, 7, 22, 19, 18], [7, 8, 9, 20, 19, 21]]
theorem checkedRing3968_4979 : ReverseStar.ringCheck adjRow3968 orders3968_4979 = true := by decide +kernel
noncomputable def orders3969_4980 : Rules.Star.Rows := [[3, 15, 14, 19, 18, 17, 16], [13, 15, 20, 22, 19], [1, 20, 14, 13, 3, 2], [3, 13, 17, 5, 4], [5, 16, 13, 18, 21, 7, 6], [9, 21, 17, 13, 19], [9, 18, 13, 14, 22, 11, 10], [0, 12, 22, 14, 15, 1], [7, 17, 18, 9, 8], [11, 19, 14, 20, 12]]
theorem checkedRing3969_4980 : ReverseStar.ringCheck adjRow3969 orders3969_4980 = true := by decide +kernel
noncomputable def orders3970_4981 : Rules.Star.Rows := [[0, 1, 2, 15, 14, 20, 22], [13, 15, 16, 17, 18, 19, 20], [2, 3, 16, 14, 13], [3, 4, 5, 17, 14, 15], [5, 6, 18, 14, 16], [6, 21, 19, 14, 17], [8, 9, 10, 20, 14, 18, 21], [10, 11, 22, 13, 14, 19], [6, 7, 8, 19, 18], [0, 13, 20, 11, 12]]
theorem checkedRing3970_4981 : ReverseStar.ringCheck adjRow3970 orders3970_4981 = true := by decide +kernel
noncomputable def orders3971_4982 : Rules.Star.Rows := [[0, 1, 2, 15, 14, 20, 22], [13, 15, 16, 17, 18, 19, 20], [2, 3, 4, 16, 14, 13], [4, 5, 17, 14, 15], [5, 6, 18, 14, 16], [6, 21, 19, 14, 17], [8, 9, 10, 20, 14, 18, 21], [10, 11, 22, 13, 14, 19], [6, 7, 8, 19, 18], [0, 13, 20, 11, 12]]
theorem checkedRing3971_4982 : ReverseStar.ringCheck adjRow3971 orders3971_4982 = true := by decide +kernel
noncomputable def orders3972_4983 : Rules.Star.Rows := [[5, 6, 18, 17, 16, 15, 14], [4, 5, 13, 15, 19], [1, 2, 19, 14, 13, 16], [0, 1, 15, 13, 17, 20, 12], [13, 18, 21, 20, 16], [6, 7, 8, 22, 21, 17, 13], [2, 3, 4, 14, 15], [11, 12, 16, 17, 21], [10, 11, 20, 17, 18, 22], [8, 9, 10, 21, 18]]
theorem checkedRing3972_4983 : ReverseStar.ringCheck adjRow3972 orders3972_4983 = true := by decide +kernel
noncomputable def orders3973_4984 : Rules.Star.Rows := [[5, 6, 17, 18, 14, 15, 16], [13, 18, 21, 19, 15], [1, 2, 3, 16, 13, 14, 19], [3, 4, 5, 13, 15], [6, 7, 22, 20, 18, 13], [10, 11, 21, 14, 13, 17, 20], [0, 1, 15, 14, 21, 12], [9, 10, 18, 17, 22], [11, 12, 19, 14, 18], [7, 8, 9, 20, 17]]
theorem checkedRing3973_4984 : ReverseStar.ringCheck adjRow3973 orders3973_4984 = true := by decide +kernel
noncomputable def orders3974_4985 : Rules.Star.Rows := [[8, 9, 10, 20, 16, 14, 22], [13, 16, 17, 18, 19, 15, 22], [4, 5, 6, 22, 14, 19, 21], [0, 17, 14, 13, 20, 12], [0, 1, 18, 14, 16], [1, 2, 19, 14, 17], [2, 21, 15, 14, 18], [10, 11, 12, 16, 13], [2, 3, 4, 15, 19], [6, 7, 8, 13, 14, 15]]
theorem checkedRing3974_4985 : ReverseStar.ringCheck adjRow3974 orders3974_4985 = true := by decide +kernel
noncomputable def orders3975_4986 : Rules.Star.Rows := [[14, 16, 15, 18, 20, 19, 17], [6, 16, 13, 17, 21, 8, 7], [3, 22, 18, 13, 16, 5, 4], [5, 15, 13, 14, 6], [10, 21, 14, 13, 19, 11], [0, 20, 13, 15, 22, 1], [11, 17, 13, 20, 12], [0, 12, 19, 13, 18], [8, 14, 17, 10, 9], [1, 18, 15, 3, 2]]
theorem checkedRing3975_4986 : ReverseStar.ringCheck adjRow3975 orders3975_4986 = true := by decide +kernel
noncomputable def orders3976_4987 : Rules.Star.Rows := [[3, 4, 5, 14, 17, 16, 15], [5, 6, 7, 17, 13], [1, 2, 3, 13, 16, 18, 20], [13, 17, 19, 21, 18, 15], [7, 8, 22, 19, 16, 13, 14], [11, 12, 20, 15, 16, 21], [10, 21, 16, 17, 22], [0, 1, 15, 18, 12], [10, 11, 18, 16, 19], [8, 9, 10, 19, 17]]
theorem checkedRing3976_4987 : ReverseStar.ringCheck adjRow3976 orders3976_4987 = true := by decide +kernel
noncomputable def orders3977_4988 : Rules.Star.Rows := [[0, 12, 17, 14, 15], [13, 17, 18, 16, 15], [0, 13, 14, 16, 1], [1, 15, 14, 18, 3, 2], [11, 20, 19, 18, 14, 13, 12], [3, 16, 14, 17, 19, 5, 4], [5, 18, 17, 20, 21, 22, 6], [9, 21, 19, 17, 11, 10], [8, 22, 19, 20, 9], [6, 19, 21, 8, 7]]
theorem checkedRing3977_4988 : ReverseStar.ringCheck adjRow3977 orders3977_4988 = true := by decide +kernel
noncomputable def orders3978_4989 : Rules.Star.Rows := [[14, 15, 16, 22, 21, 19, 18], [7, 15, 13, 18, 20, 9, 8], [5, 17, 16, 13, 14, 7, 6], [3, 22, 13, 15, 17], [3, 16, 15, 5, 4], [11, 20, 14, 13, 19, 12], [0, 12, 18, 13, 21], [9, 14, 18, 11, 10], [0, 19, 13, 22, 1], [1, 21, 13, 16, 3, 2]]
theorem checkedRing3978_4989 : ReverseStar.ringCheck adjRow3978 orders3978_4989 = true := by decide +kernel
noncomputable def orders3979_4990 : Rules.Star.Rows := [[0, 1, 16, 17, 18, 15, 13], [12, 13, 14, 18, 21], [1, 2, 3, 19, 17, 14], [7, 20, 18, 14, 16, 19, 22], [9, 23, 21, 15, 14, 17, 20], [3, 4, 5, 22, 17, 16], [7, 8, 9, 18, 17], [11, 12, 15, 18, 23], [5, 6, 7, 17, 19], [9, 10, 11, 21, 18]]
theorem checkedRing3979_4990 : ReverseStar.ringCheck adjRow3979 orders3979_4990 = true := by decide +kernel
noncomputable def orders3980_4991 : Rules.Star.Rows := [[1, 2, 3, 15, 18, 17, 16], [3, 4, 21, 18, 14], [1, 14, 17, 20, 23, 22, 19], [8, 9, 20, 16, 14, 18], [6, 7, 8, 17, 14, 15, 21], [0, 1, 16, 22, 13], [9, 10, 11, 23, 16, 17], [4, 5, 6, 18, 15], [12, 13, 19, 16, 23], [11, 12, 22, 16, 20]]
theorem checkedRing3980_4991 : ReverseStar.ringCheck adjRow3980 orders3980_4991 = true := by decide +kernel
noncomputable def orders3981_4992 : Rules.Star.Rows := [[2, 3, 4, 16, 17, 18, 15], [1, 2, 14, 18, 20, 21], [4, 5, 6, 19, 17, 14], [9, 10, 18, 14, 16, 19, 22], [10, 11, 23, 20, 15, 14, 17], [6, 7, 22, 17, 16], [13, 21, 15, 18, 23], [0, 1, 15, 20, 13], [7, 8, 9, 17, 19], [11, 12, 13, 20, 18]]
theorem checkedRing3981_4992 : ReverseStar.ringCheck adjRow3981 orders3981_4992 = true := by decide +kernel
noncomputable def orders3982_4993 : Rules.Star.Rows := [[1, 15, 16, 17, 18, 19, 20], [0, 13, 16, 14, 1], [12, 21, 17, 14, 15, 13], [8, 18, 14, 16, 21, 23, 9], [6, 19, 14, 17, 8, 7], [4, 22, 20, 14, 18, 6, 5], [1, 14, 19, 22, 2], [11, 23, 17, 16, 12], [2, 20, 19, 4, 3], [9, 17, 21, 11, 10]]
theorem checkedRing3982_4993 : ReverseStar.ringCheck adjRow3982 orders3982_4993 = true := by decide +kernel
noncomputable def orders3983_4994 : Rules.Star.Rows := [[2, 16, 17, 21, 22, 23, 20], [9, 19, 21, 17, 18, 11, 10], [0, 17, 14, 2, 1], [0, 13, 18, 15, 21, 14, 16], [11, 15, 17, 13, 12], [7, 21, 15, 9, 8], [2, 14, 23, 4, 3], [7, 22, 14, 17, 15, 19], [5, 23, 14, 21, 7, 6], [4, 20, 14, 22, 5]]
theorem checkedRing3983_4994 : ReverseStar.ringCheck adjRow3983 orders3983_4994 = true := by decide +kernel
noncomputable def orders3984_4995 : Rules.Star.Rows := [[0, 17, 16, 19, 15, 20, 18], [6, 7, 8, 22, 20, 14, 19], [3, 4, 5, 19, 14, 17, 21], [0, 1, 21, 16, 14], [0, 14, 20, 12, 13], [5, 6, 15, 14, 16], [12, 18, 14, 15, 22, 23], [1, 2, 3, 16, 17], [8, 9, 10, 23, 20, 15], [10, 11, 12, 20, 22]]
theorem checkedRing3984_4995 : ReverseStar.ringCheck adjRow3984 orders3984_4995 = true := by decide +kernel
noncomputable def orders3985_4996 : Rules.Star.Rows := [[10, 18, 17, 16, 15, 20, 19], [3, 20, 14, 16, 4], [4, 15, 14, 17, 21], [6, 21, 16, 14, 18, 8, 7], [8, 17, 14, 10, 9], [10, 14, 20, 22, 23, 11], [1, 22, 19, 14, 15, 3, 2], [4, 16, 17, 6, 5], [0, 13, 23, 19, 20, 1], [11, 19, 22, 13, 12]]
theorem checkedRing3985_4996 : ReverseStar.ringCheck adjRow3985 orders3985_4996 = true := by decide +kernel
noncomputable def orders3986_4997 : Rules.Star.Rows := [[3, 4, 15, 19, 18, 17, 16], [4, 5, 21, 19, 14], [2, 3, 14, 17, 20], [11, 23, 22, 20, 16, 14, 18], [9, 10, 11, 17, 14, 19], [7, 8, 9, 18, 14, 15, 21], [1, 2, 16, 17, 22], [5, 6, 7, 19, 15], [0, 1, 20, 17, 23, 13], [11, 12, 13, 22, 17]]
theorem checkedRing3986_4997 : ReverseStar.ringCheck adjRow3986 orders3986_4997 = true := by decide +kernel
noncomputable def orders3987_4998 : Rules.Star.Rows := [[6, 7, 19, 18, 17, 16, 15], [5, 6, 14, 16, 20], [1, 2, 22, 20, 15, 14, 17], [0, 1, 16, 14, 18, 13], [12, 13, 17, 14, 19, 21], [7, 8, 9, 23, 21, 18, 14], [4, 5, 15, 16, 22], [11, 12, 18, 19, 23], [2, 3, 4, 20, 16], [9, 10, 11, 21, 19]]
theorem checkedRing3987_4998 : ReverseStar.ringCheck adjRow3987 orders3987_4998 = true := by decide +kernel
noncomputable def orders3988_4999 : Rules.Star.Rows := [[12, 15, 16, 17, 18, 19, 20], [12, 13, 21, 16, 14], [1, 22, 17, 14, 15, 21], [3, 4, 5, 18, 14, 16, 22], [5, 6, 7, 19, 14, 17], [7, 8, 9, 23, 20, 14, 18], [11, 12, 14, 19, 23], [0, 1, 16, 15, 13], [1, 2, 3, 17, 16], [9, 10, 11, 20, 19]]
theorem checkedRing3988_4999 : ReverseStar.ringCheck adjRow3988 orders3988_4999 = true := by decide +kernel
noncomputable def orders3989_5000 : Rules.Star.Rows := [[7, 8, 19, 18, 17, 16, 15], [5, 6, 7, 14, 16], [3, 4, 5, 15, 14, 17, 20], [1, 20, 16, 14, 18, 21], [13, 21, 17, 14, 19, 22], [8, 9, 10, 23, 22, 18, 14], [1, 2, 3, 16, 17], [0, 1, 17, 18, 13], [12, 13, 18, 19, 23], [10, 11, 12, 22, 19]]
theorem checkedRing3989_5000 : ReverseStar.ringCheck adjRow3989 orders3989_5000 = true := by decide +kernel
noncomputable def orders3990_5001 : Rules.Star.Rows := [[3, 4, 23, 22, 21, 18, 15], [2, 3, 14, 18, 17, 16, 19], [0, 19, 15, 17, 20, 12, 13], [9, 10, 20, 16, 15, 18], [8, 9, 17, 15, 14, 21], [0, 1, 2, 15, 16], [10, 11, 12, 16, 17], [7, 8, 18, 14, 22], [6, 7, 21, 14, 23], [4, 5, 6, 22, 14]]
theorem checkedRing3990_5001 : ReverseStar.ringCheck adjRow3990 orders3990_5001 = true := by decide +kernel
noncomputable def orders3991_5002 : Rules.Star.Rows := [[4, 5, 6, 21, 15, 18, 20], [1, 18, 14, 21, 22, 16, 17], [11, 12, 19, 17, 15, 22, 23], [0, 1, 15, 16, 19], [1, 2, 20, 14, 15], [0, 17, 16, 12, 13], [2, 3, 4, 14, 18], [6, 7, 8, 22, 15, 14], [8, 9, 23, 16, 15, 21], [9, 10, 11, 16, 22]]
theorem checkedRing3991_5002 : ReverseStar.ringCheck adjRow3991 orders3991_5002 = true := by decide +kernel
noncomputable def orders3992_5003 : Rules.Star.Rows := [[2, 3, 18, 17, 16, 15, 19], [10, 21, 19, 14, 16], [9, 10, 15, 14, 17, 20], [5, 6, 7, 20, 16, 14, 18], [3, 4, 5, 17, 14], [1, 2, 14, 15, 21, 23, 22], [7, 8, 9, 16, 17], [10, 11, 12, 23, 19, 15], [0, 1, 19, 23, 13], [12, 13, 22, 19, 21]]
theorem checkedRing3992_5003 : ReverseStar.ringCheck adjRow3992 orders3992_5003 = true := by decide +kernel
noncomputable def orders3993_5004 : Rules.Star.Rows := [[6, 7, 15, 16, 17, 18, 19], [7, 8, 9, 16, 14], [9, 10, 23, 20, 17, 14, 15], [13, 21, 18, 14, 16, 20], [1, 2, 22, 19, 14, 17, 21], [4, 5, 6, 14, 18, 22], [12, 13, 17, 16, 23], [0, 1, 18, 17, 13], [2, 3, 4, 19, 18], [10, 11, 12, 20, 16]]
theorem checkedRing3993_5004 : ReverseStar.ringCheck adjRow3993 orders3993_5004 = true := by decide +kernel
noncomputable def orders3994_5005 : Rules.Star.Rows := [[2, 18, 17, 16, 15, 20, 19], [9, 10, 20, 14, 16], [8, 9, 15, 14, 17, 21], [4, 5, 6, 21, 16, 14, 18], [2, 3, 4, 17, 14], [1, 2, 14, 20, 22], [10, 11, 23, 22, 19, 14, 15], [6, 7, 8, 16, 17], [0, 1, 19, 20, 23, 13], [11, 12, 13, 22, 20]]
theorem checkedRing3994_5005 : ReverseStar.ringCheck adjRow3994 orders3994_5005 = true := by decide +kernel
noncomputable def orders3995_5006 : Rules.Star.Rows := [[5, 18, 17, 16, 15, 20, 19], [10, 20, 14, 16, 11], [11, 15, 14, 17, 21, 23], [1, 21, 16, 14, 18, 3, 2], [3, 17, 14, 5, 4], [5, 14, 20, 22, 6], [8, 22, 19, 14, 15, 10, 9], [0, 13, 23, 16, 17, 1], [6, 19, 20, 8, 7], [11, 16, 21, 13, 12]]
theorem checkedRing3995_5006 : ReverseStar.ringCheck adjRow3995 orders3995_5006 = true := by decide +kernel
noncomputable def orders3996_5007 : Rules.Star.Rows := [[2, 3, 4, 17, 16, 15, 18], [9, 20, 18, 14, 16], [9, 15, 14, 17, 19], [4, 5, 6, 21, 19, 16, 14], [1, 2, 14, 15, 20, 23, 22], [8, 9, 16, 17, 21], [9, 10, 11, 23, 18, 15], [6, 7, 8, 19, 17], [0, 1, 18, 23, 13], [11, 12, 13, 22, 18, 20]]
theorem checkedRing3996_5007 : ReverseStar.ringCheck adjRow3996 orders3996_5007 = true := by decide +kernel
noncomputable def orders3997_5008 : Rules.Star.Rows := [[0, 1, 17, 15, 20, 21, 22], [7, 23, 20, 14, 17, 16, 19], [3, 4, 5, 19, 15, 17, 18], [1, 18, 16, 15, 14], [1, 2, 3, 16, 17], [5, 6, 7, 15, 16], [9, 10, 21, 14, 15, 23], [10, 11, 12, 22, 14, 20], [0, 14, 21, 12, 13], [7, 8, 9, 20, 15]]
theorem checkedRing3997_5008 : ReverseStar.ringCheck adjRow3997 orders3997_5008 = true := by decide +kernel
noncomputable def orders3998_5009 : Rules.Star.Rows := [[5, 6, 7, 18, 17, 15, 19], [3, 19, 14, 17, 16, 20, 21], [10, 11, 12, 23, 20, 15, 17], [9, 10, 16, 15, 14, 18], [7, 8, 9, 17, 14], [3, 4, 5, 14, 15], [0, 22, 21, 15, 16, 23], [2, 3, 15, 20, 22], [0, 1, 2, 21, 20], [0, 20, 16, 12, 13]]
theorem checkedRing3998_5009 : ReverseStar.ringCheck adjRow3998 orders3998_5009 = true := by decide +kernel
noncomputable def orders3999_5010 : Rules.Star.Rows := [[8, 19, 18, 17, 16, 15, 20], [4, 22, 20, 14, 16], [2, 3, 4, 15, 14, 17], [1, 2, 16, 14, 18], [0, 1, 17, 14, 19, 21, 13], [8, 9, 10, 23, 21, 18, 14], [6, 7, 8, 14, 15, 22], [12, 13, 18, 19, 23], [4, 5, 6, 20, 15], [10, 11, 12, 21, 19]]
theorem checkedRing3999_5010 : ReverseStar.ringCheck adjRow3999 orders3999_5010 = true := by decide +kernel
noncomputable def orders4000_5011 : Rules.Star.Rows := [[7, 8, 19, 15, 16, 17, 18], [13, 16, 14, 19, 21], [0, 1, 17, 14, 15, 13], [1, 2, 22, 20, 18, 14, 16], [5, 6, 7, 14, 17, 20], [8, 9, 10, 23, 21, 15, 14], [4, 5, 18, 17, 22], [12, 13, 15, 19, 23], [2, 3, 4, 20, 17], [10, 11, 12, 21, 19]]
theorem checkedRing4000_5011 : ReverseStar.ringCheck adjRow4000 orders4000_5011 = true := by decide +kernel
noncomputable def orders4001_5012 : Rules.Star.Rows := [[8, 9, 19, 18, 17, 16, 15], [6, 7, 8, 14, 16], [6, 15, 14, 17, 20], [2, 3, 4, 20, 16, 14, 18], [1, 2, 17, 14, 19, 21], [9, 10, 23, 22, 21, 18, 14], [4, 5, 6, 16, 17], [0, 1, 18, 19, 22, 13], [12, 13, 21, 19, 23], [10, 11, 12, 22, 19]]
theorem checkedRing4001_5012 : ReverseStar.ringCheck adjRow4001 orders4001_5012 = true := by decide +kernel
noncomputable def orders4002_5013 : Rules.Star.Rows := [[8, 9, 19, 18, 17, 16, 15], [6, 7, 8, 14, 16], [5, 6, 15, 14, 17, 20], [1, 2, 3, 20, 16, 14, 18], [1, 17, 14, 19, 21], [9, 10, 23, 22, 21, 18, 14], [3, 4, 5, 16, 17], [0, 1, 18, 19, 22, 13], [12, 13, 21, 19, 23], [10, 11, 12, 22, 19]]
theorem checkedRing4002_5013 : ReverseStar.ringCheck adjRow4002 orders4002_5013 = true := by decide +kernel
noncomputable def orders4003_5014 : Rules.Star.Rows := [[7, 8, 18, 19, 15, 16, 17], [1, 20, 16, 14, 19], [3, 21, 17, 14, 15, 20], [5, 6, 7, 14, 16, 21], [8, 9, 10, 23, 22, 19, 14], [0, 1, 15, 14, 18, 22, 13], [1, 2, 3, 16, 15], [3, 4, 5, 17, 16], [12, 13, 19, 18, 23], [10, 11, 12, 22, 18]]
theorem checkedRing4003_5014 : ReverseStar.ringCheck adjRow4003 orders4003_5014 = true := by decide +kernel
noncomputable def orders4004_5015 : Rules.Star.Rows := [[3, 17, 16, 15, 20, 19, 18], [6, 22, 20, 14, 16], [5, 6, 15, 14, 17], [3, 4, 5, 16, 14], [1, 2, 3, 14, 19, 21], [10, 11, 23, 21, 18, 14, 20], [8, 9, 10, 19, 14, 15, 22], [0, 1, 18, 19, 23, 13], [6, 7, 8, 20, 15], [11, 12, 13, 21, 19]]
theorem checkedRing4004_5015 : ReverseStar.ringCheck adjRow4004 orders4004_5015 = true := by decide +kernel
noncomputable def orders4005_5016 : Rules.Star.Rows := [[8, 16, 15, 20, 19, 18, 17], [5, 20, 14, 16, 6], [6, 15, 14, 8, 7], [8, 14, 18, 10, 9], [10, 17, 14, 19, 21, 23, 11], [1, 21, 18, 14, 20, 22], [3, 22, 19, 14, 15, 5, 4], [0, 13, 23, 18, 19, 1], [1, 19, 20, 3, 2], [11, 18, 21, 13, 12]]
theorem checkedRing4005_5016 : ReverseStar.ringCheck adjRow4005 orders4005_5016 = true := by decide +kernel
noncomputable def orders4006_5017 : Rules.Star.Rows := [[6, 7, 8, 18, 15, 16, 17], [13, 16, 14, 18, 20], [13, 21, 19, 17, 14, 15], [4, 5, 6, 14, 16, 19, 22], [8, 9, 10, 23, 20, 15, 14], [1, 2, 22, 17, 16, 21], [12, 13, 15, 18, 23], [0, 1, 19, 16, 13], [2, 3, 4, 17, 19], [10, 11, 12, 20, 18]]
theorem checkedRing4006_5017 : ReverseStar.ringCheck adjRow4006 orders4006_5017 = true := by decide +kernel
noncomputable def orders4007_5018 : Rules.Star.Rows := [[4, 5, 15, 19, 18, 17, 16], [5, 6, 7, 19, 14], [3, 4, 14, 17, 20], [12, 13, 22, 20, 16, 14, 18], [11, 12, 17, 14, 19, 21], [7, 8, 23, 21, 18, 14, 15], [1, 2, 3, 16, 17, 22], [10, 11, 18, 19, 23], [0, 1, 20, 17, 13], [8, 9, 10, 21, 19]]
theorem checkedRing4007_5018 : ReverseStar.ringCheck adjRow4007 orders4007_5018 = true := by decide +kernel
noncomputable def orders4008_5019 : Rules.Star.Rows := [[6, 7, 19, 15, 16, 17, 18], [12, 16, 14, 19, 21], [12, 13, 17, 14, 15], [0, 1, 20, 18, 14, 16, 13], [5, 6, 14, 17, 20, 22], [7, 8, 9, 23, 21, 15, 14], [1, 2, 3, 22, 18, 17], [11, 12, 15, 19, 23], [3, 4, 5, 18, 20], [9, 10, 11, 21, 19]]
theorem checkedRing4008_5019 : ReverseStar.ringCheck adjRow4008 orders4008_5019 = true := by decide +kernel
noncomputable def orders4009_5020 : Rules.Star.Rows := [[8, 9, 19, 18, 17, 16, 15], [7, 8, 14, 16, 20], [3, 4, 5, 20, 15, 14, 17], [3, 16, 14, 18, 21], [11, 23, 22, 21, 17, 14, 19], [9, 10, 11, 18, 14], [5, 6, 7, 15, 16], [1, 2, 3, 17, 18, 22], [0, 1, 21, 18, 23, 13], [11, 12, 13, 22, 18]]
theorem checkedRing4009_5020 : ReverseStar.ringCheck adjRow4009 orders4009_5020 = true := by decide +kernel
noncomputable def orders4010_5021 : Rules.Star.Rows := [[12, 13, 16, 17, 18, 19, 15], [11, 12, 14, 19, 22], [0, 1, 20, 17, 14, 13], [3, 21, 18, 14, 16, 20], [5, 6, 7, 19, 14, 17, 21], [7, 8, 23, 22, 15, 14, 18], [1, 2, 3, 17, 16], [3, 4, 5, 18, 17], [10, 11, 15, 19, 23], [8, 9, 10, 22, 19]]
theorem checkedRing4010_5021 : ReverseStar.ringCheck adjRow4010 orders4010_5021 = true := by decide +kernel
noncomputable def orders4011_5022 : Rules.Star.Rows := [[0, 1, 2, 16, 15, 17, 21], [5, 19, 18, 17, 14, 16, 20], [2, 3, 20, 15, 14], [8, 23, 22, 21, 14, 15, 18], [7, 8, 17, 15, 19], [5, 6, 7, 18, 15], [3, 4, 5, 15, 16], [0, 14, 17, 22, 12, 13], [10, 11, 12, 21, 17, 23], [8, 9, 10, 22, 17]]
theorem checkedRing4011_5022 : ReverseStar.ringCheck adjRow4011 orders4011_5022 = true := by decide +kernel
noncomputable def orders4013_5023 : Rules.Star.Rows := [[2, 3, 15, 19, 18, 17, 16], [3, 4, 21, 19, 14], [1, 2, 14, 17, 20, 22], [10, 11, 23, 20, 16, 14, 18], [8, 9, 10, 17, 14, 19], [6, 7, 8, 18, 14, 15, 21], [13, 22, 16, 17, 23], [4, 5, 6, 19, 15], [0, 1, 16, 20, 13], [11, 12, 13, 20, 17]]
theorem checkedRing4013_5023 : ReverseStar.ringCheck adjRow4013 orders4013_5023 = true := by decide +kernel
noncomputable def orders4014_5024 : Rules.Star.Rows := [[3, 4, 17, 16, 15, 19, 18], [9, 10, 19, 14, 16], [8, 9, 15, 14, 17, 20, 22], [4, 5, 20, 16, 14], [1, 2, 3, 14, 19, 21], [10, 11, 23, 21, 18, 14, 15], [5, 6, 22, 16, 17], [0, 1, 18, 19, 23, 13], [6, 7, 8, 16, 20], [11, 12, 13, 21, 19]]
theorem checkedRing4014_5024 : ReverseStar.ringCheck adjRow4014 orders4014_5024 = true := by decide +kernel
noncomputable def orders4015_5025 : Rules.Star.Rows := [[3, 15, 20, 19, 18, 17, 16], [1, 20, 14, 3, 2], [3, 14, 17, 5, 4], [5, 16, 14, 18, 21, 7, 6], [9, 21, 17, 14, 19, 10], [10, 18, 14, 20, 22, 23], [0, 13, 22, 19, 14, 15, 1], [7, 17, 18, 9, 8], [12, 23, 19, 20, 13], [10, 19, 22, 12, 11]]
theorem checkedRing4015_5025 : ReverseStar.ringCheck adjRow4015 orders4015_5025 = true := by decide +kernel
noncomputable def orders4016_5026 : Rules.Star.Rows := [[7, 18, 17, 16, 15, 20, 19], [1, 2, 20, 14, 16], [0, 1, 15, 14, 17, 13], [12, 13, 16, 14, 18, 21], [7, 8, 9, 23, 21, 17, 14], [6, 7, 14, 20, 22], [2, 3, 4, 22, 19, 14, 15], [11, 12, 17, 18, 23], [4, 5, 6, 19, 20], [9, 10, 11, 21, 18]]
theorem checkedRing4016_5026 : ReverseStar.ringCheck adjRow4016 orders4016_5026 = true := by decide +kernel
noncomputable def orders4017_5027 : Rules.Star.Rows := [[6, 7, 19, 15, 16, 17, 18], [12, 16, 14, 19, 22], [12, 13, 20, 17, 14, 15], [1, 2, 21, 18, 14, 16, 20], [4, 5, 6, 14, 17, 21], [7, 8, 9, 23, 22, 15, 14], [0, 1, 17, 16, 13], [2, 3, 4, 18, 17], [11, 12, 15, 19, 23], [9, 10, 11, 22, 19]]
theorem checkedRing4017_5027 : ReverseStar.ringCheck adjRow4017 orders4017_5027 = true := by decide +kernel
noncomputable def orders4018_5028 : Rules.Star.Rows := [[8, 19, 16, 15, 21, 22, 23], [0, 21, 14, 16, 17, 18, 1], [4, 17, 15, 14, 19, 20, 5], [3, 18, 15, 16, 4], [1, 15, 17, 3, 2], [7, 20, 16, 14, 8], [5, 16, 19, 7, 6], [0, 13, 12, 22, 14, 15], [10, 23, 14, 21, 12, 11], [8, 14, 22, 10, 9]]
theorem checkedRing4018_5028 : ReverseStar.ringCheck adjRow4018 orders4018_5028 = true := by decide +kernel
noncomputable def orders4019_5029 : Rules.Star.Rows := [[6, 7, 20, 15, 18, 19, 22], [2, 18, 14, 20, 21, 16, 17], [0, 17, 15, 21, 23, 12, 13], [0, 1, 2, 15, 16], [2, 3, 19, 14, 15], [3, 4, 22, 14, 18], [7, 8, 9, 21, 15, 14], [9, 10, 23, 16, 15, 20], [4, 5, 6, 14, 19], [10, 11, 12, 16, 21]]
theorem checkedRing4019_5029 : ReverseStar.ringCheck adjRow4019 orders4019_5029 = true := by decide +kernel
noncomputable def orders4020_5030 : Rules.Star.Rows := [[3, 15, 16, 17, 18, 19, 20], [1, 16, 14, 3, 2], [0, 13, 17, 14, 15, 1], [12, 21, 18, 14, 16, 13], [8, 19, 14, 17, 21, 23, 9], [6, 22, 20, 14, 18, 8, 7], [3, 14, 19, 22, 4], [11, 23, 18, 17, 12], [4, 20, 19, 6, 5], [9, 18, 21, 11, 10]]
theorem checkedRing4020_5030 : ReverseStar.ringCheck adjRow4020 orders4020_5030 = true := by decide +kernel
noncomputable def orders4021_5031 : Rules.Star.Rows := [[5, 6, 7, 15, 18, 17, 16], [7, 8, 9, 18, 14], [4, 5, 14, 17, 19, 22, 21], [13, 19, 16, 14, 18, 20], [9, 10, 23, 20, 17, 14, 15], [0, 1, 22, 16, 17, 13], [12, 13, 17, 18, 23], [2, 3, 4, 16, 22], [1, 2, 21, 16, 19], [10, 11, 12, 20, 18]]
theorem checkedRing4021_5031 : ReverseStar.ringCheck adjRow4021 orders4021_5031 = true := by decide +kernel
noncomputable def orders4022_5032 : Rules.Star.Rows := [[5, 15, 16, 17, 18, 19, 20], [5, 6, 7, 16, 14], [7, 21, 17, 14, 15], [9, 10, 11, 18, 14, 16, 21], [11, 23, 22, 19, 14, 17], [1, 2, 3, 20, 14, 18, 22], [3, 4, 5, 14, 19], [7, 8, 9, 17, 16], [0, 1, 19, 18, 23, 13], [11, 12, 13, 22, 18]]
theorem checkedRing4022_5032 : ReverseStar.ringCheck adjRow4022 orders4022_5032 = true := by decide +kernel
noncomputable def orders4023_5033 : Rules.Star.Rows := [[13, 15, 16, 17, 18, 19, 20], [0, 1, 16, 14, 13], [1, 2, 21, 17, 14, 15], [4, 5, 22, 18, 14, 16, 21], [7, 8, 19, 14, 17, 22], [8, 9, 10, 23, 20, 14, 18], [12, 13, 14, 19, 23], [2, 3, 4, 17, 16], [5, 6, 7, 18, 17], [10, 11, 12, 20, 19]]
theorem checkedRing4023_5033 : ReverseStar.ringCheck adjRow4023 orders4023_5033 = true := by decide +kernel
noncomputable def orders4024_5034 : Rules.Star.Rows := [[3, 4, 15, 19, 18, 17, 16], [4, 5, 22, 19, 14], [1, 2, 3, 14, 17, 20], [13, 20, 16, 14, 18, 21], [9, 10, 23, 21, 17, 14, 19], [7, 8, 9, 18, 14, 15, 22], [0, 1, 16, 17, 13], [12, 13, 17, 18, 23], [5, 6, 7, 19, 15], [10, 11, 12, 21, 18]]
theorem checkedRing4024_5034 : ReverseStar.ringCheck adjRow4024 orders4024_5034 = true := by decide +kernel
noncomputable def orders4025_5035 : Rules.Star.Rows := [[6, 15, 16, 17, 18, 19, 20], [4, 16, 14, 6, 5], [3, 17, 14, 15, 4], [1, 21, 18, 14, 16, 3, 2], [12, 19, 14, 17, 21, 13], [11, 22, 20, 14, 18, 12], [6, 14, 19, 22, 23, 8, 7], [0, 13, 18, 17, 1], [10, 23, 20, 19, 11], [8, 20, 22, 10, 9]]
theorem checkedRing4025_5035 : ReverseStar.ringCheck adjRow4025 orders4025_5035 = true := by decide +kernel
noncomputable def orders4026_5036 : Rules.Star.Rows := [[2, 3, 15, 16, 17, 18, 19], [3, 4, 20, 16, 14], [6, 7, 17, 14, 15, 20], [7, 8, 9, 21, 18, 14, 16], [11, 23, 22, 19, 14, 17, 21], [1, 2, 14, 18, 22], [4, 5, 6, 16, 15], [9, 10, 11, 18, 17], [0, 1, 19, 18, 23, 13], [11, 12, 13, 22, 18]]
theorem checkedRing4026_5036 : ReverseStar.ringCheck adjRow4026 orders4026_5036 = true := by decide +kernel
noncomputable def orders4027_5037 : Rules.Star.Rows := [[6, 15, 16, 17, 18, 19, 20], [4, 16, 14, 6, 5], [2, 17, 14, 15, 4, 3], [1, 18, 14, 16, 2], [0, 13, 21, 19, 14, 17, 1], [10, 22, 20, 14, 18, 21, 23], [6, 14, 19, 22, 8, 7], [12, 23, 19, 18, 13], [8, 20, 19, 10, 9], [10, 19, 21, 12, 11]]
theorem checkedRing4027_5037 : ReverseStar.ringCheck adjRow4027 orders4027_5037 = true := by decide +kernel
noncomputable def orders4028_5038 : Rules.Star.Rows := [[0, 1, 15, 17, 18, 22, 23], [1, 2, 3, 20, 16, 17, 14], [8, 9, 17, 15, 20, 21, 19], [9, 10, 18, 14, 15, 16], [10, 11, 22, 14, 17], [6, 7, 8, 16, 21], [3, 4, 5, 21, 16, 15], [5, 6, 19, 16, 20], [11, 12, 23, 14, 18], [0, 14, 22, 12, 13]]
theorem checkedRing4028_5038 : ReverseStar.ringCheck adjRow4028 orders4028_5038 = true := by decide +kernel
noncomputable def orders4029_5039 : Rules.Star.Rows := [[7, 18, 17, 16, 15, 21, 22], [0, 13, 12, 23, 21, 14, 16], [0, 15, 14, 17, 19, 1], [3, 19, 16, 14, 18, 20, 4], [6, 20, 17, 14, 7], [1, 16, 17, 3, 2], [4, 17, 18, 6, 5], [9, 22, 14, 15, 23, 10], [7, 14, 21, 9, 8], [10, 21, 15, 12, 11]]
theorem checkedRing4029_5039 : ReverseStar.ringCheck adjRow4029 orders4029_5039 = true := by decide +kernel
noncomputable def orders4030_5040 : Rules.Star.Rows := [[2, 3, 4, 16, 17, 18, 15], [1, 2, 14, 18, 21], [4, 5, 6, 19, 17, 14], [8, 22, 20, 18, 14, 16, 19], [11, 23, 21, 15, 14, 17, 20], [6, 7, 8, 17, 16], [10, 11, 18, 17, 22], [0, 1, 15, 18, 23, 13], [8, 9, 10, 20, 17], [11, 12, 13, 21, 18]]
theorem checkedRing4030_5040 : ReverseStar.ringCheck adjRow4030 orders4030_5040 = true := by decide +kernel
noncomputable def orders4031_5041 : Rules.Star.Rows := [[6, 7, 18, 19, 15, 16, 17], [1, 16, 14, 19, 22], [1, 2, 20, 17, 14, 15], [4, 5, 6, 14, 16, 20], [7, 8, 9, 23, 21, 19, 14], [12, 13, 22, 15, 14, 18, 21], [2, 3, 4, 17, 16], [11, 12, 19, 18, 23], [0, 1, 15, 19, 13], [9, 10, 11, 21, 18]]
theorem checkedRing4031_5041 : ReverseStar.ringCheck adjRow4031 orders4031_5041 = true := by decide +kernel
end DFlat.Cartwheel.Cover
