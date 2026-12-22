import ReverseStar
import AdjProbeRows80
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders5127_5983 : Rules.Star.Rows := [[1, 2, 14, 17, 19, 16], [2, 15, 18, 9, 17, 13], [2, 3, 4, 22, 21, 20, 18, 14], [0, 1, 13, 19, 12], [9, 10, 11, 19, 13, 14], [8, 9, 14, 15, 20], [11, 12, 16, 13, 17], [7, 8, 18, 15, 21], [6, 7, 20, 15, 22], [4, 5, 6, 21, 15]]
theorem checkedRing5127_5983 : ReverseStar.ringCheck adjRow5127 orders5127_5983 = true := by decide +kernel
noncomputable def orders5131_5984 : Rules.Star.Rows := [[3, 4, 14, 17, 19, 16], [4, 15, 18, 11, 17, 13], [4, 5, 6, 22, 21, 20, 18, 14], [1, 2, 3, 13, 19], [11, 12, 19, 13, 14], [10, 11, 14, 15, 20], [0, 1, 16, 13, 17, 12], [9, 10, 18, 15, 21], [8, 9, 20, 15, 22], [6, 7, 8, 21, 15]]
theorem checkedRing5131_5984 : ReverseStar.ringCheck adjRow5131 orders5131_5984 = true := by decide +kernel
noncomputable def orders5120_5985 : Rules.Star.Rows := [[3, 15, 14, 13, 9, 18, 17, 16], [7, 8, 9, 12, 14], [7, 13, 12, 15, 19], [3, 4, 5, 19, 14, 12], [1, 2, 3, 12, 17, 20], [12, 18, 21, 20, 16], [9, 10, 21, 17, 12], [5, 6, 7, 14, 15], [0, 1, 16, 17, 21, 11], [10, 11, 20, 17, 18]]
theorem checkedRing5120_5985 : ReverseStar.ringCheck adjRow5120 orders5120_5985 = true := by decide +kernel
noncomputable def orders5121_5986 : Rules.Star.Rows := [[4, 14, 13, 8, 18, 17, 16, 15], [7, 8, 12, 14, 19], [4, 5, 19, 13, 12], [2, 3, 4, 12, 16], [1, 2, 15, 12, 17, 20], [12, 18, 21, 20, 16], [8, 9, 10, 21, 17, 12], [5, 6, 7, 13, 14], [0, 1, 16, 17, 21, 11], [10, 11, 20, 17, 18]]
theorem checkedRing5121_5986 : ReverseStar.ringCheck adjRow5121 orders5121_5986 = true := by decide +kernel
noncomputable def orders5122_5987 : Rules.Star.Rows := [[2, 14, 20, 15, 16, 6, 19, 21], [3, 21, 19, 5, 4], [0, 20, 12, 2, 1], [12, 20, 17, 18, 16], [6, 12, 15, 18, 8, 7], [0, 11, 10, 18, 15, 20], [8, 16, 15, 17, 10, 9], [5, 13, 21, 12, 6], [0, 17, 15, 12, 14], [2, 12, 19, 13, 3]]
theorem checkedRing5122_5987 : ReverseStar.ringCheck adjRow5122 orders5122_5987 = true := by decide +kernel
noncomputable def orders5123_5988 : Rules.Star.Rows := [[3, 13, 14, 15, 9, 16, 17, 18], [1, 14, 12, 3, 2], [1, 19, 15, 12, 13], [9, 12, 14, 19, 11, 10], [8, 20, 17, 12, 9], [12, 16, 20, 21, 18], [3, 12, 17, 21, 5, 4], [0, 11, 15, 14, 1], [7, 21, 17, 16, 8], [5, 18, 17, 20, 7, 6]]
theorem checkedRing5123_5988 : ReverseStar.ringCheck adjRow5123 orders5123_5988 = true := by decide +kernel
noncomputable def orders5124_5989 : Rules.Star.Rows := [[2, 15, 14, 11, 19, 18, 17, 16], [11, 13, 15, 20, 12], [1, 20, 14, 13, 2], [2, 13, 17, 21, 4, 3], [6, 21, 16, 13, 18, 7], [7, 17, 13, 19, 22], [9, 22, 18, 13, 11, 10], [0, 12, 14, 15, 1], [4, 16, 17, 6, 5], [7, 18, 19, 9, 8]]
theorem checkedRing5124_5989 : ReverseStar.ringCheck adjRow5124 orders5124_5989 = true := by decide +kernel
noncomputable def orders5125_5990 : Rules.Star.Rows := [[5, 14, 15, 16, 17, 11, 18, 19], [3, 15, 13, 5, 4], [2, 16, 13, 14, 3], [1, 20, 17, 13, 15, 2], [11, 13, 16, 20, 12], [11, 21, 22, 19, 13], [5, 13, 18, 22, 7, 6], [0, 12, 17, 16, 1], [9, 22, 18, 11, 10], [7, 19, 18, 21, 9, 8]]
theorem checkedRing5125_5990 : ReverseStar.ringCheck adjRow5125 orders5125_5990 = true := by decide +kernel
noncomputable def orders5126_5991 : Rules.Star.Rows := [[2, 17, 16, 15, 14, 9, 19, 18], [7, 8, 9, 13, 15], [6, 7, 14, 13, 16], [6, 15, 13, 17, 20], [2, 3, 4, 20, 16, 13], [1, 2, 13, 19, 21], [9, 10, 22, 21, 18, 13], [4, 5, 6, 16, 17], [0, 1, 18, 19, 22, 12], [10, 11, 12, 21, 19]]
theorem checkedRing5126_5991 : ReverseStar.ringCheck adjRow5126 orders5126_5991 = true := by decide +kernel
noncomputable def orders5128_5992 : Rules.Star.Rows := [[3, 17, 16, 15, 14, 10, 19, 18], [8, 9, 10, 13, 15], [7, 8, 14, 13, 16], [6, 7, 15, 13, 17, 20], [3, 4, 20, 16, 13], [1, 2, 3, 13, 19, 21], [10, 22, 21, 18, 13], [4, 5, 6, 16, 17], [0, 1, 18, 19, 22, 12], [10, 11, 12, 21, 19]]
theorem checkedRing5128_5992 : ReverseStar.ringCheck adjRow5128 orders5128_5992 = true := by decide +kernel
noncomputable def orders5129_5993 : Rules.Star.Rows := [[0, 14, 20, 6, 17, 15, 16, 18], [0, 1, 21, 20, 13], [8, 9, 16, 13, 17], [9, 10, 19, 18, 13, 15], [6, 7, 8, 15, 13], [0, 13, 16, 19, 12], [10, 11, 12, 18, 16], [5, 6, 13, 14, 21, 22], [1, 2, 3, 22, 20, 14], [3, 4, 5, 20, 21]]
theorem checkedRing5129_5993 : ReverseStar.ringCheck adjRow5129 orders5129_5993 = true := by decide +kernel
noncomputable def orders5130_5994 : Rules.Star.Rows := [[6, 17, 16, 15, 14, 11, 19, 18], [11, 13, 15, 20, 12], [1, 20, 14, 13, 16, 2], [2, 15, 13, 17, 21], [4, 21, 16, 13, 6, 5], [6, 13, 19, 22, 8, 7], [10, 22, 18, 13, 11], [0, 12, 14, 15, 1], [2, 16, 17, 4, 3], [8, 18, 19, 10, 9]]
theorem checkedRing5130_5994 : ReverseStar.ringCheck adjRow5130 orders5130_5994 = true := by decide +kernel
noncomputable def orders5132_5995 : Rules.Star.Rows := [[5, 17, 15, 14, 16, 11, 21, 19], [0, 16, 13, 15, 1], [1, 14, 13, 17, 18, 2], [0, 12, 11, 13, 14], [4, 18, 15, 13, 5], [2, 15, 17, 4, 3], [5, 13, 21, 22, 20, 6], [6, 19, 22, 8, 7], [9, 22, 19, 13, 11, 10], [8, 20, 19, 21, 9]]
theorem checkedRing5132_5995 : ReverseStar.ringCheck adjRow5132 orders5132_5995 = true := by decide +kernel
noncomputable def orders5133_5996 : Rules.Star.Rows := [[5, 17, 15, 14, 16, 11, 21, 19], [0, 16, 13, 15, 1], [1, 14, 13, 17, 18, 2], [0, 12, 11, 13, 14], [4, 18, 15, 13, 5], [2, 15, 17, 4, 3], [5, 13, 21, 22, 7, 6], [8, 22, 21, 10, 9], [10, 20, 22, 19, 13, 11], [7, 19, 21, 20, 8]]
theorem checkedRing5133_5996 : ReverseStar.ringCheck adjRow5133 orders5133_5996 = true := by decide +kernel
noncomputable def orders5134_5997 : Rules.Star.Rows := [[3, 17, 16, 15, 14, 10, 19, 18], [8, 9, 10, 13, 15], [7, 8, 14, 13, 16], [7, 15, 13, 17, 20], [3, 4, 5, 20, 16, 13], [1, 2, 3, 13, 19, 21], [10, 22, 21, 18, 13], [5, 6, 7, 16, 17], [0, 1, 18, 19, 22, 12], [10, 11, 12, 21, 19]]
theorem checkedRing5134_5997 : ReverseStar.ringCheck adjRow5134 orders5134_5997 = true := by decide +kernel
noncomputable def orders5135_5998 : Rules.Star.Rows := [[3, 17, 16, 15, 14, 8, 19, 18], [8, 13, 15, 10, 9], [10, 14, 13, 16, 11], [11, 15, 13, 17, 20, 12], [3, 21, 20, 16, 13], [3, 13, 19, 22, 4], [6, 22, 18, 13, 8, 7], [0, 12, 16, 17, 21, 1], [1, 20, 17, 3, 2], [4, 18, 19, 6, 5]]
theorem checkedRing5135_5998 : ReverseStar.ringCheck adjRow5135 orders5135_5998 = true := by decide +kernel
noncomputable def orders5136_5999 : Rules.Star.Rows := [[2, 14, 15, 16, 17, 9, 18, 19], [2, 3, 4, 15, 13], [4, 5, 16, 13, 14], [5, 20, 17, 13, 15], [7, 8, 9, 13, 16, 20], [9, 10, 22, 21, 19, 13], [1, 2, 13, 18, 21], [5, 6, 7, 17, 16], [0, 1, 19, 18, 22, 12], [10, 11, 12, 21, 18]]
theorem checkedRing5136_5999 : ReverseStar.ringCheck adjRow5136 orders5136_5999 = true := by decide +kernel
noncomputable def orders5137_6000 : Rules.Star.Rows := [[4, 17, 14, 15, 16, 11, 20, 19], [8, 15, 13, 17, 18], [8, 9, 16, 13, 14], [9, 10, 11, 13, 15], [4, 5, 6, 18, 14, 13], [6, 7, 8, 14, 17], [3, 4, 13, 20, 21, 22], [0, 21, 19, 13, 11, 12], [0, 1, 22, 19, 20], [1, 2, 3, 19, 21]]
theorem checkedRing5137_6000 : ReverseStar.ringCheck adjRow5137 orders5137_6000 = true := by decide +kernel
noncomputable def orders5138_6001 : Rules.Star.Rows := [[5, 17, 14, 15, 16, 12, 20, 19], [9, 15, 13, 17, 18], [9, 10, 16, 13, 14], [10, 11, 12, 13, 15], [5, 6, 7, 18, 14, 13], [7, 8, 9, 14, 17], [3, 4, 5, 13, 20, 21], [0, 22, 21, 19, 13, 12], [2, 3, 19, 20, 22], [0, 1, 2, 21, 20]]
theorem checkedRing5138_6001 : ReverseStar.ringCheck adjRow5138 orders5138_6001 = true := by decide +kernel
noncomputable def orders5139_6002 : Rules.Star.Rows := [[4, 14, 15, 16, 17, 9, 18, 19], [2, 15, 13, 4, 3], [1, 16, 13, 14, 2], [1, 20, 17, 13, 15], [9, 13, 16, 20, 22, 10], [7, 21, 19, 13, 9, 8], [4, 13, 18, 21, 5], [0, 12, 22, 17, 16, 1], [5, 19, 18, 7, 6], [10, 17, 20, 12, 11]]
theorem checkedRing5139_6002 : ReverseStar.ringCheck adjRow5139 orders5139_6002 = true := by decide +kernel
noncomputable def orders5140_6003 : Rules.Star.Rows := [[3, 17, 16, 15, 14, 11, 19, 18], [9, 10, 11, 13, 15], [8, 9, 14, 13, 16], [7, 8, 15, 13, 17, 20], [3, 4, 22, 20, 16, 13], [1, 2, 3, 13, 19, 21], [11, 12, 21, 18, 13], [6, 7, 16, 17, 22], [0, 1, 18, 19, 12], [4, 5, 6, 20, 17]]
theorem checkedRing5140_6003 : ReverseStar.ringCheck adjRow5140 orders5140_6003 = true := by decide +kernel
noncomputable def orders5141_6004 : Rules.Star.Rows := [[3, 17, 16, 15, 14, 10, 19, 18], [8, 9, 10, 13, 15], [8, 14, 13, 16, 20], [5, 6, 20, 15, 13, 17], [3, 4, 5, 16, 13], [1, 2, 3, 13, 19, 21], [10, 22, 21, 18, 13], [6, 7, 8, 15, 16], [0, 1, 18, 19, 22, 12], [10, 11, 12, 21, 19]]
theorem checkedRing5141_6004 : ReverseStar.ringCheck adjRow5141 orders5141_6004 = true := by decide +kernel
noncomputable def orders5142_6005 : Rules.Star.Rows := [[4, 14, 15, 16, 17, 9, 18, 19], [2, 15, 13, 4, 3], [1, 16, 13, 14, 2], [1, 20, 17, 13, 15], [9, 13, 16, 20, 22, 10], [8, 21, 19, 13, 9], [4, 13, 18, 21, 6, 5], [0, 12, 22, 17, 16, 1], [6, 19, 18, 8, 7], [10, 17, 20, 12, 11]]
theorem checkedRing5142_6005 : ReverseStar.ringCheck adjRow5142 orders5142_6005 = true := by decide +kernel
noncomputable def orders5143_6006 : Rules.Star.Rows := [[3, 14, 15, 16, 17, 11, 18, 19], [3, 4, 5, 15, 13], [5, 6, 16, 13, 14], [6, 22, 20, 17, 13, 15], [9, 10, 11, 13, 16, 20], [11, 12, 21, 19, 13], [1, 2, 3, 13, 18, 21], [8, 9, 17, 16, 22], [0, 1, 19, 18, 12], [6, 7, 8, 20, 16]]
theorem checkedRing5143_6006 : ReverseStar.ringCheck adjRow5143 orders5143_6006 = true := by decide +kernel
noncomputable def orders5144_6007 : Rules.Star.Rows := [[2, 15, 21, 20, 14, 7, 16, 19], [7, 13, 20, 9, 8], [0, 21, 13, 2, 1], [7, 18, 17, 19, 13], [4, 19, 16, 18, 5], [5, 17, 16, 7, 6], [2, 13, 16, 17, 4, 3], [9, 14, 13, 21, 22], [0, 23, 22, 20, 13, 15], [9, 20, 21, 23, 11, 10], [0, 12, 11, 22, 21]]
theorem checkedRing5144_6007 : ReverseStar.ringCheck adjRow5144 orders5144_6007 = true := by decide +kernel
noncomputable def orders5145_6008 : Rules.Star.Rows := [[4, 15, 21, 20, 14, 9, 16, 17], [9, 13, 20, 22, 11, 10], [2, 23, 21, 13, 4, 3], [7, 18, 17, 13, 9, 8], [4, 13, 16, 18, 19], [6, 19, 17, 16, 7], [4, 17, 18, 6, 5], [0, 22, 14, 13, 21], [0, 20, 13, 15, 23], [0, 12, 11, 14, 20], [0, 21, 15, 2, 1]]
theorem checkedRing5145_6008 : ReverseStar.ringCheck adjRow5145 orders5145_6008 = true := by decide +kernel
noncomputable def orders5146_6009 : Rules.Star.Rows := [[1, 15, 21, 20, 14, 6, 19, 16], [6, 13, 20, 8, 7], [0, 23, 21, 13, 1], [1, 13, 19, 17, 18], [3, 18, 16, 19, 4], [1, 16, 17, 3, 2], [4, 17, 16, 13, 6, 5], [8, 14, 13, 21, 9], [9, 20, 13, 15, 23, 22], [9, 21, 23, 11, 10], [0, 12, 11, 22, 21, 15]]
theorem checkedRing5146_6009 : ReverseStar.ringCheck adjRow5146 orders5146_6009 = true := by decide +kernel
noncomputable def orders5147_6010 : Rules.Star.Rows := [[4, 14, 15, 8, 16, 17, 18, 19], [4, 5, 20, 15, 13], [7, 8, 13, 14, 20], [8, 9, 23, 21, 17, 13], [12, 22, 18, 13, 16, 21], [1, 2, 19, 13, 17, 22], [2, 3, 4, 13, 18], [5, 6, 7, 15, 14], [11, 12, 17, 16, 23], [0, 1, 18, 17, 12], [9, 10, 11, 21, 16]]
theorem checkedRing5147_6010 : ReverseStar.ringCheck adjRow5147 orders5147_6010 = true := by decide +kernel
noncomputable def orders5148_6011 : Rules.Star.Rows := [[0, 14, 15, 5, 19, 18, 22, 23], [0, 1, 2, 16, 15, 13], [5, 13, 14, 16, 17], [2, 3, 17, 15, 14], [3, 4, 5, 15, 16], [7, 20, 22, 13, 19], [5, 6, 7, 18, 13], [7, 8, 9, 22, 18], [9, 10, 11, 23, 22], [9, 21, 23, 13, 18, 20], [0, 13, 22, 21, 11, 12]]
theorem checkedRing5148_6011 : ReverseStar.ringCheck adjRow5148 orders5148_6011 = true := by decide +kernel
noncomputable def orders5149_6012 : Rules.Star.Rows := [[2, 15, 21, 20, 14, 7, 19, 16], [7, 13, 20, 9, 8], [0, 21, 13, 2, 1], [2, 13, 19, 17, 18], [4, 18, 16, 19, 5], [2, 16, 17, 4, 3], [5, 17, 16, 13, 7, 6], [9, 14, 13, 21, 22], [0, 23, 22, 20, 13, 15], [9, 20, 21, 23, 11, 10], [0, 12, 11, 22, 21]]
theorem checkedRing5149_6012 : ReverseStar.ringCheck adjRow5149 orders5149_6012 = true := by decide +kernel
noncomputable def orders5150_6013 : Rules.Star.Rows := [[2, 14, 15, 10, 23, 22, 18, 19], [0, 16, 15, 13, 2, 1], [10, 13, 14, 16, 17], [0, 12, 17, 15, 14], [10, 15, 16, 12, 11], [4, 19, 13, 22, 20], [2, 13, 18, 4, 3], [4, 18, 22, 6, 5], [6, 22, 23, 8, 7], [6, 20, 18, 13, 23, 21], [8, 21, 22, 13, 10, 9]]
theorem checkedRing5150_6013 : ReverseStar.ringCheck adjRow5150 orders5150_6013 = true := by decide +kernel
noncomputable def orders5151_6014 : Rules.Star.Rows := [[1, 15, 21, 20, 14, 6, 16, 19], [6, 13, 20, 8, 7], [0, 23, 21, 13, 1], [6, 18, 17, 19, 13], [3, 19, 16, 18, 4], [4, 17, 16, 6, 5], [1, 13, 16, 17, 3, 2], [8, 14, 13, 21, 9], [9, 20, 13, 15, 23, 22], [9, 21, 23, 11, 10], [0, 12, 11, 22, 21, 15]]
theorem checkedRing5151_6014 : ReverseStar.ringCheck adjRow5151 orders5151_6014 = true := by decide +kernel
noncomputable def orders5152_6015 : Rules.Star.Rows := [[0, 1, 2, 13, 14, 15, 17, 16], [2, 3, 4, 14, 12], [4, 5, 18, 15, 12, 13], [12, 14, 18, 19, 17], [0, 12, 17, 10, 11], [9, 10, 16, 12, 15, 19], [5, 6, 7, 19, 15, 14], [7, 8, 9, 17, 15, 18]]
theorem checkedRing5152_6015 : ReverseStar.ringCheck adjRow5152 orders5152_6015 = true := by decide +kernel
noncomputable def orders5153_6016 : Rules.Star.Rows := [[5, 6, 7, 17, 16, 15, 14, 13], [3, 4, 5, 12, 14], [2, 3, 13, 12, 15], [1, 2, 14, 12, 16, 18], [12, 17, 19, 18, 15], [7, 8, 9, 19, 16, 12], [0, 1, 15, 16, 19, 11], [9, 10, 11, 18, 16, 17]]
theorem checkedRing5153_6016 : ReverseStar.ringCheck adjRow5153 orders5153_6016 = true := by decide +kernel
noncomputable def orders5154_6017 : Rules.Star.Rows := [[13, 14, 15, 16, 17, 19, 20, 18], [6, 14, 12, 18, 7], [5, 15, 12, 13, 6], [3, 16, 12, 14, 5, 4], [1, 17, 12, 15, 3, 2], [0, 19, 12, 16, 1], [7, 13, 12, 20, 9, 8], [0, 11, 20, 12, 17], [9, 18, 12, 19, 11, 10]]
theorem checkedRing5154_6017 : ReverseStar.ringCheck adjRow5154 orders5154_6017 = true := by decide +kernel
noncomputable def orders5155_6018 : Rules.Star.Rows := [[7, 8, 18, 17, 16, 15, 14, 13], [5, 6, 7, 12, 14], [3, 4, 5, 13, 12, 15], [2, 3, 14, 12, 16], [1, 2, 15, 12, 17, 19], [12, 18, 20, 19, 16], [8, 9, 10, 20, 17, 12], [0, 1, 16, 17, 20, 11], [10, 11, 19, 17, 18]]
theorem checkedRing5155_6018 : ReverseStar.ringCheck adjRow5155 orders5155_6018 = true := by decide +kernel
noncomputable def orders5156_6019 : Rules.Star.Rows := [[13, 14, 17, 18, 19, 16, 15, 20], [8, 14, 12, 20, 9], [7, 17, 12, 13, 8], [0, 11, 20, 12, 16], [0, 15, 12, 19, 1], [5, 18, 12, 14, 7, 6], [3, 19, 12, 17, 5, 4], [1, 16, 12, 18, 3, 2], [9, 13, 12, 15, 11, 10]]
theorem checkedRing5156_6019 : ReverseStar.ringCheck adjRow5156 orders5156_6019 = true := by decide +kernel
noncomputable def orders5157_6020 : Rules.Star.Rows := [[0, 1, 2, 13, 14, 16], [2, 3, 15, 14, 12], [9, 10, 16, 12, 13, 15, 17, 18], [3, 4, 19, 17, 14, 13], [0, 12, 14, 10, 11], [14, 15, 19, 20, 18], [8, 9, 14, 17, 20], [4, 5, 6, 20, 17, 15], [6, 7, 8, 18, 17, 19]]
theorem checkedRing5157_6020 : ReverseStar.ringCheck adjRow5157 orders5157_6020 = true := by decide +kernel
noncomputable def orders5158_6021 : Rules.Star.Rows := [[4, 5, 18, 17, 16, 15, 14, 13], [2, 3, 4, 12, 14], [1, 2, 13, 12, 15], [0, 1, 14, 12, 16, 11], [10, 11, 15, 12, 17, 19], [12, 18, 20, 19, 16], [5, 6, 7, 20, 17, 12], [9, 10, 16, 17, 20], [7, 8, 9, 19, 17, 18]]
theorem checkedRing5158_6021 : ReverseStar.ringCheck adjRow5158 orders5158_6021 = true := by decide +kernel
noncomputable def orders5159_6022 : Rules.Star.Rows := [[1, 2, 3, 13, 14, 15, 16, 17], [3, 4, 5, 14, 12], [5, 6, 18, 15, 12, 13], [12, 14, 18, 19, 16], [9, 20, 17, 12, 15, 19], [0, 1, 12, 16, 20, 11], [6, 7, 8, 19, 15, 14], [8, 9, 16, 15, 18], [9, 10, 11, 17, 16]]
theorem checkedRing5159_6022 : ReverseStar.ringCheck adjRow5159 orders5159_6022 = true := by decide +kernel
noncomputable def orders5160_6023 : Rules.Star.Rows := [[6, 7, 8, 17, 16, 15, 14, 13], [5, 6, 12, 14, 18], [2, 3, 18, 13, 12, 15], [1, 2, 14, 12, 16, 19], [12, 17, 20, 19, 15], [8, 9, 10, 20, 16, 12], [3, 4, 5, 13, 14], [0, 1, 15, 16, 20, 11], [10, 11, 19, 16, 17]]
theorem checkedRing5160_6023 : ReverseStar.ringCheck adjRow5160 orders5160_6023 = true := by decide +kernel
noncomputable def orders5161_6024 : Rules.Star.Rows := [[4, 5, 6, 17, 16, 15, 14, 13], [2, 3, 4, 12, 14], [1, 2, 13, 12, 15, 18], [11, 18, 14, 12, 16, 19], [12, 17, 20, 19, 15], [6, 7, 8, 20, 16, 12], [0, 1, 14, 15, 11], [10, 11, 15, 16, 20], [8, 9, 10, 19, 16, 17]]
theorem checkedRing5161_6024 : ReverseStar.ringCheck adjRow5161 orders5161_6024 = true := by decide +kernel
noncomputable def orders5162_6025 : Rules.Star.Rows := [[6, 7, 8, 16, 15, 13, 14, 17], [0, 20, 14, 12, 15], [12, 13, 20, 19, 17], [0, 13, 12, 16, 18], [8, 9, 10, 18, 15, 12], [4, 5, 6, 12, 14, 19], [0, 15, 16, 10, 11], [2, 3, 4, 17, 14, 20], [0, 1, 2, 19, 14, 13]]
theorem checkedRing5162_6025 : ReverseStar.ringCheck adjRow5162 orders5162_6025 = true := by decide +kernel
noncomputable def orders5163_6026 : Rules.Star.Rows := [[13, 14, 16, 17, 18, 20, 15, 19], [7, 14, 12, 19, 8], [6, 16, 12, 13, 7], [9, 19, 12, 20, 10], [4, 17, 12, 14, 6, 5], [2, 18, 12, 16, 4, 3], [0, 20, 12, 17, 2, 1], [8, 13, 12, 15, 9], [0, 11, 10, 15, 12, 18]]
theorem checkedRing5163_6026 : ReverseStar.ringCheck adjRow5163 orders5163_6026 = true := by decide +kernel
noncomputable def orders5164_6027 : Rules.Star.Rows := [[3, 4, 21, 15, 14, 16], [0, 17, 16, 13, 15, 18, 19, 12], [6, 7, 18, 14, 13, 21], [2, 3, 13, 14, 17], [0, 1, 2, 16, 14], [7, 8, 20, 19, 14, 15], [10, 11, 12, 14, 18, 20], [8, 9, 10, 19, 18], [4, 5, 6, 15, 13]]
theorem checkedRing5164_6027 : ReverseStar.ringCheck adjRow5164 orders5164_6027 = true := by decide +kernel
noncomputable def orders5165_6028 : Rules.Star.Rows := [[3, 4, 5, 18, 14, 15, 16, 17], [9, 15, 13, 18, 20], [9, 10, 16, 13, 14], [10, 21, 19, 17, 13, 15], [1, 2, 3, 13, 16, 19], [5, 6, 7, 20, 14, 13], [0, 1, 17, 16, 21, 12], [7, 8, 9, 14, 18], [10, 11, 12, 19, 16]]
theorem checkedRing5165_6028 : ReverseStar.ringCheck adjRow5165 orders5165_6028 = true := by decide +kernel
noncomputable def orders5166_6029 : Rules.Star.Rows := [[1, 2, 3, 17, 16, 15, 14, 18], [10, 21, 18, 13, 15], [9, 10, 14, 13, 16, 19], [7, 19, 15, 13, 17, 20], [3, 4, 5, 20, 16, 13], [0, 1, 13, 14, 21, 12], [7, 8, 9, 15, 16], [5, 6, 7, 16, 17], [10, 11, 12, 18, 14]]
theorem checkedRing5166_6029 : ReverseStar.ringCheck adjRow5166 orders5166_6029 = true := by decide +kernel
noncomputable def orders5167_6030 : Rules.Star.Rows := [[5, 6, 7, 17, 18, 14, 15, 16], [12, 19, 15, 13, 18], [1, 20, 16, 13, 14, 19], [3, 4, 5, 13, 15, 20], [7, 8, 9, 21, 18, 13], [11, 12, 14, 13, 17, 21], [0, 1, 15, 14, 12], [1, 2, 3, 16, 15], [9, 10, 11, 18, 17]]
theorem checkedRing5167_6030 : ReverseStar.ringCheck adjRow5167 orders5167_6030 = true := by decide +kernel
noncomputable def orders5168_6031 : Rules.Star.Rows := [[3, 4, 5, 14, 15, 16, 17, 18], [5, 6, 7, 15, 13], [7, 21, 19, 16, 13, 14], [10, 11, 17, 13, 15, 19], [11, 12, 20, 18, 13, 16], [1, 2, 3, 13, 17, 20], [9, 10, 16, 15, 21], [0, 1, 18, 17, 12], [7, 8, 9, 19, 15]]
theorem checkedRing5168_6031 : ReverseStar.ringCheck adjRow5168 orders5168_6031 = true := by decide +kernel
noncomputable def orders5169_6032 : Rules.Star.Rows := [[5, 6, 7, 18, 17, 16, 15, 14], [3, 4, 5, 13, 15, 19], [1, 19, 14, 13, 16], [0, 1, 15, 13, 17, 12], [11, 12, 16, 13, 18, 20], [7, 8, 21, 20, 17, 13], [1, 2, 3, 14, 15], [10, 11, 17, 18, 21], [8, 9, 10, 20, 18]]
theorem checkedRing5169_6032 : ReverseStar.ringCheck adjRow5169 orders5169_6032 = true := by decide +kernel
noncomputable def orders5170_6033 : Rules.Star.Rows := [[0, 12, 14, 16, 18, 20, 17, 15], [10, 16, 13, 12, 11], [0, 13, 17, 2, 1], [9, 19, 18, 13, 14, 10], [2, 15, 13, 20, 21, 3], [6, 20, 13, 16, 19, 7], [7, 18, 16, 9, 8], [5, 21, 17, 13, 18, 6], [3, 17, 20, 5, 4]]
theorem checkedRing5170_6033 : ReverseStar.ringCheck adjRow5170 orders5170_6033 = true := by decide +kernel
noncomputable def orders5171_6034 : Rules.Star.Rows := [[7, 8, 17, 16, 14, 15, 18, 19], [2, 15, 13, 16, 20, 21], [2, 3, 4, 18, 13, 14], [10, 11, 20, 14, 13, 17], [8, 9, 10, 16, 13], [4, 5, 19, 13, 15], [5, 6, 7, 13, 18], [0, 21, 14, 16, 11, 12], [0, 1, 2, 14, 20]]
theorem checkedRing5171_6034 : ReverseStar.ringCheck adjRow5171 orders5171_6034 = true := by decide +kernel
noncomputable def orders5172_6035 : Rules.Star.Rows := [[3, 4, 5, 14, 15, 16, 17, 18], [5, 6, 7, 15, 13], [7, 8, 16, 13, 14], [8, 9, 19, 17, 13, 15], [11, 21, 18, 13, 16, 19], [2, 3, 13, 17, 21, 20], [9, 10, 11, 17, 16], [0, 1, 2, 18, 21], [0, 20, 18, 17, 11, 12]]
theorem checkedRing5172_6035 : ReverseStar.ringCheck adjRow5172 orders5172_6035 = true := by decide +kernel
noncomputable def orders5173_6036 : Rules.Star.Rows := [[0, 12, 14, 16, 18, 20, 17, 15], [10, 16, 13, 12, 11], [0, 13, 17, 2, 1], [9, 19, 18, 13, 14, 10], [2, 15, 13, 20, 4, 3], [7, 21, 20, 13, 16, 19], [7, 18, 16, 9, 8], [4, 17, 13, 18, 21, 5], [5, 20, 18, 7, 6]]
theorem checkedRing5173_6036 : ReverseStar.ringCheck adjRow5173 orders5173_6036 = true := by decide +kernel
noncomputable def orders5174_6037 : Rules.Star.Rows := [[10, 11, 17, 16, 14, 15, 18, 19], [2, 21, 20, 15, 13, 16], [6, 7, 18, 13, 14, 20], [0, 1, 2, 14, 13, 17], [0, 16, 13, 11, 12], [7, 8, 19, 13, 15], [8, 9, 10, 13, 18], [4, 5, 6, 15, 14, 21], [2, 3, 4, 20, 14]]
theorem checkedRing5174_6037 : ReverseStar.ringCheck adjRow5174 orders5174_6037 = true := by decide +kernel
noncomputable def orders5175_6038 : Rules.Star.Rows := [[8, 9, 17, 16, 14, 15, 18, 19], [2, 3, 15, 13, 16, 20], [3, 4, 5, 18, 13, 14], [11, 21, 20, 14, 13, 17], [9, 10, 11, 16, 13], [5, 6, 19, 13, 15], [6, 7, 8, 13, 18], [0, 1, 2, 14, 16, 21], [0, 20, 16, 11, 12]]
theorem checkedRing5175_6038 : ReverseStar.ringCheck adjRow5175 orders5175_6038 = true := by decide +kernel
noncomputable def orders5176_6039 : Rules.Star.Rows := [[0, 1, 14, 15, 16, 17, 18, 19], [1, 2, 3, 20, 15, 13], [5, 16, 13, 14, 20], [5, 6, 7, 17, 13, 15], [7, 8, 9, 18, 13, 16], [9, 21, 19, 13, 17], [0, 13, 18, 21, 11, 12], [3, 4, 5, 15, 14], [9, 10, 11, 19, 18]]
theorem checkedRing5176_6039 : ReverseStar.ringCheck adjRow5176 orders5176_6039 = true := by decide +kernel
noncomputable def orders5177_6040 : Rules.Star.Rows := [[8, 9, 10, 14, 15, 16, 17, 18], [10, 21, 19, 15, 13], [1, 2, 16, 13, 14, 19], [2, 3, 4, 17, 13, 15], [4, 20, 18, 13, 16], [6, 7, 8, 13, 17, 20], [0, 1, 15, 14, 21, 12], [4, 5, 6, 18, 17], [10, 11, 12, 19, 14]]
theorem checkedRing5177_6040 : ReverseStar.ringCheck adjRow5177 orders5177_6040 = true := by decide +kernel
noncomputable def orders5178_6041 : Rules.Star.Rows := [[2, 3, 4, 18, 17, 16, 15, 14], [1, 2, 13, 15, 19], [10, 21, 19, 14, 13, 16], [8, 9, 10, 15, 13, 17], [8, 16, 13, 18, 20], [4, 5, 6, 20, 17, 13], [0, 1, 14, 15, 21, 12], [6, 7, 8, 17, 18], [10, 11, 12, 19, 15]]
theorem checkedRing5178_6041 : ReverseStar.ringCheck adjRow5178 orders5178_6041 = true := by decide +kernel
noncomputable def orders5179_6042 : Rules.Star.Rows := [[3, 4, 18, 19, 14, 15, 16, 17], [9, 10, 15, 13, 19], [10, 11, 16, 13, 14], [11, 12, 20, 17, 13, 15], [1, 2, 3, 13, 16, 20], [4, 5, 6, 21, 19, 13], [8, 9, 14, 13, 18, 21], [0, 1, 17, 16, 12], [6, 7, 8, 19, 18]]
theorem checkedRing5179_6042 : ReverseStar.ringCheck adjRow5179 orders5179_6042 = true := by decide +kernel
noncomputable def orders5180_6043 : Rules.Star.Rows := [[5, 15, 17, 18, 12, 20, 19, 16], [5, 6, 7, 17, 14], [3, 4, 5, 14, 19], [7, 8, 21, 18, 14, 15], [10, 11, 12, 14, 17, 21], [2, 3, 16, 14, 20, 22], [0, 22, 19, 14, 12, 13], [8, 9, 10, 18, 17], [0, 1, 2, 19, 20]]
theorem checkedRing5180_6043 : ReverseStar.ringCheck adjRow5180 orders5180_6043 = true := by decide +kernel
noncomputable def orders5181_6044 : Rules.Star.Rows := [[5, 15, 17, 18, 12, 16, 19, 20], [5, 6, 7, 17, 14], [0, 19, 14, 12, 13], [7, 8, 21, 18, 14, 15], [10, 11, 12, 14, 17, 21], [0, 1, 22, 20, 14, 16], [3, 4, 5, 14, 19, 22], [8, 9, 10, 18, 17], [1, 2, 3, 20, 19]]
theorem checkedRing5181_6044 : ReverseStar.ringCheck adjRow5181 orders5181_6044 = true := by decide +kernel
noncomputable def orders5182_6045 : Rules.Star.Rows := [[0, 1, 2, 15, 14, 16, 13, 17], [12, 16, 18, 19, 17], [7, 16, 12, 15, 20], [2, 3, 21, 20, 14, 12], [7, 8, 18, 13, 12, 14], [0, 12, 13, 19, 10, 11], [8, 9, 19, 13, 16], [9, 10, 17, 13, 18], [5, 6, 7, 14, 15, 21], [3, 4, 5, 20, 15]]
theorem checkedRing5182_6045 : ReverseStar.ringCheck adjRow5182 orders5182_6045 = true := by decide +kernel
noncomputable def orders5183_6046 : Rules.Star.Rows := [[6, 18, 17, 16, 15, 14, 13, 19], [12, 14, 20, 21, 19], [11, 20, 13, 12, 15], [0, 11, 14, 12, 16, 1], [1, 15, 12, 17, 2], [2, 16, 12, 18, 4, 3], [4, 17, 12, 6, 5], [6, 12, 13, 21, 8, 7], [10, 21, 13, 14, 11], [8, 19, 13, 20, 10, 9]]
theorem checkedRing5183_6046 : ReverseStar.ringCheck adjRow5183 orders5183_6046 = true := by decide +kernel
end DFlat.Cartwheel.Cover
