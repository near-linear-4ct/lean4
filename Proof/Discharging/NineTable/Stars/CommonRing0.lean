import ReverseStar
import AdjProbeRows0
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders0_0 : Rules.Star.Rows := [[2, 3, 4, 9, 7], [1, 2, 6, 9, 8], [0, 1, 7, 9, 5], [4, 5, 8, 7, 6]]
theorem checkedRing0_0 : ReverseStar.ringCheck adjRow0 orders0_0 = true := by decide +kernel
noncomputable def orders1_1 : Rules.Star.Rows := [[0, 1, 10, 8, 6], [4, 5, 6, 7, 10, 9], [2, 3, 4, 8, 10], [1, 2, 9, 8, 7]]
theorem checkedRing1_1 : ReverseStar.ringCheck adjRow1 orders1_1 = true := by decide +kernel
noncomputable def orders8_2 : Rules.Star.Rows := [[1, 2, 10, 13, 11, 14], [2, 3, 4, 12, 13, 9], [6, 7, 8, 14, 9, 13], [4, 5, 6, 13, 10], [6, 11, 9, 10, 12], [0, 1, 9, 11, 8]]
theorem checkedRing8_2 : ReverseStar.ringCheck adjRow8 orders8_2 = true := by decide +kernel
noncomputable def orders9_3 : Rules.Star.Rows := [[6, 7, 8, 12, 10], [4, 5, 6, 9, 12, 11], [3, 4, 10, 12, 13], [8, 14, 13, 11, 10, 9], [1, 2, 3, 11, 12, 14], [0, 1, 13, 12, 8]]
theorem checkedRing9_3 : ReverseStar.ringCheck adjRow9 orders9_3 = true := by decide +kernel
noncomputable def orders10_4 : Rules.Star.Rows := [[3, 11, 13, 8, 16, 15], [3, 4, 5, 12, 13, 10], [5, 6, 7, 13, 11], [7, 8, 10, 11, 12], [0, 1, 15, 16, 9], [1, 2, 3, 10, 16, 14], [8, 9, 14, 15, 10]]
theorem checkedRing10_4 : ReverseStar.ringCheck adjRow10 orders10_4 = true := by decide +kernel
noncomputable def orders11_5 : Rules.Star.Rows := [[0, 1, 15, 11, 9], [7, 8, 9, 10, 15, 13], [4, 5, 6, 14, 16], [2, 16, 14, 7, 11, 15], [6, 7, 13, 16, 12], [1, 2, 13, 11, 10], [2, 3, 4, 12, 14, 13]]
theorem checkedRing11_5 : ReverseStar.ringCheck adjRow11 orders11_5 = true := by decide +kernel
noncomputable def orders12_6 : Rules.Star.Rows := [[4, 13, 17, 8, 12, 14], [5, 14, 12, 7, 6], [7, 11, 14, 10, 8], [3, 16, 15, 17, 10, 4], [4, 10, 12, 11, 5], [0, 9, 17, 13, 16, 1], [1, 15, 13, 3, 2], [8, 10, 13, 15, 9]]
theorem checkedRing12_6 : ReverseStar.ringCheck adjRow12 orders12_6 = true := by decide +kernel
noncomputable def orders13_7 : Rules.Star.Rows := [[1, 2, 17, 12, 13], [0, 1, 13, 14, 16, 9], [4, 5, 13, 10, 17], [1, 10, 12, 5, 14, 11], [5, 6, 15, 16, 11, 13], [6, 7, 8, 16, 14], [8, 9, 11, 14, 15], [2, 3, 4, 12, 10]]
theorem checkedRing13_7 : ReverseStar.ringCheck adjRow13 orders13_7 = true := by decide +kernel
noncomputable def orders15_8 : Rules.Star.Rows := [[1, 2, 14, 11, 12, 15], [6, 7, 12, 10, 14, 13], [7, 8, 9, 15, 10, 11], [4, 5, 6, 11, 14], [2, 3, 4, 13, 11, 10], [0, 1, 10, 12, 9]]
theorem checkedRing15_8 : ReverseStar.ringCheck adjRow15 orders15_8 = true := by decide +kernel
noncomputable def orders17_9 : Rules.Star.Rows := [[1, 2, 3, 13, 15, 12], [0, 1, 11, 15, 10], [3, 4, 5, 14, 15, 11], [5, 17, 18, 9, 15, 13], [9, 10, 12, 11, 13, 14], [6, 7, 8, 18, 17], [5, 6, 16, 18, 14], [8, 9, 14, 17, 16]]
theorem checkedRing17_9 : ReverseStar.ringCheck adjRow17 orders17_9 = true := by decide +kernel
noncomputable def orders18_10 : Rules.Star.Rows := [[2, 3, 15, 14, 13], [1, 2, 13, 17, 18], [2, 11, 14, 8, 17, 12], [7, 8, 13, 11, 15, 16], [3, 4, 5, 16, 14, 11], [5, 6, 7, 14, 15], [8, 9, 10, 18, 12, 13], [0, 1, 12, 17, 10]]
theorem checkedRing18_10 : ReverseStar.ringCheck adjRow18 orders18_10 = true := by decide +kernel
noncomputable def orders19_11 : Rules.Star.Rows := [[3, 4, 17, 18, 16], [7, 8, 15, 14, 13], [5, 6, 7, 12, 14], [4, 5, 13, 12, 15, 17], [8, 9, 10, 17, 14, 12], [1, 2, 3, 11, 18], [4, 14, 15, 10, 18, 11], [0, 1, 16, 11, 17, 10]]
theorem checkedRing19_11 : ReverseStar.ringCheck adjRow19 orders19_11 = true := by decide +kernel
noncomputable def orders20_12 : Rules.Star.Rows := [[6, 7, 13, 14, 16], [0, 1, 18, 15, 17, 10], [2, 14, 11, 7, 15, 18], [2, 3, 4, 16, 11, 13], [7, 8, 17, 12, 18, 13], [4, 5, 6, 11, 14], [8, 9, 10, 12, 15], [1, 2, 13, 15, 12]]
theorem checkedRing20_12 : ReverseStar.ringCheck adjRow20 orders20_12 = true := by decide +kernel
noncomputable def orders21_13 : Rules.Star.Rows := [[1, 2, 17, 15, 18], [7, 8, 17, 14, 13, 16], [4, 5, 16, 12, 14], [2, 3, 4, 13, 12, 17], [8, 9, 10, 18, 11, 17], [5, 6, 7, 12, 13], [2, 14, 12, 8, 15, 11], [0, 1, 11, 15, 10]]
theorem checkedRing21_13 : ReverseStar.ringCheck adjRow21 orders21_13 = true := by decide +kernel
noncomputable def orders22_14 : Rules.Star.Rows := [[4, 5, 6, 15, 12, 13], [10, 14, 16, 13, 11, 15], [3, 4, 11, 12, 16], [0, 1, 16, 12, 10], [6, 18, 17, 10, 12, 11], [1, 2, 3, 13, 12, 14], [9, 10, 15, 18, 19], [6, 7, 19, 17, 15], [7, 8, 9, 17, 18]]
theorem checkedRing22_14 : ReverseStar.ringCheck adjRow22 orders22_14 = true := by decide +kernel
noncomputable def orders24_15 : Rules.Star.Rows := [[4, 5, 6, 13, 12, 14], [8, 9, 15, 14, 11, 13], [6, 7, 8, 12, 11], [3, 4, 11, 12, 15, 16], [9, 10, 17, 16, 14, 12], [1, 2, 3, 14, 15, 17], [0, 1, 16, 15, 10]]
theorem checkedRing24_15 : ReverseStar.ringCheck adjRow24 orders24_15 = true := by decide +kernel
noncomputable def orders25_16 : Rules.Star.Rows := [[5, 6, 7, 12, 14, 13], [7, 8, 9, 14, 11], [5, 11, 14, 17, 15, 16], [9, 10, 17, 13, 11, 12], [1, 2, 3, 16, 13, 17], [3, 4, 5, 13, 15], [0, 1, 15, 13, 14, 10]]
theorem checkedRing25_16 : ReverseStar.ringCheck adjRow25 orders25_16 = true := by decide +kernel
noncomputable def orders26_17 : Rules.Star.Rows := [[7, 8, 9, 17, 16, 15], [9, 10, 11, 18, 19, 17], [3, 4, 5, 15, 16], [5, 6, 7, 12, 16, 14], [2, 3, 14, 15, 12, 17], [2, 16, 12, 9, 13, 19], [0, 1, 19, 13, 11], [1, 2, 17, 13, 18]]
theorem checkedRing26_17 : ReverseStar.ringCheck adjRow26 orders26_17 = true := by decide +kernel
noncomputable def orders27_18 : Rules.Star.Rows := [[4, 5, 6, 13, 15, 14], [6, 7, 8, 15, 12], [2, 3, 4, 12, 15, 17], [8, 9, 17, 14, 12, 13], [9, 10, 11, 19, 18, 17], [2, 14, 15, 9, 16, 18], [1, 2, 17, 16, 19], [0, 1, 18, 16, 11]]
theorem checkedRing27_18 : ReverseStar.ringCheck adjRow27 orders27_18 = true := by decide +kernel
noncomputable def orders28_19 : Rules.Star.Rows := [[7, 13, 19, 20, 14, 15], [3, 19, 12, 7, 17, 16], [9, 15, 12, 20, 11, 10], [7, 12, 14, 9, 8], [3, 13, 17, 18, 4], [6, 18, 16, 13, 7], [4, 16, 17, 6, 5], [1, 20, 12, 13, 3, 2], [0, 11, 14, 12, 19, 1]]
theorem checkedRing28_19 : ReverseStar.ringCheck adjRow28 orders28_19 = true := by decide +kernel
noncomputable def orders29_20 : Rules.Star.Rows := [[2, 14, 13, 9, 18, 19], [7, 8, 9, 12, 14, 16], [2, 17, 15, 16, 13, 12], [4, 5, 6, 16, 14, 17], [6, 7, 13, 14, 15], [2, 3, 4, 15, 14], [9, 10, 11, 20, 19, 12], [1, 2, 12, 18, 20], [0, 1, 19, 18, 11]]
theorem checkedRing29_20 : ReverseStar.ringCheck adjRow29 orders29_20 = true := by decide +kernel
noncomputable def orders30_21 : Rules.Star.Rows := [[4, 13, 14, 10, 18, 17], [4, 5, 16, 14, 12], [9, 10, 12, 13, 16, 15], [7, 8, 9, 14, 16], [5, 6, 7, 15, 14, 13], [2, 3, 4, 12, 18, 19], [10, 11, 20, 19, 17, 12], [1, 2, 17, 18, 20], [0, 1, 19, 18, 11]]
theorem checkedRing30_21 : ReverseStar.ringCheck adjRow30 orders30_21 = true := by decide +kernel
noncomputable def orders31_22 : Rules.Star.Rows := [[4, 13, 20, 10, 16, 17], [3, 19, 18, 20, 12, 4], [5, 17, 15, 7, 6], [7, 14, 17, 16, 9, 8], [9, 15, 17, 12, 10], [4, 12, 16, 15, 14, 5], [0, 11, 20, 13, 19, 1], [1, 18, 13, 3, 2], [10, 12, 13, 18, 11]]
theorem checkedRing31_22 : ReverseStar.ringCheck adjRow31 orders31_22 = true := by decide +kernel
noncomputable def orders33_23 : Rules.Star.Rows := [[7, 8, 9, 14, 13], [7, 12, 14, 19, 17, 18], [9, 10, 11, 19, 13, 12], [4, 5, 6, 18, 16], [2, 3, 4, 15, 18, 17], [1, 2, 16, 18, 13, 19], [6, 7, 13, 17, 16, 15], [0, 1, 17, 13, 14, 11]]
theorem checkedRing33_23 : ReverseStar.ringCheck adjRow33 orders33_23 = true := by decide +kernel
noncomputable def orders35_24 : Rules.Star.Rows := [[6, 15, 16, 12, 21, 17], [9, 10, 11, 16, 15, 18], [6, 7, 18, 14, 16, 13], [11, 12, 13, 15, 14], [5, 6, 13, 21, 19, 20], [7, 8, 9, 14, 15], [1, 2, 3, 20, 17, 21], [3, 4, 5, 17, 19], [0, 1, 19, 17, 13, 12]]
theorem checkedRing35_24 : ReverseStar.ringCheck adjRow35 orders35_24 = true := by decide +kernel
noncomputable def orders36_25 : Rules.Star.Rows := [[2, 3, 4, 14, 17], [4, 5, 19, 17, 13], [1, 18, 16, 21, 20, 22], [7, 8, 9, 21, 15, 18], [1, 2, 13, 14, 19, 18], [1, 17, 19, 7, 16, 15], [5, 6, 7, 18, 17, 14], [10, 11, 12, 22, 15, 21], [9, 10, 20, 15, 16], [0, 1, 15, 20, 12]]
theorem checkedRing36_25 : ReverseStar.ringCheck adjRow36 orders36_25 = true := by decide +kernel
noncomputable def orders37_26 : Rules.Star.Rows := [[10, 11, 12, 22, 21, 19], [4, 5, 6, 20, 15, 17], [2, 17, 14, 20, 16, 18], [7, 8, 9, 18, 15, 20], [2, 3, 4, 14, 15], [2, 15, 16, 9, 19, 21], [9, 10, 13, 21, 18], [6, 7, 16, 15, 14], [1, 2, 18, 19, 13, 22], [0, 1, 21, 13, 12]]
theorem checkedRing37_26 : ReverseStar.ringCheck adjRow37 orders37_26 = true := by decide +kernel
noncomputable def orders40_27 : Rules.Star.Rows := [[3, 4, 5, 11, 10], [1, 2, 10, 11, 12], [2, 3, 8, 11, 9], [5, 6, 7, 12, 9, 10, 8], [0, 1, 9, 11, 7]]
theorem checkedRing40_27 : ReverseStar.ringCheck adjRow40 orders40_27 = true := by decide +kernel
noncomputable def orders41_28 : Rules.Star.Rows := [[4, 5, 11, 10, 14], [7, 8, 14, 9, 11], [5, 6, 7, 10, 9], [1, 2, 13, 14, 15], [2, 3, 4, 14, 12], [4, 9, 10, 8, 15, 12, 13], [0, 1, 12, 14, 8]]
theorem checkedRing41_28 : ReverseStar.ringCheck adjRow41 orders41_28 = true := by decide +kernel
noncomputable def orders43_29 : Rules.Star.Rows := [[1, 2, 10, 13, 11], [2, 3, 4, 13, 9], [1, 9, 13, 12, 14], [6, 7, 8, 14, 11, 13], [4, 5, 6, 12, 11, 9, 10], [0, 1, 11, 12, 8]]
theorem checkedRing43_29 : ReverseStar.ringCheck adjRow43 orders43_29 = true := by decide +kernel
noncomputable def orders44_30 : Rules.Star.Rows := [[5, 6, 11, 13, 12], [1, 2, 13, 11, 14], [6, 7, 8, 14, 10, 13, 9], [3, 4, 5, 9, 13], [2, 3, 12, 9, 11, 10], [0, 1, 10, 11, 8]]
theorem checkedRing44_30 : ReverseStar.ringCheck adjRow44 orders44_30 = true := by decide +kernel
noncomputable def orders45_31 : Rules.Star.Rows := [[3, 4, 5, 10, 13, 12], [5, 6, 7, 13, 9], [1, 2, 12, 13, 14], [2, 3, 9, 13, 11], [7, 8, 14, 11, 12, 9, 10], [0, 1, 11, 13, 8]]
theorem checkedRing45_31 : ReverseStar.ringCheck adjRow45 orders45_31 = true := by decide +kernel
noncomputable def orders46_32 : Rules.Star.Rows := [[5, 6, 7, 13, 10], [4, 5, 9, 13, 12], [1, 2, 12, 13, 14], [2, 3, 4, 10, 13, 11], [7, 8, 14, 11, 12, 10, 9], [0, 1, 11, 13, 8]]
theorem checkedRing46_32 : ReverseStar.ringCheck adjRow46 orders46_32 = true := by decide +kernel
noncomputable def orders47_33 : Rules.Star.Rows := [[6, 7, 8, 12, 15], [5, 6, 15, 14, 13], [8, 9, 16, 15, 10], [3, 4, 5, 11, 14], [1, 2, 3, 13, 11, 15], [1, 14, 11, 6, 10, 12, 16], [0, 1, 15, 12, 9]]
theorem checkedRing47_33 : ReverseStar.ringCheck adjRow47 orders47_33 = true := by decide +kernel
noncomputable def orders50_34 : Rules.Star.Rows := [[6, 7, 8, 17, 14], [1, 2, 13, 15, 16, 12], [0, 1, 11, 16, 9], [2, 3, 4, 15, 11], [5, 6, 10, 17, 16], [4, 5, 16, 11, 13], [5, 14, 17, 9, 12, 11, 15], [8, 9, 16, 14, 10]]
theorem checkedRing50_34 : ReverseStar.ringCheck adjRow50 orders50_34 = true := by decide +kernel
noncomputable def orders51_35 : Rules.Star.Rows := [[6, 7, 8, 12, 11], [4, 5, 6, 10, 12, 13], [8, 9, 14, 15, 13, 11, 10], [2, 3, 4, 11, 12, 15], [0, 1, 15, 12, 9], [1, 2, 13, 12, 14]]
theorem checkedRing51_35 : ReverseStar.ringCheck adjRow51 orders51_35 = true := by decide +kernel
noncomputable def orders2_36 : Rules.Star.Rows := [[5, 6, 10, 11, 12], [6, 7, 13, 14, 10], [2, 11, 8, 6, 9, 14], [2, 3, 12, 8, 10], [3, 4, 5, 8, 11], [0, 1, 14, 9, 7], [1, 2, 10, 9, 13]]
theorem checkedRing2_36 : ReverseStar.ringCheck adjRow2 orders2_36 = true := by decide +kernel
noncomputable def orders3_37 : Rules.Star.Rows := [[1, 2, 3, 11, 12], [0, 1, 12, 10, 7], [5, 6, 7, 9, 12, 11], [3, 4, 5, 10, 12, 8], [1, 8, 11, 10, 9]]
theorem checkedRing3_37 : ReverseStar.ringCheck adjRow3 orders3_37 = true := by decide +kernel
noncomputable def orders4_38 : Rules.Star.Rows := [[2, 3, 4, 10, 9], [1, 2, 8, 10, 11, 12], [4, 5, 11, 9, 8], [5, 6, 7, 12, 9, 10], [0, 1, 9, 11, 7]]
theorem checkedRing4_38 : ReverseStar.ringCheck adjRow4 orders4_38 = true := by decide +kernel
noncomputable def orders5_39 : Rules.Star.Rows := [[3, 11, 12, 7, 15, 14], [4, 5, 6, 12, 11], [3, 4, 10, 12, 9], [6, 7, 9, 11, 10], [0, 1, 14, 15, 8], [1, 2, 3, 9, 15, 13], [7, 8, 13, 14, 9]]
theorem checkedRing5_39 : ReverseStar.ringCheck adjRow5 orders5_39 = true := by decide +kernel
noncomputable def orders6_40 : Rules.Star.Rows := [[3, 4, 5, 10, 11, 12], [5, 6, 7, 11, 9], [7, 8, 13, 12, 9, 10], [1, 2, 3, 9, 11, 13], [0, 1, 12, 11, 8]]
theorem checkedRing6_40 : ReverseStar.ringCheck adjRow6 orders6_40 = true := by decide +kernel
noncomputable def orders34_41 : Rules.Star.Rows := [[8, 9, 10, 15, 16], [4, 17, 15, 11, 19, 18], [10, 11, 14, 17, 16, 13], [6, 7, 8, 13, 15, 17], [4, 5, 6, 16, 15, 14], [2, 3, 4, 14, 19, 21], [11, 12, 20, 21, 18, 14], [0, 1, 21, 19, 12], [1, 2, 18, 19, 20]]
theorem checkedRing34_41 : ReverseStar.ringCheck adjRow34 orders34_41 = true := by decide +kernel
noncomputable def orders42_42 : Rules.Star.Rows := [[4, 5, 6, 12, 14, 11, 10], [2, 3, 4, 9, 11], [1, 2, 10, 9, 14, 13], [6, 7, 8, 14, 9], [0, 1, 11, 14, 8], [8, 13, 11, 9, 12]]
theorem checkedRing42_42 : ReverseStar.ringCheck adjRow42 orders42_42 = true := by decide +kernel
noncomputable def orders48_43 : Rules.Star.Rows := [[5, 6, 7, 11, 14], [7, 15, 12, 14, 10], [0, 1, 14, 11, 15, 9], [2, 3, 4, 16, 17], [1, 17, 16, 5, 10, 11, 12], [7, 8, 9, 12, 11], [4, 5, 14, 17, 13], [1, 2, 13, 16, 14]]
theorem checkedRing48_43 : ReverseStar.ringCheck adjRow48 orders48_43 = true := by decide +kernel
noncomputable def orders49_44 : Rules.Star.Rows := [[6, 7, 16, 15, 12], [1, 2, 17, 13, 14], [5, 6, 10, 15, 14], [4, 5, 14, 11, 17], [1, 11, 13, 5, 12, 15], [0, 1, 14, 12, 10, 16, 9], [7, 8, 9, 15, 10], [2, 3, 4, 13, 11]]
theorem checkedRing49_44 : ReverseStar.ringCheck adjRow49 orders49_44 = true := by decide +kernel
noncomputable def orders52_45 : Rules.Star.Rows := [[6, 7, 8, 11, 12], [8, 9, 15, 13, 12, 10], [5, 6, 10, 11, 13, 14], [1, 2, 3, 14, 12, 11, 15], [3, 4, 5, 12, 13], [0, 1, 13, 11, 9]]
theorem checkedRing52_45 : ReverseStar.ringCheck adjRow52 orders52_45 = true := by decide +kernel
noncomputable def orders53_46 : Rules.Star.Rows := [[1, 2, 3, 12, 15, 11], [5, 6, 7, 14, 12], [0, 1, 9, 15, 13, 8], [3, 4, 5, 10, 14, 15, 9], [7, 8, 11, 15, 14], [7, 13, 15, 12, 10], [9, 12, 14, 13, 11]]
theorem checkedRing53_46 : ReverseStar.ringCheck adjRow53 orders53_46 = true := by decide +kernel
noncomputable def orders54_47 : Rules.Star.Rows := [[1, 2, 3, 10, 12, 15, 11], [3, 4, 5, 12, 9], [0, 1, 9, 15, 13, 8], [5, 6, 14, 15, 9, 10], [7, 8, 11, 15, 14], [6, 7, 13, 15, 12], [9, 12, 14, 13, 11]]
theorem checkedRing54_47 : ReverseStar.ringCheck adjRow54 orders54_47 = true := by decide +kernel
noncomputable def orders55_48 : Rules.Star.Rows := [[7, 8, 11, 15, 12, 10], [5, 6, 7, 9, 12], [0, 1, 14, 15, 9, 8], [3, 4, 5, 10, 9, 15, 13], [2, 3, 12, 15, 14], [1, 2, 13, 15, 11], [9, 11, 14, 13, 12]]
theorem checkedRing55_48 : ReverseStar.ringCheck adjRow55 orders55_48 = true := by decide +kernel
noncomputable def orders56_49 : Rules.Star.Rows := [[1, 2, 3, 13, 14, 11, 16], [7, 12, 16, 10, 14, 15], [7, 8, 9, 16, 11], [3, 4, 5, 14, 10], [5, 15, 11, 10, 13], [5, 6, 7, 11, 14], [0, 1, 10, 11, 12, 9]]
theorem checkedRing56_49 : ReverseStar.ringCheck adjRow56 orders56_49 = true := by decide +kernel
noncomputable def orders57_50 : Rules.Star.Rows := [[1, 2, 3, 12, 13], [5, 6, 7, 15, 14, 13, 12], [3, 4, 5, 11, 13, 10], [1, 10, 12, 11, 14], [1, 13, 11, 15, 16], [7, 8, 9, 16, 14, 11], [0, 1, 14, 15, 9]]
theorem checkedRing57_50 : ReverseStar.ringCheck adjRow57 orders57_50 = true := by decide +kernel
noncomputable def orders58_51 : Rules.Star.Rows := [[6, 7, 14, 16, 15, 11, 12], [2, 3, 4, 12, 10, 15], [4, 5, 6, 10, 11], [0, 1, 16, 14, 9], [7, 8, 9, 13, 16, 10], [1, 2, 11, 10, 16], [1, 15, 10, 14, 13]]
theorem checkedRing58_51 : ReverseStar.ringCheck adjRow58 orders58_51 = true := by decide +kernel
noncomputable def orders59_52 : Rules.Star.Rows := [[1, 2, 12, 11, 15, 13], [4, 5, 15, 10, 12], [2, 3, 4, 11, 10], [1, 10, 15, 14, 16], [7, 8, 9, 16, 13, 15], [5, 6, 7, 14, 13, 10, 11], [0, 1, 13, 14, 9]]
theorem checkedRing59_52 : ReverseStar.ringCheck adjRow59 orders59_52 = true := by decide +kernel
noncomputable def orders60_53 : Rules.Star.Rows := [[1, 2, 12, 11, 15, 16], [4, 5, 6, 15, 10, 12], [2, 3, 4, 11, 10], [0, 1, 16, 14, 9], [8, 9, 13, 16, 15], [6, 7, 8, 14, 16, 10, 11], [1, 10, 15, 14, 13]]
theorem checkedRing60_53 : ReverseStar.ringCheck adjRow60 orders60_53 = true := by decide +kernel
noncomputable def orders61_54 : Rules.Star.Rows := [[7, 13, 11, 12, 15], [1, 14, 12, 10, 13, 16], [3, 4, 5, 15, 10, 11, 14], [7, 8, 9, 16, 11, 10], [1, 2, 3, 12, 11], [5, 6, 7, 10, 12], [0, 1, 11, 13, 9]]
theorem checkedRing61_54 : ReverseStar.ringCheck adjRow61 orders61_54 = true := by decide +kernel
noncomputable def orders62_55 : Rules.Star.Rows := [[8, 9, 16, 14, 15, 13, 11], [6, 7, 8, 10, 13], [2, 3, 4, 15, 14], [4, 5, 6, 11, 10, 15], [1, 2, 12, 15, 10, 16], [4, 13, 10, 14, 12], [0, 1, 14, 10, 9]]
theorem checkedRing62_55 : ReverseStar.ringCheck adjRow62 orders62_55 = true := by decide +kernel
noncomputable def orders63_56 : Rules.Star.Rows := [[7, 8, 9, 16, 13, 14], [3, 4, 12, 14, 15], [4, 5, 6, 14, 11], [1, 15, 14, 10, 16], [6, 7, 10, 13, 15, 11, 12], [1, 2, 3, 11, 14, 13], [0, 1, 13, 10, 9]]
theorem checkedRing63_56 : ReverseStar.ringCheck adjRow63 orders63_56 = true := by decide +kernel
noncomputable def orders38_57 : Rules.Star.Rows := [[6, 7, 8, 14, 16, 15], [8, 9, 10, 18, 16, 13], [5, 6, 13, 16, 17, 20], [12, 17, 15, 13, 14, 18], [12, 21, 19, 20, 15, 16], [10, 11, 12, 16, 14], [1, 2, 3, 20, 17, 21], [3, 4, 5, 15, 17, 19], [0, 1, 19, 17, 12]]
theorem checkedRing38_57 : ReverseStar.ringCheck adjRow38 orders38_57 = true := by decide +kernel
noncomputable def orders39_58 : Rules.Star.Rows := [[6, 15, 17, 16, 20, 18], [6, 7, 8, 17, 14], [10, 11, 20, 14, 17], [8, 9, 10, 16, 14, 15], [6, 14, 20, 13, 23, 19], [5, 6, 18, 23, 21, 22], [11, 12, 13, 18, 14, 16], [1, 2, 3, 22, 19, 23], [3, 4, 5, 19, 21], [0, 1, 21, 19, 18, 13]]
theorem checkedRing39_58 : ReverseStar.ringCheck adjRow39 orders39_58 = true := by decide +kernel
end DFlat.Cartwheel.Cover
