import ReverseStar
import AdjProbeRows5
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders383_4801 : Rules.Star.Rows := [[2, 13, 15, 16, 19, 14, 20], [2, 3, 4, 15, 12], [8, 9, 17, 18, 20, 12, 19], [4, 5, 16, 12, 13], [5, 6, 19, 12, 15], [9, 10, 11, 18, 14], [0, 1, 20, 14, 17, 11], [6, 7, 8, 14, 12, 16], [1, 2, 12, 14, 18]]
theorem checkedRing383_4801 : ReverseStar.ringCheck adjRow383 orders383_4801 = true := by decide +kernel
noncomputable def orders320_4802 : Rules.Star.Rows := [[1, 14, 17, 15, 13, 16, 19], [7, 8, 9, 16, 12, 15], [1, 2, 3, 17, 12], [7, 13, 12, 17, 18], [9, 10, 11, 19, 12, 13], [3, 4, 5, 18, 15, 12, 14], [5, 6, 7, 15, 17], [0, 1, 12, 16, 11]]
theorem checkedRing320_4802 : ReverseStar.ringCheck adjRow320 orders320_4802 = true := by decide +kernel
noncomputable def orders321_4803 : Rules.Star.Rows := [[7, 8, 15, 13, 18], [3, 4, 5, 18, 12, 15, 14], [1, 2, 3, 13, 15, 17], [8, 9, 16, 17, 14, 13, 12], [9, 10, 11, 19, 17, 15], [1, 14, 15, 16, 19], [5, 6, 7, 12, 13], [0, 1, 17, 16, 11]]
theorem checkedRing321_4803 : ReverseStar.ringCheck adjRow321 orders321_4803 = true := by decide +kernel
noncomputable def orders322_4804 : Rules.Star.Rows := [[5, 6, 17, 18, 13, 16], [1, 2, 3, 16, 12, 18, 14], [1, 13, 18, 15, 19], [9, 10, 11, 19, 14, 18], [3, 4, 5, 12, 13], [6, 7, 8, 18, 12], [8, 9, 15, 14, 13, 12, 17], [0, 1, 14, 15, 11]]
theorem checkedRing322_4804 : ReverseStar.ringCheck adjRow322 orders322_4804 = true := by decide +kernel
noncomputable def orders323_4805 : Rules.Star.Rows := [[3, 4, 14, 13, 16], [6, 7, 8, 17, 16, 12, 14], [4, 5, 6, 13, 12], [0, 1, 19, 18, 11], [1, 2, 3, 12, 13, 17, 19], [8, 9, 18, 19, 16, 13], [9, 10, 11, 15, 19, 17], [1, 16, 17, 18, 15]]
theorem checkedRing323_4805 : ReverseStar.ringCheck adjRow323 orders323_4805 = true := by decide +kernel
noncomputable def orders324_4806 : Rules.Star.Rows := [[3, 4, 5, 15, 18, 16, 14], [7, 8, 9, 18, 15], [3, 12, 16, 19, 17], [5, 6, 7, 13, 18, 12], [9, 10, 11, 19, 14, 12, 18], [1, 2, 3, 14, 19], [9, 16, 12, 15, 13], [0, 1, 17, 14, 16, 11]]
theorem checkedRing324_4806 : ReverseStar.ringCheck adjRow324 orders324_4806 = true := by decide +kernel
noncomputable def orders325_4807 : Rules.Star.Rows := [[5, 6, 7, 18, 17, 13], [4, 5, 12, 17, 14], [2, 3, 4, 13, 17], [1, 17, 18, 16, 19], [9, 10, 11, 19, 15, 18], [1, 2, 14, 13, 12, 18, 15], [7, 8, 9, 16, 15, 17, 12], [0, 1, 15, 16, 11]]
theorem checkedRing325_4807 : ReverseStar.ringCheck adjRow325 orders325_4807 = true := by decide +kernel
noncomputable def orders326_4808 : Rules.Star.Rows := [[7, 8, 9, 16, 14, 13, 17], [4, 18, 17, 12, 14, 15], [1, 2, 15, 13, 12, 16, 19], [2, 3, 4, 13, 14], [9, 10, 11, 19, 14, 12], [6, 7, 12, 13, 18], [4, 5, 6, 17, 13], [0, 1, 14, 16, 11]]
theorem checkedRing326_4808 : ReverseStar.ringCheck adjRow326 orders326_4808 = true := by decide +kernel
noncomputable def orders327_4809 : Rules.Star.Rows := [[6, 7, 8, 15, 16, 13, 14], [3, 4, 14, 12, 16], [4, 5, 6, 12, 13], [8, 9, 10, 17, 16, 12], [2, 3, 13, 12, 15, 17, 18], [10, 11, 19, 18, 16, 15], [1, 2, 16, 17, 19], [0, 1, 18, 17, 11]]
theorem checkedRing327_4809 : ReverseStar.ringCheck adjRow327 orders327_4809 = true := by decide +kernel
noncomputable def orders328_4810 : Rules.Star.Rows := [[3, 4, 5, 13, 18], [5, 6, 7, 14, 18, 12], [7, 8, 9, 15, 16, 18, 13], [9, 10, 11, 17, 19, 16, 14], [2, 18, 14, 15, 19], [0, 1, 19, 15, 11], [2, 3, 12, 13, 14, 16], [1, 2, 16, 15, 17]]
theorem checkedRing328_4810 : ReverseStar.ringCheck adjRow328 orders328_4810 = true := by decide +kernel
noncomputable def orders329_4811 : Rules.Star.Rows := [[6, 7, 8, 16, 13], [4, 5, 6, 12, 16, 15, 18], [9, 10, 11, 19, 18, 15], [9, 14, 18, 13, 16], [8, 9, 15, 13, 12], [1, 2, 3, 18, 19], [3, 4, 13, 15, 14, 19, 17], [0, 1, 17, 18, 14, 11]]
theorem checkedRing329_4811 : ReverseStar.ringCheck adjRow329 orders329_4811 = true := by decide +kernel
noncomputable def orders330_4812 : Rules.Star.Rows := [[7, 8, 9, 13, 14], [9, 10, 18, 16, 14, 12], [5, 6, 7, 12, 13, 16], [2, 3, 16, 18, 17], [3, 4, 5, 14, 13, 18, 15], [1, 2, 15, 18, 19], [10, 11, 19, 17, 15, 16, 13], [0, 1, 17, 18, 11]]
theorem checkedRing330_4812 : ReverseStar.ringCheck adjRow330 orders330_4812 = true := by decide +kernel
noncomputable def orders331_4813 : Rules.Star.Rows := [[4, 5, 6, 17, 14], [8, 9, 15, 19, 16, 14, 18], [3, 4, 12, 17, 18, 13, 16], [9, 10, 11, 19, 13], [1, 2, 3, 14, 13, 19], [6, 7, 18, 14, 12], [7, 8, 13, 14, 17], [0, 1, 16, 13, 15, 11]]
theorem checkedRing331_4813 : ReverseStar.ringCheck adjRow331 orders331_4813 = true := by decide +kernel
noncomputable def orders332_4814 : Rules.Star.Rows := [[7, 8, 13, 18, 17], [8, 9, 14, 16, 18, 12], [9, 10, 11, 19, 16, 13], [2, 3, 4, 18, 16], [1, 2, 15, 18, 13, 14, 19], [5, 6, 7, 12, 18], [4, 5, 17, 12, 13, 16, 15], [0, 1, 16, 14, 11]]
theorem checkedRing332_4814 : ReverseStar.ringCheck adjRow332 orders332_4814 = true := by decide +kernel
noncomputable def orders333_4815 : Rules.Star.Rows := [[9, 10, 19, 15, 14], [4, 5, 15, 19, 18, 16, 17], [7, 8, 9, 12, 15], [5, 6, 7, 14, 12, 19, 13], [1, 2, 17, 13, 18], [2, 3, 4, 13, 16], [0, 1, 16, 13, 19, 11], [10, 11, 18, 13, 15, 12]]
theorem checkedRing333_4815 : ReverseStar.ringCheck adjRow333 orders333_4815 = true := by decide +kernel
noncomputable def orders334_4816 : Rules.Star.Rows := [[1, 2, 3, 17, 13, 14, 19], [8, 15, 14, 12, 17, 16], [10, 11, 19, 12, 13, 15], [8, 9, 10, 14, 13], [7, 8, 13, 17, 18], [3, 4, 5, 18, 16, 13, 12], [5, 6, 7, 16, 17], [0, 1, 12, 14, 11]]
theorem checkedRing334_4816 : ReverseStar.ringCheck adjRow334 orders334_4816 = true := by decide +kernel
noncomputable def orders335_4817 : Rules.Star.Rows := [[7, 8, 9, 16, 18, 17], [2, 3, 4, 14, 18], [4, 5, 17, 18, 13], [1, 2, 18, 16, 19], [9, 10, 11, 19, 15, 18, 12], [5, 6, 7, 12, 18, 14], [2, 13, 14, 17, 12, 16, 15], [0, 1, 15, 16, 11]]
theorem checkedRing335_4817 : ReverseStar.ringCheck adjRow335 orders335_4817 = true := by decide +kernel
noncomputable def orders336_4818 : Rules.Star.Rows := [[8, 14, 13, 19, 18, 15, 16], [10, 11, 19, 12, 14], [8, 9, 10, 13, 12], [5, 6, 16, 12, 18, 17], [6, 7, 8, 12, 15], [3, 4, 5, 15, 18], [1, 2, 3, 17, 15, 12, 19], [0, 1, 18, 12, 13, 11]]
theorem checkedRing336_4818 : ReverseStar.ringCheck adjRow336 orders336_4818 = true := by decide +kernel
noncomputable def orders337_4819 : Rules.Star.Rows := [[8, 9, 10, 17, 14, 13], [7, 8, 12, 14, 15], [4, 5, 15, 13, 12, 17, 16], [5, 6, 7, 13, 14], [2, 3, 4, 14, 17, 18], [10, 11, 19, 18, 16, 14, 12], [1, 2, 16, 17, 19], [0, 1, 18, 17, 11]]
theorem checkedRing337_4819 : ReverseStar.ringCheck adjRow337 orders337_4819 = true := by decide +kernel
noncomputable def orders338_4820 : Rules.Star.Rows := [[5, 6, 15, 16, 14], [10, 11, 17, 16, 15, 19], [3, 4, 5, 12, 16], [6, 7, 8, 19, 13, 16, 12], [3, 14, 12, 15, 13, 17, 18], [0, 1, 18, 16, 13, 11], [1, 2, 3, 16, 17], [8, 9, 10, 13, 15]]
theorem checkedRing338_4820 : ReverseStar.ringCheck adjRow338 orders338_4820 = true := by decide +kernel
noncomputable def orders339_4821 : Rules.Star.Rows := [[5, 6, 7, 17, 18], [8, 9, 10, 19, 14, 18, 17], [3, 18, 13, 19, 15, 16], [0, 1, 16, 14, 19, 11], [1, 2, 3, 14, 15], [7, 8, 13, 18, 12], [3, 4, 5, 12, 17, 13, 14], [10, 11, 15, 14, 13]]
theorem checkedRing339_4821 : ReverseStar.ringCheck adjRow339 orders339_4821 = true := by decide +kernel
noncomputable def orders340_4822 : Rules.Star.Rows := [[3, 4, 17, 16, 18, 13, 14], [1, 14, 12, 18, 15, 19], [1, 2, 3, 12, 13], [9, 10, 11, 19, 13, 18], [6, 7, 18, 12, 17], [4, 5, 6, 16, 12], [7, 8, 9, 15, 13, 12, 16], [0, 1, 13, 15, 11]]
theorem checkedRing340_4822 : ReverseStar.ringCheck adjRow340 orders340_4822 = true := by decide +kernel
noncomputable def orders341_4823 : Rules.Star.Rows := [[2, 3, 4, 17, 16, 18, 14], [8, 9, 10, 15, 18], [1, 2, 12, 18, 15, 19], [10, 11, 19, 14, 18, 13], [6, 7, 18, 12, 17], [4, 5, 6, 16, 12], [7, 8, 13, 15, 14, 12, 16], [0, 1, 14, 15, 11]]
theorem checkedRing341_4823 : ReverseStar.ringCheck adjRow341 orders341_4823 = true := by decide +kernel
noncomputable def orders342_4824 : Rules.Star.Rows := [[1, 2, 3, 19, 18], [5, 6, 7, 14, 15, 17], [7, 8, 9, 15, 13], [9, 10, 16, 17, 13, 14], [10, 11, 18, 17, 15], [4, 5, 13, 15, 16, 18, 19], [0, 1, 12, 19, 17, 16, 11], [3, 4, 17, 18, 12]]
theorem checkedRing342_4824 : ReverseStar.ringCheck adjRow342 orders342_4824 = true := by decide +kernel
noncomputable def orders343_4825 : Rules.Star.Rows := [[2, 14, 13, 18, 17, 15, 16], [4, 5, 6, 18, 12, 14], [2, 3, 4, 13, 12], [9, 10, 11, 19, 16, 12, 17], [1, 2, 12, 15, 19], [7, 8, 9, 15, 12, 18], [6, 7, 17, 12, 13], [0, 1, 16, 15, 11]]
theorem checkedRing343_4825 : ReverseStar.ringCheck adjRow343 orders343_4825 = true := by decide +kernel
noncomputable def orders344_4826 : Rules.Star.Rows := [[4, 5, 6, 17, 16, 13, 14], [9, 15, 19, 18, 14, 12, 16], [3, 4, 12, 13, 18], [9, 10, 11, 19, 13], [8, 9, 13, 12, 17], [6, 7, 8, 16, 12], [1, 2, 3, 14, 13, 19], [0, 1, 18, 13, 15, 11]]
theorem checkedRing344_4826 : ReverseStar.ringCheck adjRow344 orders344_4826 = true := by decide +kernel
noncomputable def orders345_4827 : Rules.Star.Rows := [[7, 8, 9, 13, 16], [9, 15, 19, 14, 16, 12], [3, 4, 18, 16, 13, 19, 17], [9, 10, 11, 19, 13], [6, 7, 12, 13, 14, 18], [1, 2, 3, 14, 19], [4, 5, 6, 16, 14], [0, 1, 17, 14, 13, 15, 11]]
theorem checkedRing345_4827 : ReverseStar.ringCheck adjRow345 orders345_4827 = true := by decide +kernel
noncomputable def orders346_4828 : Rules.Star.Rows := [[4, 5, 6, 15, 16, 13], [3, 4, 12, 16, 17], [8, 9, 10, 18, 16], [6, 7, 8, 16, 12], [8, 14, 18, 17, 13, 12, 15], [1, 2, 3, 13, 16, 18, 19], [10, 11, 19, 17, 16, 14], [0, 1, 17, 18, 11]]
theorem checkedRing346_4828 : ReverseStar.ringCheck adjRow346 orders346_4828 = true := by decide +kernel
noncomputable def orders347_4829 : Rules.Star.Rows := [[3, 4, 5, 17, 13, 15], [7, 16, 18, 14, 15, 12, 17], [1, 2, 15, 13, 18, 19], [2, 3, 12, 13, 14], [7, 8, 9, 18, 13], [5, 6, 7, 13, 12], [9, 10, 11, 19, 14, 13, 16], [0, 1, 14, 18, 11]]
theorem checkedRing347_4829 : ReverseStar.ringCheck adjRow347 orders347_4829 = true := by decide +kernel
noncomputable def orders348_4830 : Rules.Star.Rows := [[6, 7, 8, 15, 12], [4, 5, 6, 11, 15, 17, 16], [1, 2, 3, 16, 14], [0, 1, 13, 16, 19, 10], [8, 9, 18, 17, 12, 11], [3, 4, 12, 17, 19, 14, 13], [12, 15, 18, 19, 16], [9, 10, 19, 17, 15], [10, 14, 16, 17, 18]]
theorem checkedRing348_4830 : ReverseStar.ringCheck adjRow348 orders348_4830 = true := by decide +kernel
noncomputable def orders349_4831 : Rules.Star.Rows := [[7, 8, 18, 13, 15, 12, 17], [3, 4, 5, 17, 11, 15, 16], [1, 14, 15, 11, 18, 19], [1, 2, 16, 15, 13], [11, 13, 14, 16, 12], [2, 3, 12, 15, 14], [5, 6, 7, 11, 12], [8, 9, 10, 19, 13, 11], [0, 1, 13, 18, 10]]
theorem checkedRing349_4831 : ReverseStar.ringCheck adjRow349 orders349_4831 = true := by decide +kernel
noncomputable def orders350_4832 : Rules.Star.Rows := [[8, 9, 10, 12, 18, 13], [0, 1, 16, 17, 18, 11, 10], [7, 8, 11, 18, 19], [3, 4, 5, 15, 17], [5, 6, 7, 19, 17, 14], [1, 2, 3, 17, 12], [3, 14, 15, 19, 18, 12, 16], [11, 12, 17, 19, 13], [7, 13, 18, 17, 15]]
theorem checkedRing350_4832 : ReverseStar.ringCheck adjRow350 orders350_4832 = true := by decide +kernel
noncomputable def orders351_4833 : Rules.Star.Rows := [[7, 8, 9, 14, 13, 12], [5, 6, 7, 11, 13], [5, 12, 11, 14, 15, 18, 16], [9, 10, 15, 13, 11], [0, 1, 19, 18, 13, 14, 10], [3, 4, 5, 13, 18, 17], [2, 3, 16, 18, 19], [13, 15, 19, 17, 16], [1, 2, 17, 18, 15]]
theorem checkedRing351_4833 : ReverseStar.ringCheck adjRow351 orders351_4833 = true := by decide +kernel
noncomputable def orders352_4834 : Rules.Star.Rows := [[0, 1, 16, 13, 12, 18, 10], [5, 14, 17, 18, 11, 13, 19], [11, 16, 15, 19, 12], [5, 6, 7, 17, 12], [3, 4, 19, 13, 16], [1, 2, 3, 15, 13, 11], [7, 8, 9, 18, 12, 14], [9, 10, 11, 12, 17], [4, 5, 12, 13, 15]]
theorem checkedRing352_4834 : ReverseStar.ringCheck adjRow352 orders352_4834 = true := by decide +kernel
noncomputable def orders353_4835 : Rules.Star.Rows := [[5, 6, 13, 19, 18, 14, 16], [6, 7, 8, 19, 12], [1, 2, 3, 16, 12, 18], [1, 18, 19, 17, 20], [3, 4, 5, 12, 14], [9, 10, 11, 20, 15, 19], [1, 14, 12, 19, 15], [8, 9, 17, 15, 18, 12, 13], [0, 1, 15, 17, 11]]
theorem checkedRing353_4835 : ReverseStar.ringCheck adjRow353 orders353_4835 = true := by decide +kernel
noncomputable def orders354_4836 : Rules.Star.Rows := [[1, 18, 13, 17, 19], [4, 15, 14, 17, 12, 18, 20], [8, 9, 17, 13, 15, 16], [4, 5, 6, 16, 14, 13], [6, 7, 8, 14, 15], [9, 10, 11, 19, 12, 13, 14], [1, 2, 20, 13, 12], [0, 1, 12, 17, 11], [2, 3, 4, 13, 18]]
theorem checkedRing354_4836 : ReverseStar.ringCheck adjRow354 orders354_4836 = true := by decide +kernel
noncomputable def orders355_4837 : Rules.Star.Rows := [[3, 4, 17, 15, 16, 14, 19], [5, 6, 7, 15, 17], [10, 11, 18, 19, 12, 16, 20], [7, 16, 12, 17, 13], [7, 8, 20, 14, 12, 15], [4, 5, 13, 15, 12], [0, 1, 19, 14, 11], [1, 2, 3, 12, 14, 18], [8, 9, 10, 14, 16]]
theorem checkedRing355_4837 : ReverseStar.ringCheck adjRow355 orders355_4837 = true := by decide +kernel
noncomputable def orders356_4838 : Rules.Star.Rows := [[3, 4, 14, 18, 19, 17, 16], [6, 7, 8, 18, 14, 15], [4, 15, 13, 18, 12], [4, 5, 6, 13, 14], [1, 2, 3, 12, 17], [0, 1, 16, 12, 19, 11], [8, 9, 20, 19, 12, 14, 13], [11, 17, 12, 18, 20], [9, 10, 11, 19, 18]]
theorem checkedRing356_4838 : ReverseStar.ringCheck adjRow356 orders356_4838 = true := by decide +kernel
noncomputable def orders357_4839 : Rules.Star.Rows := [[7, 8, 9, 13, 17], [9, 14, 16, 17, 12], [9, 10, 11, 20, 16, 13], [5, 6, 7, 17, 18], [1, 2, 19, 17, 13, 14, 20], [7, 12, 13, 16, 19, 18, 15], [3, 4, 5, 15, 17, 19], [2, 3, 18, 17, 16], [0, 1, 16, 14, 11]]
theorem checkedRing357_4839 : ReverseStar.ringCheck adjRow357 orders357_4839 = true := by decide +kernel
noncomputable def orders358_4840 : Rules.Star.Rows := [[6, 7, 14, 18, 19], [1, 2, 18, 14, 16, 15, 17], [7, 20, 16, 13, 18, 12], [9, 10, 11, 17, 13, 16], [9, 15, 13, 14, 20], [0, 1, 13, 15, 11], [2, 3, 4, 19, 12, 14, 13], [4, 5, 6, 12, 18], [7, 8, 9, 16, 14]]
theorem checkedRing358_4840 : ReverseStar.ringCheck adjRow358 orders358_4840 = true := by decide +kernel
noncomputable def orders359_4841 : Rules.Star.Rows := [[6, 7, 8, 14, 13], [4, 5, 6, 12, 14, 16], [8, 19, 16, 13, 12], [1, 2, 3, 16, 17, 18, 20], [3, 4, 13, 14, 19, 17, 15], [10, 18, 15, 16, 19], [10, 11, 20, 15, 17], [8, 9, 10, 17, 16, 14], [0, 1, 15, 18, 11]]
theorem checkedRing359_4841 : ReverseStar.ringCheck adjRow359 orders359_4841 = true := by decide +kernel
noncomputable def orders360_4842 : Rules.Star.Rows := [[4, 5, 6, 18, 13, 15, 14], [8, 9, 15, 12, 18], [3, 4, 12, 15, 16], [9, 19, 17, 16, 14, 12, 13], [1, 2, 3, 14, 15, 17], [1, 16, 15, 19, 20], [6, 7, 8, 13, 12], [9, 10, 11, 20, 17, 15], [0, 1, 17, 19, 11]]
theorem checkedRing360_4842 : ReverseStar.ringCheck adjRow360 orders360_4842 = true := by decide +kernel
noncomputable def orders361_4843 : Rules.Star.Rows := [[3, 4, 5, 17, 14], [9, 10, 15, 20, 14, 17, 19], [1, 2, 3, 12, 17, 13, 20], [10, 11, 18, 20, 13], [5, 6, 7, 19, 17], [5, 16, 19, 13, 14, 12], [0, 1, 20, 15, 11], [7, 8, 9, 13, 17, 16], [1, 14, 13, 15, 18]]
theorem checkedRing361_4843 : ReverseStar.ringCheck adjRow361 orders361_4843 = true := by decide +kernel
noncomputable def orders362_4844 : Rules.Star.Rows := [[10, 11, 20, 17, 19, 18], [1, 2, 3, 16, 14, 19, 17], [6, 7, 19, 13, 16, 15], [4, 5, 6, 14, 16], [3, 4, 15, 14, 13], [1, 13, 19, 12, 20], [8, 9, 10, 12, 19], [7, 8, 18, 12, 17, 13, 14], [0, 1, 17, 12, 11]]
theorem checkedRing362_4844 : ReverseStar.ringCheck adjRow362 orders362_4844 = true := by decide +kernel
noncomputable def orders363_4845 : Rules.Star.Rows := [[6, 7, 17, 16, 13, 14, 15], [1, 2, 3, 14, 12, 16], [3, 4, 15, 12, 13], [4, 5, 6, 12, 14], [0, 1, 13, 12, 17, 20, 11], [7, 8, 18, 20, 16, 12], [8, 9, 19, 20, 17], [9, 10, 11, 20, 18], [11, 16, 17, 18, 19]]
theorem checkedRing363_4845 : ReverseStar.ringCheck adjRow363 orders363_4845 = true := by decide +kernel
noncomputable def orders364_4846 : Rules.Star.Rows := [[1, 2, 19, 15, 20], [7, 8, 9, 15, 19, 18, 17], [3, 4, 5, 16, 17, 18], [9, 10, 11, 20, 12, 19, 13], [5, 6, 7, 17, 14], [7, 13, 18, 14, 16], [2, 3, 14, 17, 13, 19], [2, 18, 13, 15, 12], [0, 1, 12, 15, 11]]
theorem checkedRing364_4846 : ReverseStar.ringCheck adjRow364 orders364_4846 = true := by decide +kernel
noncomputable def orders365_4847 : Rules.Star.Rows := [[3, 4, 5, 13, 14], [5, 6, 15, 14, 12], [1, 2, 3, 12, 13, 15, 17], [6, 7, 16, 17, 14, 13], [7, 8, 18, 19, 17, 15], [0, 1, 14, 15, 16, 19, 11], [8, 9, 20, 19, 16], [11, 17, 16, 18, 20], [9, 10, 11, 19, 18]]
theorem checkedRing365_4847 : ReverseStar.ringCheck adjRow365 orders365_4847 = true := by decide +kernel
noncomputable def orders366_4848 : Rules.Star.Rows := [[1, 2, 19, 15, 14, 13, 18], [9, 10, 20, 18, 12, 14], [7, 8, 9, 13, 12, 15, 16], [4, 5, 16, 14, 12, 19], [5, 6, 7, 14, 15], [0, 1, 18, 20, 11], [1, 12, 13, 20, 17], [2, 3, 4, 15, 12], [10, 11, 17, 18, 13]]
theorem checkedRing366_4848 : ReverseStar.ringCheck adjRow366 orders366_4848 = true := by decide +kernel
noncomputable def orders367_4849 : Rules.Star.Rows := [[10, 13, 17, 14, 15], [8, 17, 12, 10, 9], [4, 16, 15, 12, 17, 20, 5], [10, 12, 14, 16, 19, 18, 11], [3, 19, 15, 14, 4], [7, 20, 14, 12, 13, 8], [0, 11, 15, 19, 1], [1, 18, 15, 16, 3, 2], [5, 14, 17, 7, 6]]
theorem checkedRing367_4849 : ReverseStar.ringCheck adjRow367 orders367_4849 = true := by decide +kernel
noncomputable def orders368_4850 : Rules.Star.Rows := [[1, 2, 3, 14, 13, 15, 20], [5, 6, 17, 15, 12, 14], [3, 4, 5, 13, 12], [10, 11, 20, 12, 13, 17, 16], [10, 15, 17, 19, 18], [6, 7, 19, 16, 15, 13], [8, 9, 10, 16, 19], [7, 8, 18, 16, 17], [0, 1, 12, 15, 11]]
theorem checkedRing368_4850 : ReverseStar.ringCheck adjRow368 orders368_4850 = true := by decide +kernel
noncomputable def orders369_4851 : Rules.Star.Rows := [[10, 11, 13, 14, 15], [0, 1, 19, 17, 14, 12, 11], [5, 6, 20, 15, 12, 13, 17], [9, 10, 12, 14, 20, 18], [3, 4, 5, 17, 19], [5, 14, 13, 19, 16], [7, 8, 9, 15, 20], [1, 2, 3, 16, 17, 13], [6, 7, 18, 15, 14]]
theorem checkedRing369_4851 : ReverseStar.ringCheck adjRow369 orders369_4851 = true := by decide +kernel
noncomputable def orders370_4852 : Rules.Star.Rows := [[3, 15, 14, 16, 13, 20, 18], [6, 20, 12, 16, 8, 7], [9, 16, 12, 15, 19, 11, 10], [3, 17, 19, 14, 12], [8, 13, 12, 14, 9], [1, 19, 15, 3, 2], [3, 12, 20, 5, 4], [0, 11, 14, 15, 17, 1], [5, 18, 12, 13, 6]]
theorem checkedRing370_4852 : ReverseStar.ringCheck adjRow370 orders370_4852 = true := by decide +kernel
noncomputable def orders371_4853 : Rules.Star.Rows := [[8, 13, 17, 20, 15, 14, 19], [8, 9, 10, 17, 12], [4, 5, 6, 19, 12, 15, 18], [1, 16, 18, 14, 12, 20], [1, 2, 3, 18, 15], [10, 11, 20, 12, 13], [3, 4, 14, 15, 16], [6, 7, 8, 12, 14], [0, 1, 15, 12, 17, 11]]
theorem checkedRing371_4853 : ReverseStar.ringCheck adjRow371 orders371_4853 = true := by decide +kernel
noncomputable def orders372_4854 : Rules.Star.Rows := [[5, 6, 7, 13, 19, 14, 16], [7, 8, 18, 19, 12], [1, 2, 15, 16, 12, 19], [2, 3, 4, 16, 14], [4, 5, 12, 14, 15], [9, 10, 11, 20, 19, 18], [8, 9, 17, 19, 13], [1, 14, 12, 13, 18, 17, 20], [0, 1, 19, 17, 11]]
theorem checkedRing372_4854 : ReverseStar.ringCheck adjRow372 orders372_4854 = true := by decide +kernel
noncomputable def orders373_4855 : Rules.Star.Rows := [[8, 9, 10, 13, 15], [10, 17, 18, 16, 14, 15, 12], [5, 6, 7, 15, 13, 16], [7, 8, 12, 13, 14], [4, 5, 14, 13, 18], [10, 11, 20, 19, 18, 13], [2, 3, 4, 16, 13, 17, 19], [1, 2, 18, 17, 20], [0, 1, 19, 17, 11]]
theorem checkedRing373_4855 : ReverseStar.ringCheck adjRow373 orders373_4855 = true := by decide +kernel
noncomputable def orders374_4856 : Rules.Star.Rows := [[5, 6, 7, 19, 13, 15, 16], [1, 15, 12, 19, 18], [8, 9, 10, 17, 19], [1, 2, 20, 16, 12, 13], [4, 5, 12, 15, 20], [10, 11, 18, 19, 14], [0, 1, 13, 19, 17, 11], [7, 8, 14, 17, 18, 13, 12], [2, 3, 4, 16, 15]]
theorem checkedRing374_4856 : ReverseStar.ringCheck adjRow374 orders374_4856 = true := by decide +kernel
noncomputable def orders375_4857 : Rules.Star.Rows := [[5, 6, 16, 18, 13], [4, 5, 12, 18, 19, 14, 15], [1, 17, 15, 13, 19, 20], [3, 4, 13, 14, 17], [6, 7, 8, 18, 12], [1, 2, 3, 15, 14], [8, 9, 19, 13, 12, 16], [9, 10, 11, 20, 14, 13, 18], [0, 1, 14, 19, 11]]
theorem checkedRing375_4857 : ReverseStar.ringCheck adjRow375 orders375_4857 = true := by decide +kernel
noncomputable def orders376_4858 : Rules.Star.Rows := [[1, 2, 15, 18, 14, 16, 20], [4, 5, 6, 19, 17], [8, 9, 10, 16, 12, 18], [2, 3, 17, 18, 12], [10, 11, 20, 12, 14], [3, 4, 13, 19, 18, 15], [7, 8, 14, 12, 15, 17, 19], [6, 7, 18, 17, 13], [0, 1, 12, 16, 11]]
theorem checkedRing376_4858 : ReverseStar.ringCheck adjRow376 orders376_4858 = true := by decide +kernel
noncomputable def orders377_4859 : Rules.Star.Rows := [[1, 2, 17, 18, 20], [8, 9, 18, 17, 19, 15, 14], [6, 7, 8, 13, 15, 16], [3, 4, 16, 14, 13, 19], [4, 5, 6, 14, 15], [2, 19, 13, 18, 12], [9, 10, 11, 20, 12, 17, 13], [2, 3, 15, 13, 17], [0, 1, 12, 18, 11]]
theorem checkedRing377_4859 : ReverseStar.ringCheck adjRow377 orders377_4859 = true := by decide +kernel
noncomputable def orders378_4860 : Rules.Star.Rows := [[4, 5, 6, 16, 19, 13], [2, 3, 4, 12, 19], [7, 8, 9, 15, 17, 19, 16], [9, 10, 11, 20, 18, 17, 14], [6, 7, 14, 19, 12], [2, 19, 14, 15, 18], [1, 2, 17, 15, 20], [2, 13, 12, 16, 14, 17], [0, 1, 18, 15, 11]]
theorem checkedRing378_4860 : ReverseStar.ringCheck adjRow378 orders378_4860 = true := by decide +kernel
noncomputable def orders379_4861 : Rules.Star.Rows := [[7, 8, 9, 15, 16], [2, 3, 4, 17, 15, 18], [9, 10, 11, 20, 19, 18, 15], [9, 14, 18, 13, 17, 16, 12], [5, 6, 7, 12, 15, 17], [4, 5, 16, 15, 13], [2, 13, 15, 14, 19], [1, 2, 18, 14, 20], [0, 1, 19, 14, 11]]
theorem checkedRing379_4861 : ReverseStar.ringCheck adjRow379 orders379_4861 = true := by decide +kernel
noncomputable def orders380_4862 : Rules.Star.Rows := [[7, 8, 20, 17, 15, 13], [6, 7, 12, 15, 16], [3, 4, 5, 16, 15], [3, 14, 16, 13, 12, 17, 19], [5, 6, 13, 15, 14], [10, 11, 18, 19, 15, 12, 20], [0, 1, 19, 17, 11], [1, 2, 3, 15, 17, 18], [8, 9, 10, 17, 12]]
theorem checkedRing380_4862 : ReverseStar.ringCheck adjRow380 orders380_4862 = true := by decide +kernel
noncomputable def orders381_4863 : Rules.Star.Rows := [[6, 7, 19, 13, 18], [2, 3, 16, 18, 12, 19, 15], [8, 9, 17, 15, 19], [1, 2, 13, 19, 14, 17, 20], [3, 4, 5, 18, 13], [9, 10, 11, 20, 15, 14], [5, 6, 12, 13, 16], [7, 8, 14, 15, 13, 12], [0, 1, 15, 17, 11]]
theorem checkedRing381_4863 : ReverseStar.ringCheck adjRow381 orders381_4863 = true := by decide +kernel
noncomputable def orders382_4864 : Rules.Star.Rows := [[7, 8, 9, 13, 15], [9, 10, 14, 15, 12], [10, 11, 17, 15, 13], [7, 12, 13, 14, 17, 19, 16], [5, 6, 7, 15, 19], [11, 20, 18, 19, 15, 14], [1, 2, 3, 19, 17, 20], [3, 4, 5, 16, 15, 17, 18], [0, 1, 18, 17, 11]]
theorem checkedRing382_4864 : ReverseStar.ringCheck adjRow382 orders382_4864 = true := by decide +kernel
end DFlat.Cartwheel.Cover
