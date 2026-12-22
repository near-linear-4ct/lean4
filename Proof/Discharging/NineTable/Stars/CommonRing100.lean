import ReverseStar
import AdjProbeRows100
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders6400_59 : Rules.Star.Rows := [[3, 4, 5, 17, 18, 19, 15, 16], [1, 16, 14, 19, 22], [1, 2, 3, 14, 15], [5, 6, 20, 18, 14], [8, 9, 21, 19, 14, 17, 20], [11, 23, 22, 15, 14, 18, 21], [6, 7, 8, 18, 17], [9, 10, 11, 19, 18], [0, 1, 15, 19, 23, 13], [11, 12, 13, 22, 19]]
theorem checkedRing6400_59 : ReverseStar.ringCheck adjRow6400 orders6400_59 = true := by decide +kernel
noncomputable def orders6409_60 : Rules.Star.Rows := [[4, 5, 6, 16, 15, 19, 18, 17], [8, 9, 19, 14, 16], [6, 7, 8, 15, 14], [3, 4, 14, 18, 20], [1, 20, 17, 14, 19, 21, 22], [9, 10, 23, 21, 18, 14, 15], [1, 2, 3, 17, 18], [12, 13, 22, 18, 19, 23], [0, 1, 18, 21, 13], [10, 11, 12, 21, 19]]
theorem checkedRing6409_60 : ReverseStar.ringCheck adjRow6409 orders6409_60 = true := by decide +kernel
noncomputable def orders6418_61 : Rules.Star.Rows := [[5, 6, 7, 16, 15, 19, 18, 17], [9, 10, 19, 14, 16], [7, 8, 9, 15, 14], [3, 4, 5, 14, 18], [3, 17, 14, 19, 20, 22, 21], [10, 11, 23, 20, 18, 14, 15], [13, 22, 18, 19, 23], [1, 2, 3, 18, 22], [0, 1, 21, 18, 20, 13], [11, 12, 13, 20, 19]]
theorem checkedRing6418_61 : ReverseStar.ringCheck adjRow6418 orders6418_61 = true := by decide +kernel
noncomputable def orders6420_62 : Rules.Star.Rows := [[4, 5, 6, 18, 19, 15, 16, 17], [1, 16, 14, 19, 21], [1, 2, 17, 14, 15], [2, 3, 4, 14, 16], [6, 7, 8, 22, 20, 19, 14], [11, 23, 21, 15, 14, 18, 20], [10, 11, 19, 18, 22], [0, 1, 15, 19, 23, 13], [8, 9, 10, 20, 18], [11, 12, 13, 21, 19]]
theorem checkedRing6420_62 : ReverseStar.ringCheck adjRow6420 orders6420_62 = true := by decide +kernel
noncomputable def orders6446_63 : Rules.Star.Rows := [[11, 12, 18, 17, 15, 20, 21], [7, 8, 20, 14, 17, 16, 22], [2, 3, 24, 23, 22, 15, 17, 19], [0, 19, 16, 15, 14, 18], [0, 17, 14, 12, 13], [0, 1, 2, 16, 17], [8, 9, 21, 14, 15], [9, 10, 11, 14, 20], [6, 7, 15, 16, 23], [5, 6, 22, 16, 24], [3, 4, 5, 23, 16]]
theorem checkedRing6446_63 : ReverseStar.ringCheck adjRow6446 orders6446_63 = true := by decide +kernel
noncomputable def orders6449_64 : Rules.Star.Rows := [[2, 3, 24, 23, 22, 15, 21], [0, 21, 14, 22, 16, 18, 13], [8, 9, 20, 19, 18, 15, 22, 17], [6, 7, 8, 16, 22], [12, 13, 15, 16, 19], [11, 12, 18, 16, 20], [9, 10, 11, 19, 16], [0, 1, 2, 14, 15], [6, 17, 16, 15, 14, 23], [5, 6, 22, 14, 24], [3, 4, 5, 23, 14]]
theorem checkedRing6449_64 : ReverseStar.ringCheck adjRow6449 orders6449_64 = true := by decide +kernel
noncomputable def orders6451_65 : Rules.Star.Rows := [[6, 7, 8, 16, 15, 19, 18, 17], [11, 19, 14, 16, 20], [8, 9, 20, 15, 14], [4, 5, 6, 14, 18], [3, 4, 17, 14, 19, 21, 22], [11, 24, 23, 21, 18, 14, 15], [9, 10, 11, 15, 16], [1, 22, 18, 19, 23], [1, 2, 3, 18, 21], [0, 1, 21, 19, 24, 13], [11, 12, 13, 23, 19]]
theorem checkedRing6451_65 : ReverseStar.ringCheck adjRow6451 orders6451_65 = true := by decide +kernel
noncomputable def orders6458_66 : Rules.Star.Rows := [[2, 3, 19, 17, 16, 15, 20, 18], [7, 21, 20, 14, 16], [6, 7, 15, 14, 17], [5, 6, 16, 14, 19], [0, 1, 2, 14, 20], [3, 4, 5, 17, 14], [0, 18, 14, 15, 21, 22, 13], [7, 8, 23, 24, 22, 20, 15], [12, 13, 20, 21, 24], [8, 9, 10, 24, 21], [10, 11, 12, 22, 21, 23]]
theorem checkedRing6458_66 : ReverseStar.ringCheck adjRow6458 orders6458_66 = true := by decide +kernel
noncomputable def orders6401_67 : Rules.Star.Rows := [[5, 6, 7, 18, 16, 15, 17, 19], [13, 22, 17, 14, 16, 20], [9, 10, 21, 20, 15, 14, 18], [2, 3, 19, 14, 15, 22, 23], [7, 8, 9, 16, 14], [3, 4, 5, 14, 17], [12, 13, 15, 16, 21], [10, 11, 12, 20, 16], [0, 23, 17, 15, 13], [0, 1, 2, 17, 22]]
theorem checkedRing6401_67 : ReverseStar.ringCheck adjRow6401 orders6401_67 = true := by decide +kernel
noncomputable def orders6402_68 : Rules.Star.Rows := [[2, 3, 4, 17, 16, 15, 19, 18], [8, 9, 19, 14, 16], [8, 15, 14, 17, 20], [4, 5, 6, 20, 16, 14], [1, 2, 14, 19, 21, 23, 22], [9, 10, 11, 21, 18, 14, 15], [6, 7, 8, 16, 17], [11, 12, 23, 18, 19], [0, 1, 18, 23, 13], [12, 13, 22, 18, 21]]
theorem checkedRing6402_68 : ReverseStar.ringCheck adjRow6402 orders6402_68 = true := by decide +kernel
noncomputable def orders6403_69 : Rules.Star.Rows := [[8, 9, 19, 20, 15, 16, 17, 18], [1, 2, 16, 14, 20], [2, 3, 17, 14, 15], [3, 4, 5, 21, 18, 14, 16], [7, 8, 14, 17, 21], [9, 10, 23, 22, 20, 14], [0, 1, 15, 14, 19, 22, 13], [5, 6, 7, 18, 17], [12, 13, 20, 19, 23], [10, 11, 12, 22, 19]]
theorem checkedRing6403_69 : ReverseStar.ringCheck adjRow6403 orders6403_69 = true := by decide +kernel
noncomputable def orders6404_70 : Rules.Star.Rows := [[4, 5, 6, 17, 16, 19, 20], [10, 11, 12, 22, 21, 16, 18], [8, 18, 15, 21, 23, 19, 14, 17], [6, 7, 8, 16, 14], [8, 9, 10, 15, 16], [2, 20, 14, 16, 23], [2, 3, 4, 14, 19], [0, 23, 16, 15, 22], [0, 21, 15, 12, 13], [0, 1, 2, 19, 16, 21]]
theorem checkedRing6404_70 : ReverseStar.ringCheck adjRow6404 orders6404_70 = true := by decide +kernel
noncomputable def orders6405_71 : Rules.Star.Rows := [[2, 3, 4, 15, 19, 18, 17, 16], [4, 5, 22, 19, 14], [1, 2, 14, 17, 20], [11, 23, 20, 16, 14, 18, 21], [9, 21, 17, 14, 19], [7, 8, 9, 18, 14, 15, 22], [0, 1, 16, 17, 23, 13], [9, 10, 11, 17, 18], [5, 6, 7, 19, 15], [11, 12, 13, 20, 17]]
theorem checkedRing6405_71 : ReverseStar.ringCheck adjRow6405 orders6405_71 = true := by decide +kernel
noncomputable def orders6406_72 : Rules.Star.Rows := [[5, 6, 15, 16, 17, 18, 19, 20], [6, 7, 8, 16, 14], [8, 9, 17, 14, 15], [9, 10, 23, 21, 18, 14, 16], [0, 1, 19, 14, 17, 21, 13], [1, 22, 20, 14, 18], [3, 4, 5, 14, 19, 22], [12, 13, 18, 17, 23], [1, 2, 3, 20, 19], [10, 11, 12, 21, 17]]
theorem checkedRing6406_72 : ReverseStar.ringCheck adjRow6406 orders6406_72 = true := by decide +kernel
noncomputable def orders6407_73 : Rules.Star.Rows := [[1, 2, 3, 15, 16, 17, 18, 19], [3, 4, 5, 16, 14], [5, 20, 17, 14, 15], [8, 9, 18, 14, 16, 20, 22], [9, 10, 23, 21, 19, 14, 17], [0, 1, 14, 18, 21, 13], [5, 6, 22, 17, 16], [12, 13, 19, 18, 23], [6, 7, 8, 17, 20], [10, 11, 12, 21, 18]]
theorem checkedRing6407_73 : ReverseStar.ringCheck adjRow6407 orders6407_73 = true := by decide +kernel
noncomputable def orders6408_74 : Rules.Star.Rows := [[0, 1, 16, 17, 18, 19, 15, 13], [12, 13, 14, 19, 22], [1, 2, 20, 17, 14], [4, 5, 21, 18, 14, 16, 20], [7, 8, 19, 14, 17, 21], [8, 9, 23, 22, 15, 14, 18], [2, 3, 4, 17, 16], [5, 6, 7, 18, 17], [11, 12, 15, 19, 23], [9, 10, 11, 22, 19]]
theorem checkedRing6408_74 : ReverseStar.ringCheck adjRow6408 orders6408_74 = true := by decide +kernel
noncomputable def orders6410_75 : Rules.Star.Rows := [[5, 6, 20, 19, 18, 17, 16, 15], [3, 4, 5, 14, 16], [2, 3, 15, 14, 17], [1, 2, 16, 14, 18, 21, 22], [9, 10, 23, 21, 17, 14, 19], [8, 9, 18, 14, 20], [6, 7, 8, 19, 14], [12, 13, 22, 17, 18, 23], [0, 1, 17, 21, 13], [10, 11, 12, 21, 18]]
theorem checkedRing6410_75 : ReverseStar.ringCheck adjRow6410 orders6410_75 = true := by decide +kernel
noncomputable def orders6411_76 : Rules.Star.Rows := [[6, 7, 20, 19, 18, 17, 16, 15], [4, 5, 6, 14, 16], [3, 4, 15, 14, 17], [3, 16, 14, 18, 21], [0, 1, 21, 17, 14, 19, 13], [12, 13, 18, 14, 20, 22], [7, 8, 9, 23, 22, 19, 14], [1, 2, 3, 17, 18], [11, 12, 19, 20, 23], [9, 10, 11, 22, 20]]
theorem checkedRing6411_76 : ReverseStar.ringCheck adjRow6411 orders6411_76 = true := by decide +kernel
noncomputable def orders6412_77 : Rules.Star.Rows := [[4, 5, 18, 17, 16, 15, 20, 19], [12, 13, 20, 14, 16], [11, 12, 15, 14, 17], [10, 11, 16, 14, 18, 21], [5, 6, 7, 23, 21, 17, 14], [3, 4, 14, 20, 22], [0, 1, 22, 19, 14, 15, 13], [9, 10, 17, 18, 23], [1, 2, 3, 19, 20], [7, 8, 9, 21, 18]]
theorem checkedRing6412_77 : ReverseStar.ringCheck adjRow6412 orders6412_77 = true := by decide +kernel
noncomputable def orders6413_78 : Rules.Star.Rows := [[3, 4, 5, 19, 18, 17, 16, 15], [1, 2, 3, 14, 16], [1, 15, 14, 17, 20], [12, 13, 20, 16, 14, 18, 21], [9, 23, 21, 17, 14, 19, 22], [5, 6, 7, 22, 18, 14], [0, 1, 16, 17, 13], [11, 12, 17, 18, 23], [7, 8, 9, 18, 19], [9, 10, 11, 21, 18]]
theorem checkedRing6413_78 : ReverseStar.ringCheck adjRow6413 orders6413_78 = true := by decide +kernel
noncomputable def orders6414_79 : Rules.Star.Rows := [[12, 13, 16, 15, 20, 19, 18, 17], [1, 2, 20, 14, 16], [0, 1, 15, 14, 13], [11, 12, 14, 18, 21], [7, 8, 23, 21, 17, 14, 19], [6, 7, 18, 14, 20, 22], [2, 3, 4, 22, 19, 14, 15], [10, 11, 17, 18, 23], [4, 5, 6, 19, 20], [8, 9, 10, 21, 18]]
theorem checkedRing6414_79 : ReverseStar.ringCheck adjRow6414 orders6414_79 = true := by decide +kernel
noncomputable def orders6415_80 : Rules.Star.Rows := [[0, 1, 15, 16, 17, 18, 19, 13], [1, 2, 20, 16, 14], [5, 6, 17, 14, 15, 20, 22], [6, 7, 8, 18, 14, 16], [8, 9, 23, 21, 19, 14, 17], [12, 13, 14, 18, 21], [2, 3, 22, 16, 15], [11, 12, 19, 18, 23], [3, 4, 5, 16, 20], [9, 10, 11, 21, 18]]
theorem checkedRing6415_80 : ReverseStar.ringCheck adjRow6415 orders6415_80 = true := by decide +kernel
noncomputable def orders6416_81 : Rules.Star.Rows := [[8, 15, 16, 17, 18, 19, 20, 21], [6, 16, 14, 8, 7], [5, 17, 14, 15, 6], [4, 18, 14, 16, 5], [2, 19, 14, 17, 4, 3], [1, 20, 14, 18, 2], [0, 13, 22, 21, 14, 19, 1], [8, 14, 20, 22, 23, 10, 9], [12, 23, 21, 20, 13], [10, 21, 22, 12, 11]]
theorem checkedRing6416_81 : ReverseStar.ringCheck adjRow6416 orders6416_81 = true := by decide +kernel
noncomputable def orders6417_82 : Rules.Star.Rows := [[2, 3, 4, 15, 19, 18, 17, 16], [4, 5, 6, 19, 14], [1, 2, 14, 17, 20], [12, 13, 20, 16, 14, 18, 21], [9, 23, 21, 17, 14, 19, 22], [6, 7, 22, 18, 14, 15], [0, 1, 16, 17, 13], [11, 12, 17, 18, 23], [7, 8, 9, 18, 19], [9, 10, 11, 21, 18]]
theorem checkedRing6417_82 : ReverseStar.ringCheck adjRow6417 orders6417_82 = true := by decide +kernel
noncomputable def orders6419_83 : Rules.Star.Rows := [[12, 13, 18, 19, 20, 15, 16, 17], [6, 7, 16, 14, 20], [7, 8, 23, 21, 17, 14, 15], [11, 12, 14, 16, 21], [0, 1, 19, 14, 13], [1, 2, 3, 22, 20, 14, 18], [5, 6, 15, 14, 19, 22], [10, 11, 17, 16, 23], [3, 4, 5, 20, 19], [8, 9, 10, 21, 16]]
theorem checkedRing6419_83 : ReverseStar.ringCheck adjRow6419 orders6419_83 = true := by decide +kernel
noncomputable def orders6421_84 : Rules.Star.Rows := [[11, 12, 18, 17, 16, 15, 20, 19], [5, 6, 20, 14, 16], [3, 4, 5, 15, 14, 17], [1, 2, 3, 16, 14, 18, 21], [12, 13, 21, 17, 14], [10, 11, 14, 20, 22], [6, 7, 23, 22, 19, 14, 15], [0, 1, 17, 18, 13], [9, 10, 19, 20, 23], [7, 8, 9, 22, 20]]
theorem checkedRing6421_84 : ReverseStar.ringCheck adjRow6421 orders6421_84 = true := by decide +kernel
noncomputable def orders6422_85 : Rules.Star.Rows := [[1, 2, 3, 19, 18, 17, 16, 15], [0, 1, 14, 16, 13], [13, 15, 14, 17, 20], [9, 10, 23, 20, 16, 14, 18], [7, 8, 9, 17, 14, 19, 21], [3, 22, 21, 18, 14], [12, 13, 16, 17, 23], [5, 6, 7, 18, 19, 22], [3, 4, 5, 21, 19], [10, 11, 12, 20, 17]]
theorem checkedRing6422_85 : ReverseStar.ringCheck adjRow6422 orders6422_85 = true := by decide +kernel
noncomputable def orders6423_86 : Rules.Star.Rows := [[4, 5, 6, 16, 15, 19, 18, 17], [8, 9, 19, 14, 16], [6, 7, 8, 15, 14], [3, 4, 14, 18, 20], [13, 22, 20, 17, 14, 19, 21], [9, 10, 23, 21, 18, 14, 15], [1, 2, 3, 17, 18, 22], [12, 13, 18, 19, 23], [0, 1, 20, 18, 13], [10, 11, 12, 21, 19]]
theorem checkedRing6423_86 : ReverseStar.ringCheck adjRow6423 orders6423_86 = true := by decide +kernel
noncomputable def orders6424_87 : Rules.Star.Rows := [[3, 4, 19, 14, 15, 16, 17, 18], [9, 15, 13, 19, 22], [9, 10, 20, 16, 13, 14], [13, 15, 20, 21, 17], [0, 1, 18, 13, 16, 21, 12], [1, 2, 3, 13, 17], [4, 5, 6, 23, 22, 14, 13], [10, 11, 21, 16, 15], [11, 12, 17, 16, 20], [8, 9, 14, 19, 23], [6, 7, 8, 22, 19]]
theorem checkedRing6424_87 : ReverseStar.ringCheck adjRow6424 orders6424_87 = true := by decide +kernel
noncomputable def orders6425_88 : Rules.Star.Rows := [[4, 5, 6, 15, 14, 18, 17, 16], [8, 9, 18, 13, 15], [6, 7, 8, 14, 13], [3, 4, 13, 17, 19, 22, 21], [13, 18, 20, 19, 16], [9, 10, 23, 20, 17, 13, 14], [12, 22, 16, 17, 20], [12, 19, 17, 18, 23], [1, 2, 3, 16, 22], [0, 1, 21, 16, 19, 12], [10, 11, 12, 20, 18]]
theorem checkedRing6425_88 : ReverseStar.ringCheck adjRow6425 orders6425_88 = true := by decide +kernel
noncomputable def orders6426_89 : Rules.Star.Rows := [[7, 8, 18, 16, 15, 19, 20], [10, 11, 23, 22, 15, 16, 17], [1, 2, 21, 19, 13, 16, 14, 22], [13, 18, 17, 14, 15], [9, 10, 14, 16, 18], [8, 9, 17, 16, 13], [4, 5, 20, 13, 15, 21], [5, 6, 7, 13, 19], [2, 3, 4, 19, 15], [0, 1, 15, 14, 23], [0, 22, 14, 11, 12]]
theorem checkedRing6426_89 : ReverseStar.ringCheck adjRow6426 orders6426_89 = true := by decide +kernel
noncomputable def orders6427_90 : Rules.Star.Rows := [[1, 2, 16, 17, 18, 19, 14, 15], [13, 19, 22, 20, 15], [0, 1, 13, 14, 20, 12], [2, 3, 4, 17, 13], [4, 5, 6, 21, 18, 13, 16], [8, 19, 13, 17, 21], [8, 9, 23, 22, 14, 13, 18], [11, 12, 15, 14, 22], [6, 7, 8, 18, 17], [11, 20, 14, 19, 23], [9, 10, 11, 22, 19]]
theorem checkedRing6427_90 : ReverseStar.ringCheck adjRow6427 orders6427_90 = true := by decide +kernel
noncomputable def orders6433_91 : Rules.Star.Rows := [[5, 6, 17, 15, 16, 14, 19, 20], [0, 23, 22, 19, 13, 16, 12], [8, 9, 10, 18, 16, 13, 17], [12, 14, 13, 15, 18], [6, 7, 8, 15, 13], [10, 11, 12, 16, 15], [13, 14, 22, 21, 20], [4, 5, 13, 19, 21], [3, 4, 20, 19, 22], [2, 3, 21, 19, 14, 23], [0, 1, 2, 22, 14]]
theorem checkedRing6433_91 : ReverseStar.ringCheck adjRow6433 orders6433_91 = true := by decide +kernel
noncomputable def orders6434_92 : Rules.Star.Rows := [[6, 7, 8, 19, 14, 16, 15, 20], [11, 12, 17, 16, 13, 19, 22], [1, 2, 21, 20, 13, 16, 18], [13, 14, 17, 18, 15], [0, 18, 16, 14, 12], [0, 1, 15, 16, 17], [8, 9, 22, 14, 13], [5, 6, 13, 15, 21, 23], [2, 3, 23, 20, 15], [9, 10, 11, 14, 19], [3, 4, 5, 20, 21]]
theorem checkedRing6434_92 : ReverseStar.ringCheck adjRow6434 orders6434_92 = true := by decide +kernel
noncomputable def orders6436_93 : Rules.Star.Rows := [[8, 21, 20, 19, 14, 16, 15, 22], [0, 1, 2, 17, 16, 13, 19], [4, 5, 23, 22, 13, 16, 18], [13, 14, 17, 18, 15], [2, 3, 18, 16, 14], [3, 4, 15, 16, 17], [0, 14, 13, 20, 12], [10, 11, 12, 19, 13, 21], [8, 9, 10, 20, 13], [7, 8, 13, 15, 23], [5, 6, 7, 22, 15]]
theorem checkedRing6436_93 : ReverseStar.ringCheck adjRow6436 orders6436_93 = true := by decide +kernel
noncomputable def orders6440_94 : Rules.Star.Rows := [[3, 4, 15, 16, 17, 18, 19, 14], [1, 2, 3, 13, 19], [4, 5, 6, 16, 13], [6, 7, 23, 20, 17, 13, 15], [10, 21, 18, 13, 16, 20], [13, 17, 21, 22, 19], [0, 1, 14, 13, 18, 22, 12], [9, 10, 17, 16, 23], [10, 11, 22, 18, 17], [11, 12, 19, 18, 21], [7, 8, 9, 20, 16]]
theorem checkedRing6440_94 : ReverseStar.ringCheck adjRow6440 orders6440_94 = true := by decide +kernel
noncomputable def orders6441_95 : Rules.Star.Rows := [[3, 4, 15, 14, 19, 18, 17, 16], [8, 19, 13, 15, 20], [4, 5, 6, 20, 14, 13], [1, 2, 3, 13, 17], [0, 1, 16, 13, 18, 21, 12], [13, 19, 22, 21, 17], [8, 9, 23, 22, 18, 13, 14], [6, 7, 8, 14, 15], [11, 12, 17, 18, 22], [11, 21, 18, 19, 23], [9, 10, 11, 22, 19]]
theorem checkedRing6441_95 : ReverseStar.ringCheck adjRow6441 orders6441_95 = true := by decide +kernel
noncomputable def orders6443_96 : Rules.Star.Rows := [[2, 3, 18, 15, 22, 16, 14, 17], [0, 17, 13, 16, 20, 21, 12], [6, 7, 8, 22, 13, 18, 19], [13, 22, 23, 20, 14], [0, 1, 2, 13, 14], [3, 4, 19, 15, 13], [4, 5, 6, 15, 18], [10, 21, 14, 16, 23], [10, 11, 12, 14, 20], [8, 9, 23, 16, 13, 15], [9, 10, 20, 16, 22]]
theorem checkedRing6443_96 : ReverseStar.ringCheck adjRow6443 orders6443_96 = true := by decide +kernel
noncomputable def orders6444_97 : Rules.Star.Rows := [[11, 12, 18, 19, 14, 15, 16, 17], [13, 19, 22, 20, 15], [6, 16, 13, 14, 20], [6, 7, 23, 21, 17, 13, 15], [10, 11, 13, 16, 21], [0, 1, 19, 13, 12], [1, 2, 3, 22, 14, 13, 18], [5, 6, 15, 14, 22], [9, 10, 17, 16, 23], [3, 4, 5, 20, 14, 19], [7, 8, 9, 21, 16]]
theorem checkedRing6444_97 : ReverseStar.ringCheck adjRow6444 orders6444_97 = true := by decide +kernel
noncomputable def orders6447_98 : Rules.Star.Rows := [[3, 4, 5, 17, 16, 15, 19, 18], [10, 21, 19, 14, 16], [10, 15, 14, 17, 20], [5, 6, 7, 22, 20, 16, 14], [1, 2, 3, 14, 19], [1, 18, 14, 15, 21, 24, 23], [9, 10, 16, 17, 22], [10, 11, 12, 24, 19, 15], [7, 8, 9, 20, 17], [0, 1, 19, 24, 13], [12, 13, 23, 19, 21]]
theorem checkedRing6447_98 : ReverseStar.ringCheck adjRow6447 orders6447_98 = true := by decide +kernel
noncomputable def orders6448_99 : Rules.Star.Rows := [[2, 3, 4, 17, 16, 15, 19, 18], [9, 10, 19, 14, 16], [9, 15, 14, 17, 20], [4, 5, 6, 22, 20, 16, 14], [1, 2, 14, 19, 21], [10, 24, 23, 21, 18, 14, 15], [8, 9, 16, 17, 22], [0, 1, 18, 19, 23, 13], [6, 7, 8, 20, 17], [12, 13, 21, 19, 24], [10, 11, 12, 23, 19]]
theorem checkedRing6448_99 : ReverseStar.ringCheck adjRow6448 orders6448_99 = true := by decide +kernel
noncomputable def orders6452_100 : Rules.Star.Rows := [[7, 8, 21, 20, 16, 15, 17, 18], [1, 2, 24, 19, 17, 14, 16], [0, 1, 15, 14, 20, 23, 22], [5, 18, 14, 15, 19], [5, 6, 7, 14, 17], [4, 5, 17, 15, 24], [10, 23, 16, 14, 21], [8, 9, 10, 20, 14], [0, 16, 23, 12, 13], [10, 11, 12, 22, 16, 20], [2, 3, 4, 19, 15]]
theorem checkedRing6452_100 : ReverseStar.ringCheck adjRow6452 orders6452_100 = true := by decide +kernel
noncomputable def orders6453_101 : Rules.Star.Rows := [[12, 13, 15, 16, 17, 18, 19, 20], [0, 1, 16, 14, 13], [1, 2, 3, 17, 14, 15], [3, 21, 18, 14, 16], [6, 7, 19, 14, 17, 21, 23], [7, 8, 24, 22, 20, 14, 18], [11, 12, 14, 19, 22], [3, 4, 23, 18, 17], [10, 11, 20, 19, 24], [4, 5, 6, 18, 21], [8, 9, 10, 22, 19]]
theorem checkedRing6453_101 : ReverseStar.ringCheck adjRow6453 orders6453_101 = true := by decide +kernel
noncomputable def orders6454_102 : Rules.Star.Rows := [[5, 6, 15, 16, 17, 18, 19, 20], [6, 7, 8, 16, 14], [8, 9, 17, 14, 15], [9, 10, 18, 14, 16], [10, 11, 24, 21, 19, 14, 17], [1, 2, 22, 20, 14, 18, 21], [5, 14, 19, 22, 23], [0, 1, 19, 18, 24, 13], [2, 3, 23, 20, 19], [3, 4, 5, 20, 22], [11, 12, 13, 21, 18]]
theorem checkedRing6454_102 : ReverseStar.ringCheck adjRow6454 orders6454_102 = true := by decide +kernel
noncomputable def orders6455_103 : Rules.Star.Rows := [[6, 7, 8, 17, 18, 16, 19], [10, 11, 12, 23, 24, 16, 18], [3, 21, 19, 14, 18, 15, 24, 22], [8, 9, 10, 18, 14], [10, 15, 16, 14, 17], [6, 14, 16, 21, 20], [4, 5, 6, 19, 21], [3, 4, 20, 19, 16], [1, 2, 3, 16, 24], [0, 24, 15, 12, 13], [0, 1, 22, 16, 15, 23]]
theorem checkedRing6455_103 : ReverseStar.ringCheck adjRow6455 orders6455_103 = true := by decide +kernel
noncomputable def orders6456_104 : Rules.Star.Rows := [[6, 7, 17, 18, 19, 20, 15, 16], [3, 21, 16, 14, 20], [5, 6, 14, 15, 21], [7, 8, 9, 18, 14], [9, 22, 19, 14, 17], [11, 24, 23, 20, 14, 18, 22], [1, 2, 3, 15, 14, 19, 23], [3, 4, 5, 16, 15], [9, 10, 11, 19, 18], [0, 1, 20, 19, 24, 13], [11, 12, 13, 23, 19]]
theorem checkedRing6456_104 : ReverseStar.ringCheck adjRow6456 orders6456_104 = true := by decide +kernel
noncomputable def orders6457_105 : Rules.Star.Rows := [[11, 12, 16, 15, 20, 19, 18, 17], [1, 20, 14, 16, 21], [12, 13, 21, 15, 14], [10, 11, 14, 18, 22], [6, 7, 24, 22, 17, 14, 19], [4, 5, 6, 18, 14, 20, 23], [1, 2, 23, 19, 14, 15], [0, 1, 15, 16, 13], [9, 10, 17, 18, 24], [2, 3, 4, 19, 20], [7, 8, 9, 22, 18]]
theorem checkedRing6457_105 : ReverseStar.ringCheck adjRow6457 orders6457_105 = true := by decide +kernel
noncomputable def orders6459_106 : Rules.Star.Rows := [[11, 17, 16, 15, 20, 21, 22, 23], [2, 3, 19, 24, 20, 14, 16], [0, 1, 2, 15, 14, 17, 18], [11, 12, 18, 16, 14], [0, 16, 17, 12, 13], [3, 4, 5, 24, 15], [7, 21, 14, 15, 24], [7, 8, 22, 14, 20], [8, 9, 23, 14, 21], [9, 10, 11, 14, 22], [5, 6, 7, 20, 15, 19]]
theorem checkedRing6459_106 : ReverseStar.ringCheck adjRow6459 orders6459_106 = true := by decide +kernel
noncomputable def orders6460_107 : Rules.Star.Rows := [[5, 15, 16, 17, 18, 19, 20, 21], [5, 6, 7, 16, 14], [7, 8, 17, 14, 15], [8, 9, 18, 14, 16], [9, 22, 19, 14, 17], [11, 24, 23, 20, 14, 18, 22], [1, 2, 3, 21, 14, 19, 23], [3, 4, 5, 14, 20], [9, 10, 11, 19, 18], [0, 1, 20, 19, 24, 13], [11, 12, 13, 23, 19]]
theorem checkedRing6460_107 : ReverseStar.ringCheck adjRow6460 orders6460_107 = true := by decide +kernel
noncomputable def orders6462_108 : Rules.Star.Rows := [[4, 22, 21, 17, 15, 16, 20, 23], [11, 18, 16, 14, 17, 19], [7, 20, 14, 15, 18, 9, 8], [0, 13, 19, 15, 14, 21, 24], [9, 16, 15, 11, 10], [11, 15, 17, 13, 12], [6, 23, 14, 16, 7], [2, 24, 17, 14, 22], [2, 21, 14, 4, 3], [4, 14, 20, 6, 5], [0, 17, 21, 2, 1]]
theorem checkedRing6462_108 : ReverseStar.ringCheck adjRow6462 orders6462_108 = true := by decide +kernel
noncomputable def orders6463_109 : Rules.Star.Rows := [[0, 13, 12, 19, 18, 15, 16], [7, 17, 20, 23, 16, 14, 18, 24], [0, 14, 15, 23, 21, 22, 1], [5, 20, 15, 7, 6], [9, 24, 15, 14, 19, 10], [10, 18, 14, 12, 11], [4, 23, 15, 17, 5], [3, 22, 16, 23, 4], [1, 16, 21, 3, 2], [4, 21, 16, 15, 20], [7, 15, 18, 9, 8]]
theorem checkedRing6463_109 : ReverseStar.ringCheck adjRow6463 orders6463_109 = true := by decide +kernel
end DFlat.Cartwheel.Cover
