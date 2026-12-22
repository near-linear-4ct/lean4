import ReverseStar
import AdjProbeRows115
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders7360_823 : Rules.Star.Rows := [[2, 16, 19, 17, 18, 9, 15, 22, 20], [7, 22, 14, 9, 8], [0, 19, 14, 2, 1], [11, 18, 14, 19, 21], [9, 14, 17, 11, 10], [0, 13, 21, 17, 14, 16], [2, 14, 22, 23, 24], [11, 17, 19, 13, 12], [6, 23, 20, 14, 15, 7], [4, 24, 20, 22, 6, 5], [2, 20, 23, 4, 3]]
theorem checkedRing7360_823 : ReverseStar.ringCheck adjRow7360 orders7360_823 = true := by decide +kernel
noncomputable def orders7361_824 : Rules.Star.Rows := [[0, 15, 16, 19, 20, 7, 24, 17, 23], [0, 1, 2, 16, 14], [2, 3, 19, 14, 15], [11, 22, 23, 14, 24, 18], [9, 10, 11, 17, 24], [3, 4, 21, 20, 14, 16], [6, 7, 14, 19, 21], [4, 5, 6, 20, 19], [11, 12, 13, 23, 17], [0, 14, 17, 22, 13], [7, 8, 9, 18, 17, 14]]
theorem checkedRing7361_824 : ReverseStar.ringCheck adjRow7361 orders7361_824 = true := by decide +kernel
noncomputable def orders7362_825 : Rules.Star.Rows := [[2, 16, 17, 10, 15, 20, 21, 22, 23], [8, 20, 14, 10, 9], [0, 18, 17, 14, 2, 1], [10, 14, 16, 18, 19, 11], [0, 13, 19, 17, 16], [11, 17, 18, 13, 12], [7, 21, 14, 15, 8], [6, 24, 22, 14, 20, 7], [4, 23, 14, 21, 24], [2, 14, 22, 4, 3], [4, 22, 21, 6, 5]]
theorem checkedRing7362_825 : ReverseStar.ringCheck adjRow7362 orders7362_825 = true := by decide +kernel
noncomputable def orders7363_826 : Rules.Star.Rows := [[2, 16, 17, 10, 15, 20, 21, 22, 23], [8, 20, 14, 10, 9], [0, 18, 17, 14, 2, 1], [10, 14, 16, 18, 19, 11], [0, 13, 19, 17, 16], [11, 17, 18, 13, 12], [8, 24, 21, 14, 15], [5, 22, 14, 20, 24, 6], [4, 23, 14, 21, 5], [2, 14, 22, 4, 3], [6, 21, 20, 8, 7]]
theorem checkedRing7363_826 : ReverseStar.ringCheck adjRow7363 orders7363_826 = true := by decide +kernel
noncomputable def orders7364_827 : Rules.Star.Rows := [[0, 15, 16, 20, 21, 7, 18, 17, 23], [0, 1, 2, 16, 14], [2, 3, 20, 14, 15], [10, 24, 23, 14, 18, 19], [7, 8, 19, 17, 14], [8, 9, 10, 17, 18], [3, 4, 22, 21, 14, 16], [6, 7, 14, 20, 22], [4, 5, 6, 21, 20], [0, 14, 17, 24, 12, 13], [10, 11, 12, 23, 17]]
theorem checkedRing7364_827 : ReverseStar.ringCheck adjRow7364 orders7364_827 = true := by decide +kernel
noncomputable def orders7365_828 : Rules.Star.Rows := [[2, 16, 19, 17, 18, 9, 15, 23, 20], [9, 22, 24, 23, 14], [0, 19, 14, 2, 1], [11, 18, 14, 19, 21], [9, 14, 17, 11, 10], [0, 13, 21, 17, 14, 16], [2, 14, 23, 4, 3], [11, 17, 19, 13, 12], [7, 24, 15, 9, 8], [4, 20, 14, 15, 24, 5], [5, 23, 15, 22, 7, 6]]
theorem checkedRing7365_828 : ReverseStar.ringCheck adjRow7365 orders7365_828 = true := by decide +kernel
noncomputable def orders7366_829 : Rules.Star.Rows := [[0, 15, 23, 24, 16, 7, 19, 18, 20], [0, 1, 2, 23, 14], [5, 6, 7, 14, 24], [3, 4, 5, 24, 23], [11, 21, 20, 14, 19, 22], [7, 8, 9, 22, 18, 14], [0, 14, 18, 21, 13], [11, 12, 13, 20, 18], [9, 10, 11, 18, 19], [2, 3, 17, 24, 14, 15], [5, 16, 14, 23, 17]]
theorem checkedRing7366_829 : ReverseStar.ringCheck adjRow7366 orders7366_829 = true := by decide +kernel
noncomputable def orders7367_830 : Rules.Star.Rows := [[1, 15, 16, 11, 21, 18, 20, 19, 23], [0, 17, 16, 14, 1], [11, 14, 15, 17, 12], [0, 13, 12, 16, 15], [7, 20, 14, 21, 22], [5, 24, 23, 14, 20], [5, 19, 14, 18, 7, 6], [9, 22, 18, 14, 11, 10], [7, 18, 21, 9, 8], [1, 14, 19, 24, 3, 2], [3, 23, 19, 5, 4]]
theorem checkedRing7367_830 : ReverseStar.ringCheck adjRow7367 orders7367_830 = true := by decide +kernel
noncomputable def orders7368_831 : Rules.Star.Rows := [[5, 19, 18, 17, 16, 15, 10, 21, 20], [10, 14, 16, 12, 11], [12, 15, 14, 17, 13], [0, 13, 16, 14, 18, 1], [1, 17, 14, 19, 22, 2], [5, 23, 22, 18, 14], [5, 14, 21, 24, 6], [8, 24, 20, 14, 10, 9], [2, 18, 19, 23, 3], [3, 22, 19, 5, 4], [6, 20, 21, 8, 7]]
theorem checkedRing7368_831 : ReverseStar.ringCheck adjRow7368 orders7368_831 = true := by decide +kernel
noncomputable def orders7369_832 : Rules.Star.Rows := [[0, 15, 23, 24, 16, 7, 20, 18, 19], [0, 1, 2, 23, 14], [5, 6, 7, 14, 24], [3, 4, 5, 24, 23], [10, 22, 19, 14, 20, 21], [0, 14, 18, 22, 12, 13], [7, 8, 21, 18, 14], [8, 9, 10, 18, 20], [10, 11, 12, 19, 18], [2, 3, 17, 24, 14, 15], [5, 16, 14, 23, 17]]
theorem checkedRing7369_832 : ReverseStar.ringCheck adjRow7369 orders7369_832 = true := by decide +kernel
noncomputable def orders7370_833 : Rules.Star.Rows := [[0, 17, 16, 15, 20, 7, 19, 22, 21], [3, 18, 20, 14, 16], [2, 3, 15, 14, 17], [0, 1, 2, 16, 14], [3, 4, 5, 20, 15], [7, 24, 23, 22, 14], [5, 6, 7, 14, 15, 18], [0, 14, 22, 12, 13], [11, 12, 21, 14, 19, 23], [9, 10, 11, 22, 19, 24], [7, 8, 9, 23, 19]]
theorem checkedRing7370_833 : ReverseStar.ringCheck adjRow7370 orders7370_833 = true := by decide +kernel
noncomputable def orders7371_834 : Rules.Star.Rows := [[1, 15, 18, 16, 17, 8, 21, 22, 19], [0, 20, 18, 14, 1], [10, 17, 14, 18, 11], [8, 14, 16, 10, 9], [11, 16, 14, 15, 20, 12], [1, 14, 22, 23, 24], [0, 13, 12, 18, 15], [6, 22, 14, 8, 7], [5, 23, 19, 14, 21, 6], [3, 24, 19, 22, 5, 4], [1, 19, 23, 3, 2]]
theorem checkedRing7371_834 : ReverseStar.ringCheck adjRow7371 orders7371_834 = true := by decide +kernel
noncomputable def orders7372_835 : Rules.Star.Rows := [[1, 15, 18, 16, 17, 8, 21, 22, 19], [0, 20, 18, 14, 1], [10, 17, 14, 18, 11], [8, 14, 16, 10, 9], [11, 16, 14, 15, 20, 12], [1, 14, 22, 3, 2], [0, 13, 12, 18, 15], [8, 23, 24, 22, 14], [3, 19, 14, 21, 24, 4], [6, 24, 21, 8, 7], [4, 22, 21, 23, 6, 5]]
theorem checkedRing7372_835 : ReverseStar.ringCheck adjRow7372 orders7372_835 = true := by decide +kernel
noncomputable def orders7373_836 : Rules.Star.Rows := [[0, 17, 16, 15, 20, 7, 19, 22, 21], [3, 18, 20, 14, 16], [2, 3, 15, 14, 17], [0, 1, 2, 16, 14], [3, 4, 5, 20, 15], [7, 8, 9, 22, 14], [5, 6, 7, 14, 15, 18], [0, 14, 22, 24, 23], [9, 10, 24, 21, 14, 19], [0, 21, 24, 12, 13], [10, 11, 12, 23, 21, 22]]
theorem checkedRing7373_836 : ReverseStar.ringCheck adjRow7373 orders7373_836 = true := by decide +kernel
noncomputable def orders7374_837 : Rules.Star.Rows := [[2, 14, 15, 7, 22, 21, 18, 19, 20], [2, 3, 4, 16, 15, 13], [7, 13, 14, 16, 17], [4, 5, 17, 15, 14], [5, 6, 7, 15, 16], [13, 21, 23, 24, 19], [0, 20, 13, 18, 24], [0, 1, 2, 13, 19], [9, 10, 23, 18, 13, 22], [7, 8, 9, 21, 13], [10, 11, 12, 24, 18, 21], [0, 19, 18, 23, 12]]
theorem checkedRing7374_837 : ReverseStar.ringCheck adjRow7374 orders7374_837 = true := by decide +kernel
noncomputable def orders7375_838 : Rules.Star.Rows := [[2, 16, 15, 14, 10, 22, 21, 18, 19], [10, 13, 15, 17, 11], [0, 17, 14, 13, 16], [0, 15, 13, 2, 1], [0, 12, 11, 14, 15], [13, 21, 24, 20, 19], [2, 13, 18, 20, 3], [3, 19, 18, 24, 4], [6, 24, 18, 13, 22, 23], [8, 23, 21, 13, 10, 9], [6, 21, 22, 8, 7], [4, 20, 18, 21, 6, 5]]
theorem checkedRing7375_838 : ReverseStar.ringCheck adjRow7375 orders7375_838 = true := by decide +kernel
noncomputable def orders7377_839 : Rules.Star.Rows := [[0, 15, 21, 22, 23, 6, 18, 14, 17], [3, 20, 17, 13, 18, 19], [0, 12, 11, 16, 21, 13], [9, 24, 21, 15, 11, 10], [0, 13, 14, 20, 1], [5, 19, 14, 13, 6], [3, 14, 18, 5, 4], [1, 17, 14, 3, 2], [13, 15, 16, 24, 22], [8, 23, 13, 21, 24], [6, 13, 22, 8, 7], [8, 22, 21, 16, 9]]
theorem checkedRing7377_839 : ReverseStar.ringCheck adjRow7377 orders7377_839 = true := by decide +kernel
noncomputable def orders7378_840 : Rules.Star.Rows := [[0, 16, 17, 18, 19, 20, 9, 14, 24], [9, 10, 15, 24, 13], [10, 11, 12, 24, 14], [0, 1, 22, 17, 13], [3, 4, 18, 13, 16, 22], [4, 5, 21, 19, 13, 17], [13, 18, 21, 23, 20], [7, 8, 9, 13, 19, 23], [5, 6, 23, 19, 18], [1, 2, 3, 17, 16], [6, 7, 20, 19, 21], [0, 13, 14, 15, 12]]
theorem checkedRing7378_840 : ReverseStar.ringCheck adjRow7378 orders7378_840 = true := by decide +kernel
noncomputable def orders7379_841 : Rules.Star.Rows := [[2, 15, 16, 14, 8, 19, 20, 21, 22], [7, 8, 13, 16, 17], [2, 3, 18, 16, 13], [5, 17, 14, 13, 15, 18], [5, 6, 7, 14, 16], [3, 4, 5, 16, 15], [8, 9, 10, 20, 13], [10, 11, 23, 21, 13, 19], [13, 20, 23, 24, 22], [0, 1, 2, 13, 21, 24], [11, 12, 24, 21, 20], [0, 22, 21, 23, 12]]
theorem checkedRing7379_841 : ReverseStar.ringCheck adjRow7379 orders7379_841 = true := by decide +kernel
noncomputable def orders7380_842 : Rules.Star.Rows := [[3, 17, 16, 15, 22, 23, 9, 18, 21], [0, 25, 22, 14, 16], [0, 15, 14, 17, 1], [1, 16, 14, 3, 2], [8, 20, 19, 21, 14, 9], [5, 21, 18, 20, 6], [6, 19, 18, 8, 7], [3, 14, 18, 19, 5, 4], [12, 24, 23, 14, 15, 25], [9, 14, 22, 24, 10], [10, 23, 22, 12, 11], [0, 13, 12, 22, 15]]
theorem checkedRing7380_842 : ReverseStar.ringCheck adjRow7380 orders7380_842 = true := by decide +kernel
noncomputable def orders7381_843 : Rules.Star.Rows := [[3, 17, 16, 15, 22, 23, 9, 18, 21], [0, 25, 22, 14, 16], [0, 15, 14, 17, 1], [1, 16, 14, 3, 2], [7, 19, 21, 14, 9, 8], [6, 20, 21, 18, 7], [4, 21, 19, 6, 5], [3, 14, 18, 19, 20, 4], [12, 24, 23, 14, 15, 25], [9, 14, 22, 24, 10], [10, 23, 22, 12, 11], [0, 13, 12, 22, 15]]
theorem checkedRing7381_843 : ReverseStar.ringCheck adjRow7381 orders7381_843 = true := by decide +kernel
noncomputable def orders7382_844 : Rules.Star.Rows := [[0, 1, 2, 14, 15, 21, 16, 18, 17], [2, 3, 4, 15, 13], [4, 5, 21, 13, 14], [7, 20, 18, 13, 21], [0, 13, 18, 19, 11, 12], [13, 16, 20, 19, 17], [9, 10, 11, 17, 18, 20], [7, 8, 9, 19, 18, 16], [5, 6, 7, 16, 13, 15]]
theorem checkedRing7382_844 : ReverseStar.ringCheck adjRow7382 orders7382_844 = true := by decide +kernel
noncomputable def orders7383_845 : Rules.Star.Rows := [[4, 5, 6, 17, 16, 14, 15, 18, 19], [13, 16, 22, 20, 21, 15], [0, 1, 18, 13, 14, 21], [8, 9, 22, 14, 13, 17], [6, 7, 8, 16, 13], [1, 2, 19, 13, 15], [2, 3, 4, 13, 18], [11, 12, 21, 14, 22], [0, 15, 14, 20, 12], [9, 10, 11, 20, 14, 16]]
theorem checkedRing7383_845 : ReverseStar.ringCheck adjRow7383 orders7383_845 = true := by decide +kernel
noncomputable def orders7384_846 : Rules.Star.Rows := [[5, 6, 7, 19, 14, 15, 16, 17, 18], [13, 19, 22, 20, 15], [11, 12, 16, 13, 14, 20], [0, 1, 17, 13, 15, 12], [1, 21, 18, 13, 16], [3, 4, 5, 13, 17, 21], [7, 8, 9, 22, 14, 13], [10, 11, 15, 14, 22], [1, 2, 3, 18, 17], [9, 10, 20, 14, 19]]
theorem checkedRing7384_846 : ReverseStar.ringCheck adjRow7384 orders7384_846 = true := by decide +kernel
noncomputable def orders7385_847 : Rules.Star.Rows := [[5, 6, 7, 16, 15, 14, 17, 18, 19], [13, 15, 21, 20, 17], [9, 10, 21, 14, 13, 16], [7, 8, 9, 15, 13], [0, 22, 18, 13, 14, 20], [2, 3, 19, 13, 17, 22], [3, 4, 5, 13, 18], [0, 17, 14, 21, 12], [10, 11, 12, 20, 14, 15], [0, 1, 2, 18, 17]]
theorem checkedRing7385_847 : ReverseStar.ringCheck adjRow7385 orders7385_847 = true := by decide +kernel
noncomputable def orders7386_848 : Rules.Star.Rows := [[1, 2, 3, 14, 15, 16, 17, 18, 19], [3, 4, 5, 15, 13], [5, 6, 20, 16, 13, 14], [13, 15, 20, 21, 17], [9, 18, 13, 16, 21], [9, 10, 22, 19, 13, 17], [0, 1, 13, 18, 22, 12], [6, 7, 8, 21, 16, 15], [8, 9, 17, 16, 20], [10, 11, 12, 19, 18]]
theorem checkedRing7386_848 : ReverseStar.ringCheck adjRow7386 orders7386_848 = true := by decide +kernel
noncomputable def orders7387_849 : Rules.Star.Rows := [[4, 5, 6, 19, 18, 17, 16, 15, 14], [2, 3, 4, 13, 15], [1, 2, 14, 13, 16, 20], [11, 12, 20, 15, 13, 17], [10, 11, 16, 13, 18, 21], [13, 19, 22, 21, 17], [6, 7, 8, 22, 18, 13], [0, 1, 15, 16, 12], [9, 10, 17, 18, 22], [8, 9, 21, 18, 19]]
theorem checkedRing7387_849 : ReverseStar.ringCheck adjRow7387 orders7387_849 = true := by decide +kernel
noncomputable def orders7388_850 : Rules.Star.Rows := [[8, 9, 10, 16, 15, 14, 17, 18, 19], [13, 15, 22, 21, 17], [0, 22, 14, 13, 16, 12], [10, 11, 12, 15, 13], [2, 3, 18, 13, 14, 21], [3, 4, 20, 19, 13, 17], [6, 7, 8, 13, 18, 20], [4, 5, 6, 19, 18], [1, 2, 17, 14, 22], [0, 1, 21, 14, 15]]
theorem checkedRing7388_850 : ReverseStar.ringCheck adjRow7388 orders7388_850 = true := by decide +kernel
noncomputable def orders7389_851 : Rules.Star.Rows := [[0, 1, 2, 14, 15, 16, 17, 18, 19], [2, 3, 4, 20, 15, 13], [6, 16, 13, 14, 20], [6, 7, 8, 17, 13, 15], [8, 21, 18, 13, 16], [13, 17, 21, 22, 19], [0, 13, 18, 22, 11, 12], [4, 5, 6, 15, 14], [8, 9, 22, 18, 17], [9, 10, 11, 19, 18, 21]]
theorem checkedRing7389_851 : ReverseStar.ringCheck adjRow7389 orders7389_851 = true := by decide +kernel
noncomputable def orders7390_852 : Rules.Star.Rows := [[3, 4, 5, 19, 14, 15, 16, 17, 18], [13, 19, 20, 21, 22, 15], [12, 16, 13, 14, 22], [0, 17, 13, 15, 12], [0, 1, 18, 13, 16], [1, 2, 3, 13, 17], [5, 6, 7, 20, 14, 13], [7, 8, 9, 21, 14, 19], [9, 10, 11, 22, 14, 20], [11, 12, 15, 14, 21]]
theorem checkedRing7390_852 : ReverseStar.ringCheck adjRow7390 orders7390_852 = true := by decide +kernel
noncomputable def orders7391_853 : Rules.Star.Rows := [[14, 15, 16, 17, 21, 22, 19, 18, 20], [4, 5, 15, 13, 20], [5, 6, 16, 13, 14], [6, 7, 8, 17, 13, 15], [8, 9, 21, 13, 16], [1, 2, 3, 20, 13, 19], [0, 1, 18, 13, 22], [3, 4, 14, 13, 18], [9, 10, 11, 22, 13, 17], [0, 19, 13, 21, 11, 12]]
theorem checkedRing7391_853 : ReverseStar.ringCheck adjRow7391 orders7391_853 = true := by decide +kernel
noncomputable def orders7392_854 : Rules.Star.Rows := [[4, 5, 6, 16, 21, 14, 15, 17, 18], [11, 12, 15, 13, 21, 22], [0, 20, 17, 13, 14, 12], [6, 7, 8, 21, 13], [13, 15, 20, 19, 18], [3, 4, 13, 17, 19], [2, 3, 18, 17, 20], [0, 1, 2, 19, 17, 15], [8, 9, 22, 14, 13, 16], [9, 10, 11, 14, 21]]
theorem checkedRing7392_854 : ReverseStar.ringCheck adjRow7392 orders7392_854 = true := by decide +kernel
noncomputable def orders7393_855 : Rules.Star.Rows := [[14, 15, 16, 17, 18, 19, 20, 21, 22], [0, 1, 15, 13, 22], [1, 2, 16, 13, 14], [2, 3, 17, 13, 15], [3, 4, 18, 13, 16], [4, 5, 6, 19, 13, 17], [6, 7, 8, 20, 13, 18], [8, 9, 10, 21, 13, 19], [10, 11, 12, 22, 13, 20], [0, 14, 13, 21, 12]]
theorem checkedRing7393_855 : ReverseStar.ringCheck adjRow7393 orders7393_855 = true := by decide +kernel
noncomputable def orders7394_856 : Rules.Star.Rows := [[0, 12, 11, 19, 18, 17, 14, 15, 16], [6, 20, 15, 13, 17, 7], [13, 14, 20, 21, 22, 16], [0, 13, 15, 22, 2, 1], [7, 14, 13, 18, 8], [8, 17, 13, 19, 9], [9, 18, 13, 11, 10], [5, 21, 15, 14, 6], [4, 22, 15, 20, 5], [2, 16, 15, 21, 4, 3]]
theorem checkedRing7394_856 : ReverseStar.ringCheck adjRow7394 orders7394_856 = true := by decide +kernel
noncomputable def orders7395_857 : Rules.Star.Rows := [[0, 12, 11, 19, 18, 17, 16, 15, 14], [0, 13, 15, 2, 1], [2, 14, 13, 16, 3], [3, 15, 13, 17, 21], [13, 18, 22, 20, 21, 16], [8, 22, 17, 13, 19, 9], [9, 18, 13, 11, 10], [5, 21, 17, 22, 6], [3, 16, 17, 20, 5, 4], [6, 20, 17, 18, 8, 7]]
theorem checkedRing7395_857 : ReverseStar.ringCheck adjRow7395 orders7395_857 = true := by decide +kernel
noncomputable def orders7396_858 : Rules.Star.Rows := [[0, 12, 11, 19, 18, 17, 16, 15, 14], [0, 13, 15, 2, 1], [2, 14, 13, 16, 3], [3, 15, 13, 17, 21], [13, 18, 20, 22, 21, 16], [8, 20, 17, 13, 19, 9], [9, 18, 13, 11, 10], [6, 22, 17, 18, 8, 7], [3, 16, 17, 22, 4], [4, 21, 17, 20, 6, 5]]
theorem checkedRing7396_858 : ReverseStar.ringCheck adjRow7396 orders7396_858 = true := by decide +kernel
noncomputable def orders7397_859 : Rules.Star.Rows := [[0, 1, 2, 16, 15, 14, 17, 18, 19], [8, 9, 17, 13, 15, 22], [13, 16, 21, 20, 22, 14], [2, 3, 4, 21, 15, 13], [9, 10, 18, 13, 14], [10, 11, 19, 13, 17], [0, 13, 18, 11, 12], [5, 6, 22, 15, 21], [4, 5, 20, 15, 16], [6, 7, 8, 14, 15, 20]]
theorem checkedRing7397_859 : ReverseStar.ringCheck adjRow7397 orders7397_859 = true := by decide +kernel
noncomputable def orders7398_860 : Rules.Star.Rows := [[14, 15, 20, 16, 22, 21, 17, 18, 19], [0, 1, 15, 13, 19], [1, 2, 20, 13, 14], [4, 5, 22, 13, 20], [8, 9, 10, 18, 13, 21], [10, 11, 19, 13, 17], [0, 14, 13, 18, 11, 12], [2, 3, 4, 16, 13, 15], [7, 8, 17, 13, 22], [5, 6, 7, 21, 13, 16]]
theorem checkedRing7398_860 : ReverseStar.ringCheck adjRow7398 orders7398_860 = true := by decide +kernel
noncomputable def orders7399_861 : Rules.Star.Rows := [[0, 1, 2, 14, 15, 16, 17, 18, 19], [2, 3, 4, 22, 15, 13], [13, 14, 22, 21, 16], [7, 17, 13, 15, 21], [7, 8, 18, 13, 16], [8, 9, 20, 19, 13, 17], [0, 13, 18, 20, 11, 12], [9, 10, 11, 19, 18], [6, 7, 16, 15, 22], [4, 5, 6, 21, 15, 14]]
theorem checkedRing7399_861 : ReverseStar.ringCheck adjRow7399 orders7399_861 = true := by decide +kernel
noncomputable def orders7400_862 : Rules.Star.Rows := [[5, 6, 7, 14, 15, 16, 17, 18, 19], [7, 8, 9, 15, 13], [9, 20, 16, 13, 14], [13, 15, 20, 22, 21, 17], [1, 2, 18, 13, 16, 21], [2, 3, 19, 13, 17], [3, 4, 5, 13, 18], [9, 10, 22, 16, 15], [0, 1, 17, 16, 22, 12], [10, 11, 12, 21, 16, 20]]
theorem checkedRing7400_862 : ReverseStar.ringCheck adjRow7400 orders7400_862 = true := by decide +kernel
noncomputable def orders7401_863 : Rules.Star.Rows := [[8, 9, 18, 16, 14, 15], [5, 6, 15, 13, 16, 19, 20, 21, 22], [6, 7, 8, 13, 14], [13, 18, 17, 19, 14], [11, 12, 19, 16, 18], [9, 10, 11, 17, 16, 13], [0, 20, 14, 16, 17, 12], [0, 1, 2, 21, 14, 19], [2, 3, 22, 14, 20], [3, 4, 5, 14, 21]]
theorem checkedRing7401_863 : ReverseStar.ringCheck adjRow7401 orders7401_863 = true := by decide +kernel
noncomputable def orders7402_864 : Rules.Star.Rows := [[0, 1, 2, 14, 15, 16, 17, 18, 19], [2, 3, 22, 15, 13], [13, 14, 22, 21, 16], [6, 7, 17, 13, 15, 21], [7, 8, 18, 13, 16], [8, 9, 20, 19, 13, 17], [0, 13, 18, 20, 11, 12], [9, 10, 11, 19, 18], [4, 5, 6, 16, 15, 22], [3, 4, 21, 15, 14]]
theorem checkedRing7402_864 : ReverseStar.ringCheck adjRow7402 orders7402_864 = true := by decide +kernel
noncomputable def orders7403_865 : Rules.Star.Rows := [[9, 10, 11, 17, 16, 14, 15, 18, 19], [13, 16, 20, 21, 22, 15], [5, 6, 18, 13, 14, 22], [0, 1, 20, 14, 13, 17], [0, 16, 13, 11, 12], [6, 7, 19, 13, 15], [7, 8, 9, 13, 18], [1, 2, 21, 14, 16], [2, 3, 22, 14, 20], [3, 4, 5, 15, 14, 21]]
theorem checkedRing7403_865 : ReverseStar.ringCheck adjRow7403 orders7403_865 = true := by decide +kernel
noncomputable def orders7404_866 : Rules.Star.Rows := [[5, 6, 20, 15, 14, 16, 17, 18, 19], [13, 15, 21, 22, 16], [8, 9, 21, 14, 13, 20], [0, 1, 17, 13, 14, 22], [1, 2, 18, 13, 16], [2, 3, 19, 13, 17], [3, 4, 5, 13, 18], [6, 7, 8, 15, 13], [9, 10, 11, 22, 14, 15], [0, 16, 14, 21, 11, 12]]
theorem checkedRing7404_866 : ReverseStar.ringCheck adjRow7404 orders7404_866 = true := by decide +kernel
noncomputable def orders7405_867 : Rules.Star.Rows := [[1, 2, 3, 14, 15, 16, 17, 18, 19], [3, 4, 5, 20, 15, 13], [13, 14, 20, 21, 16], [7, 8, 17, 13, 15, 21], [8, 9, 18, 13, 16], [9, 10, 22, 19, 13, 17], [0, 1, 13, 18, 22, 12], [5, 6, 21, 15, 14], [6, 7, 16, 15, 20], [10, 11, 12, 19, 18]]
theorem checkedRing7405_867 : ReverseStar.ringCheck adjRow7405 orders7405_867 = true := by decide +kernel
noncomputable def orders7406_868 : Rules.Star.Rows := [[0, 12, 11, 17, 16, 15, 14, 20, 21], [4, 20, 13, 15, 6, 5], [6, 14, 13, 16, 19, 7], [13, 17, 18, 19, 15], [10, 18, 16, 13, 11], [9, 19, 16, 17, 10], [7, 15, 16, 18, 9, 8], [4, 22, 21, 13, 14], [0, 13, 20, 22, 2, 1], [2, 21, 20, 4, 3]]
theorem checkedRing7406_868 : ReverseStar.ringCheck adjRow7406 orders7406_868 = true := by decide +kernel
noncomputable def orders7407_869 : Rules.Star.Rows := [[5, 6, 7, 19, 16, 15, 17, 18, 20], [12, 22, 17, 14, 16, 21], [9, 10, 21, 15, 14, 19], [0, 23, 18, 14, 15, 22], [2, 3, 20, 14, 17, 23], [7, 8, 9, 16, 14], [3, 4, 5, 14, 18], [10, 11, 12, 15, 16], [0, 17, 15, 12, 13], [0, 1, 2, 18, 17]]
theorem checkedRing7407_869 : ReverseStar.ringCheck adjRow7407 orders7407_869 = true := by decide +kernel
noncomputable def orders7408_870 : Rules.Star.Rows := [[0, 15, 16, 17, 18, 19, 20, 21, 22], [0, 1, 2, 16, 14], [2, 3, 17, 14, 15], [3, 4, 23, 18, 14, 16], [6, 7, 19, 14, 17, 23], [7, 8, 9, 20, 14, 18], [9, 10, 11, 21, 14, 19], [11, 12, 22, 14, 20], [0, 14, 21, 12, 13], [4, 5, 6, 18, 17]]
theorem checkedRing7408_870 : ReverseStar.ringCheck adjRow7408 orders7408_870 = true := by decide +kernel
noncomputable def orders7409_871 : Rules.Star.Rows := [[0, 15, 16, 17, 18, 19, 20, 21, 22], [0, 1, 23, 16, 14], [3, 4, 17, 14, 15, 23], [4, 5, 6, 18, 14, 16], [6, 7, 8, 19, 14, 17], [8, 9, 10, 20, 14, 18], [10, 11, 21, 14, 19], [11, 12, 22, 14, 20], [0, 14, 21, 12, 13], [1, 2, 3, 16, 15]]
theorem checkedRing7409_871 : ReverseStar.ringCheck adjRow7409 orders7409_871 = true := by decide +kernel
noncomputable def orders7410_872 : Rules.Star.Rows := [[3, 20, 19, 18, 17, 16, 15, 21, 22], [8, 21, 14, 16, 10, 9], [10, 15, 14, 17, 11], [11, 16, 14, 18, 12], [0, 13, 12, 17, 14, 19], [0, 18, 14, 20, 1], [1, 19, 14, 3, 2], [7, 23, 22, 14, 15, 8], [3, 14, 21, 23, 5, 4], [5, 22, 21, 7, 6]]
theorem checkedRing7410_872 : ReverseStar.ringCheck adjRow7410 orders7410_872 = true := by decide +kernel
noncomputable def orders7411_873 : Rules.Star.Rows := [[4, 17, 16, 15, 18, 19, 20, 21, 22], [7, 8, 18, 14, 16], [6, 7, 15, 14, 17], [4, 5, 6, 16, 14], [8, 9, 10, 19, 14, 15], [10, 11, 20, 14, 18], [11, 12, 13, 21, 14, 19], [0, 23, 22, 14, 20, 13], [2, 3, 4, 14, 21, 23], [0, 1, 2, 22, 21]]
theorem checkedRing7411_873 : ReverseStar.ringCheck adjRow7411 orders7411_873 = true := by decide +kernel
noncomputable def orders7412_874 : Rules.Star.Rows := [[7, 8, 21, 20, 17, 15, 16, 18, 19], [0, 1, 16, 14, 17], [1, 2, 18, 14, 15], [0, 15, 14, 20, 13], [2, 3, 23, 19, 14, 16], [5, 6, 7, 14, 18, 23], [12, 13, 17, 14, 21, 22], [8, 9, 10, 22, 20, 14], [10, 11, 12, 20, 21], [3, 4, 5, 19, 18]]
theorem checkedRing7412_874 : ReverseStar.ringCheck adjRow7412 orders7412_874 = true := by decide +kernel
noncomputable def orders7413_875 : Rules.Star.Rows := [[7, 8, 9, 20, 19, 18, 15, 16, 17], [4, 16, 14, 18, 22], [4, 5, 17, 14, 15], [5, 6, 7, 14, 16], [0, 23, 22, 15, 14, 19], [0, 18, 14, 20, 21, 13], [9, 10, 11, 21, 19, 14], [11, 12, 13, 19, 20], [2, 3, 4, 15, 18, 23], [0, 1, 2, 22, 18]]
theorem checkedRing7413_875 : ReverseStar.ringCheck adjRow7413 orders7413_875 = true := by decide +kernel
noncomputable def orders7414_876 : Rules.Star.Rows := [[6, 7, 8, 13, 14, 15, 16, 17, 18], [8, 9, 10, 14, 12], [10, 11, 22, 15, 12, 13], [12, 14, 22, 21, 16], [1, 20, 17, 12, 15, 21], [12, 16, 20, 19, 18], [4, 5, 6, 12, 17, 19], [2, 3, 4, 18, 17, 20], [1, 2, 19, 17, 16], [0, 1, 16, 15, 22], [0, 21, 15, 14, 11]]
theorem checkedRing7414_876 : ReverseStar.ringCheck adjRow7414 orders7414_876 = true := by decide +kernel
noncomputable def orders7415_877 : Rules.Star.Rows := [[0, 1, 2, 22, 20, 18, 13, 14, 17], [8, 15, 14, 12, 18, 19], [12, 13, 15, 16, 17], [8, 9, 16, 14, 13], [9, 10, 17, 14, 15], [0, 12, 14, 16, 10, 11], [12, 20, 21, 19, 13], [7, 8, 13, 18, 21], [4, 5, 21, 18, 12, 22], [5, 6, 7, 19, 18, 20], [2, 3, 4, 20, 12]]
theorem checkedRing7415_877 : ReverseStar.ringCheck adjRow7415 orders7415_877 = true := by decide +kernel
noncomputable def orders7416_878 : Rules.Star.Rows := [[5, 6, 7, 19, 18, 17, 16, 15, 14], [4, 5, 13, 15, 20], [1, 2, 20, 14, 13, 16], [1, 15, 13, 17, 21], [12, 21, 16, 13, 18, 22], [13, 19, 23, 22, 17], [7, 8, 9, 23, 18, 13], [2, 3, 4, 14, 15], [0, 1, 16, 17, 12], [11, 12, 17, 18, 23], [9, 10, 11, 22, 18, 19]]
theorem checkedRing7416_878 : ReverseStar.ringCheck adjRow7416 orders7416_878 = true := by decide +kernel
noncomputable def orders7417_879 : Rules.Star.Rows := [[9, 10, 19, 14, 15, 17], [3, 4, 18, 15, 13, 19, 20, 21, 23], [13, 14, 18, 16, 17], [6, 7, 17, 15, 18], [7, 8, 9, 13, 15, 16], [4, 5, 6, 16, 15, 14], [10, 11, 22, 20, 14, 13], [0, 21, 14, 19, 22], [0, 1, 23, 14, 20], [0, 20, 19, 11, 12], [1, 2, 3, 14, 21]]
theorem checkedRing7417_879 : ReverseStar.ringCheck adjRow7417 orders7417_879 = true := by decide +kernel
noncomputable def orders7418_880 : Rules.Star.Rows := [[7, 8, 20, 16, 15, 14, 17, 18, 19], [0, 23, 17, 13, 15], [0, 14, 13, 16, 22], [13, 20, 21, 22, 15], [2, 3, 18, 13, 14, 23], [3, 4, 5, 19, 13, 17], [5, 6, 7, 13, 18], [8, 9, 10, 21, 16, 13], [10, 11, 12, 22, 16, 20], [0, 15, 16, 21, 12], [0, 1, 2, 17, 14]]
theorem checkedRing7418_880 : ReverseStar.ringCheck adjRow7418 orders7418_880 = true := by decide +kernel
noncomputable def orders7419_881 : Rules.Star.Rows := [[4, 18, 15, 14, 19, 20, 21, 22, 23], [8, 9, 19, 13, 15, 17], [13, 18, 16, 17, 14], [6, 7, 17, 15, 18], [7, 8, 14, 15, 16], [4, 5, 6, 16, 15, 13], [9, 10, 20, 13, 14], [10, 11, 21, 13, 19], [0, 22, 13, 20, 11, 12], [0, 1, 2, 23, 13, 21], [2, 3, 4, 13, 22]]
theorem checkedRing7419_881 : ReverseStar.ringCheck adjRow7419 orders7419_881 = true := by decide +kernel
noncomputable def orders7420_882 : Rules.Star.Rows := [[3, 4, 5, 20, 19, 14, 15, 16, 17], [8, 9, 21, 15, 13, 19], [13, 14, 21, 22, 16], [11, 18, 17, 13, 15, 22], [2, 3, 13, 16, 18, 23], [0, 23, 17, 16, 11, 12], [7, 8, 14, 13, 20], [5, 6, 7, 19, 13], [9, 10, 22, 15, 14], [10, 11, 16, 15, 21], [0, 1, 2, 17, 18]]
theorem checkedRing7420_882 : ReverseStar.ringCheck adjRow7420 orders7420_882 = true := by decide +kernel
noncomputable def orders7421_883 : Rules.Star.Rows := [[2, 15, 14, 16, 7, 22, 18, 17, 20], [4, 5, 16, 13, 15], [2, 3, 4, 14, 13], [5, 6, 7, 13, 14], [13, 18, 19, 21, 20], [13, 22, 23, 19, 17], [11, 21, 17, 18, 23], [0, 1, 2, 13, 17, 21], [0, 20, 17, 19, 11, 12], [7, 8, 9, 23, 18, 13], [9, 10, 11, 19, 18, 22]]
theorem checkedRing7421_883 : ReverseStar.ringCheck adjRow7421 orders7421_883 = true := by decide +kernel
noncomputable def orders7422_884 : Rules.Star.Rows := [[3, 4, 15, 14, 19, 22], [8, 9, 10, 20, 19, 13, 15, 16, 17], [4, 5, 16, 14, 13], [5, 18, 17, 14, 15], [7, 8, 14, 16, 18], [5, 6, 7, 17, 16], [13, 14, 20, 23, 21, 22], [10, 11, 23, 19, 14], [0, 1, 22, 19, 23], [1, 2, 3, 13, 19, 21], [0, 21, 19, 20, 11, 12]]
theorem checkedRing7422_884 : ReverseStar.ringCheck adjRow7422 orders7422_884 = true := by decide +kernel
noncomputable def orders7423_885 : Rules.Star.Rows := [[9, 10, 11, 18, 14, 17, 15, 16, 19], [13, 18, 23, 22, 17], [3, 4, 16, 13, 17], [4, 20, 19, 13, 15], [2, 3, 15, 13, 14, 22], [0, 23, 14, 13, 11, 12], [8, 9, 13, 16, 20, 21], [4, 5, 6, 21, 19, 16], [6, 7, 8, 19, 20], [1, 2, 17, 14, 23], [0, 1, 22, 14, 18]]
theorem checkedRing7423_885 : ReverseStar.ringCheck adjRow7423 orders7423_885 = true := by decide +kernel
end DFlat.Cartwheel.Cover
