import ReverseStar
import AdjProbeRows110
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders7040_590 : Rules.Star.Rows := [[2, 17, 14, 15, 19, 20, 22, 23], [5, 6, 7, 16, 15, 13, 17, 18], [9, 19, 13, 14, 16], [7, 8, 9, 15, 14], [2, 3, 18, 14, 13], [3, 4, 5, 14, 17], [9, 21, 20, 13, 15], [11, 22, 13, 19, 21], [9, 10, 11, 20, 19], [0, 23, 13, 20, 11, 12], [0, 1, 2, 13, 22]]
theorem checkedRing7040_590 : ReverseStar.ringCheck adjRow7040 orders7040_590 = true := by decide +kernel
noncomputable def orders7041_591 : Rules.Star.Rows := [[6, 18, 17, 16, 15, 12, 20, 19], [10, 11, 12, 14, 16], [9, 10, 15, 14, 17], [8, 9, 16, 14, 18], [6, 7, 8, 17, 14], [4, 5, 6, 14, 20, 21], [12, 13, 24, 23, 22, 21, 19, 14], [3, 4, 19, 20, 22], [2, 3, 21, 20, 23], [1, 2, 22, 20, 24], [0, 1, 23, 20, 13]]
theorem checkedRing7041_591 : ReverseStar.ringCheck adjRow7041 orders7041_591 = true := by decide +kernel
noncomputable def orders7043_592 : Rules.Star.Rows := [[2, 14, 15, 11, 16, 17, 18, 19], [1, 20, 15, 13, 2], [11, 13, 14, 20, 12], [9, 17, 13, 11, 10], [8, 21, 18, 13, 16, 9], [13, 17, 21, 22, 19], [2, 13, 18, 22, 23, 24, 4, 3], [0, 12, 15, 14, 1], [7, 22, 18, 17, 8], [7, 23, 19, 18, 21], [6, 24, 19, 22, 7], [4, 19, 23, 6, 5]]
theorem checkedRing7043_592 : ReverseStar.ringCheck adjRow7043 orders7043_592 = true := by decide +kernel
noncomputable def orders7045_593 : Rules.Star.Rows := [[2, 21, 20, 15, 22, 23, 24, 25], [5, 18, 17, 16, 11, 22, 14, 20], [9, 10, 11, 15, 17], [8, 9, 16, 15, 18, 19], [5, 6, 19, 17, 15], [6, 7, 8, 17, 18], [4, 5, 15, 14, 21], [2, 3, 4, 20, 14], [11, 12, 23, 14, 15], [12, 13, 24, 14, 22], [0, 25, 14, 23, 13], [0, 1, 2, 14, 24]]
theorem checkedRing7045_593 : ReverseStar.ringCheck adjRow7045 orders7045_593 = true := by decide +kernel
noncomputable def orders7047_594 : Rules.Star.Rows := [[2, 3, 4, 16, 15, 14, 19, 18], [9, 10, 21, 20, 19, 13, 15, 17], [6, 7, 17, 14, 13, 16], [4, 5, 6, 15, 13], [7, 8, 9, 14, 15], [1, 2, 13, 19, 22], [13, 14, 20, 22, 18], [0, 22, 19, 14, 21, 12], [10, 11, 12, 20, 14], [0, 1, 18, 19, 20]]
theorem checkedRing7047_594 : ReverseStar.ringCheck adjRow7047 orders7047_594 = true := by decide +kernel
noncomputable def orders7048_595 : Rules.Star.Rows := [[2, 3, 4, 19, 18, 15, 14, 20], [9, 10, 11, 21, 20, 13, 15, 16], [13, 18, 17, 16, 14], [8, 9, 14, 15, 17], [7, 8, 16, 15, 18], [6, 7, 17, 15, 13, 19], [4, 5, 6, 18, 13], [2, 13, 14, 21, 22], [0, 22, 20, 14, 11, 12], [0, 1, 2, 20, 21]]
theorem checkedRing7048_595 : ReverseStar.ringCheck adjRow7048 orders7048_595 = true := by decide +kernel
noncomputable def orders7049_596 : Rules.Star.Rows := [[0, 1, 2, 21, 22, 15, 14, 17], [8, 9, 19, 18, 17, 13, 15, 16], [13, 22, 20, 16, 14], [7, 8, 14, 15, 20], [0, 13, 14, 18, 12], [11, 12, 17, 14, 19], [9, 10, 11, 18, 14], [5, 6, 7, 16, 15, 22], [2, 3, 4, 22, 13], [4, 5, 20, 15, 13, 21]]
theorem checkedRing7049_596 : ReverseStar.ringCheck adjRow7049 orders7049_596 = true := by decide +kernel
noncomputable def orders7050_597 : Rules.Star.Rows := [[10, 11, 16, 15, 14, 18, 19, 20], [2, 3, 4, 21, 18, 13, 15, 17], [0, 17, 14, 13, 16], [0, 15, 13, 11, 12], [0, 1, 2, 14, 15], [13, 14, 21, 22, 19], [8, 20, 13, 18, 22], [8, 9, 10, 13, 19], [4, 5, 6, 22, 18, 14], [6, 7, 8, 19, 18, 21]]
theorem checkedRing7050_597 : ReverseStar.ringCheck adjRow7050 orders7050_597 = true := by decide +kernel
noncomputable def orders7051_598 : Rules.Star.Rows := [[4, 5, 6, 18, 17, 15, 14, 19], [0, 1, 20, 19, 13, 15, 16, 21], [13, 17, 22, 16, 14], [11, 21, 14, 15, 22], [8, 9, 22, 15, 13, 18], [6, 7, 8, 17, 13], [3, 4, 13, 14, 20], [1, 2, 3, 19, 14], [0, 14, 16, 11, 12], [9, 10, 11, 16, 15, 17]]
theorem checkedRing7051_598 : ReverseStar.ringCheck adjRow7051 orders7051_598 = true := by decide +kernel
noncomputable def orders7052_599 : Rules.Star.Rows := [[9, 10, 22, 18, 17, 14, 15, 16], [3, 4, 5, 15, 13, 17, 20, 21], [5, 6, 7, 16, 13, 14], [7, 8, 9, 13, 15], [13, 18, 19, 20, 14], [12, 19, 17, 13, 22], [0, 20, 17, 18, 12], [0, 1, 21, 14, 17, 19], [1, 2, 3, 14, 20], [10, 11, 12, 18, 13]]
theorem checkedRing7052_599 : ReverseStar.ringCheck adjRow7052 orders7052_599 = true := by decide +kernel
noncomputable def orders7053_600 : Rules.Star.Rows := [[0, 1, 2, 19, 18, 14, 15, 16], [8, 9, 17, 15, 13, 18, 21, 22], [11, 16, 13, 14, 17], [0, 13, 15, 11, 12], [9, 10, 11, 15, 14], [13, 19, 20, 21, 14], [2, 3, 20, 18, 13], [3, 4, 5, 21, 18, 19], [5, 6, 22, 14, 18, 20], [6, 7, 8, 14, 21]]
theorem checkedRing7053_600 : ReverseStar.ringCheck adjRow7053 orders7053_600 = true := by decide +kernel
noncomputable def orders7054_601 : Rules.Star.Rows := [[1, 2, 3, 16, 15, 19, 18, 17], [7, 19, 14, 16, 20], [3, 4, 5, 20, 15, 14], [0, 1, 14, 18, 13], [12, 13, 17, 14, 19, 21], [7, 8, 23, 22, 21, 18, 14, 15], [5, 6, 7, 15, 16], [11, 12, 18, 19, 22], [10, 11, 21, 19, 23], [8, 9, 10, 22, 19]]
theorem checkedRing7054_601 : ReverseStar.ringCheck adjRow7054 orders7054_601 = true := by decide +kernel
noncomputable def orders7055_602 : Rules.Star.Rows := [[4, 5, 6, 19, 18, 17, 16, 15], [2, 3, 4, 14, 16], [1, 2, 15, 14, 17, 20], [13, 20, 16, 14, 18], [12, 13, 17, 14, 19, 21], [6, 7, 8, 23, 22, 21, 18, 14], [0, 1, 16, 17, 13], [11, 12, 18, 19, 22], [10, 11, 21, 19, 23], [8, 9, 10, 22, 19]]
theorem checkedRing7055_602 : ReverseStar.ringCheck adjRow7055 orders7055_602 = true := by decide +kernel
noncomputable def orders7057_603 : Rules.Star.Rows := [[6, 7, 8, 18, 17, 16, 14, 15], [3, 4, 15, 13, 16, 21, 22, 23], [4, 5, 6, 13, 14], [12, 21, 14, 13, 17, 20], [13, 18, 19, 20, 16], [8, 9, 10, 19, 17, 13], [10, 11, 20, 17, 18], [11, 12, 16, 17, 19], [0, 22, 14, 16, 12], [0, 1, 23, 14, 21], [1, 2, 3, 14, 22]]
theorem checkedRing7057_603 : ReverseStar.ringCheck adjRow7057 orders7057_603 = true := by decide +kernel
noncomputable def orders7058_604 : Rules.Star.Rows := [[4, 5, 17, 16, 15, 14, 19, 18], [10, 23, 19, 13, 15], [10, 14, 13, 16, 20], [13, 17, 21, 20, 15], [5, 6, 7, 21, 16, 13], [3, 4, 13, 19, 22], [0, 1, 22, 18, 13, 14, 23, 12], [9, 10, 15, 16, 21], [7, 8, 9, 20, 16, 17], [1, 2, 3, 18, 19], [10, 11, 12, 19, 14]]
theorem checkedRing7058_604 : ReverseStar.ringCheck adjRow7058 orders7058_604 = true := by decide +kernel
noncomputable def orders7059_605 : Rules.Star.Rows := [[4, 5, 6, 19, 18, 15, 14, 21], [0, 1, 22, 21, 13, 15, 16, 23], [13, 18, 17, 16, 14], [11, 23, 14, 15, 17], [10, 11, 16, 15, 18], [10, 17, 15, 13, 19, 20], [6, 7, 8, 20, 18, 13], [8, 9, 10, 18, 19], [3, 4, 13, 14, 22], [1, 2, 3, 21, 14], [0, 14, 16, 11, 12]]
theorem checkedRing7059_605 : ReverseStar.ringCheck adjRow7059 orders7059_605 = true := by decide +kernel
noncomputable def orders7060_606 : Rules.Star.Rows := [[5, 6, 7, 18, 14, 15, 21, 22], [10, 11, 12, 16, 15, 13, 18, 19], [13, 14, 16, 17, 21], [0, 17, 15, 14, 12], [0, 1, 21, 15, 16], [7, 20, 19, 14, 13], [9, 10, 14, 18, 20], [7, 8, 9, 19, 18], [1, 23, 22, 13, 15, 17], [3, 4, 5, 13, 21, 23], [1, 2, 3, 22, 21]]
theorem checkedRing7060_606 : ReverseStar.ringCheck adjRow7060 orders7060_606 = true := by decide +kernel
noncomputable def orders7062_607 : Rules.Star.Rows := [[2, 3, 16, 15, 20, 21, 23, 24], [8, 22, 20, 14, 16, 17, 18, 19], [3, 4, 17, 15, 14], [4, 5, 18, 15, 16], [5, 6, 19, 15, 17], [6, 7, 8, 15, 18], [10, 11, 21, 14, 15, 22], [11, 12, 13, 23, 14, 20], [8, 9, 10, 20, 15], [0, 24, 14, 21, 13], [0, 1, 2, 14, 23]]
theorem checkedRing7062_607 : ReverseStar.ringCheck adjRow7062 orders7062_607 = true := by decide +kernel
noncomputable def orders7063_608 : Rules.Star.Rows := [[0, 19, 15, 16, 17, 18, 24, 22], [9, 20, 16, 14, 19, 21, 11, 10], [6, 17, 14, 15, 20, 7], [5, 18, 14, 16, 6], [5, 23, 24, 14, 17], [0, 13, 21, 15, 14], [7, 16, 15, 9, 8], [11, 15, 19, 13, 12], [0, 14, 24, 2, 1], [3, 24, 18, 5, 4], [2, 22, 14, 18, 23, 3]]
theorem checkedRing7063_608 : ReverseStar.ringCheck adjRow7063 orders7063_608 = true := by decide +kernel
noncomputable def orders7064_609 : Rules.Star.Rows := [[8, 9, 20, 19, 15, 16, 17, 18], [4, 16, 14, 19, 24, 23, 22, 21], [4, 5, 17, 14, 15], [5, 6, 18, 14, 16], [6, 7, 8, 14, 17], [11, 12, 24, 15, 14, 20], [9, 10, 11, 19, 14], [2, 3, 4, 15, 22], [1, 2, 21, 15, 23], [0, 1, 22, 15, 24], [0, 23, 15, 19, 12, 13]]
theorem checkedRing7064_609 : ReverseStar.ringCheck adjRow7064 orders7064_609 = true := by decide +kernel
noncomputable def orders7066_610 : Rules.Star.Rows := [[3, 16, 15, 17, 20, 21, 22, 23], [7, 8, 9, 19, 17, 14, 16, 18], [3, 4, 24, 18, 15, 14], [11, 12, 20, 14, 15, 19], [6, 7, 15, 16, 24], [9, 10, 11, 17, 15], [12, 13, 21, 14, 17], [0, 22, 14, 20, 13], [0, 1, 23, 14, 21], [1, 2, 3, 14, 22], [4, 5, 6, 18, 16]]
theorem checkedRing7066_610 : ReverseStar.ringCheck adjRow7066 orders7066_610 = true := by decide +kernel
noncomputable def orders7068_611 : Rules.Star.Rows := [[3, 17, 22, 24, 19, 18, 15, 20], [11, 12, 23, 21, 20, 14, 18, 16], [9, 10, 11, 15, 18], [3, 4, 5, 22, 14], [8, 9, 16, 15, 14, 19], [7, 8, 18, 14, 24], [1, 2, 3, 14, 15, 21], [0, 1, 20, 15, 23], [5, 6, 24, 14, 17], [0, 21, 15, 12, 13], [6, 7, 19, 14, 22]]
theorem checkedRing7068_611 : ReverseStar.ringCheck adjRow7068 orders7068_611 = true := by decide +kernel
noncomputable def orders7070_612 : Rules.Star.Rows := [[4, 16, 15, 18, 20, 21, 22, 23], [7, 8, 9, 19, 18, 14, 16, 17], [4, 5, 17, 15, 14], [5, 6, 7, 15, 16], [11, 12, 20, 14, 15, 19], [9, 10, 11, 18, 15], [12, 24, 21, 14, 18], [0, 1, 22, 14, 20, 24], [1, 2, 23, 14, 21], [2, 3, 4, 14, 22], [0, 21, 20, 12, 13]]
theorem checkedRing7070_612 : ReverseStar.ringCheck adjRow7070 orders7070_612 = true := by decide +kernel
noncomputable def orders7071_613 : Rules.Star.Rows := [[0, 18, 15, 16, 20, 21, 22, 23], [9, 17, 16, 14, 18, 19, 11, 10], [6, 20, 14, 15, 17, 7], [7, 16, 15, 9, 8], [0, 13, 19, 15, 14], [11, 15, 18, 13, 12], [5, 21, 14, 16, 6], [4, 22, 14, 20, 5], [3, 24, 23, 14, 21, 4], [0, 14, 22, 24, 1], [1, 23, 22, 3, 2]]
theorem checkedRing7071_613 : ReverseStar.ringCheck adjRow7071 orders7071_613 = true := by decide +kernel
noncomputable def orders7072_614 : Rules.Star.Rows := [[9, 10, 20, 23, 19, 15, 16, 17], [4, 18, 16, 14, 19, 21, 22, 24], [6, 7, 17, 14, 15, 18], [7, 8, 9, 14, 16], [4, 5, 6, 16, 15], [0, 21, 15, 14, 23], [10, 11, 12, 23, 14], [0, 1, 22, 15, 19], [1, 2, 24, 15, 21], [0, 19, 14, 20, 12, 13], [2, 3, 4, 15, 22]]
theorem checkedRing7072_614 : ReverseStar.ringCheck adjRow7072 orders7072_614 = true := by decide +kernel
noncomputable def orders7073_615 : Rules.Star.Rows := [[10, 11, 20, 23, 19, 15, 16, 17], [5, 18, 16, 14, 19, 21, 22, 24], [7, 8, 17, 14, 15, 18], [8, 9, 10, 14, 16], [5, 6, 7, 16, 15], [0, 21, 15, 14, 23], [11, 12, 13, 23, 14], [0, 1, 2, 22, 15, 19], [2, 3, 24, 15, 21], [0, 19, 14, 20, 13], [3, 4, 5, 15, 22]]
theorem checkedRing7073_615 : ReverseStar.ringCheck adjRow7073 orders7073_615 = true := by decide +kernel
noncomputable def orders7077_616 : Rules.Star.Rows := [[5, 17, 16, 15, 18, 19, 23, 24], [8, 9, 22, 21, 20, 18, 14, 16], [7, 8, 15, 14, 17], [5, 6, 7, 16, 14], [0, 19, 14, 15, 20, 13], [0, 1, 25, 23, 14, 18], [12, 13, 18, 15, 21], [11, 12, 20, 15, 22], [9, 10, 11, 21, 15], [3, 24, 14, 19, 25], [3, 4, 5, 14, 23], [1, 2, 3, 23, 19]]
theorem checkedRing7077_616 : ReverseStar.ringCheck adjRow7077 orders7077_616 = true := by decide +kernel
noncomputable def orders7079_617 : Rules.Star.Rows := [[3, 4, 5, 18, 16, 14, 15, 17], [9, 10, 11, 21, 15, 13, 16, 20], [13, 14, 21, 22, 17], [13, 18, 19, 20, 14], [2, 3, 13, 15, 22], [5, 6, 19, 16, 13], [6, 7, 20, 16, 18], [7, 8, 9, 14, 16, 19], [0, 22, 15, 14, 11, 12], [0, 1, 2, 17, 15, 21]]
theorem checkedRing7079_617 : ReverseStar.ringCheck adjRow7079 orders7079_617 = true := by decide +kernel
noncomputable def orders7080_618 : Rules.Star.Rows := [[7, 8, 9, 16, 15, 18, 19, 21], [0, 20, 18, 14, 16, 17, 12, 13], [9, 10, 17, 15, 14], [10, 11, 12, 15, 16], [14, 15, 20, 23, 22, 19], [4, 5, 21, 14, 18, 22], [0, 1, 23, 18, 15], [5, 6, 7, 14, 19], [3, 4, 19, 18, 23], [1, 2, 3, 22, 18, 20]]
theorem checkedRing7080_618 : ReverseStar.ringCheck adjRow7080 orders7080_618 = true := by decide +kernel
noncomputable def orders7081_619 : Rules.Star.Rows := [[3, 4, 5, 17, 16, 15, 19, 18], [10, 19, 14, 16, 20], [14, 17, 21, 20, 15], [5, 6, 7, 21, 16, 14], [1, 2, 3, 14, 19, 22, 24, 23], [10, 11, 22, 18, 14, 15], [9, 10, 15, 16, 21], [7, 8, 9, 20, 16, 17], [11, 12, 24, 18, 19], [0, 1, 18, 24, 13], [12, 13, 23, 18, 22]]
theorem checkedRing7081_619 : ReverseStar.ringCheck adjRow7081 orders7081_619 = true := by decide +kernel
noncomputable def orders7082_620 : Rules.Star.Rows := [[1, 2, 22, 21, 20, 16, 15, 17], [10, 11, 12, 18, 17, 14, 16, 19], [7, 8, 19, 15, 14, 20], [0, 1, 14, 15, 18], [0, 17, 15, 12, 13], [8, 9, 10, 15, 16], [7, 16, 14, 21, 23], [14, 22, 24, 23, 20], [2, 3, 4, 24, 21, 14], [6, 7, 20, 21, 24], [4, 5, 6, 23, 21, 22]]
theorem checkedRing7082_620 : ReverseStar.ringCheck adjRow7082 orders7082_620 = true := by decide +kernel
noncomputable def orders7083_621 : Rules.Star.Rows := [[10, 11, 22, 21, 20, 15, 16, 18], [2, 3, 4, 17, 16, 14, 20, 24], [8, 18, 14, 15, 17, 19], [4, 5, 6, 19, 16, 15], [8, 9, 10, 14, 16], [6, 7, 8, 16, 17], [14, 21, 23, 24, 15], [13, 23, 20, 14, 22], [11, 12, 13, 21, 14], [0, 24, 20, 21, 13], [0, 1, 2, 15, 20, 23]]
theorem checkedRing7083_621 : ReverseStar.ringCheck adjRow7083 orders7083_621 = true := by decide +kernel
noncomputable def orders7087_622 : Rules.Star.Rows := [[10, 11, 12, 23, 22, 18, 15, 16], [5, 6, 17, 16, 14, 18, 19, 20], [8, 9, 10, 14, 15, 17], [6, 7, 8, 16, 15], [14, 22, 21, 19, 15], [3, 20, 15, 18, 21], [3, 4, 5, 15, 19], [2, 3, 19, 18, 22], [2, 21, 18, 14, 23, 24], [0, 24, 22, 14, 12, 13], [0, 1, 2, 22, 23]]
theorem checkedRing7087_622 : ReverseStar.ringCheck adjRow7087 orders7087_622 = true := by decide +kernel
noncomputable def orders7088_623 : Rules.Star.Rows := [[0, 1, 2, 24, 23, 16, 15, 17], [14, 16, 18, 19, 20, 21, 22, 17], [5, 6, 18, 15, 14, 23], [0, 14, 15, 22, 12, 13], [6, 7, 8, 19, 15, 16], [8, 9, 20, 15, 18], [9, 10, 21, 15, 19], [10, 11, 22, 15, 20], [11, 12, 17, 15, 21], [4, 5, 16, 14, 24], [2, 3, 4, 23, 14]]
theorem checkedRing7088_623 : ReverseStar.ringCheck adjRow7088 orders7088_623 = true := by decide +kernel
noncomputable def orders7089_624 : Rules.Star.Rows := [[7, 8, 9, 20, 19, 14, 15, 16], [2, 3, 18, 15, 13, 19, 21, 24], [13, 14, 18, 17, 16], [6, 7, 13, 15, 17], [5, 6, 16, 15, 18], [3, 4, 5, 17, 15, 14], [11, 22, 21, 14, 13, 20], [9, 10, 11, 19, 13], [14, 19, 22, 23, 24], [11, 12, 23, 21, 19], [0, 24, 21, 22, 12], [0, 1, 2, 14, 21, 23]]
theorem checkedRing7089_624 : ReverseStar.ringCheck adjRow7089 orders7089_624 = true := by decide +kernel
noncomputable def orders7090_625 : Rules.Star.Rows := [[4, 21, 19, 15, 17, 16, 24, 25], [9, 10, 11, 18, 17, 14, 19, 20], [0, 1, 24, 14, 17, 23], [14, 15, 18, 23, 16], [11, 12, 23, 17, 15], [7, 20, 15, 14, 21, 22], [7, 8, 9, 15, 19], [4, 5, 22, 19, 14], [5, 6, 7, 19, 21], [0, 16, 17, 18, 12, 13], [1, 2, 25, 14, 16], [2, 3, 4, 14, 24]]
theorem checkedRing7090_625 : ReverseStar.ringCheck adjRow7090 orders7090_625 = true := by decide +kernel
noncomputable def orders7093_626 : Rules.Star.Rows := [[10, 11, 12, 17, 16, 15, 18, 20], [1, 2, 23, 22, 21, 18, 14, 16], [0, 1, 15, 14, 17], [0, 16, 14, 12, 13], [14, 15, 21, 19, 20], [8, 9, 20, 18, 21], [9, 10, 14, 18, 19], [8, 19, 18, 15, 22, 25], [6, 25, 21, 15, 23, 24], [2, 3, 4, 24, 22, 15], [4, 5, 6, 22, 23], [6, 7, 8, 21, 22]]
theorem checkedRing7093_626 : ReverseStar.ringCheck adjRow7093 orders7093_626 = true := by decide +kernel
noncomputable def orders7101_627 : Rules.Star.Rows := [[9, 10, 11, 18, 17, 16, 19, 20], [5, 6, 19, 15, 17, 21, 22, 23], [13, 24, 21, 16, 15, 18], [11, 12, 13, 17, 15], [6, 7, 20, 15, 16], [7, 8, 9, 15, 19], [0, 25, 22, 16, 17, 24], [2, 26, 23, 16, 21, 25], [4, 5, 16, 22, 26], [0, 21, 17, 13, 14], [0, 1, 2, 22, 21], [2, 3, 4, 23, 22]]
theorem checkedRing7101_627 : ReverseStar.ringCheck adjRow7101 orders7101_627 = true := by decide +kernel
noncomputable def orders7103_628 : Rules.Star.Rows := [[3, 17, 16, 15, 9, 20, 19, 18], [8, 9, 14, 16, 21], [14, 17, 22, 21, 15], [3, 4, 5, 22, 16, 14], [1, 2, 3, 14, 19, 23, 26, 25], [14, 20, 24, 23, 18], [9, 10, 11, 24, 19, 14], [7, 8, 15, 16, 22], [5, 6, 7, 21, 16, 17], [12, 26, 18, 19, 24], [11, 12, 23, 19, 20], [0, 1, 18, 26, 13], [12, 13, 25, 18, 23]]
theorem checkedRing7103_628 : ReverseStar.ringCheck adjRow7103 orders7103_628 = true := by decide +kernel
end DFlat.Cartwheel.Cover
