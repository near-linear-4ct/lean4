import ReverseStar
import AdjProbeRows57
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders3652_4650 : Rules.Star.Rows := [[1, 16, 17, 18, 7, 20, 21], [0, 19, 26, 25, 17, 15, 1], [10, 24, 18, 15, 16, 25], [7, 15, 17, 24, 8], [0, 14, 13, 26, 16], [5, 22, 21, 15, 7, 6], [1, 15, 20, 22, 23, 2], [4, 23, 21, 20, 5], [2, 21, 22, 4, 3], [8, 18, 17, 10, 9], [10, 17, 16, 26, 12, 11], [12, 25, 16, 19, 13]]
theorem checkedRing3652_4650 : ReverseStar.ringCheck adjRow3652 orders3652_4650 = true := by decide +kernel
noncomputable def orders3653_4651 : Rules.Star.Rows := [[1, 16, 17, 18, 7, 21, 20], [0, 19, 26, 25, 17, 15, 1], [10, 24, 18, 15, 16, 25], [7, 15, 17, 24, 8], [0, 14, 13, 26, 16], [1, 15, 21, 22, 3, 2], [6, 23, 22, 20, 15, 7], [3, 20, 21, 23, 4], [4, 22, 21, 6, 5], [8, 18, 17, 10, 9], [10, 17, 16, 26, 12, 11], [12, 25, 16, 19, 13]]
theorem checkedRing3653_4651 : ReverseStar.ringCheck adjRow3653 orders3653_4651 = true := by decide +kernel
noncomputable def orders3657_4652 : Rules.Star.Rows := [[1, 16, 17, 18, 8, 22, 21], [0, 19, 25, 20, 17, 15, 1], [10, 18, 15, 16, 20, 11], [8, 15, 17, 10, 9], [0, 14, 13, 25, 16], [11, 17, 16, 25, 12], [1, 15, 22, 23, 3, 2], [8, 24, 26, 23, 21, 15], [3, 21, 22, 26, 4], [6, 26, 22, 8, 7], [12, 20, 16, 19, 13], [4, 23, 22, 24, 6, 5]]
theorem checkedRing3657_4652 : ReverseStar.ringCheck adjRow3657 orders3657_4652 = true := by decide +kernel
noncomputable def orders3658_4653 : Rules.Star.Rows := [[1, 16, 17, 18, 8, 21, 22], [0, 19, 25, 20, 17, 15, 1], [10, 18, 15, 16, 20, 11], [8, 15, 17, 10, 9], [0, 14, 13, 25, 16], [11, 17, 16, 25, 12], [6, 23, 22, 15, 8, 7], [1, 15, 21, 23, 26, 24], [5, 26, 22, 21, 6], [1, 22, 26, 3, 2], [12, 20, 16, 19, 13], [3, 24, 22, 23, 5, 4]]
theorem checkedRing3658_4653 : ReverseStar.ringCheck adjRow3658 orders3658_4653 = true := by decide +kernel
noncomputable def orders3659_4654 : Rules.Star.Rows := [[1, 16, 18, 17, 8, 20, 22], [0, 25, 18, 15, 1], [8, 15, 18, 24, 9], [13, 19, 24, 17, 15, 16, 25], [11, 24, 18, 13, 12], [6, 21, 22, 15, 8, 7], [5, 26, 22, 20, 6], [1, 15, 20, 21, 26, 23], [1, 22, 26, 3, 2], [9, 17, 18, 19, 11, 10], [0, 14, 13, 18, 16], [3, 23, 22, 21, 5, 4]]
theorem checkedRing3659_4654 : ReverseStar.ringCheck adjRow3659 orders3659_4654 = true := by decide +kernel
noncomputable def orders3660_4655 : Rules.Star.Rows := [[4, 17, 16, 13, 20, 19, 18], [13, 15, 17, 21, 14], [3, 24, 21, 16, 15, 4], [4, 15, 19, 22, 25, 5], [9, 22, 18, 15, 20, 23, 26], [12, 23, 19, 15, 13], [0, 14, 16, 17, 24, 1], [7, 25, 18, 19, 9, 8], [11, 26, 19, 20, 12], [1, 21, 17, 3, 2], [5, 18, 22, 7, 6], [9, 19, 23, 11, 10]]
theorem checkedRing3660_4655 : ReverseStar.ringCheck adjRow3660 orders3660_4655 = true := by decide +kernel
noncomputable def orders3664_4656 : Rules.Star.Rows := [[0, 1, 16, 18, 19], [1, 2, 3, 18, 15], [3, 20, 21, 22, 13, 19, 18], [3, 17, 19, 15, 16], [0, 15, 18, 17, 13, 14], [3, 4, 27, 26, 25, 21, 17], [9, 23, 22, 17, 20, 25], [12, 13, 17, 21, 23, 24], [9, 10, 24, 22, 21], [10, 11, 12, 22, 23], [7, 8, 9, 21, 20, 26], [6, 7, 25, 20, 27], [4, 5, 6, 26, 20]]
theorem checkedRing3664_4656 : ReverseStar.ringCheck adjRow3664 orders3664_4656 = true := by decide +kernel
noncomputable def orders3666_4657 : Rules.Star.Rows := [[0, 16, 17, 18, 6, 21, 20], [0, 19, 27, 24, 26, 17, 15], [9, 23, 18, 15, 16, 26], [6, 15, 17, 23, 7], [0, 14, 13, 27, 16], [0, 15, 21, 22, 2, 1], [5, 25, 22, 20, 15, 6], [2, 20, 21, 25, 3], [7, 18, 17, 9, 8], [10, 26, 16, 27, 11], [3, 22, 21, 5, 4], [9, 17, 16, 24, 10], [11, 24, 16, 19, 13, 12]]
theorem checkedRing3666_4657 : ReverseStar.ringCheck adjRow3666 orders3666_4657 = true := by decide +kernel
noncomputable def orders3668_4658 : Rules.Star.Rows := [[0, 16, 26, 5, 21, 20, 19], [0, 18, 17, 26, 15], [2, 3, 26, 16, 18], [0, 1, 2, 17, 16], [0, 15, 20, 27, 25, 24, 14], [9, 27, 19, 15, 21, 22], [5, 23, 22, 20, 15], [7, 8, 9, 20, 21, 23], [5, 6, 7, 22, 21], [12, 13, 14, 19, 25], [11, 12, 24, 19, 27], [3, 4, 5, 15, 16, 17], [9, 10, 11, 25, 19, 20]]
theorem checkedRing3668_4658 : ReverseStar.ringCheck adjRow3668 orders3668_4658 = true := by decide +kernel
noncomputable def orders3669_4659 : Rules.Star.Rows := [[2, 3, 19, 18, 16], [0, 1, 2, 15, 18], [0, 18, 19, 5, 20, 21, 22], [0, 16, 15, 19, 17], [3, 4, 5, 17, 18, 15], [5, 6, 27, 26, 25, 21, 17], [11, 23, 22, 17, 20, 25], [0, 17, 21, 23, 24, 14], [11, 12, 24, 22, 21], [12, 13, 14, 22, 23], [9, 10, 11, 21, 20, 26], [8, 9, 25, 20, 27], [6, 7, 8, 26, 20]]
theorem checkedRing3669_4659 : ReverseStar.ringCheck adjRow3669 orders3669_4659 = true := by decide +kernel
noncomputable def orders3670_4660 : Rules.Star.Rows := [[15, 16, 17, 18, 19, 20, 21], [12, 13, 16, 14, 21], [0, 1, 17, 14, 15, 13], [1, 2, 3, 18, 14, 16], [3, 4, 5, 19, 14, 17], [5, 6, 7, 20, 14, 18], [7, 8, 9, 22, 21, 14, 19], [11, 12, 15, 14, 20, 22], [9, 10, 11, 21, 20]]
theorem checkedRing3670_4660 : ReverseStar.ringCheck adjRow3670 orders3670_4660 = true := by decide +kernel
noncomputable def orders3671_4661 : Rules.Star.Rows := [[3, 4, 17, 18, 14, 15, 16], [13, 18, 21, 19, 15], [13, 14, 19, 22, 20, 16], [1, 2, 3, 13, 15, 20], [4, 5, 6, 18, 13], [6, 7, 8, 21, 14, 13, 17], [10, 22, 15, 14, 21], [0, 1, 16, 15, 22, 12], [8, 9, 10, 19, 14, 18], [10, 11, 12, 20, 15, 19]]
theorem checkedRing3671_4661 : ReverseStar.ringCheck adjRow3671 orders3671_4661 = true := by decide +kernel
noncomputable def orders3672_4662 : Rules.Star.Rows := [[5, 6, 7, 14, 20, 19], [7, 8, 9, 15, 20, 13], [9, 10, 11, 22, 20, 14], [1, 2, 3, 19, 20, 17, 18], [16, 20, 22, 21, 18], [0, 1, 16, 17, 21, 12], [3, 4, 5, 13, 20, 16], [13, 14, 15, 22, 17, 16, 19], [11, 12, 18, 17, 22], [11, 21, 17, 20, 15]]
theorem checkedRing3672_4662 : ReverseStar.ringCheck adjRow3672 orders3672_4662 = true := by decide +kernel
noncomputable def orders3673_4663 : Rules.Star.Rows := [[14, 15, 16, 17, 18, 19, 20], [0, 21, 15, 13, 20, 2, 1], [13, 14, 21, 22, 16], [9, 17, 13, 15, 22], [8, 18, 13, 16, 9], [6, 19, 13, 17, 8, 7], [4, 20, 13, 18, 6, 5], [2, 14, 13, 19, 4, 3], [0, 12, 11, 22, 15, 14], [9, 16, 15, 21, 11, 10]]
theorem checkedRing3673_4663 : ReverseStar.ringCheck adjRow3673 orders3673_4663 = true := by decide +kernel
noncomputable def orders3674_4664 : Rules.Star.Rows := [[15, 16, 17, 18, 19, 20, 21], [10, 16, 14, 21, 23], [8, 17, 14, 15, 10, 9], [6, 18, 14, 16, 8, 7], [4, 22, 19, 14, 17, 6, 5], [1, 20, 14, 18, 22, 2], [0, 13, 21, 14, 19, 1], [12, 23, 15, 14, 20, 13], [2, 19, 18, 4, 3], [10, 15, 21, 12, 11]]
theorem checkedRing3674_4664 : ReverseStar.ringCheck adjRow3674 orders3674_4664 = true := by decide +kernel
noncomputable def orders3675_4665 : Rules.Star.Rows := [[3, 4, 5, 17, 18, 15, 16], [14, 18, 21, 19, 16], [1, 2, 3, 14, 15, 19], [5, 6, 22, 20, 18, 14], [10, 23, 21, 15, 14, 17, 20], [0, 1, 16, 15, 21, 13], [8, 9, 10, 18, 17, 22], [12, 13, 19, 15, 18, 23], [6, 7, 8, 20, 17], [10, 11, 12, 21, 18]]
theorem checkedRing3675_4665 : ReverseStar.ringCheck adjRow3675 orders3675_4665 = true := by decide +kernel
noncomputable def orders3676_4666 : Rules.Star.Rows := [[2, 3, 4, 20, 16, 15, 17], [10, 18, 23, 17, 14, 16, 19], [14, 20, 21, 22, 19, 15], [0, 1, 2, 14, 15, 23], [10, 11, 12, 23, 15], [8, 9, 10, 15, 16, 22], [4, 5, 6, 21, 16, 14], [6, 7, 22, 16, 20], [7, 8, 19, 16, 21], [0, 17, 15, 18, 12, 13]]
theorem checkedRing3676_4666 : ReverseStar.ringCheck adjRow3676 orders3676_4666 = true := by decide +kernel
noncomputable def orders3677_4667 : Rules.Star.Rows := [[15, 17, 16, 22, 21, 20, 19], [1, 17, 14, 19, 2], [0, 13, 18, 23, 22, 14, 17], [0, 16, 14, 15, 1], [11, 23, 16, 13, 12], [2, 15, 14, 20, 4, 3], [4, 19, 14, 21, 6, 5], [6, 20, 14, 22, 8, 7], [8, 21, 14, 16, 23, 9], [9, 22, 16, 18, 11, 10]]
theorem checkedRing3677_4667 : ReverseStar.ringCheck adjRow3677 orders3677_4667 = true := by decide +kernel
noncomputable def orders3678_4668 : Rules.Star.Rows := [[5, 6, 17, 18, 19, 15, 16], [1, 20, 16, 14, 19], [3, 4, 5, 14, 15, 20], [6, 7, 8, 21, 18, 14], [14, 17, 21, 23, 22, 19], [0, 1, 15, 14, 18, 22, 13], [1, 2, 3, 16, 15], [8, 9, 10, 23, 18, 17], [12, 13, 19, 18, 23], [10, 11, 12, 22, 18, 21]]
theorem checkedRing3678_4668 : ReverseStar.ringCheck adjRow3678 orders3678_4668 = true := by decide +kernel
noncomputable def orders3679_4669 : Rules.Star.Rows := [[3, 4, 15, 16, 17, 18, 19], [4, 5, 6, 20, 16, 14], [8, 9, 17, 14, 15, 20], [9, 10, 11, 21, 18, 14, 16], [14, 17, 21, 23, 22, 19], [1, 2, 3, 14, 18, 22], [6, 7, 8, 16, 15], [11, 12, 23, 18, 17], [0, 1, 19, 18, 23, 13], [12, 13, 22, 18, 21]]
theorem checkedRing3679_4669 : ReverseStar.ringCheck adjRow3679 orders3679_4669 = true := by decide +kernel
noncomputable def orders3680_4670 : Rules.Star.Rows := [[0, 1, 2, 16, 15, 17, 18], [6, 7, 19, 17, 14, 16, 22], [2, 23, 22, 15, 14], [14, 15, 19, 20, 21, 18], [0, 14, 17, 21, 12, 13], [7, 8, 20, 17, 15], [8, 9, 10, 21, 17, 19], [10, 11, 12, 18, 17, 20], [4, 5, 6, 15, 16, 23], [2, 3, 4, 22, 16]]
theorem checkedRing3680_4670 : ReverseStar.ringCheck adjRow3680 orders3680_4670 = true := by decide +kernel
noncomputable def orders3681_4671 : Rules.Star.Rows := [[3, 4, 5, 15, 16, 17, 18], [5, 6, 19, 16, 14], [10, 20, 17, 14, 15, 19, 22], [14, 16, 20, 23, 21, 18], [1, 2, 3, 14, 17, 21], [6, 7, 8, 22, 16, 15], [10, 11, 23, 17, 16], [0, 1, 18, 17, 23, 13], [8, 9, 10, 16, 19], [11, 12, 13, 21, 17, 20]]
theorem checkedRing3681_4671 : ReverseStar.ringCheck adjRow3681 orders3681_4671 = true := by decide +kernel
noncomputable def orders3682_4672 : Rules.Star.Rows := [[8, 9, 19, 18, 17, 16, 15], [6, 7, 8, 14, 16], [4, 5, 6, 15, 14, 17], [3, 4, 16, 14, 18, 20], [14, 19, 21, 22, 20, 17], [9, 10, 11, 23, 21, 18, 14], [1, 2, 3, 17, 18, 22], [13, 22, 18, 19, 23], [0, 1, 20, 18, 21, 13], [11, 12, 13, 21, 19]]
theorem checkedRing3682_4672 : ReverseStar.ringCheck adjRow3682 orders3682_4672 = true := by decide +kernel
noncomputable def orders3683_4673 : Rules.Star.Rows := [[2, 3, 4, 20, 19, 18, 15], [0, 1, 2, 14, 18, 17, 16], [0, 15, 17, 12, 13], [11, 12, 16, 15, 18], [11, 17, 15, 14, 19, 21], [14, 20, 23, 22, 21, 18], [4, 5, 6, 23, 19, 14], [9, 10, 11, 18, 19, 22], [7, 8, 9, 21, 19, 23], [6, 7, 22, 19, 20]]
theorem checkedRing3683_4673 : ReverseStar.ringCheck adjRow3683 orders3683_4673 = true := by decide +kernel
noncomputable def orders3684_4674 : Rules.Star.Rows := [[5, 6, 7, 17, 15, 16, 21], [14, 17, 18, 22, 19, 20, 16], [2, 3, 21, 14, 15, 20], [7, 8, 18, 15, 14], [8, 9, 23, 22, 15, 17], [0, 20, 15, 22, 12, 13], [0, 1, 2, 16, 15, 19], [3, 4, 5, 14, 16], [11, 12, 19, 15, 18, 23], [9, 10, 11, 22, 18]]
theorem checkedRing3684_4674 : ReverseStar.ringCheck adjRow3684 orders3684_4674 = true := by decide +kernel
noncomputable def orders3685_4675 : Rules.Star.Rows := [[4, 5, 6, 17, 15, 16, 21], [14, 17, 18, 22, 19, 20, 16], [1, 2, 21, 14, 15, 20], [6, 7, 18, 15, 14], [7, 8, 9, 22, 15, 17], [11, 12, 23, 20, 15, 22], [0, 1, 16, 15, 19, 23], [2, 3, 4, 14, 16], [9, 10, 11, 19, 15, 18], [0, 20, 19, 12, 13]]
theorem checkedRing3685_4675 : ReverseStar.ringCheck adjRow3685 orders3685_4675 = true := by decide +kernel
noncomputable def orders3686_4676 : Rules.Star.Rows := [[4, 5, 6, 17, 15, 16, 21], [14, 17, 18, 22, 19, 20, 16], [1, 2, 21, 14, 15, 20], [6, 7, 8, 18, 15, 14], [8, 9, 22, 15, 17], [11, 12, 23, 20, 15, 22], [0, 1, 16, 15, 19, 23], [2, 3, 4, 14, 16], [9, 10, 11, 19, 15, 18], [0, 20, 19, 12, 13]]
theorem checkedRing3686_4676 : ReverseStar.ringCheck adjRow3686 orders3686_4676 = true := by decide +kernel
noncomputable def orders3687_4677 : Rules.Star.Rows := [[7, 8, 15, 16, 17, 18, 19], [8, 9, 20, 16, 14], [14, 15, 20, 23, 21, 17], [1, 2, 18, 14, 16, 21], [2, 3, 4, 22, 19, 14, 17], [6, 7, 14, 18, 22], [9, 10, 11, 23, 16, 15], [0, 1, 17, 16, 23, 13], [4, 5, 6, 19, 18], [11, 12, 13, 21, 16, 20]]
theorem checkedRing3687_4677 : ReverseStar.ringCheck adjRow3687 orders3687_4677 = true := by decide +kernel
noncomputable def orders3688_4678 : Rules.Star.Rows := [[0, 1, 16, 15, 17, 21, 18], [14, 16, 20, 22, 19, 23, 17], [1, 2, 3, 20, 15, 14], [9, 10, 21, 14, 15, 23], [0, 14, 21, 12, 13], [6, 7, 23, 15, 22], [3, 4, 22, 15, 16], [10, 11, 12, 18, 14, 17], [4, 5, 6, 19, 15, 20], [7, 8, 9, 17, 15, 19]]
theorem checkedRing3688_4678 : ReverseStar.ringCheck adjRow3688 orders3688_4678 = true := by decide +kernel
noncomputable def orders3689_4679 : Rules.Star.Rows := [[5, 6, 7, 18, 15, 16, 17], [12, 19, 16, 14, 18, 21], [14, 15, 19, 22, 20, 17], [3, 4, 5, 14, 16, 20], [7, 8, 9, 23, 21, 15, 14], [12, 13, 22, 16, 15], [1, 2, 3, 17, 16, 22], [11, 12, 15, 18, 23], [0, 1, 20, 16, 19, 13], [9, 10, 11, 21, 18]]
theorem checkedRing3689_4679 : ReverseStar.ringCheck adjRow3689 orders3689_4679 = true := by decide +kernel
noncomputable def orders3690_4680 : Rules.Star.Rows := [[0, 1, 17, 23, 20, 15, 18], [14, 20, 21, 22, 16, 19, 18], [10, 11, 19, 15, 22], [1, 2, 3, 23, 14], [0, 14, 15, 19, 12, 13], [11, 12, 18, 15, 16], [5, 6, 21, 15, 14, 23], [6, 7, 8, 22, 15, 20], [8, 9, 10, 16, 15, 21], [3, 4, 5, 20, 14, 17]]
theorem checkedRing3690_4680 : ReverseStar.ringCheck adjRow3690 orders3690_4680 = true := by decide +kernel
noncomputable def orders3691_4681 : Rules.Star.Rows := [[1, 2, 15, 16, 17, 18, 19], [2, 3, 4, 16, 14], [4, 5, 6, 20, 17, 14, 15], [8, 21, 18, 14, 16, 20], [14, 17, 21, 23, 22, 19], [0, 1, 14, 18, 22, 13], [6, 7, 8, 17, 16], [8, 9, 10, 23, 18, 17], [12, 13, 19, 18, 23], [10, 11, 12, 22, 18, 21]]
theorem checkedRing3691_4681 : ReverseStar.ringCheck adjRow3691 orders3691_4681 = true := by decide +kernel
noncomputable def orders3692_4682 : Rules.Star.Rows := [[10, 11, 12, 22, 16, 15, 21], [14, 16, 17, 18, 19, 20, 21], [2, 17, 15, 14, 22, 23], [2, 3, 4, 18, 15, 16], [4, 5, 6, 19, 15, 17], [6, 7, 8, 20, 15, 18], [8, 9, 21, 15, 19], [9, 10, 14, 15, 20], [0, 23, 16, 14, 12, 13], [0, 1, 2, 16, 22]]
theorem checkedRing3692_4682 : ReverseStar.ringCheck adjRow3692 orders3692_4682 = true := by decide +kernel
noncomputable def orders3693_4683 : Rules.Star.Rows := [[5, 6, 7, 17, 15, 16, 22], [14, 17, 18, 19, 20, 21, 16], [2, 3, 22, 14, 15, 21], [7, 8, 9, 18, 15, 14], [9, 10, 19, 15, 17], [10, 11, 23, 20, 15, 18], [0, 21, 15, 19, 23, 13], [0, 1, 2, 16, 15, 20], [3, 4, 5, 14, 16], [11, 12, 13, 20, 19]]
theorem checkedRing3693_4683 : ReverseStar.ringCheck adjRow3693 orders3693_4683 = true := by decide +kernel
noncomputable def orders3694_4684 : Rules.Star.Rows := [[5, 6, 20, 16, 15, 17, 18], [0, 1, 17, 14, 16, 23, 19], [14, 20, 22, 21, 23, 15], [1, 2, 3, 18, 14, 15], [3, 4, 5, 14, 17], [0, 15, 23, 12, 13], [6, 7, 8, 22, 16, 14], [10, 11, 23, 16, 22], [8, 9, 10, 21, 16, 20], [11, 12, 19, 15, 16, 21]]
theorem checkedRing3694_4684 : ReverseStar.ringCheck adjRow3694 orders3694_4684 = true := by decide +kernel
noncomputable def orders3695_4685 : Rules.Star.Rows := [[3, 4, 20, 16, 15, 17, 19], [11, 12, 18, 17, 14, 16, 21], [14, 20, 22, 23, 21, 15], [0, 1, 19, 14, 15, 18], [0, 17, 15, 12, 13], [1, 2, 3, 14, 17], [4, 5, 6, 22, 16, 14], [9, 10, 11, 15, 16, 23], [6, 7, 23, 16, 20], [7, 8, 9, 21, 16, 22]]
theorem checkedRing3695_4685 : ReverseStar.ringCheck adjRow3695 orders3695_4685 = true := by decide +kernel
noncomputable def orders3696_4686 : Rules.Star.Rows := [[2, 3, 4, 19, 16, 15, 20], [9, 10, 21, 20, 14, 16, 17], [14, 19, 18, 17, 15], [8, 9, 15, 16, 18], [6, 7, 8, 17, 16, 19], [4, 5, 6, 18, 16, 14], [2, 14, 15, 21, 22, 23], [10, 11, 12, 22, 20, 15], [0, 23, 20, 21, 12, 13], [0, 1, 2, 20, 22]]
theorem checkedRing3696_4686 : ReverseStar.ringCheck adjRow3696 orders3696_4686 = true := by decide +kernel
noncomputable def orders3697_4687 : Rules.Star.Rows := [[5, 6, 7, 17, 16, 15, 21], [0, 22, 21, 14, 16, 18, 13], [14, 17, 19, 20, 18, 15], [7, 8, 9, 19, 16, 14], [11, 12, 13, 15, 16, 20], [9, 10, 20, 16, 17], [10, 11, 18, 16, 19], [4, 5, 14, 15, 22, 23], [0, 1, 2, 23, 21, 15], [2, 3, 4, 21, 22]]
theorem checkedRing3697_4687 : ReverseStar.ringCheck adjRow3697 orders3697_4687 = true := by decide +kernel
noncomputable def orders3698_4688 : Rules.Star.Rows := [[5, 6, 15, 16, 17, 18, 19], [6, 7, 8, 16, 14], [8, 9, 10, 20, 17, 14, 15], [14, 16, 20, 23, 21, 18], [1, 22, 19, 14, 17, 21], [3, 4, 5, 14, 18, 22], [10, 11, 23, 17, 16], [0, 1, 18, 17, 23, 13], [1, 2, 3, 19, 18], [11, 12, 13, 21, 17, 20]]
theorem checkedRing3698_4688 : ReverseStar.ringCheck adjRow3698 orders3698_4688 = true := by decide +kernel
noncomputable def orders3699_4689 : Rules.Star.Rows := [[4, 5, 6, 17, 15, 16, 21], [14, 17, 18, 22, 19, 20, 16], [1, 2, 21, 14, 15, 20], [6, 7, 8, 18, 15, 14], [8, 9, 10, 22, 15, 17], [11, 12, 23, 20, 15, 22], [0, 1, 16, 15, 19, 23], [2, 3, 4, 14, 16], [10, 11, 19, 15, 18], [0, 20, 19, 12, 13]]
theorem checkedRing3699_4689 : ReverseStar.ringCheck adjRow3699 orders3699_4689 = true := by decide +kernel
noncomputable def orders3700_4690 : Rules.Star.Rows := [[3, 4, 19, 15, 16, 17, 18], [14, 19, 22, 20, 16], [9, 10, 17, 14, 15, 20], [10, 11, 23, 21, 18, 14, 16], [1, 2, 3, 14, 17, 21], [4, 5, 6, 22, 15, 14], [8, 9, 16, 15, 22], [0, 1, 18, 17, 23, 13], [6, 7, 8, 20, 15, 19], [11, 12, 13, 21, 17]]
theorem checkedRing3700_4690 : ReverseStar.ringCheck adjRow3700 orders3700_4690 = true := by decide +kernel
noncomputable def orders3701_4691 : Rules.Star.Rows := [[0, 1, 17, 21, 20, 15, 18], [14, 20, 16, 19, 23, 22, 18], [6, 7, 19, 15, 20], [1, 2, 3, 21, 14], [0, 14, 15, 22, 12, 13], [7, 8, 23, 15, 16], [5, 6, 16, 15, 14, 21], [3, 4, 5, 20, 14, 17], [10, 11, 12, 18, 15, 23], [8, 9, 10, 22, 15, 19]]
theorem checkedRing3701_4691 : ReverseStar.ringCheck adjRow3701 orders3701_4691 = true := by decide +kernel
noncomputable def orders3702_4692 : Rules.Star.Rows := [[3, 4, 16, 15, 19, 18, 17], [14, 16, 20, 22, 19], [4, 5, 6, 20, 15, 14], [1, 2, 3, 14, 18, 21], [11, 23, 21, 17, 14, 19], [9, 10, 11, 18, 14, 15, 22], [6, 7, 8, 22, 15, 16], [0, 1, 17, 18, 23, 13], [8, 9, 19, 15, 20], [11, 12, 13, 21, 18]]
theorem checkedRing3702_4692 : ReverseStar.ringCheck adjRow3702 orders3702_4692 = true := by decide +kernel
noncomputable def orders3703_4693 : Rules.Star.Rows := [[15, 16, 17, 18, 19, 20, 21], [3, 22, 16, 14, 21], [5, 6, 17, 14, 15, 22], [6, 7, 8, 18, 14, 16], [8, 9, 10, 19, 14, 17], [10, 11, 23, 20, 14, 18], [0, 1, 21, 14, 19, 23, 13], [1, 2, 3, 15, 14, 20], [3, 4, 5, 16, 15], [11, 12, 13, 20, 19]]
theorem checkedRing3703_4693 : ReverseStar.ringCheck adjRow3703 orders3703_4693 = true := by decide +kernel
noncomputable def orders3704_4694 : Rules.Star.Rows := [[4, 5, 6, 22, 21, 16, 15], [2, 3, 4, 14, 16, 17, 18], [14, 21, 20, 19, 17, 15], [12, 23, 18, 15, 16, 19], [0, 1, 2, 15, 17, 23], [10, 11, 12, 17, 16, 20], [8, 9, 10, 19, 16, 21], [8, 20, 16, 14, 22], [6, 7, 8, 21, 14], [0, 18, 17, 12, 13]]
theorem checkedRing3704_4694 : ReverseStar.ringCheck adjRow3704 orders3704_4694 = true := by decide +kernel
noncomputable def orders3705_4695 : Rules.Star.Rows := [[15, 16, 17, 18, 19, 20, 21], [6, 16, 14, 21, 7], [4, 17, 14, 15, 6, 5], [3, 18, 14, 16, 4], [1, 22, 19, 14, 17, 3, 2], [11, 20, 14, 18, 22, 23], [9, 21, 14, 19, 11, 10], [7, 15, 14, 20, 9, 8], [0, 13, 23, 19, 18, 1], [11, 19, 22, 13, 12]]
theorem checkedRing3705_4695 : ReverseStar.ringCheck adjRow3705 orders3705_4695 = true := by decide +kernel
noncomputable def orders3706_4696 : Rules.Star.Rows := [[0, 1, 17, 22, 20, 15, 18], [14, 20, 21, 16, 19, 23, 18], [8, 9, 19, 15, 21], [1, 2, 3, 22, 14], [0, 14, 15, 23, 12, 13], [9, 10, 23, 15, 16], [5, 6, 21, 15, 14, 22], [6, 7, 8, 16, 15, 20], [3, 4, 5, 20, 14, 17], [10, 11, 12, 18, 15, 19]]
theorem checkedRing3706_4696 : ReverseStar.ringCheck adjRow3706 orders3706_4696 = true := by decide +kernel
noncomputable def orders3707_4697 : Rules.Star.Rows := [[3, 4, 15, 16, 17, 18, 19], [4, 5, 20, 16, 14], [7, 8, 17, 14, 15, 20], [8, 9, 10, 21, 18, 14, 16], [14, 17, 21, 23, 22, 19], [1, 2, 3, 14, 18, 22], [5, 6, 7, 16, 15], [10, 11, 23, 18, 17], [0, 1, 19, 18, 23, 13], [11, 12, 13, 22, 18, 21]]
theorem checkedRing3707_4697 : ReverseStar.ringCheck adjRow3707 orders3707_4697 = true := by decide +kernel
noncomputable def orders3708_4698 : Rules.Star.Rows := [[2, 3, 19, 18, 17, 16, 20], [10, 11, 22, 20, 15, 17], [8, 9, 10, 16, 15, 18], [7, 8, 17, 15, 19, 21], [3, 4, 5, 21, 18, 15], [1, 2, 15, 16, 22, 24, 23], [5, 6, 7, 18, 19], [11, 12, 13, 24, 20, 16], [0, 1, 20, 24, 14], [13, 14, 23, 20, 22]]
theorem checkedRing3708_4698 : ReverseStar.ringCheck adjRow3708 orders3708_4698 = true := by decide +kernel
noncomputable def orders3709_4699 : Rules.Star.Rows := [[9, 16, 17, 18, 19, 20, 21], [7, 17, 15, 9, 8], [5, 18, 15, 16, 7, 6], [3, 19, 15, 17, 5, 4], [1, 20, 15, 18, 3, 2], [1, 23, 24, 22, 21, 15, 19], [9, 15, 20, 22, 10], [10, 21, 20, 24, 12, 11], [0, 14, 24, 20, 1], [12, 22, 20, 23, 14, 13]]
theorem checkedRing3709_4699 : ReverseStar.ringCheck adjRow3709 orders3709_4699 = true := by decide +kernel
noncomputable def orders3710_4700 : Rules.Star.Rows := [[3, 18, 17, 16, 21, 20, 19], [8, 9, 21, 15, 17], [7, 8, 16, 15, 18, 22], [3, 4, 5, 22, 17, 15], [1, 2, 3, 15, 20, 23], [11, 12, 24, 23, 19, 15, 21], [9, 10, 11, 20, 15, 16], [5, 6, 7, 17, 18], [0, 1, 19, 20, 24, 14], [12, 13, 14, 23, 20]]
theorem checkedRing3710_4700 : ReverseStar.ringCheck adjRow3710 orders3710_4700 = true := by decide +kernel
noncomputable def orders3711_4701 : Rules.Star.Rows := [[1, 2, 16, 17, 18, 19, 20], [2, 3, 4, 17, 15], [4, 5, 21, 18, 15, 16], [7, 8, 9, 19, 15, 17, 21], [9, 10, 22, 20, 15, 18], [1, 15, 19, 22, 24, 23], [5, 6, 7, 18, 17], [10, 11, 12, 24, 20, 19], [0, 1, 20, 24, 14], [12, 13, 14, 23, 20, 22]]
theorem checkedRing3711_4701 : ReverseStar.ringCheck adjRow3711 orders3711_4701 = true := by decide +kernel
noncomputable def orders3649_4702 : Rules.Star.Rows := [[2, 3, 4, 22, 18], [1, 2, 17, 20, 24, 23, 19], [2, 18, 21, 10, 20, 16], [2, 15, 22, 26, 25, 21, 17], [0, 1, 16, 23, 14], [10, 11, 12, 24, 16, 17], [8, 9, 10, 17, 18, 25], [4, 5, 26, 18, 15], [13, 14, 19, 16, 24], [12, 13, 23, 16, 20], [7, 8, 21, 18, 26], [5, 6, 7, 25, 18, 22]]
theorem checkedRing3649_4702 : ReverseStar.ringCheck adjRow3649 orders3649_4702 = true := by decide +kernel
noncomputable def orders3661_4703 : Rules.Star.Rows := [[8, 9, 10, 16, 19], [10, 17, 20, 24, 23, 19, 15], [2, 20, 16, 10, 18, 21], [10, 11, 22, 26, 25, 21, 17], [7, 8, 15, 16, 23], [2, 3, 4, 24, 16, 17], [1, 2, 17, 18, 25], [11, 12, 13, 26, 18], [5, 6, 7, 19, 16, 24], [4, 5, 23, 16, 20], [0, 1, 21, 18, 26, 14], [13, 14, 25, 18, 22]]
theorem checkedRing3661_4703 : ReverseStar.ringCheck adjRow3661 orders3661_4703 = true := by decide +kernel
end DFlat.Cartwheel.Cover
