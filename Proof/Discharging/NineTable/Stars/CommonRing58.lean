import ReverseStar
import AdjProbeRows58
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders3712_4704 : Rules.Star.Rows := [[9, 10, 11, 19, 18, 17, 16], [7, 8, 9, 15, 17, 20], [4, 5, 20, 16, 15, 18], [3, 4, 17, 15, 19, 21], [11, 22, 24, 23, 21, 18, 15], [5, 6, 7, 16, 17], [1, 2, 3, 18, 19, 23], [11, 12, 13, 24, 19], [0, 1, 21, 19, 24, 14], [13, 14, 23, 19, 22]]
theorem checkedRing3712_4704 : ReverseStar.ringCheck adjRow3712 orders3712_4704 = true := by decide +kernel
noncomputable def orders3713_4705 : Rules.Star.Rows := [[11, 16, 17, 18, 19, 20, 21], [9, 17, 15, 11, 10], [7, 22, 18, 15, 16, 9, 8], [4, 19, 15, 17, 22, 5], [2, 20, 15, 18, 4, 3], [1, 23, 21, 15, 19, 2], [11, 15, 20, 23, 24, 12], [5, 18, 17, 7, 6], [0, 14, 24, 21, 20, 1], [12, 21, 23, 14, 13]]
theorem checkedRing3713_4705 : ReverseStar.ringCheck adjRow3713 orders3713_4705 = true := by decide +kernel
noncomputable def orders3714_4706 : Rules.Star.Rows := [[4, 5, 6, 19, 16, 17, 18], [0, 1, 17, 15, 19, 20, 21], [1, 2, 18, 15, 16], [2, 3, 4, 15, 17], [6, 7, 8, 20, 16, 15], [8, 9, 22, 21, 16, 19], [0, 16, 20, 22, 23, 24], [9, 10, 11, 23, 21, 20], [11, 12, 13, 24, 21, 22], [0, 21, 23, 13, 14]]
theorem checkedRing3714_4706 : ReverseStar.ringCheck adjRow3714 orders3714_4706 = true := by decide +kernel
noncomputable def orders3715_4707 : Rules.Star.Rows := [[3, 19, 18, 17, 16, 21, 20], [10, 11, 21, 15, 17], [8, 9, 10, 16, 15, 18], [7, 8, 17, 15, 19, 22], [3, 4, 5, 22, 18, 15], [1, 2, 3, 15, 21, 23], [11, 12, 24, 23, 20, 15, 16], [5, 6, 7, 18, 19], [0, 1, 20, 21, 24, 14], [12, 13, 14, 23, 21]]
theorem checkedRing3715_4707 : ReverseStar.ringCheck adjRow3715 orders3715_4707 = true := by decide +kernel
noncomputable def orders3716_4708 : Rules.Star.Rows := [[3, 4, 16, 17, 18, 19, 20], [4, 5, 6, 17, 15], [6, 23, 21, 18, 15, 16], [10, 11, 19, 15, 17, 21], [11, 12, 24, 22, 20, 15, 18], [1, 2, 3, 15, 19, 22], [8, 9, 10, 18, 17, 23], [0, 1, 20, 19, 24, 14], [6, 7, 8, 21, 17], [12, 13, 14, 22, 19]]
theorem checkedRing3716_4708 : ReverseStar.ringCheck adjRow3716 orders3716_4708 = true := by decide +kernel
noncomputable def orders3717_4709 : Rules.Star.Rows := [[10, 11, 20, 19, 18, 17, 16], [8, 9, 10, 15, 17], [6, 7, 8, 16, 15, 18], [4, 5, 6, 17, 15, 19], [3, 4, 18, 15, 20, 21], [11, 22, 24, 23, 21, 19, 15], [1, 2, 3, 19, 20, 23], [11, 12, 13, 24, 20], [0, 1, 21, 20, 24, 14], [13, 14, 23, 20, 22]]
theorem checkedRing3717_4709 : ReverseStar.ringCheck adjRow3717 orders3717_4709 = true := by decide +kernel
noncomputable def orders3718_4710 : Rules.Star.Rows := [[10, 11, 19, 20, 16, 17, 18], [3, 4, 17, 15, 20], [4, 23, 21, 18, 15, 16], [8, 9, 10, 15, 17, 21], [11, 12, 24, 22, 20, 15], [1, 2, 3, 16, 15, 19, 22], [6, 7, 8, 18, 17, 23], [0, 1, 20, 19, 24, 14], [4, 5, 6, 21, 17], [12, 13, 14, 22, 19]]
theorem checkedRing3718_4710 : ReverseStar.ringCheck adjRow3718 orders3718_4710 = true := by decide +kernel
noncomputable def orders3719_4711 : Rules.Star.Rows := [[3, 4, 18, 17, 16, 20, 19], [10, 11, 20, 15, 17], [9, 10, 16, 15, 18, 21], [4, 5, 23, 21, 17, 15], [1, 2, 3, 15, 20, 22], [11, 12, 24, 22, 19, 15, 16], [7, 8, 9, 17, 18, 23], [0, 1, 19, 20, 24, 14], [5, 6, 7, 21, 18], [12, 13, 14, 22, 20]]
theorem checkedRing3719_4711 : ReverseStar.ringCheck adjRow3719 orders3719_4711 = true := by decide +kernel
noncomputable def orders3720_4712 : Rules.Star.Rows := [[9, 16, 17, 18, 19, 20, 21], [7, 17, 15, 9, 8], [5, 18, 15, 16, 7, 6], [3, 19, 15, 17, 5, 4], [1, 20, 15, 18, 3, 2], [1, 23, 24, 22, 21, 15, 19], [9, 15, 20, 22, 11, 10], [11, 21, 20, 24, 12], [0, 14, 24, 20, 1], [12, 22, 20, 23, 14, 13]]
theorem checkedRing3720_4712 : ReverseStar.ringCheck adjRow3720 orders3720_4712 = true := by decide +kernel
noncomputable def orders3721_4713 : Rules.Star.Rows := [[1, 2, 3, 16, 17, 18, 19], [3, 4, 5, 20, 17, 15], [8, 9, 18, 15, 16, 20, 23], [9, 10, 21, 19, 15, 17], [1, 15, 18, 21, 24, 22], [5, 6, 23, 17, 16], [10, 11, 12, 24, 19, 18], [0, 1, 19, 24, 14], [6, 7, 8, 17, 20], [12, 13, 14, 22, 19, 21]]
theorem checkedRing3721_4713 : ReverseStar.ringCheck adjRow3721 orders3721_4713 = true := by decide +kernel
noncomputable def orders3722_4714 : Rules.Star.Rows := [[2, 16, 15, 14, 17, 18, 23], [5, 6, 7, 19, 17, 13, 15], [4, 5, 14, 13, 16], [2, 3, 4, 15, 13], [13, 14, 19, 20, 18], [13, 17, 20, 21, 22, 23], [7, 8, 9, 20, 17, 14], [9, 10, 21, 18, 17, 19], [10, 11, 22, 18, 20], [0, 23, 18, 21, 11, 12], [0, 1, 2, 13, 18, 22]]
theorem checkedRing3722_4714 : ReverseStar.ringCheck adjRow3722 orders3722_4714 = true := by decide +kernel
noncomputable def orders3723_4715 : Rules.Star.Rows := [[0, 1, 2, 24, 18, 15, 16], [10, 17, 16, 14, 18, 19, 22], [0, 14, 15, 17, 12, 13], [10, 11, 12, 16, 15], [4, 20, 19, 15, 14, 24], [15, 18, 20, 23, 21, 22], [4, 5, 6, 23, 19, 18], [7, 8, 9, 22, 19, 23], [9, 10, 15, 19, 21], [6, 7, 21, 19, 20], [2, 3, 4, 18, 14]]
theorem checkedRing3723_4715 : ReverseStar.ringCheck adjRow3723 orders3723_4715 = true := by decide +kernel
noncomputable def orders3725_4716 : Rules.Star.Rows := [[0, 17, 15, 16, 19, 20, 24], [9, 16, 14, 17, 18, 11, 10], [7, 19, 14, 15, 9, 8], [0, 13, 18, 15, 14], [11, 15, 17, 13, 12], [7, 21, 20, 14, 16], [14, 19, 21, 22, 23, 24], [5, 22, 20, 19, 7, 6], [4, 23, 20, 21, 5], [2, 24, 20, 22, 4, 3], [0, 14, 20, 23, 2, 1]]
theorem checkedRing3725_4716 : ReverseStar.ringCheck adjRow3725 orders3725_4716 = true := by decide +kernel
noncomputable def orders3726_4717 : Rules.Star.Rows := [[12, 13, 21, 20, 15, 16, 18], [6, 7, 17, 16, 14, 20], [14, 15, 17, 19, 18], [7, 8, 9, 19, 16, 15], [10, 11, 12, 14, 16, 19], [9, 10, 18, 16, 17], [5, 6, 15, 14, 21, 24], [0, 22, 23, 24, 20, 14, 13], [0, 1, 2, 23, 21], [2, 3, 24, 21, 22], [3, 4, 5, 20, 21, 23]]
theorem checkedRing3726_4717 : ReverseStar.ringCheck adjRow3726 orders3726_4717 = true := by decide +kernel
noncomputable def orders3727_4718 : Rules.Star.Rows := [[15, 16, 20, 17, 21, 18, 22], [6, 19, 24, 23, 16, 14, 22], [0, 20, 14, 15, 23], [11, 21, 14, 20, 12], [8, 22, 14, 21, 9], [4, 24, 15, 6, 5], [0, 13, 12, 17, 14, 16], [9, 18, 14, 17, 11, 10], [6, 15, 14, 18, 8, 7], [0, 16, 15, 24, 2, 1], [2, 23, 15, 19, 4, 3]]
theorem checkedRing3727_4718 : ReverseStar.ringCheck adjRow3727 orders3727_4718 = true := by decide +kernel
noncomputable def orders3728_4719 : Rules.Star.Rows := [[1, 2, 3, 22, 16, 17, 15], [0, 1, 14, 17, 18, 19], [14, 22, 23, 24, 21, 20, 17], [10, 18, 15, 14, 16, 20], [10, 11, 12, 19, 15, 17], [0, 15, 18, 12, 13], [8, 9, 10, 17, 16, 21], [7, 8, 20, 16, 24], [3, 4, 5, 23, 16, 14], [5, 6, 24, 16, 22], [6, 7, 21, 16, 23]]
theorem checkedRing3728_4719 : ReverseStar.ringCheck adjRow3728 orders3728_4719 = true := by decide +kernel
noncomputable def orders3729_4720 : Rules.Star.Rows := [[0, 1, 2, 17, 16, 15, 20], [14, 16, 19, 22, 23, 21, 20], [7, 19, 15, 14, 17, 24], [2, 3, 18, 24, 16, 14], [3, 4, 5, 24, 17], [7, 8, 22, 15, 16], [0, 14, 15, 21, 12, 13], [10, 11, 12, 20, 15, 23], [8, 9, 23, 15, 19], [9, 10, 21, 15, 22], [5, 6, 7, 16, 17, 18]]
theorem checkedRing3729_4720 : ReverseStar.ringCheck adjRow3729 orders3729_4720 = true := by decide +kernel
noncomputable def orders3730_4721 : Rules.Star.Rows := [[8, 9, 19, 18, 17, 16, 15], [6, 7, 8, 14, 16], [4, 5, 6, 15, 14, 17, 20], [14, 18, 21, 23, 20, 16], [13, 21, 17, 14, 19, 22], [9, 10, 24, 22, 18, 14], [2, 3, 4, 16, 17, 23], [0, 1, 23, 17, 18, 13], [12, 13, 18, 19, 24], [1, 2, 20, 17, 21], [10, 11, 12, 22, 19]]
theorem checkedRing3730_4721 : ReverseStar.ringCheck adjRow3730 orders3730_4721 = true := by decide +kernel
noncomputable def orders3731_4722 : Rules.Star.Rows := [[2, 3, 17, 16, 15, 19, 18], [10, 19, 14, 16, 20], [14, 17, 21, 23, 20, 15], [3, 4, 5, 21, 16, 14], [1, 2, 14, 19, 22], [10, 11, 24, 22, 18, 14, 15], [9, 10, 15, 16, 23], [5, 6, 7, 23, 16, 17], [0, 1, 18, 19, 24, 13], [7, 8, 9, 20, 16, 21], [11, 12, 13, 22, 19]]
theorem checkedRing3731_4722 : ReverseStar.ringCheck adjRow3731 orders3731_4722 = true := by decide +kernel
noncomputable def orders3732_4723 : Rules.Star.Rows := [[3, 19, 18, 17, 16, 15, 20], [14, 16, 21, 23, 20], [8, 21, 15, 14, 17], [8, 16, 14, 18, 10, 9], [10, 17, 14, 19, 22, 24, 11], [1, 22, 18, 14, 3, 2], [3, 14, 15, 23, 5, 4], [7, 23, 15, 16, 8], [0, 13, 24, 18, 19, 1], [5, 20, 15, 21, 7, 6], [11, 18, 22, 13, 12]]
theorem checkedRing3732_4723 : ReverseStar.ringCheck adjRow3732 orders3732_4723 = true := by decide +kernel
noncomputable def orders3733_4724 : Rules.Star.Rows := [[10, 18, 17, 15, 16, 22, 24], [2, 16, 14, 17, 19, 4, 3], [0, 22, 14, 15, 2, 1], [14, 18, 21, 20, 19, 15], [8, 21, 17, 14, 10, 9], [4, 15, 17, 20, 5], [5, 19, 17, 21, 7, 6], [7, 20, 17, 18, 8], [0, 13, 23, 24, 14, 16], [11, 24, 22, 13, 12], [10, 14, 22, 23, 11]]
theorem checkedRing3733_4724 : ReverseStar.ringCheck adjRow3733 orders3733_4724 = true := by decide +kernel
noncomputable def orders3734_4725 : Rules.Star.Rows := [[8, 16, 15, 17, 23, 24, 22], [14, 16, 20, 19, 21, 18, 17], [7, 20, 15, 14, 8], [0, 23, 14, 15, 18, 1], [1, 17, 15, 21, 2], [4, 21, 15, 20, 5], [5, 19, 15, 16, 7, 6], [2, 18, 15, 19, 4, 3], [8, 14, 24, 10, 9], [0, 13, 12, 24, 14, 17], [10, 22, 14, 23, 12, 11]]
theorem checkedRing3734_4725 : ReverseStar.ringCheck adjRow3734 orders3734_4725 = true := by decide +kernel
noncomputable def orders3735_4726 : Rules.Star.Rows := [[1, 2, 3, 17, 18, 15, 16], [7, 8, 20, 16, 14, 18, 24], [0, 1, 14, 15, 20, 21], [3, 4, 5, 19, 18, 14], [14, 17, 19, 24, 15], [5, 6, 24, 18, 17], [8, 23, 22, 21, 16, 15], [0, 16, 20, 22, 12, 13], [10, 11, 12, 21, 20, 23], [8, 9, 10, 22, 20], [6, 7, 15, 18, 19]]
theorem checkedRing3735_4726 : ReverseStar.ringCheck adjRow3735 orders3735_4726 = true := by decide +kernel
noncomputable def orders3736_4727 : Rules.Star.Rows := [[0, 13, 17, 16, 15, 22, 23], [5, 22, 14, 16, 18, 6], [14, 17, 19, 20, 21, 18, 15], [11, 19, 16, 14, 13, 12], [6, 15, 16, 21, 8, 7], [10, 20, 16, 17, 11], [9, 21, 16, 19, 10], [8, 18, 16, 20, 9], [4, 24, 23, 14, 15, 5], [0, 14, 22, 24, 2, 1], [2, 23, 22, 4, 3]]
theorem checkedRing3736_4727 : ReverseStar.ringCheck adjRow3736 orders3736_4727 = true := by decide +kernel
noncomputable def orders3737_4728 : Rules.Star.Rows := [[8, 9, 18, 19, 15, 16, 17], [1, 20, 16, 14, 19], [14, 15, 20, 23, 21, 17], [6, 7, 8, 14, 16, 21], [9, 10, 24, 22, 19, 14], [0, 1, 15, 14, 18, 22, 13], [1, 2, 23, 16, 15], [4, 5, 6, 17, 16, 23], [12, 13, 19, 18, 24], [2, 3, 4, 21, 16, 20], [10, 11, 12, 22, 18]]
theorem checkedRing3737_4728 : ReverseStar.ringCheck adjRow3737 orders3737_4728 = true := by decide +kernel
noncomputable def orders3738_4729 : Rules.Star.Rows := [[0, 1, 15, 16, 17, 22, 21], [1, 2, 3, 19, 16, 14], [14, 15, 19, 18, 20, 17], [7, 8, 22, 14, 16, 20], [4, 5, 20, 16, 19], [3, 4, 18, 16, 15], [5, 6, 7, 17, 16, 18], [0, 14, 22, 24, 13], [8, 9, 23, 24, 21, 14, 17], [9, 10, 11, 24, 22], [11, 12, 13, 21, 22, 23]]
theorem checkedRing3738_4729 : ReverseStar.ringCheck adjRow3738 orders3738_4729 = true := by decide +kernel
noncomputable def orders3739_4730 : Rules.Star.Rows := [[7, 8, 19, 18, 17, 16, 15], [6, 7, 14, 16, 20], [14, 17, 21, 23, 20, 15], [1, 21, 16, 14, 18, 22], [10, 11, 24, 22, 17, 14, 19], [8, 9, 10, 18, 14], [5, 6, 15, 16, 23], [1, 2, 3, 23, 16, 17], [0, 1, 17, 18, 24, 13], [3, 4, 5, 20, 16, 21], [11, 12, 13, 22, 18]]
theorem checkedRing3739_4730 : ReverseStar.ringCheck adjRow3739 orders3739_4730 = true := by decide +kernel
noncomputable def orders3740_4731 : Rules.Star.Rows := [[3, 15, 16, 17, 18, 19, 20], [3, 4, 21, 16, 14], [14, 15, 21, 22, 17], [7, 8, 18, 14, 16, 22], [8, 9, 10, 19, 14, 17], [10, 11, 24, 23, 20, 14, 18], [1, 2, 3, 14, 19, 23], [4, 5, 22, 16, 15], [5, 6, 7, 17, 16, 21], [0, 1, 20, 19, 24, 13], [11, 12, 13, 23, 19]]
theorem checkedRing3740_4731 : ReverseStar.ringCheck adjRow3740 orders3740_4731 = true := by decide +kernel
noncomputable def orders3741_4732 : Rules.Star.Rows := [[7, 8, 9, 16, 15, 20, 23], [0, 21, 20, 14, 16, 17, 19], [9, 10, 11, 17, 15, 14], [11, 18, 19, 15, 16], [11, 12, 13, 19, 17], [0, 15, 17, 18, 13], [14, 15, 21, 24, 22, 23], [0, 1, 2, 24, 20, 15], [4, 5, 6, 23, 20, 24], [6, 7, 14, 20, 22], [2, 3, 4, 22, 20, 21]]
theorem checkedRing3741_4732 : ReverseStar.ringCheck adjRow3741 orders3741_4732 = true := by decide +kernel
noncomputable def orders3742_4733 : Rules.Star.Rows := [[1, 2, 18, 19, 15, 16, 17], [14, 19, 23, 20, 16], [9, 21, 17, 14, 15, 20], [1, 14, 16, 21, 24, 22], [2, 3, 4, 19, 14], [4, 5, 6, 23, 15, 14, 18], [8, 9, 16, 15, 23], [9, 10, 11, 24, 17, 16], [0, 1, 17, 24, 13], [6, 7, 8, 20, 15, 19], [11, 12, 13, 22, 17, 21]]
theorem checkedRing3742_4733 : ReverseStar.ringCheck adjRow3742 orders3742_4733 = true := by decide +kernel
noncomputable def orders3743_4734 : Rules.Star.Rows := [[1, 2, 3, 22, 16, 17, 15], [0, 1, 14, 17, 18, 19], [14, 22, 23, 24, 21, 20, 17], [10, 18, 15, 14, 16, 20], [10, 11, 12, 19, 15, 17], [0, 15, 18, 12, 13], [9, 10, 17, 16, 21], [7, 8, 9, 20, 16, 24], [3, 4, 5, 23, 16, 14], [5, 6, 24, 16, 22], [6, 7, 21, 16, 23]]
theorem checkedRing3743_4734 : ReverseStar.ringCheck adjRow3743 orders3743_4734 = true := by decide +kernel
noncomputable def orders3744_4735 : Rules.Star.Rows := [[5, 6, 18, 17, 16, 15, 19], [12, 22, 21, 20, 19, 14, 16], [10, 11, 12, 15, 14, 17], [8, 9, 10, 16, 14, 18], [6, 7, 8, 17, 14], [3, 4, 5, 14, 15, 20], [2, 3, 19, 15, 21, 24], [15, 22, 23, 24, 20], [0, 23, 21, 15, 12, 13], [0, 1, 24, 21, 22], [1, 2, 20, 21, 23]]
theorem checkedRing3744_4735 : ReverseStar.ringCheck adjRow3744 orders3744_4735 = true := by decide +kernel
noncomputable def orders3747_4736 : Rules.Star.Rows := [[0, 1, 16, 15, 20, 24], [8, 21, 20, 14, 16, 17, 19], [1, 2, 3, 18, 17, 15, 14], [5, 6, 19, 15, 16, 18], [3, 4, 5, 17, 16], [6, 7, 8, 15, 17], [14, 15, 21, 22, 23, 24], [8, 9, 10, 22, 20, 15], [10, 11, 12, 23, 20, 21], [12, 13, 24, 20, 22], [0, 14, 20, 23, 13]]
theorem checkedRing3747_4736 : ReverseStar.ringCheck adjRow3747 orders3747_4736 = true := by decide +kernel
noncomputable def orders3749_4737 : Rules.Star.Rows := [[6, 21, 15, 16, 17, 18, 23], [2, 22, 16, 14, 21, 4, 3], [0, 13, 17, 14, 15, 22], [12, 19, 18, 14, 16, 13], [14, 17, 19, 20, 24, 23], [10, 20, 18, 17, 12, 11], [8, 24, 18, 19, 10, 9], [4, 15, 14, 6, 5], [0, 16, 15, 2, 1], [6, 14, 18, 24, 7], [7, 23, 18, 20, 8]]
theorem checkedRing3749_4737 : ReverseStar.ringCheck adjRow3749 orders3749_4737 = true := by decide +kernel
noncomputable def orders3750_4738 : Rules.Star.Rows := [[0, 1, 20, 19, 18, 23, 15], [0, 14, 23, 16, 24, 17, 13], [8, 9, 24, 15, 23], [11, 12, 13, 15, 24], [7, 23, 14, 19, 22], [14, 20, 21, 22, 18], [1, 2, 3, 21, 19, 14], [3, 4, 5, 22, 19, 20], [5, 6, 7, 18, 19, 21], [7, 8, 16, 15, 14, 18], [9, 10, 11, 17, 15, 16]]
theorem checkedRing3750_4738 : ReverseStar.ringCheck adjRow3750 orders3750_4738 = true := by decide +kernel
noncomputable def orders3751_4739 : Rules.Star.Rows := [[8, 9, 10, 18, 17, 15, 16], [6, 16, 14, 17, 19, 20, 21], [6, 7, 8, 14, 15], [12, 13, 19, 15, 14, 18], [10, 11, 12, 17, 14], [0, 22, 20, 15, 17, 13], [15, 19, 22, 23, 24, 21], [4, 5, 6, 15, 20, 24], [0, 1, 2, 23, 20, 19], [2, 3, 24, 20, 22], [3, 4, 21, 20, 23]]
theorem checkedRing3751_4739 : ReverseStar.ringCheck adjRow3751 orders3751_4739 = true := by decide +kernel
noncomputable def orders3752_4740 : Rules.Star.Rows := [[0, 1, 24, 23, 22, 15, 16], [6, 7, 19, 17, 16, 14, 22], [0, 14, 15, 17, 18, 13], [15, 19, 21, 20, 18, 16], [11, 12, 13, 16, 17, 20], [7, 8, 21, 17, 15], [10, 11, 18, 17, 21], [8, 9, 10, 20, 17, 19], [5, 6, 15, 14, 23], [3, 4, 5, 22, 14, 24], [1, 2, 3, 23, 14]]
theorem checkedRing3752_4740 : ReverseStar.ringCheck adjRow3752 orders3752_4740 = true := by decide +kernel
noncomputable def orders3753_4741 : Rules.Star.Rows := [[7, 18, 17, 16, 13, 20, 19], [13, 15, 17, 21, 14], [15, 18, 22, 24, 21, 16], [5, 22, 17, 15, 7, 6], [7, 15, 20, 23, 25, 9, 8], [12, 23, 19, 15, 13], [0, 14, 16, 17, 24, 1], [3, 24, 17, 18, 5, 4], [11, 25, 19, 20, 12], [1, 21, 17, 22, 3, 2], [9, 19, 23, 11, 10]]
theorem checkedRing3753_4741 : ReverseStar.ringCheck adjRow3753 orders3753_4741 = true := by decide +kernel
noncomputable def orders3754_4742 : Rules.Star.Rows := [[3, 4, 16, 17, 18, 19, 20], [4, 24, 21, 17, 15], [8, 9, 18, 15, 16, 21], [9, 10, 22, 19, 15, 17], [12, 25, 23, 20, 15, 18, 22], [1, 2, 3, 15, 19, 23], [6, 7, 8, 17, 16, 24], [10, 11, 12, 19, 18], [0, 1, 20, 19, 25, 14], [4, 5, 6, 21, 16], [12, 13, 14, 23, 19]]
theorem checkedRing3754_4742 : ReverseStar.ringCheck adjRow3754 orders3754_4742 = true := by decide +kernel
noncomputable def orders3755_4743 : Rules.Star.Rows := [[2, 17, 16, 8, 25, 20, 21], [6, 7, 8, 15, 17, 18, 19], [2, 3, 18, 16, 15], [3, 4, 19, 16, 17], [4, 5, 6, 16, 18], [15, 25, 24, 23, 22, 21], [0, 1, 2, 15, 20, 22], [0, 21, 20, 23, 13, 14], [11, 12, 13, 22, 20, 24], [9, 10, 11, 23, 20, 25], [8, 9, 24, 20, 15]]
theorem checkedRing3755_4743 : ReverseStar.ringCheck adjRow3755 orders3755_4743 = true := by decide +kernel
noncomputable def orders3758_4744 : Rules.Star.Rows := [[10, 11, 20, 16, 17, 18, 19], [1, 17, 15, 20, 22], [1, 2, 3, 18, 15, 16], [3, 21, 19, 15, 17], [9, 10, 15, 18, 21, 23, 24], [11, 12, 25, 22, 16, 15], [3, 4, 5, 23, 19, 18], [0, 1, 16, 20, 25, 14], [5, 6, 7, 24, 19, 21], [7, 8, 9, 19, 23], [12, 13, 14, 22, 20]]
theorem checkedRing3758_4744 : ReverseStar.ringCheck adjRow3758 orders3758_4744 = true := by decide +kernel
noncomputable def orders3759_4745 : Rules.Star.Rows := [[6, 19, 24, 18, 16, 17, 21], [0, 20, 22, 25, 17, 15, 18], [10, 23, 21, 15, 16, 25], [0, 16, 15, 24, 2, 1], [4, 24, 15, 6, 5], [0, 14, 13, 22, 16], [6, 15, 17, 23, 8, 7], [12, 25, 16, 20, 13], [8, 21, 17, 10, 9], [2, 18, 15, 19, 4, 3], [10, 17, 16, 22, 12, 11]]
theorem checkedRing3759_4745 : ReverseStar.ringCheck adjRow3759 orders3759_4745 = true := by decide +kernel
noncomputable def orders3760_4746 : Rules.Star.Rows := [[11, 19, 18, 17, 16, 20, 22], [1, 2, 25, 21, 20, 15, 17], [0, 1, 16, 15, 18], [0, 17, 15, 19, 13, 14], [11, 12, 13, 18, 15], [6, 23, 22, 15, 16, 21], [4, 5, 6, 20, 16, 25], [10, 11, 15, 20, 23, 24], [6, 7, 8, 24, 22, 20], [8, 9, 10, 22, 23], [2, 3, 4, 21, 16]]
theorem checkedRing3760_4746 : ReverseStar.ringCheck adjRow3760 orders3760_4746 = true := by decide +kernel
noncomputable def orders3762_4747 : Rules.Star.Rows := [[2, 3, 4, 18, 17, 16, 19], [10, 22, 19, 15, 17], [9, 10, 16, 15, 18, 20], [4, 21, 23, 20, 17, 15], [1, 2, 15, 16, 22, 25, 24], [7, 8, 9, 17, 18, 23], [4, 5, 6, 23, 18], [10, 11, 12, 25, 19, 16], [6, 7, 20, 18, 21], [0, 1, 19, 25, 14], [12, 13, 14, 24, 19, 22]]
theorem checkedRing3762_4747 : ReverseStar.ringCheck adjRow3762 orders3762_4747 = true := by decide +kernel
noncomputable def orders3763_4748 : Rules.Star.Rows := [[5, 22, 16, 12, 19, 20, 24], [12, 15, 22, 17, 18, 23, 13], [1, 18, 16, 22, 3, 2], [0, 23, 16, 17, 1], [10, 21, 20, 15, 12, 11], [15, 19, 21, 25, 24], [8, 25, 20, 19, 10, 9], [3, 17, 16, 15, 5, 4], [0, 14, 13, 16, 18], [5, 15, 20, 25, 7, 6], [7, 24, 20, 21, 8]]
theorem checkedRing3763_4748 : ReverseStar.ringCheck adjRow3763 orders3763_4748 = true := by decide +kernel
noncomputable def orders3764_4749 : Rules.Star.Rows := [[2, 3, 18, 17, 16, 20, 19], [10, 11, 20, 15, 17], [9, 10, 16, 15, 18, 21], [3, 22, 24, 21, 17, 15], [1, 2, 15, 20, 23], [11, 12, 25, 23, 19, 15, 16], [7, 8, 9, 17, 18, 24], [3, 4, 5, 24, 18], [0, 1, 19, 20, 25, 14], [5, 6, 7, 21, 18, 22], [12, 13, 14, 23, 20]]
theorem checkedRing3764_4749 : ReverseStar.ringCheck adjRow3764 orders3764_4749 = true := by decide +kernel
noncomputable def orders3765_4750 : Rules.Star.Rows := [[5, 20, 21, 19, 12, 16, 24], [12, 13, 25, 18, 17, 24, 15], [1, 2, 3, 24, 16, 18], [0, 1, 17, 16, 25], [10, 11, 12, 15, 21, 22], [5, 6, 23, 21, 15], [15, 20, 23, 22, 19], [8, 9, 10, 19, 21, 23], [6, 7, 8, 22, 21, 20], [3, 4, 5, 15, 16, 17], [0, 18, 16, 13, 14]]
theorem checkedRing3765_4750 : ReverseStar.ringCheck adjRow3765 orders3765_4750 = true := by decide +kernel
noncomputable def orders3767_4751 : Rules.Star.Rows := [[12, 19, 20, 17, 16, 21, 22], [2, 18, 21, 15, 17, 23, 24], [7, 23, 16, 15, 20, 8], [0, 21, 16, 2, 1], [10, 20, 15, 12, 11], [8, 17, 15, 19, 10, 9], [0, 14, 22, 15, 16, 18], [12, 15, 21, 14, 13], [6, 25, 24, 16, 17, 7], [2, 16, 23, 25, 4, 3], [4, 24, 23, 6, 5]]
theorem checkedRing3767_4751 : ReverseStar.ringCheck adjRow3767 orders3767_4751 = true := by decide +kernel
noncomputable def orders3768_4752 : Rules.Star.Rows := [[2, 3, 18, 17, 16, 20, 19], [9, 10, 20, 15, 17], [9, 16, 15, 18, 21, 23], [3, 4, 5, 21, 17, 15], [1, 2, 15, 20, 22, 25, 24], [10, 11, 22, 19, 15, 16], [5, 6, 7, 23, 17, 18], [11, 12, 13, 25, 19, 20], [7, 8, 9, 17, 21], [0, 1, 19, 25, 14], [13, 14, 24, 19, 22]]
theorem checkedRing3768_4752 : ReverseStar.ringCheck adjRow3768 orders3768_4752 = true := by decide +kernel
noncomputable def orders3769_4753 : Rules.Star.Rows := [[0, 19, 16, 17, 21, 20, 22], [2, 3, 4, 18, 17, 15, 19], [6, 21, 15, 16, 18], [4, 5, 6, 17, 16], [0, 1, 2, 16, 15], [8, 9, 23, 22, 15, 21], [6, 7, 8, 20, 15, 17], [0, 15, 20, 23, 24, 25], [9, 10, 11, 24, 22, 20], [11, 12, 13, 25, 22, 23], [0, 22, 24, 13, 14]]
theorem checkedRing3769_4753 : ReverseStar.ringCheck adjRow3769 orders3769_4753 = true := by decide +kernel
noncomputable def orders3770_4754 : Rules.Star.Rows := [[8, 9, 10, 19, 18, 17, 16], [8, 15, 17, 20, 23, 22], [2, 3, 20, 16, 15, 18], [1, 2, 17, 15, 19, 21], [10, 11, 25, 24, 21, 18, 15], [3, 4, 23, 16, 17], [0, 1, 18, 19, 24, 14], [6, 7, 8, 16, 23], [4, 5, 6, 22, 16, 20], [13, 14, 21, 19, 25], [11, 12, 13, 24, 19]]
theorem checkedRing3770_4754 : ReverseStar.ringCheck adjRow3770 orders3770_4754 = true := by decide +kernel
noncomputable def orders3771_4755 : Rules.Star.Rows := [[1, 2, 18, 17, 16, 20, 19], [9, 10, 20, 15, 17], [8, 9, 16, 15, 18, 21], [2, 22, 24, 21, 17, 15], [0, 1, 15, 20, 23, 14], [10, 11, 25, 23, 19, 15, 16], [6, 7, 8, 17, 18, 24], [2, 3, 4, 24, 18], [13, 14, 19, 20, 25], [4, 5, 6, 21, 18, 22], [11, 12, 13, 23, 20]]
theorem checkedRing3771_4755 : ReverseStar.ringCheck adjRow3771 orders3771_4755 = true := by decide +kernel
noncomputable def orders3772_4756 : Rules.Star.Rows := [[3, 17, 16, 8, 20, 19, 18], [7, 8, 15, 17, 21], [3, 4, 5, 21, 16, 15], [1, 2, 3, 15, 19, 22], [15, 20, 23, 25, 24, 22, 18], [8, 9, 10, 23, 19, 15], [5, 6, 7, 16, 17], [0, 1, 18, 19, 24, 14], [10, 11, 12, 25, 19, 20], [13, 14, 22, 19, 25], [12, 13, 24, 19, 23]]
theorem checkedRing3772_4756 : ReverseStar.ringCheck adjRow3772 orders3772_4756 = true := by decide +kernel
noncomputable def orders3773_4757 : Rules.Star.Rows := [[1, 2, 19, 18, 20, 16, 17], [7, 8, 9, 22, 17, 15, 20], [0, 1, 15, 16, 22, 23], [4, 5, 21, 20, 15, 19], [2, 3, 4, 18, 15], [7, 16, 15, 18, 21], [5, 6, 7, 20, 18], [9, 25, 24, 23, 17, 16], [0, 17, 22, 24, 13, 14], [11, 12, 13, 23, 22, 25], [9, 10, 11, 24, 22]]
theorem checkedRing3773_4757 : ReverseStar.ringCheck adjRow3773 orders3773_4757 = true := by decide +kernel
noncomputable def orders3761_4758 : Rules.Star.Rows := [[5, 6, 7, 21, 18], [3, 4, 5, 17, 19], [5, 18, 20, 23, 22, 19, 16], [5, 15, 21, 25, 24, 20, 17], [1, 2, 3, 16, 17, 22], [12, 13, 23, 17, 18, 24], [7, 8, 9, 25, 18, 15], [0, 1, 19, 17, 23, 14], [13, 14, 22, 17, 20], [11, 12, 20, 18, 25], [9, 10, 11, 24, 18, 21]]
theorem checkedRing3761_4758 : ReverseStar.ringCheck adjRow3761 orders3761_4758 = true := by decide +kernel
end DFlat.Cartwheel.Cover
