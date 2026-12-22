import ReverseStar
import AdjProbeRows60
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders3840_4865 : Rules.Star.Rows := [[1, 17, 18, 19, 8, 21, 22], [0, 20, 27, 26, 18, 16, 1], [11, 25, 19, 16, 17, 26], [8, 16, 18, 25, 9], [0, 15, 14, 27, 17], [6, 23, 22, 16, 8, 7], [1, 16, 21, 23, 28, 24], [5, 28, 22, 21, 6], [1, 22, 28, 3, 2], [9, 19, 18, 11, 10], [11, 18, 17, 27, 13, 12], [13, 26, 17, 20, 14], [3, 24, 22, 23, 5, 4]]
theorem checkedRing3840_4865 : ReverseStar.ringCheck adjRow3840 orders3840_4865 = true := by decide +kernel
noncomputable def orders3842_4866 : Rules.Star.Rows := [[5, 6, 7, 18, 15, 16, 17], [14, 18, 21, 19, 16], [14, 15, 19, 22, 20, 17], [3, 4, 5, 14, 16, 20], [7, 8, 9, 23, 21, 15, 14], [12, 13, 22, 16, 15, 21], [1, 2, 3, 17, 16, 22], [11, 12, 19, 15, 18, 23], [0, 1, 20, 16, 19, 13], [9, 10, 11, 21, 18]]
theorem checkedRing3842_4866 : ReverseStar.ringCheck adjRow3842 orders3842_4866 = true := by decide +kernel
noncomputable def orders3843_4867 : Rules.Star.Rows := [[15, 16, 17, 18, 19, 20, 21], [8, 16, 14, 21, 22, 10, 9], [6, 17, 14, 15, 8, 7], [4, 18, 14, 16, 6, 5], [2, 19, 14, 17, 4, 3], [0, 20, 14, 18, 2, 1], [0, 23, 21, 14, 19], [14, 20, 23, 22, 15], [10, 15, 21, 23, 12, 11], [0, 13, 12, 22, 21, 20]]
theorem checkedRing3843_4867 : ReverseStar.ringCheck adjRow3843 orders3843_4867 = true := by decide +kernel
noncomputable def orders3844_4868 : Rules.Star.Rows := [[5, 6, 7, 18, 16, 17, 22], [15, 18, 19, 23, 20, 21, 17], [2, 3, 22, 15, 16, 21], [7, 8, 9, 19, 16, 15], [9, 10, 24, 23, 16, 18], [0, 21, 16, 23, 13, 14], [0, 1, 2, 17, 16, 20], [3, 4, 5, 15, 17], [12, 13, 20, 16, 19, 24], [10, 11, 12, 23, 19]]
theorem checkedRing3844_4868 : ReverseStar.ringCheck adjRow3844 orders3844_4868 = true := by decide +kernel
noncomputable def orders3845_4869 : Rules.Star.Rows := [[4, 5, 6, 18, 16, 17, 22], [15, 18, 19, 23, 20, 21, 17], [1, 2, 22, 15, 16, 21], [6, 7, 8, 19, 16, 15], [8, 9, 10, 23, 16, 18], [12, 13, 24, 21, 16, 23], [0, 1, 17, 16, 20, 24], [2, 3, 4, 15, 17], [10, 11, 12, 20, 16, 19], [0, 21, 20, 13, 14]]
theorem checkedRing3845_4869 : ReverseStar.ringCheck adjRow3845 orders3845_4869 = true := by decide +kernel
noncomputable def orders3846_4870 : Rules.Star.Rows := [[5, 6, 7, 18, 16, 17, 23], [15, 18, 19, 20, 21, 22, 17], [2, 3, 23, 15, 16, 22], [7, 8, 9, 19, 16, 15], [9, 10, 11, 20, 16, 18], [11, 12, 24, 21, 16, 19], [0, 22, 16, 20, 24, 14], [0, 1, 2, 17, 16, 21], [3, 4, 5, 15, 17], [12, 13, 14, 21, 20]]
theorem checkedRing3846_4870 : ReverseStar.ringCheck adjRow3846 orders3846_4870 = true := by decide +kernel
noncomputable def orders3847_4871 : Rules.Star.Rows := [[16, 17, 22, 21, 20, 19, 18], [4, 5, 6, 17, 15, 18, 23], [6, 7, 22, 15, 16], [0, 24, 23, 16, 15, 19], [0, 18, 15, 20, 13, 14], [11, 12, 13, 19, 15, 21], [9, 10, 11, 20, 15, 22], [7, 8, 9, 21, 15, 17], [2, 3, 4, 16, 18, 24], [0, 1, 2, 23, 18]]
theorem checkedRing3847_4871 : ReverseStar.ringCheck adjRow3847 orders3847_4871 = true := by decide +kernel
noncomputable def orders3849_4872 : Rules.Star.Rows := [[2, 3, 4, 17, 16, 15, 18], [14, 16, 19, 21, 18], [14, 17, 20, 22, 19, 15], [4, 5, 6, 20, 16, 14], [1, 2, 14, 15, 21, 24, 23], [10, 21, 15, 16, 22], [6, 7, 8, 22, 16, 17], [10, 11, 24, 18, 15, 19], [8, 9, 10, 19, 16, 20], [0, 1, 18, 24, 13], [11, 12, 13, 23, 18, 21]]
theorem checkedRing3849_4872 : ReverseStar.ringCheck adjRow3849 orders3849_4872 = true := by decide +kernel
noncomputable def orders3851_4873 : Rules.Star.Rows := [[0, 1, 16, 17, 18, 23, 22], [1, 2, 3, 20, 17, 15], [15, 16, 20, 19, 21, 18], [7, 8, 23, 15, 17, 21], [4, 5, 21, 17, 20], [3, 4, 19, 17, 16], [5, 6, 7, 18, 17, 19], [0, 15, 23, 25, 13, 14], [8, 9, 24, 25, 22, 15, 18], [9, 10, 11, 25, 23], [11, 12, 13, 22, 23, 24]]
theorem checkedRing3851_4873 : ReverseStar.ringCheck adjRow3851 orders3851_4873 = true := by decide +kernel
noncomputable def orders3852_4874 : Rules.Star.Rows := [[0, 18, 25, 23, 21, 16, 19], [15, 21, 22, 17, 20, 24, 19], [9, 10, 20, 16, 22], [0, 1, 2, 25, 15], [0, 15, 16, 24, 13, 14], [10, 11, 24, 16, 17], [6, 7, 22, 16, 15, 23], [7, 8, 9, 17, 16, 21], [4, 5, 6, 21, 15, 25], [11, 12, 13, 19, 16, 20], [2, 3, 4, 23, 15, 18]]
theorem checkedRing3852_4874 : ReverseStar.ringCheck adjRow3852 orders3852_4874 = true := by decide +kernel
noncomputable def orders3853_4875 : Rules.Star.Rows := [[10, 11, 19, 20, 16, 17, 18], [3, 21, 17, 15, 20], [15, 16, 21, 24, 22, 18], [8, 9, 10, 15, 17, 22], [11, 12, 25, 23, 20, 15], [1, 2, 3, 16, 15, 19, 23], [3, 4, 24, 17, 16], [6, 7, 8, 18, 17, 24], [0, 1, 20, 19, 25, 14], [4, 5, 6, 22, 17, 21], [12, 13, 14, 23, 19]]
theorem checkedRing3853_4875 : ReverseStar.ringCheck adjRow3853 orders3853_4875 = true := by decide +kernel
noncomputable def orders3855_4876 : Rules.Star.Rows := [[0, 1, 16, 17, 18, 23, 22], [1, 2, 3, 20, 17, 15], [15, 16, 20, 19, 21, 18], [7, 8, 23, 15, 17, 21], [4, 5, 21, 17, 20], [3, 4, 19, 17, 16], [5, 6, 7, 18, 17, 19], [0, 15, 23, 25, 24, 14], [8, 9, 10, 25, 22, 15, 18], [12, 13, 14, 22, 25], [10, 11, 12, 24, 22, 23]]
theorem checkedRing3855_4876 : ReverseStar.ringCheck adjRow3855 orders3855_4876 = true := by decide +kernel
noncomputable def orders3856_4877 : Rules.Star.Rows := [[9, 10, 11, 19, 18, 17, 16], [8, 9, 15, 17, 20], [15, 18, 21, 23, 20, 16], [2, 21, 17, 15, 19, 22], [11, 12, 25, 24, 22, 18, 15], [6, 7, 8, 16, 17, 23], [2, 3, 4, 23, 17, 18], [1, 2, 18, 19, 24], [4, 5, 6, 20, 17, 21], [0, 1, 22, 19, 25, 14], [12, 13, 14, 24, 19]]
theorem checkedRing3856_4877 : ReverseStar.ringCheck adjRow3856 orders3856_4877 = true := by decide +kernel
noncomputable def orders3857_4878 : Rules.Star.Rows := [[3, 4, 18, 17, 16, 20, 19], [11, 20, 15, 17, 21], [15, 18, 22, 24, 21, 16], [4, 5, 6, 22, 17, 15], [1, 2, 3, 15, 20, 23], [11, 12, 25, 23, 19, 15, 16], [10, 11, 16, 17, 24], [6, 7, 8, 24, 17, 18], [0, 1, 19, 20, 25, 14], [8, 9, 10, 21, 17, 22], [12, 13, 14, 23, 20]]
theorem checkedRing3857_4878 : ReverseStar.ringCheck adjRow3857 orders3857_4878 = true := by decide +kernel
noncomputable def orders3858_4879 : Rules.Star.Rows := [[3, 4, 19, 20, 16, 17, 18], [10, 21, 17, 15, 20], [15, 16, 21, 25, 22, 18], [1, 2, 3, 15, 17, 22], [4, 23, 24, 20, 15], [8, 9, 10, 16, 15, 19, 24], [10, 11, 12, 25, 17, 16], [0, 1, 18, 17, 25, 14], [4, 5, 6, 24, 19], [6, 7, 8, 20, 19, 23], [12, 13, 14, 22, 17, 21]]
theorem checkedRing3858_4879 : ReverseStar.ringCheck adjRow3858 orders3858_4879 = true := by decide +kernel
noncomputable def orders3859_4880 : Rules.Star.Rows := [[3, 4, 16, 17, 18, 19, 20], [4, 5, 21, 17, 15], [15, 16, 21, 24, 22, 18], [10, 11, 19, 15, 17, 22], [11, 12, 25, 23, 20, 15, 18], [1, 2, 3, 15, 19, 23], [5, 6, 24, 17, 16], [8, 9, 10, 18, 17, 24], [0, 1, 20, 19, 25, 14], [6, 7, 8, 22, 17, 21], [12, 13, 14, 23, 19]]
theorem checkedRing3859_4880 : ReverseStar.ringCheck adjRow3859 orders3859_4880 = true := by decide +kernel
noncomputable def orders3860_4881 : Rules.Star.Rows := [[7, 8, 9, 17, 16, 21, 24], [0, 22, 21, 15, 17, 18, 20], [9, 10, 11, 18, 16, 15], [11, 19, 20, 16, 17], [11, 12, 13, 20, 18], [0, 16, 18, 19, 13, 14], [15, 16, 22, 25, 23, 24], [0, 1, 2, 25, 21, 16], [4, 5, 6, 24, 21, 25], [6, 7, 15, 21, 23], [2, 3, 4, 23, 21, 22]]
theorem checkedRing3860_4881 : ReverseStar.ringCheck adjRow3860 orders3860_4881 = true := by decide +kernel
noncomputable def orders3861_4882 : Rules.Star.Rows := [[2, 3, 18, 17, 16, 20, 19], [11, 20, 15, 17, 21], [15, 18, 22, 24, 21, 16], [3, 4, 5, 22, 17, 15], [1, 2, 15, 20, 23], [11, 12, 25, 23, 19, 15, 16], [9, 10, 11, 16, 17, 24], [5, 6, 7, 24, 17, 18], [0, 1, 19, 20, 25, 14], [7, 8, 9, 21, 17, 22], [12, 13, 14, 23, 20]]
theorem checkedRing3861_4882 : ReverseStar.ringCheck adjRow3861 orders3861_4882 = true := by decide +kernel
noncomputable def orders3862_4883 : Rules.Star.Rows := [[1, 2, 3, 23, 17, 18, 16], [0, 1, 15, 18, 19, 20], [15, 23, 24, 25, 22, 21, 18], [11, 19, 16, 15, 17, 21], [11, 12, 13, 20, 16, 18], [0, 16, 19, 13, 14], [9, 10, 11, 18, 17, 22], [7, 8, 9, 21, 17, 25], [3, 4, 5, 24, 17, 15], [5, 6, 25, 17, 23], [6, 7, 22, 17, 24]]
theorem checkedRing3862_4883 : ReverseStar.ringCheck adjRow3862 orders3862_4883 = true := by decide +kernel
noncomputable def orders3864_4884 : Rules.Star.Rows := [[3, 4, 19, 18, 17, 21, 20], [11, 12, 21, 16, 18], [10, 11, 17, 16, 19, 22], [4, 23, 25, 22, 18, 16], [1, 2, 3, 16, 21, 24], [12, 13, 26, 24, 20, 16, 17], [8, 9, 10, 18, 19, 25], [4, 5, 6, 25, 19], [0, 1, 20, 21, 26, 15], [6, 7, 8, 22, 19, 23], [13, 14, 15, 24, 21]]
theorem checkedRing3864_4884 : ReverseStar.ringCheck adjRow3864 orders3864_4884 = true := by decide +kernel
noncomputable def orders3868_4885 : Rules.Star.Rows := [[2, 3, 19, 18, 17, 16, 20], [10, 11, 23, 20, 15, 17], [9, 10, 16, 15, 18, 21], [15, 19, 22, 24, 21, 17], [3, 4, 5, 22, 18, 15], [1, 2, 15, 16, 23, 26, 25], [8, 9, 17, 18, 24], [5, 6, 24, 18, 19], [11, 12, 26, 20, 16], [6, 7, 8, 21, 18, 22], [0, 1, 20, 26, 14], [12, 13, 14, 25, 20, 23]]
theorem checkedRing3868_4885 : ReverseStar.ringCheck adjRow3868 orders3868_4885 = true := by decide +kernel
noncomputable def orders3869_4886 : Rules.Star.Rows := [[8, 17, 16, 18, 21, 22, 23], [4, 19, 18, 15, 17, 6, 5], [6, 16, 15, 8, 7], [0, 21, 15, 16, 19, 20], [2, 20, 18, 16, 4, 3], [0, 18, 19, 2, 1], [0, 14, 24, 22, 15, 18], [15, 21, 24, 25, 26, 23], [8, 15, 22, 26, 10, 9], [12, 25, 22, 21, 14, 13], [11, 26, 22, 24, 12], [10, 23, 22, 25, 11]]
theorem checkedRing3869_4886 : ReverseStar.ringCheck adjRow3869 orders3869_4886 = true := by decide +kernel
noncomputable def orders3871_4887 : Rules.Star.Rows := [[0, 18, 16, 17, 19, 20, 21], [12, 24, 23, 17, 15, 18, 13], [7, 19, 15, 16, 23, 8], [0, 14, 13, 16, 15], [7, 26, 20, 15, 17], [15, 19, 26, 25, 22, 21], [0, 15, 20, 22, 2, 1], [2, 21, 20, 25, 4, 3], [8, 17, 16, 24, 10, 9], [10, 23, 16, 12, 11], [4, 22, 20, 26, 5], [5, 25, 20, 19, 7, 6]]
theorem checkedRing3871_4887 : ReverseStar.ringCheck adjRow3871 orders3871_4887 = true := by decide +kernel
noncomputable def orders3872_4888 : Rules.Star.Rows := [[0, 14, 17, 25, 24, 18, 16], [0, 15, 18, 19, 20, 21, 1], [12, 25, 15, 14, 13], [8, 19, 16, 15, 24, 9], [8, 22, 20, 16, 18], [16, 19, 22, 23, 26, 21], [1, 16, 20, 26, 3, 2], [6, 23, 20, 19, 8, 7], [5, 26, 20, 22, 6], [9, 18, 15, 25, 10], [10, 24, 15, 17, 12, 11], [3, 21, 20, 23, 5, 4]]
theorem checkedRing3872_4888 : ReverseStar.ringCheck adjRow3872 orders3872_4888 = true := by decide +kernel
noncomputable def orders3873_4889 : Rules.Star.Rows := [[0, 1, 2, 24, 17, 16, 23], [13, 23, 15, 17, 18, 19, 21], [4, 5, 18, 16, 15, 24], [5, 6, 20, 19, 16, 17], [16, 18, 20, 25, 22, 21], [6, 7, 8, 25, 19, 18], [13, 16, 19, 22, 26], [10, 11, 26, 21, 19, 25], [0, 15, 16, 13, 14], [2, 3, 4, 17, 15], [8, 9, 10, 22, 19, 20], [11, 12, 13, 21, 22]]
theorem checkedRing3873_4889 : ReverseStar.ringCheck adjRow3873 orders3873_4889 = true := by decide +kernel
noncomputable def orders3874_4890 : Rules.Star.Rows := [[2, 18, 17, 19, 21, 22, 24], [0, 15, 23, 20, 19, 16, 18], [0, 17, 16, 2, 1], [10, 21, 16, 17, 20, 11], [11, 19, 17, 23, 13, 12], [9, 26, 22, 16, 19, 10], [7, 27, 24, 16, 21, 26], [13, 20, 17, 15, 14], [2, 16, 22, 27, 25, 3], [3, 24, 27, 5, 4], [7, 22, 21, 9, 8], [5, 25, 24, 22, 7, 6]]
theorem checkedRing3874_4890 : ReverseStar.ringCheck adjRow3874 orders3874_4890 = true := by decide +kernel
noncomputable def orders3875_4891 : Rules.Star.Rows := [[5, 20, 19, 13, 18, 17, 21], [16, 18, 22, 25, 21], [11, 22, 17, 16, 13, 12], [13, 16, 20, 23, 15, 14], [5, 24, 26, 23, 19, 16], [5, 16, 17, 25, 27, 7, 6], [10, 25, 17, 18, 11], [0, 15, 19, 20, 26, 1], [3, 26, 20, 5, 4], [9, 27, 21, 17, 22, 10], [1, 23, 20, 24, 3, 2], [7, 21, 25, 9, 8]]
theorem checkedRing3875_4891 : ReverseStar.ringCheck adjRow3875 orders3875_4891 = true := by decide +kernel
noncomputable def orders3876_4892 : Rules.Star.Rows := [[2, 17, 21, 20, 9, 19, 18], [1, 24, 21, 16, 2], [2, 16, 19, 22, 3], [8, 26, 25, 22, 18, 16, 9], [9, 16, 21, 23, 11, 10], [16, 17, 24, 27, 23, 20], [3, 18, 19, 25, 5, 4], [11, 20, 21, 27, 13, 12], [0, 15, 27, 21, 17, 1], [5, 22, 19, 26, 6], [6, 25, 19, 8, 7], [13, 23, 21, 24, 15, 14]]
theorem checkedRing3876_4892 : ReverseStar.ringCheck adjRow3876 orders3876_4892 = true := by decide +kernel
noncomputable def orders3877_4893 : Rules.Star.Rows := [[12, 20, 19, 18, 17, 21, 23], [1, 2, 26, 22, 21, 16, 18], [0, 1, 17, 16, 19], [0, 18, 16, 20, 14, 15], [12, 13, 14, 19, 16], [6, 24, 23, 16, 17, 22], [4, 5, 6, 21, 17, 26], [12, 16, 21, 24, 27, 25], [6, 7, 8, 27, 23, 21], [10, 11, 12, 23, 27], [2, 3, 4, 22, 17], [8, 9, 10, 25, 23, 24]]
theorem checkedRing3877_4893 : ReverseStar.ringCheck adjRow3877 orders3877_4893 = true := by decide +kernel
noncomputable def orders3878_4894 : Rules.Star.Rows := [[6, 7, 27, 21, 17, 18, 22], [0, 18, 16, 21, 24, 25, 23], [0, 20, 26, 22, 16, 17], [9, 10, 11, 21, 27], [0, 1, 2, 26, 18], [11, 24, 17, 16, 27, 19], [4, 5, 6, 16, 18, 26], [0, 17, 25, 14, 15], [11, 12, 13, 25, 17, 21], [13, 14, 23, 17, 24], [2, 3, 4, 22, 18, 20], [7, 8, 9, 19, 21, 16]]
theorem checkedRing3878_4894 : ReverseStar.ringCheck adjRow3878 orders3878_4894 = true := by decide +kernel
noncomputable def orders3879_4895 : Rules.Star.Rows := [[12, 13, 17, 16, 18, 23, 24], [15, 17, 19, 21, 20, 22, 18], [0, 19, 16, 15, 13, 14], [6, 23, 15, 16, 22], [0, 1, 21, 16, 17], [3, 4, 22, 16, 21], [1, 2, 3, 20, 16, 19], [4, 5, 6, 18, 16, 20], [6, 7, 25, 24, 15, 18], [12, 15, 23, 25, 26, 27], [7, 8, 9, 26, 24, 23], [9, 10, 27, 24, 25], [10, 11, 12, 24, 26]]
theorem checkedRing3879_4895 : ReverseStar.ringCheck adjRow3879 orders3879_4895 = true := by decide +kernel
noncomputable def orders3880_4896 : Rules.Star.Rows := [[2, 20, 19, 10, 18, 17, 21], [16, 18, 22, 25, 21], [10, 11, 12, 22, 17, 16], [8, 9, 10, 16, 20, 23], [2, 24, 26, 23, 19, 16], [1, 2, 16, 17, 25, 28, 27], [12, 13, 25, 17, 18], [6, 7, 8, 19, 20, 26], [2, 3, 4, 26, 20], [13, 28, 21, 17, 22], [4, 5, 6, 23, 20, 24], [0, 1, 21, 28, 15], [13, 14, 15, 27, 21, 25]]
theorem checkedRing3880_4896 : ReverseStar.ringCheck adjRow3880 orders3880_4896 = true := by decide +kernel
noncomputable def orders3881_4897 : Rules.Star.Rows := [[5, 6, 7, 19, 18, 17, 16], [3, 4, 5, 15, 17, 20], [15, 18, 21, 23, 20, 16], [15, 19, 22, 25, 24, 21, 17], [7, 8, 9, 22, 18, 15], [1, 2, 3, 16, 17, 23], [14, 23, 17, 18, 24], [9, 10, 11, 25, 18, 19], [0, 1, 20, 17, 21, 14], [13, 14, 21, 18, 25], [11, 12, 13, 24, 18, 22]]
theorem checkedRing3881_4897 : ReverseStar.ringCheck adjRow3881 orders3881_4897 = true := by decide +kernel
noncomputable def orders3885_4898 : Rules.Star.Rows := [[2, 16, 15, 13, 14, 17, 20], [8, 14, 12, 15, 19], [6, 18, 17, 12, 13, 8, 7], [0, 11, 10, 19, 13, 12, 16], [0, 15, 12, 2, 1], [4, 20, 12, 14, 18], [4, 17, 14, 6, 5], [8, 13, 15, 10, 9], [2, 12, 17, 4, 3]]
theorem checkedRing3885_4898 : ReverseStar.ringCheck adjRow3885 orders3885_4898 = true := by decide +kernel
noncomputable def orders3886_4899 : Rules.Star.Rows := [[3, 16, 15, 14, 13, 18, 17], [9, 20, 18, 12, 14], [9, 13, 12, 15, 19], [5, 6, 7, 19, 14, 12, 16], [3, 4, 5, 15, 12], [1, 2, 3, 12, 18], [0, 1, 17, 12, 13, 20, 11], [7, 8, 9, 14, 15], [9, 10, 11, 18, 13]]
theorem checkedRing3886_4899 : ReverseStar.ringCheck adjRow3886 orders3886_4899 = true := by decide +kernel
noncomputable def orders3887_4900 : Rules.Star.Rows := [[3, 17, 16, 10, 15, 14, 18], [8, 20, 18, 13, 15], [8, 14, 13, 10, 9], [10, 13, 17, 19, 21, 12, 11], [2, 19, 16, 13, 3], [3, 13, 14, 20, 22, 5, 4], [1, 21, 16, 17, 2], [7, 22, 18, 14, 8], [0, 12, 16, 19, 1], [5, 18, 20, 7, 6]]
theorem checkedRing3887_4900 : ReverseStar.ringCheck adjRow3887 orders3887_4900 = true := by decide +kernel
noncomputable def orders3888_4901 : Rules.Star.Rows := [[4, 5, 16, 15, 13, 19, 20], [0, 19, 12, 15, 14, 10, 11], [8, 9, 10, 13, 15, 17, 18], [12, 16, 17, 14, 13], [5, 6, 17, 15, 12], [6, 18, 14, 15, 16], [6, 7, 8, 14, 17], [0, 1, 2, 20, 12, 13], [2, 3, 4, 12, 19]]
theorem checkedRing3888_4901 : ReverseStar.ringCheck adjRow3888 orders3888_4901 = true := by decide +kernel
noncomputable def orders3889_4902 : Rules.Star.Rows := [[7, 8, 19, 15, 14, 13, 18], [2, 3, 4, 20, 18, 12, 14], [0, 1, 2, 13, 12, 15, 16], [12, 19, 17, 16, 14], [0, 14, 15, 17, 11], [10, 11, 16, 15, 19], [6, 7, 12, 13, 20], [8, 9, 10, 17, 15, 12], [4, 5, 6, 18, 13]]
theorem checkedRing3889_4902 : ReverseStar.ringCheck adjRow3889 orders3889_4902 = true := by decide +kernel
noncomputable def orders3890_4903 : Rules.Star.Rows := [[0, 1, 2, 19, 13, 15, 16], [6, 7, 14, 15, 12, 19, 20], [7, 8, 9, 18, 17, 15, 13], [12, 13, 14, 17, 16], [0, 12, 15, 17, 11], [11, 16, 15, 14, 18], [9, 10, 11, 17, 14], [2, 3, 4, 20, 13, 12], [4, 5, 6, 13, 19]]
theorem checkedRing3890_4903 : ReverseStar.ringCheck adjRow3890 orders3890_4903 = true := by decide +kernel
noncomputable def orders3891_4904 : Rules.Star.Rows := [[3, 4, 15, 14, 18, 17, 16], [8, 18, 13, 15, 19], [4, 5, 6, 19, 14, 13], [1, 2, 3, 13, 17], [0, 1, 16, 13, 18, 20, 12], [8, 9, 21, 20, 17, 13, 14], [6, 7, 8, 14, 15], [11, 12, 17, 18, 21], [9, 10, 11, 20, 18]]
theorem checkedRing3891_4904 : ReverseStar.ringCheck adjRow3891 orders3891_4904 = true := by decide +kernel
noncomputable def orders3892_4905 : Rules.Star.Rows := [[3, 17, 16, 15, 14, 19, 18], [10, 21, 19, 13, 15], [8, 9, 10, 14, 13, 16], [6, 7, 8, 15, 13, 17, 20], [3, 4, 20, 16, 13], [1, 2, 3, 13, 19], [0, 1, 18, 13, 14, 21, 12], [4, 5, 6, 16, 17], [10, 11, 12, 19, 14]]
theorem checkedRing3892_4905 : ReverseStar.ringCheck adjRow3892 orders3892_4905 = true := by decide +kernel
noncomputable def orders3893_4906 : Rules.Star.Rows := [[6, 7, 20, 14, 16, 15, 18], [9, 10, 19, 21, 16, 13, 20], [2, 3, 4, 18, 13, 16, 17], [0, 17, 15, 13, 14, 21], [0, 1, 2, 15, 16], [4, 5, 6, 13, 15], [10, 11, 12, 21, 14], [7, 8, 9, 14, 13], [0, 16, 14, 19, 12]]
theorem checkedRing3893_4906 : ReverseStar.ringCheck adjRow3893 orders3893_4906 = true := by decide +kernel
noncomputable def orders3894_4907 : Rules.Star.Rows := [[3, 4, 5, 14, 17, 16, 15], [5, 6, 7, 17, 13], [1, 2, 3, 13, 16, 18, 20], [11, 18, 15, 13, 17, 19], [7, 8, 21, 19, 16, 13, 14], [11, 12, 20, 15, 16], [10, 11, 16, 17, 21], [0, 1, 15, 18, 12], [8, 9, 10, 19, 17]]
theorem checkedRing3894_4907 : ReverseStar.ringCheck adjRow3894 orders3894_4907 = true := by decide +kernel
noncomputable def orders3895_4908 : Rules.Star.Rows := [[8, 15, 14, 19, 18, 17, 16], [10, 21, 19, 13, 15], [8, 9, 10, 14, 13], [7, 8, 13, 17, 20], [3, 4, 5, 20, 16, 13, 18], [1, 2, 3, 17, 13, 19], [0, 1, 18, 13, 14, 21, 12], [5, 6, 7, 16, 17], [10, 11, 12, 19, 14]]
theorem checkedRing3895_4908 : ReverseStar.ringCheck adjRow3895 orders3895_4908 = true := by decide +kernel
noncomputable def orders3896_4909 : Rules.Star.Rows := [[3, 4, 5, 16, 14, 20, 21], [0, 20, 13, 16, 15, 11, 12], [10, 11, 14, 16, 17, 18, 19], [5, 6, 17, 15, 14, 13], [6, 7, 18, 15, 16], [7, 8, 19, 15, 17], [8, 9, 10, 15, 18], [0, 1, 21, 13, 14], [1, 2, 3, 13, 20]]
theorem checkedRing3896_4909 : ReverseStar.ringCheck adjRow3896 orders3896_4909 = true := by decide +kernel
noncomputable def orders3897_4910 : Rules.Star.Rows := [[5, 6, 18, 17, 16, 15, 14], [3, 4, 5, 13, 15], [3, 14, 13, 16, 19], [0, 1, 19, 15, 13, 17, 12], [11, 12, 16, 13, 18, 20], [6, 7, 8, 21, 20, 17, 13], [1, 2, 3, 15, 16], [10, 11, 17, 18, 21], [8, 9, 10, 20, 18]]
theorem checkedRing3897_4910 : ReverseStar.ringCheck adjRow3897 orders3897_4910 = true := by decide +kernel
noncomputable def orders3898_4911 : Rules.Star.Rows := [[10, 11, 14, 15, 16, 17, 18], [11, 12, 19, 15, 13], [1, 2, 20, 16, 13, 14, 19], [4, 5, 17, 13, 15, 20], [5, 6, 7, 21, 18, 13, 16], [9, 10, 13, 17, 21], [0, 1, 15, 14, 12], [2, 3, 4, 16, 15], [7, 8, 9, 18, 17]]
theorem checkedRing3898_4911 : ReverseStar.ringCheck adjRow3898 orders3898_4911 = true := by decide +kernel
noncomputable def orders3899_4912 : Rules.Star.Rows := [[1, 2, 15, 14, 18, 17, 16], [4, 20, 18, 13, 15], [2, 3, 4, 14, 13], [0, 1, 13, 17, 19, 12], [8, 9, 21, 19, 16, 13, 18], [6, 7, 8, 17, 13, 14, 20], [11, 12, 16, 17, 21], [4, 5, 6, 18, 14], [9, 10, 11, 19, 17]]
theorem checkedRing3899_4912 : ReverseStar.ringCheck adjRow3899 orders3899_4912 = true := by decide +kernel
noncomputable def orders3900_4913 : Rules.Star.Rows := [[8, 9, 10, 21, 17, 18], [1, 2, 3, 16, 15, 18, 17], [5, 6, 18, 14, 16], [3, 4, 5, 15, 14], [1, 14, 18, 13, 21, 20, 19], [6, 7, 8, 13, 17, 14, 15], [0, 1, 17, 20, 12], [11, 12, 19, 17, 21], [10, 11, 20, 17, 13]]
theorem checkedRing3900_4913 : ReverseStar.ringCheck adjRow3900 orders3900_4913 = true := by decide +kernel
noncomputable def orders3901_4914 : Rules.Star.Rows := [[3, 4, 5, 16, 17, 14, 15], [1, 15, 13, 17, 19], [1, 2, 3, 13, 14], [5, 6, 7, 20, 18, 17, 13], [10, 21, 19, 14, 13, 16, 18], [9, 10, 17, 16, 20], [0, 1, 14, 17, 21, 12], [7, 8, 9, 18, 16], [10, 11, 12, 19, 17]]
theorem checkedRing3901_4914 : ReverseStar.ringCheck adjRow3901 orders3901_4914 = true := by decide +kernel
noncomputable def orders3902_4915 : Rules.Star.Rows := [[7, 8, 14, 18, 17, 16, 15], [8, 9, 21, 18, 13], [5, 6, 7, 13, 16], [4, 5, 15, 13, 17, 19], [1, 2, 19, 16, 13, 18, 20], [11, 12, 20, 17, 13, 14, 21], [2, 3, 4, 16, 17], [0, 1, 17, 18, 12], [9, 10, 11, 18, 14]]
theorem checkedRing3902_4915 : ReverseStar.ringCheck adjRow3902 orders3902_4915 = true := by decide +kernel
noncomputable def orders3903_4916 : Rules.Star.Rows := [[5, 6, 7, 17, 16, 15, 14], [4, 5, 13, 15, 18], [1, 2, 18, 14, 13, 16, 19], [12, 19, 15, 13, 17, 20], [7, 8, 9, 21, 20, 16, 13], [2, 3, 4, 14, 15], [0, 1, 15, 16, 12], [11, 12, 16, 17, 21], [9, 10, 11, 20, 17]]
theorem checkedRing3903_4916 : ReverseStar.ringCheck adjRow3903 orders3903_4916 = true := by decide +kernel
end DFlat.Cartwheel.Cover
