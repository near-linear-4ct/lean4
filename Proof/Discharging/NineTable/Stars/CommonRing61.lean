import ReverseStar
import AdjProbeRows61
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders3904_4917 : Rules.Star.Rows := [[4, 15, 14, 19, 18, 17, 16], [1, 19, 13, 15, 2], [2, 14, 13, 4, 3], [4, 13, 17, 6, 5], [6, 16, 13, 18, 20, 8, 7], [10, 20, 17, 13, 19, 21], [0, 12, 21, 18, 13, 14, 1], [8, 17, 18, 10, 9], [10, 18, 19, 12, 11]]
theorem checkedRing3904_4917 : ReverseStar.ringCheck adjRow3904 orders3904_4917 = true := by decide +kernel
noncomputable def orders3905_4918 : Rules.Star.Rows := [[5, 6, 13, 14, 15, 16, 17], [6, 21, 18, 14, 12], [9, 10, 19, 15, 12, 13, 18], [12, 14, 19, 20, 16], [1, 2, 3, 17, 12, 15, 20], [3, 4, 5, 12, 16], [8, 9, 14, 13, 21], [10, 11, 20, 15, 14], [0, 1, 16, 15, 19, 11], [6, 7, 8, 18, 13]]
theorem checkedRing3905_4918 : ReverseStar.ringCheck adjRow3905 orders3905_4918 = true := by decide +kernel
noncomputable def orders3906_4919 : Rules.Star.Rows := [[2, 3, 14, 15, 16, 17, 13], [1, 2, 12, 17, 20], [3, 4, 5, 15, 12], [5, 6, 7, 18, 16, 12, 14], [12, 15, 18, 19, 17], [9, 21, 20, 13, 12, 16, 19], [7, 8, 19, 16, 15], [8, 9, 17, 16, 18], [0, 1, 13, 17, 21, 11], [9, 10, 11, 20, 17]]
theorem checkedRing3906_4919 : ReverseStar.ringCheck adjRow3906 orders3906_4919 = true := by decide +kernel
noncomputable def orders3907_4920 : Rules.Star.Rows := [[0, 12, 18, 17, 16, 15, 14], [0, 13, 15, 19, 21, 22, 1], [7, 20, 19, 14, 13, 16, 8], [8, 15, 13, 17, 9], [9, 16, 13, 18, 10], [10, 17, 13, 12, 11], [5, 21, 14, 15, 20], [5, 19, 15, 7, 6], [3, 22, 14, 19, 5, 4], [1, 14, 21, 3, 2]]
theorem checkedRing3907_4920 : ReverseStar.ringCheck adjRow3907 orders3907_4920 = true := by decide +kernel
noncomputable def orders3908_4921 : Rules.Star.Rows := [[7, 14, 15, 16, 17, 18, 19], [7, 8, 9, 15, 13], [9, 22, 20, 16, 13, 14], [0, 1, 17, 13, 15, 20, 12], [1, 21, 18, 13, 16], [3, 4, 5, 19, 13, 17, 21], [5, 6, 7, 13, 18], [11, 12, 16, 15, 22], [1, 2, 3, 18, 17], [9, 10, 11, 20, 15]]
theorem checkedRing3908_4921 : ReverseStar.ringCheck adjRow3908 orders3908_4921 = true := by decide +kernel
noncomputable def orders3909_4922 : Rules.Star.Rows := [[6, 7, 18, 17, 16, 15, 14], [6, 13, 15, 19, 21], [2, 3, 19, 14, 13, 16], [1, 2, 15, 13, 17], [0, 1, 16, 13, 18, 20, 12], [7, 8, 9, 22, 20, 17, 13], [3, 4, 21, 14, 15], [11, 12, 17, 18, 22], [4, 5, 6, 14, 19], [9, 10, 11, 20, 18]]
theorem checkedRing3909_4922 : ReverseStar.ringCheck adjRow3909 orders3909_4922 = true := by decide +kernel
noncomputable def orders3910_4923 : Rules.Star.Rows := [[4, 5, 16, 17, 18, 14, 15], [1, 19, 15, 13, 18], [3, 4, 13, 14, 19], [5, 6, 7, 20, 17, 13], [9, 22, 21, 18, 13, 16, 20], [0, 1, 14, 13, 17, 21, 12], [1, 2, 3, 15, 14], [7, 8, 9, 17, 16], [11, 12, 18, 17, 22], [9, 10, 11, 21, 17]]
theorem checkedRing3910_4923 : ReverseStar.ringCheck adjRow3910 orders3910_4923 = true := by decide +kernel
noncomputable def orders3911_4924 : Rules.Star.Rows := [[5, 6, 16, 15, 14, 18, 17], [12, 20, 18, 13, 15], [11, 12, 14, 13, 16, 19], [6, 7, 22, 21, 19, 15, 13], [3, 4, 5, 13, 18], [1, 2, 3, 17, 13, 14, 20], [10, 11, 15, 16, 21], [0, 1, 18, 14, 12], [9, 10, 19, 16, 22], [7, 8, 9, 21, 16]]
theorem checkedRing3911_4924 : ReverseStar.ringCheck adjRow3911 orders3911_4924 = true := by decide +kernel
noncomputable def orders3912_4925 : Rules.Star.Rows := [[2, 3, 4, 14, 20, 21, 22], [4, 5, 16, 15, 18, 20, 13], [9, 10, 19, 18, 14, 16, 17], [5, 6, 7, 17, 15, 14], [7, 8, 9, 15, 16], [12, 20, 14, 15, 19], [10, 11, 12, 18, 15], [12, 21, 13, 14, 18], [0, 22, 13, 20, 12], [0, 1, 2, 13, 21]]
theorem checkedRing3912_4925 : ReverseStar.ringCheck adjRow3912 orders3912_4925 = true := by decide +kernel
noncomputable def orders3913_4926 : Rules.Star.Rows := [[0, 1, 16, 14, 17, 21, 22], [7, 8, 17, 13, 16, 15, 18], [3, 4, 19, 18, 14, 16, 20], [1, 20, 15, 14, 13], [8, 9, 21, 13, 14], [6, 7, 14, 15, 19], [4, 5, 6, 18, 15], [1, 2, 3, 15, 16], [9, 10, 11, 22, 13, 17], [0, 13, 21, 11, 12]]
theorem checkedRing3913_4926 : ReverseStar.ringCheck adjRow3913 orders3913_4926 = true := by decide +kernel
noncomputable def orders3914_4927 : Rules.Star.Rows := [[2, 3, 19, 18, 17, 14, 16], [7, 8, 20, 15, 16, 13, 17], [0, 1, 16, 14, 20, 22, 21], [1, 2, 13, 14, 15], [6, 7, 14, 13, 18], [5, 6, 17, 13, 19], [3, 4, 5, 18, 13], [8, 9, 22, 15, 14], [0, 15, 22, 11, 12], [9, 10, 11, 21, 15, 20]]
theorem checkedRing3914_4927 : ReverseStar.ringCheck adjRow3914 orders3914_4927 = true := by decide +kernel
noncomputable def orders3915_4928 : Rules.Star.Rows := [[0, 12, 18, 15, 16, 14, 17], [2, 17, 13, 16, 19, 4, 3], [6, 16, 13, 18, 21, 20, 7], [6, 19, 14, 13, 15], [0, 13, 14, 2, 1], [12, 22, 21, 15, 13], [4, 14, 16, 6, 5], [7, 15, 21, 9, 8], [9, 20, 15, 18, 22, 10], [10, 21, 18, 12, 11]]
theorem checkedRing3915_4928 : ReverseStar.ringCheck adjRow3915 orders3915_4928 = true := by decide +kernel
noncomputable def orders3916_4929 : Rules.Star.Rows := [[8, 9, 22, 21, 17, 15, 16], [4, 5, 20, 19, 16, 15, 18], [1, 2, 18, 14, 16, 13, 17], [8, 13, 15, 14, 19], [0, 1, 15, 13, 21], [2, 3, 4, 14, 15], [7, 8, 16, 14, 20], [5, 6, 7, 19, 14], [0, 17, 13, 22, 11, 12], [9, 10, 11, 21, 13]]
theorem checkedRing3916_4929 : ReverseStar.ringCheck adjRow3916 orders3916_4929 = true := by decide +kernel
noncomputable def orders3917_4930 : Rules.Star.Rows := [[8, 9, 18, 17, 16, 15, 14], [6, 7, 8, 13, 15], [6, 14, 13, 16, 19], [2, 3, 4, 19, 15, 13, 17], [2, 16, 13, 18, 20], [9, 10, 22, 21, 20, 17, 13], [4, 5, 6, 15, 16], [1, 2, 17, 18, 21], [0, 1, 20, 18, 22, 12], [10, 11, 12, 21, 18]]
theorem checkedRing3917_4930 : ReverseStar.ringCheck adjRow3917 orders3917_4930 = true := by decide +kernel
noncomputable def orders3918_4931 : Rules.Star.Rows := [[9, 10, 20, 19, 14, 15, 16], [2, 17, 15, 13, 19, 21, 22], [6, 7, 16, 13, 14, 17, 18], [7, 8, 9, 13, 15], [2, 3, 4, 18, 15, 14], [4, 5, 6, 15, 17], [12, 21, 14, 13, 20], [10, 11, 12, 19, 13], [0, 22, 14, 19, 12], [0, 1, 2, 14, 21]]
theorem checkedRing3918_4931 : ReverseStar.ringCheck adjRow3918 orders3918_4931 = true := by decide +kernel
noncomputable def orders3919_4932 : Rules.Star.Rows := [[2, 3, 4, 17, 15, 14, 16], [0, 16, 13, 15, 20, 21, 22], [8, 20, 14, 13, 17, 18, 19], [0, 1, 2, 13, 14], [4, 5, 18, 15, 13], [5, 6, 19, 15, 17], [6, 7, 8, 15, 18], [8, 9, 10, 21, 14, 15], [10, 11, 22, 14, 20], [0, 14, 21, 11, 12]]
theorem checkedRing3919_4932 : ReverseStar.ringCheck adjRow3919 orders3919_4932 = true := by decide +kernel
noncomputable def orders3920_4933 : Rules.Star.Rows := [[6, 7, 19, 15, 14, 16, 21], [0, 16, 13, 15, 12], [11, 12, 14, 13, 19, 20, 17], [0, 1, 2, 18, 21, 13, 14], [9, 10, 11, 15, 20], [2, 3, 22, 21, 16], [7, 8, 20, 15, 13], [8, 9, 17, 15, 19], [5, 6, 13, 16, 18, 22], [3, 4, 5, 21, 18]]
theorem checkedRing3920_4933 : ReverseStar.ringCheck adjRow3920 orders3920_4933 = true := by decide +kernel
noncomputable def orders3921_4934 : Rules.Star.Rows := [[7, 8, 17, 18, 14, 15, 16], [1, 2, 15, 13, 18], [2, 19, 16, 13, 14], [5, 6, 7, 13, 15, 19, 21], [8, 9, 22, 20, 18, 13], [0, 1, 14, 13, 17, 20, 12], [2, 3, 21, 16, 15], [11, 12, 18, 17, 22], [3, 4, 5, 16, 19], [9, 10, 11, 20, 17]]
theorem checkedRing3921_4934 : ReverseStar.ringCheck adjRow3921 orders3921_4934 = true := by decide +kernel
noncomputable def orders3922_4935 : Rules.Star.Rows := [[0, 16, 15, 14, 19, 21, 22], [6, 7, 8, 20, 19, 13, 15], [5, 6, 14, 13, 16, 17, 18], [0, 1, 17, 15, 13], [1, 2, 3, 18, 15, 16], [3, 4, 5, 15, 17], [10, 21, 13, 14, 20], [8, 9, 10, 19, 14], [10, 11, 22, 13, 19], [0, 13, 21, 11, 12]]
theorem checkedRing3922_4935 : ReverseStar.ringCheck adjRow3922 orders3922_4935 = true := by decide +kernel
noncomputable def orders3923_4936 : Rules.Star.Rows := [[7, 8, 9, 17, 15, 14, 16], [5, 16, 13, 15, 20, 21, 22], [0, 20, 14, 13, 17, 18, 12], [5, 6, 7, 13, 14], [9, 19, 18, 15, 13], [11, 12, 15, 17, 19], [9, 10, 11, 18, 17], [0, 1, 2, 21, 14, 15], [2, 3, 22, 14, 20], [3, 4, 5, 14, 21]]
theorem checkedRing3923_4936 : ReverseStar.ringCheck adjRow3923 orders3923_4936 = true := by decide +kernel
noncomputable def orders3924_4937 : Rules.Star.Rows := [[8, 17, 16, 15, 14, 19, 18], [1, 19, 13, 15, 2], [2, 14, 13, 16, 20], [4, 20, 15, 13, 17, 6, 5], [6, 16, 13, 8, 7], [8, 13, 19, 21, 22, 9], [0, 12, 21, 18, 13, 14, 1], [2, 15, 16, 4, 3], [11, 22, 18, 19, 12], [9, 18, 21, 11, 10]]
theorem checkedRing3924_4937 : ReverseStar.ringCheck adjRow3924 orders3924_4937 = true := by decide +kernel
noncomputable def orders3925_4938 : Rules.Star.Rows := [[1, 14, 15, 16, 17, 18, 19], [0, 12, 15, 13, 1], [11, 20, 16, 13, 14, 12], [7, 17, 13, 15, 20, 22, 8], [7, 21, 18, 13, 16], [3, 19, 13, 17, 21, 5, 4], [1, 13, 18, 3, 2], [10, 22, 16, 15, 11], [5, 18, 17, 7, 6], [8, 16, 20, 10, 9]]
theorem checkedRing3925_4938 : ReverseStar.ringCheck adjRow3925 orders3925_4938 = true := by decide +kernel
noncomputable def orders3926_4939 : Rules.Star.Rows := [[2, 15, 14, 19, 18, 17, 16], [4, 21, 19, 13, 15], [2, 3, 4, 14, 13], [1, 2, 13, 17, 20], [9, 10, 22, 20, 16, 13, 18], [8, 9, 17, 13, 19], [6, 7, 8, 18, 13, 14, 21], [0, 1, 16, 17, 22, 12], [4, 5, 6, 19, 14], [10, 11, 12, 20, 17]]
theorem checkedRing3926_4939 : ReverseStar.ringCheck adjRow3926 orders3926_4939 = true := by decide +kernel
noncomputable def orders3927_4940 : Rules.Star.Rows := [[3, 14, 15, 16, 17, 18, 19], [3, 4, 5, 15, 13], [5, 20, 16, 13, 14], [7, 8, 9, 17, 13, 15, 20], [9, 22, 21, 18, 13, 16], [0, 1, 19, 13, 17, 21, 12], [1, 2, 3, 13, 18], [5, 6, 7, 16, 15], [11, 12, 18, 17, 22], [9, 10, 11, 21, 17]]
theorem checkedRing3927_4940 : ReverseStar.ringCheck adjRow3927 orders3927_4940 = true := by decide +kernel
noncomputable def orders3928_4941 : Rules.Star.Rows := [[10, 11, 19, 18, 15, 14, 16], [6, 7, 17, 16, 13, 15, 20], [1, 2, 22, 20, 14, 13, 18], [9, 10, 13, 14, 17], [7, 8, 9, 16, 14], [0, 1, 15, 13, 19], [0, 18, 13, 11, 12], [5, 6, 14, 15, 22, 21], [3, 4, 5, 20, 22], [2, 3, 21, 20, 15]]
theorem checkedRing3928_4941 : ReverseStar.ringCheck adjRow3928 orders3928_4941 = true := by decide +kernel
noncomputable def orders3929_4942 : Rules.Star.Rows := [[2, 15, 19, 7, 18, 17, 16], [2, 3, 22, 19, 14], [1, 2, 14, 17, 20], [12, 13, 20, 16, 14, 18, 21], [7, 8, 9, 23, 21, 17, 14], [5, 6, 7, 14, 15, 22], [0, 1, 16, 17, 13], [11, 12, 17, 18, 23], [3, 4, 5, 19, 15], [9, 10, 11, 21, 18]]
theorem checkedRing3929_4942 : ReverseStar.ringCheck adjRow3929 orders3929_4942 = true := by decide +kernel
noncomputable def orders3930_4943 : Rules.Star.Rows := [[0, 13, 20, 17, 15, 18, 19], [4, 18, 14, 17, 10, 21, 23], [5, 23, 21, 22, 6], [10, 15, 14, 20, 11], [2, 19, 14, 15, 4, 3], [0, 14, 18, 2, 1], [11, 17, 14, 13, 12], [8, 22, 16, 23, 15, 10, 9], [6, 16, 21, 8, 7], [4, 15, 21, 16, 5]]
theorem checkedRing3930_4943 : ReverseStar.ringCheck adjRow3930 orders3930_4943 = true := by decide +kernel
noncomputable def orders3931_4944 : Rules.Star.Rows := [[0, 15, 16, 17, 5, 19, 18], [0, 1, 2, 16, 14], [2, 3, 17, 14, 15], [3, 4, 5, 14, 16], [0, 14, 19, 20, 21, 13], [5, 6, 7, 22, 20, 18, 14], [10, 11, 21, 18, 19, 22, 23], [11, 12, 13, 18, 20], [7, 8, 23, 20, 19], [8, 9, 10, 20, 22]]
theorem checkedRing3931_4944 : ReverseStar.ringCheck adjRow3931 orders3931_4944 = true := by decide +kernel
noncomputable def orders3934_4945 : Rules.Star.Rows := [[0, 14, 16, 5, 19, 17, 18], [0, 1, 15, 16, 13], [1, 2, 3, 16, 14], [3, 4, 5, 13, 14, 15], [13, 19, 20, 22, 18], [0, 13, 17, 22, 23, 11, 12], [5, 6, 7, 21, 20, 17, 13], [9, 22, 17, 19, 21], [7, 8, 9, 20, 19], [9, 23, 18, 17, 20], [9, 10, 11, 18, 22]]
theorem checkedRing3934_4945 : ReverseStar.ringCheck adjRow3934 orders3934_4945 = true := by decide +kernel
noncomputable def orders3935_4946 : Rules.Star.Rows := [[2, 18, 17, 16, 9, 15, 19], [9, 10, 21, 19, 14], [7, 8, 9, 14, 17], [6, 7, 16, 14, 18, 20, 22], [2, 3, 20, 17, 14], [1, 2, 14, 15, 21, 24, 23], [3, 4, 22, 17, 18], [10, 11, 24, 19, 15], [4, 5, 6, 17, 20], [0, 1, 19, 24, 13], [11, 12, 13, 23, 19, 21]]
theorem checkedRing3935_4946 : ReverseStar.ringCheck adjRow3935 orders3935_4946 = true := by decide +kernel
noncomputable def orders3936_4947 : Rules.Star.Rows := [[5, 18, 17, 12, 16, 15, 19], [10, 21, 19, 14, 16], [10, 15, 14, 12, 11], [12, 14, 18, 20, 23, 22, 13], [4, 20, 17, 14, 5], [5, 14, 15, 21, 24, 7, 6], [2, 23, 17, 18, 4, 3], [9, 24, 19, 15, 10], [0, 13, 17, 23, 1], [1, 22, 17, 20, 2], [7, 19, 21, 9, 8]]
theorem checkedRing3936_4947 : ReverseStar.ringCheck adjRow3936 orders3936_4947 = true := by decide +kernel
noncomputable def orders3937_4948 : Rules.Star.Rows := [[0, 17, 20, 16, 7, 19, 18], [9, 10, 11, 23, 19], [6, 7, 14, 20, 22], [0, 1, 2, 20, 14], [0, 14, 19, 23, 24], [7, 8, 9, 15, 23, 18, 14], [2, 3, 21, 22, 16, 14, 17], [3, 4, 5, 22, 20], [5, 6, 16, 20, 21], [11, 12, 24, 18, 19, 15], [0, 18, 23, 12, 13]]
theorem checkedRing3937_4948 : ReverseStar.ringCheck adjRow3937 orders3937_4948 = true := by decide +kernel
noncomputable def orders3938_4949 : Rules.Star.Rows := [[2, 17, 20, 16, 9, 18, 19], [0, 19, 23, 12, 13], [8, 9, 14, 20, 22], [2, 3, 4, 20, 14], [9, 24, 23, 19, 14], [0, 1, 2, 14, 18, 23, 15], [4, 5, 21, 22, 16, 14, 17], [5, 6, 7, 22, 20], [7, 8, 16, 20, 21], [11, 12, 15, 19, 18, 24], [9, 10, 11, 23, 18]]
theorem checkedRing3938_4949 : ReverseStar.ringCheck adjRow3938 orders3938_4949 = true := by decide +kernel
noncomputable def orders3939_4950 : Rules.Star.Rows := [[11, 12, 18, 19, 15, 16, 17], [1, 20, 21, 8, 16, 14, 19], [8, 9, 17, 14, 15], [9, 10, 11, 14, 16], [0, 19, 14, 12, 13], [0, 1, 15, 14, 18], [1, 2, 24, 23, 22, 21, 15], [6, 7, 8, 15, 20, 22], [5, 6, 21, 20, 23], [4, 5, 22, 20, 24], [2, 3, 4, 23, 20]]
theorem checkedRing3939_4950 : ReverseStar.ringCheck adjRow3939 orders3939_4950 = true := by decide +kernel
noncomputable def orders3940_4951 : Rules.Star.Rows := [[1, 15, 16, 17, 7, 23, 18], [0, 20, 19, 22, 16, 14, 1], [9, 17, 14, 15, 22, 10], [7, 14, 16, 9, 8], [1, 14, 23, 21, 2], [11, 22, 15, 20, 12], [0, 13, 12, 19, 15], [2, 18, 23, 24, 3], [10, 16, 15, 19, 11], [5, 24, 21, 18, 14, 7, 6], [3, 21, 23, 5, 4]]
theorem checkedRing3940_4951 : ReverseStar.ringCheck adjRow3940 orders3940_4951 = true := by decide +kernel
noncomputable def orders3941_4952 : Rules.Star.Rows := [[3, 16, 15, 7, 19, 18, 17], [6, 7, 14, 16, 20], [3, 4, 20, 15, 14], [1, 2, 3, 14, 18, 21, 23], [12, 21, 17, 14, 19, 22], [7, 8, 9, 24, 22, 18, 14], [4, 5, 6, 15, 16], [12, 13, 23, 17, 18], [11, 12, 18, 19, 24], [0, 1, 17, 21, 13], [9, 10, 11, 22, 19]]
theorem checkedRing3941_4952 : ReverseStar.ringCheck adjRow3941 orders3941_4952 = true := by decide +kernel
noncomputable def orders3942_4953 : Rules.Star.Rows := [[2, 17, 20, 16, 10, 18, 19], [0, 19, 23, 12, 13], [10, 14, 20, 22, 24], [2, 3, 4, 20, 14], [10, 11, 23, 19, 14], [0, 1, 2, 14, 18, 23, 15], [4, 5, 21, 22, 16, 14, 17], [5, 6, 7, 22, 20], [7, 8, 24, 16, 20, 21], [11, 12, 15, 19, 18], [8, 9, 10, 16, 22]]
theorem checkedRing3942_4953 : ReverseStar.ringCheck adjRow3942 orders3942_4953 = true := by decide +kernel
noncomputable def orders3943_4954 : Rules.Star.Rows := [[6, 18, 17, 16, 12, 15, 19], [11, 21, 19, 14, 12], [12, 14, 17, 20, 13], [4, 23, 22, 20, 16, 14, 18], [4, 17, 14, 6, 5], [6, 14, 15, 21, 24, 8, 7], [0, 13, 16, 17, 22, 1], [10, 24, 19, 15, 11], [1, 20, 17, 23, 2], [2, 22, 17, 4, 3], [8, 19, 21, 10, 9]]
theorem checkedRing3943_4954 : ReverseStar.ringCheck adjRow3943 orders3943_4954 = true := by decide +kernel
noncomputable def orders3944_4955 : Rules.Star.Rows := [[3, 17, 16, 15, 10, 19, 18], [8, 9, 10, 14, 16], [7, 8, 15, 14, 17, 20, 22], [3, 4, 20, 16, 14], [1, 2, 3, 14, 19, 21, 23], [10, 11, 24, 21, 18, 14], [4, 5, 22, 16, 17], [13, 23, 18, 19, 24], [5, 6, 7, 16, 20], [0, 1, 18, 21, 13], [11, 12, 13, 21, 19]]
theorem checkedRing3944_4955 : ReverseStar.ringCheck adjRow3944 orders3944_4955 = true := by decide +kernel
noncomputable def orders3945_4956 : Rules.Star.Rows := [[4, 16, 15, 8, 19, 18, 17], [7, 8, 14, 16, 20], [4, 5, 20, 15, 14], [3, 4, 14, 18, 21], [13, 23, 21, 17, 14, 19, 22], [8, 9, 10, 24, 22, 18, 14], [5, 6, 7, 15, 16], [1, 2, 3, 17, 18, 23], [12, 13, 18, 19, 24], [0, 1, 21, 18, 13], [10, 11, 12, 22, 19]]
theorem checkedRing3945_4956 : ReverseStar.ringCheck adjRow3945 orders3945_4956 = true := by decide +kernel
noncomputable def orders3946_4957 : Rules.Star.Rows := [[4, 5, 19, 16, 14, 20, 21], [0, 20, 13, 16, 15, 11, 12], [9, 10, 11, 14, 16, 17, 18], [13, 19, 17, 15, 14], [7, 18, 15, 16, 19], [7, 8, 9, 15, 17], [5, 6, 7, 17, 16, 13], [0, 1, 2, 21, 13, 14], [2, 3, 4, 13, 20]]
theorem checkedRing3946_4957 : ReverseStar.ringCheck adjRow3946 orders3946_4957 = true := by decide +kernel
noncomputable def orders3947_4958 : Rules.Star.Rows := [[2, 3, 18, 15, 14, 16, 17], [13, 15, 20, 19, 16], [5, 6, 21, 20, 14, 13, 18], [0, 17, 13, 14, 19, 11, 12], [0, 1, 2, 13, 16], [3, 4, 5, 15, 13], [9, 10, 11, 16, 14, 20], [8, 9, 19, 14, 15, 21], [6, 7, 8, 20, 15]]
theorem checkedRing3947_4958 : ReverseStar.ringCheck adjRow3947 orders3947_4958 = true := by decide +kernel
noncomputable def orders3948_4959 : Rules.Star.Rows := [[4, 5, 6, 16, 15, 14, 17], [13, 15, 18, 20, 17], [10, 21, 18, 14, 13, 16, 19], [6, 7, 8, 19, 15, 13], [2, 3, 4, 13, 14, 20], [0, 1, 20, 14, 15, 21, 12], [8, 9, 10, 15, 16], [1, 2, 17, 14, 18], [10, 11, 12, 18, 15]]
theorem checkedRing3948_4959 : ReverseStar.ringCheck adjRow3948 orders3948_4959 = true := by decide +kernel
noncomputable def orders3949_4960 : Rules.Star.Rows := [[0, 1, 17, 16, 14, 15, 18], [13, 16, 22, 20, 15], [9, 10, 11, 18, 13, 14, 20], [6, 22, 14, 13, 17, 21, 19], [1, 2, 21, 16, 13], [0, 13, 15, 11, 12], [4, 5, 6, 16, 21], [7, 8, 9, 15, 14, 22], [2, 3, 4, 19, 16, 17], [6, 7, 20, 14, 16]]
theorem checkedRing3949_4960 : ReverseStar.ringCheck adjRow3949 orders3949_4960 = true := by decide +kernel
noncomputable def orders3950_4961 : Rules.Star.Rows := [[4, 5, 14, 18, 17, 16, 15], [5, 6, 7, 18, 13], [2, 3, 4, 13, 16], [1, 2, 15, 13, 17, 19], [13, 18, 20, 22, 21, 19, 16], [7, 8, 9, 20, 17, 13, 14], [0, 1, 16, 17, 21, 12], [9, 10, 22, 17, 18], [11, 12, 19, 17, 22], [10, 11, 21, 17, 20]]
theorem checkedRing3950_4961 : ReverseStar.ringCheck adjRow3950 orders3950_4961 = true := by decide +kernel
noncomputable def orders3951_4962 : Rules.Star.Rows := [[5, 6, 18, 14, 15, 16, 17], [13, 18, 21, 19, 15], [12, 20, 16, 13, 14, 19], [1, 2, 3, 17, 13, 15, 20], [3, 4, 5, 13, 16], [6, 7, 8, 22, 21, 14, 13], [11, 12, 15, 14, 21], [0, 1, 16, 15, 12], [10, 11, 19, 14, 18, 22], [8, 9, 10, 21, 18]]
theorem checkedRing3951_4962 : ReverseStar.ringCheck adjRow3951 orders3951_4962 = true := by decide +kernel
noncomputable def orders3952_4963 : Rules.Star.Rows := [[10, 11, 18, 14, 16, 15, 19], [0, 1, 2, 17, 16, 13, 18], [5, 21, 20, 19, 13, 16, 22], [13, 14, 17, 22, 15], [2, 3, 22, 16, 14], [0, 14, 13, 11, 12], [9, 10, 13, 15, 20], [7, 8, 9, 19, 15, 21], [5, 6, 7, 20, 15], [3, 4, 5, 15, 16, 17]]
theorem checkedRing3952_4963 : ReverseStar.ringCheck adjRow3952 orders3952_4963 = true := by decide +kernel
noncomputable def orders3953_4964 : Rules.Star.Rows := [[4, 5, 18, 14, 15, 16, 17], [13, 18, 21, 19, 15], [11, 12, 16, 13, 14, 19], [0, 1, 20, 17, 13, 15, 12], [3, 4, 13, 16, 20], [5, 6, 7, 22, 21, 14, 13], [10, 11, 15, 14, 21], [1, 2, 3, 17, 16], [9, 10, 19, 14, 18, 22], [7, 8, 9, 21, 18]]
theorem checkedRing3953_4964 : ReverseStar.ringCheck adjRow3953 orders3953_4964 = true := by decide +kernel
noncomputable def orders3954_4965 : Rules.Star.Rows := [[1, 15, 14, 19, 18, 17, 16], [13, 15, 20, 22, 19], [0, 12, 20, 14, 13, 1], [1, 13, 17, 3, 2], [3, 16, 13, 18, 21, 4], [6, 21, 17, 13, 19, 8, 7], [8, 18, 13, 14, 22, 10, 9], [11, 22, 14, 15, 12], [4, 17, 18, 6, 5], [10, 19, 14, 20, 11]]
theorem checkedRing3954_4965 : ReverseStar.ringCheck adjRow3954 orders3954_4965 = true := by decide +kernel
noncomputable def orders3955_4966 : Rules.Star.Rows := [[5, 6, 22, 17, 16, 15, 18], [0, 16, 17, 19, 20, 11, 12], [2, 3, 18, 13, 16], [0, 1, 2, 15, 13, 17, 14], [13, 22, 21, 19, 14, 16], [3, 4, 5, 13, 15], [9, 20, 14, 17, 21], [9, 10, 11, 14, 19], [8, 9, 19, 17, 22], [6, 7, 8, 21, 17, 13]]
theorem checkedRing3955_4966 : ReverseStar.ringCheck adjRow3955 orders3955_4966 = true := by decide +kernel
noncomputable def orders3956_4967 : Rules.Star.Rows := [[5, 6, 17, 16, 14, 21, 22], [0, 1, 21, 13, 16, 15, 19], [8, 9, 20, 19, 14, 16, 18], [13, 17, 18, 15, 14], [6, 7, 18, 16, 13], [7, 8, 15, 16, 17], [0, 14, 15, 20, 11, 12], [9, 10, 11, 19, 15], [1, 2, 3, 22, 13, 14], [3, 4, 5, 13, 21]]
theorem checkedRing3956_4967 : ReverseStar.ringCheck adjRow3956 orders3956_4967 = true := by decide +kernel
noncomputable def orders3957_4968 : Rules.Star.Rows := [[5, 6, 7, 16, 15, 14, 22], [0, 1, 2, 17, 22, 13, 15], [0, 14, 13, 16, 18, 21, 12], [7, 8, 19, 18, 15, 13], [2, 3, 4, 22, 14], [15, 16, 19, 20, 21], [8, 9, 20, 18, 16], [9, 10, 21, 18, 19], [10, 11, 12, 15, 18, 20], [4, 5, 13, 14, 17]]
theorem checkedRing3957_4968 : ReverseStar.ringCheck adjRow3957 orders3957_4968 = true := by decide +kernel
noncomputable def orders3958_4969 : Rules.Star.Rows := [[7, 8, 9, 19, 17, 14, 20], [4, 5, 20, 13, 17, 16, 15], [2, 3, 4, 14, 16, 21, 22], [12, 21, 15, 14, 17, 18], [13, 19, 18, 16, 14], [11, 12, 16, 17, 19], [9, 10, 11, 18, 17, 13], [5, 6, 7, 13, 14], [0, 22, 15, 16, 12], [0, 1, 2, 15, 21]]
theorem checkedRing3958_4969 : ReverseStar.ringCheck adjRow3958 orders3958_4969 = true := by decide +kernel
noncomputable def orders3959_4970 : Rules.Star.Rows := [[4, 16, 15, 17, 14, 20, 21], [9, 20, 13, 17, 19, 11, 10], [0, 18, 17, 13, 16, 2, 1], [2, 15, 13, 4, 3], [13, 15, 18, 19, 14], [0, 12, 19, 17, 15], [11, 14, 17, 18, 12], [8, 22, 21, 13, 14, 9], [4, 13, 20, 22, 6, 5], [6, 21, 20, 8, 7]]
theorem checkedRing3959_4970 : ReverseStar.ringCheck adjRow3959 orders3959_4970 = true := by decide +kernel
noncomputable def orders3960_4971 : Rules.Star.Rows := [[8, 9, 19, 14, 16, 15, 18], [0, 22, 16, 13, 19, 11, 12], [3, 4, 20, 18, 13, 16, 17], [13, 14, 22, 17, 15], [2, 3, 15, 16, 22], [8, 13, 15, 20, 21], [9, 10, 11, 14, 13], [4, 5, 6, 21, 18, 15], [6, 7, 8, 18, 20], [0, 1, 2, 17, 16, 14]]
theorem checkedRing3960_4971 : ReverseStar.ringCheck adjRow3960 orders3960_4971 = true := by decide +kernel
noncomputable def orders3961_4972 : Rules.Star.Rows := [[2, 3, 4, 14, 15, 20, 21], [4, 5, 6, 19, 16, 15, 13], [11, 22, 20, 13, 14, 16, 18], [14, 19, 17, 18, 15], [8, 9, 18, 16, 19], [9, 10, 11, 15, 16, 17], [6, 7, 8, 17, 16, 14], [0, 21, 13, 15, 22], [0, 1, 2, 13, 20], [0, 20, 15, 11, 12]]
theorem checkedRing3961_4972 : ReverseStar.ringCheck adjRow3961 orders3961_4972 = true := by decide +kernel
noncomputable def orders3962_4973 : Rules.Star.Rows := [[5, 6, 19, 18, 16, 14, 21], [0, 1, 22, 21, 13, 16, 15], [0, 14, 16, 17, 20, 11, 12], [13, 18, 17, 15, 14], [9, 20, 15, 16, 18], [8, 9, 17, 16, 13, 19], [6, 7, 8, 18, 13], [9, 10, 11, 15, 17], [3, 4, 5, 13, 14, 22], [1, 2, 3, 21, 14]]
theorem checkedRing3962_4973 : ReverseStar.ringCheck adjRow3962 orders3962_4973 = true := by decide +kernel
noncomputable def orders3963_4974 : Rules.Star.Rows := [[6, 7, 8, 19, 17, 16, 14], [4, 5, 6, 13, 16, 15, 20], [11, 22, 21, 20, 14, 16, 18], [13, 17, 18, 15, 14], [10, 18, 16, 13, 19], [10, 11, 15, 16, 17], [8, 9, 10, 17, 13], [2, 3, 4, 14, 15, 21], [0, 1, 2, 20, 15, 22], [0, 21, 15, 11, 12]]
theorem checkedRing3963_4974 : ReverseStar.ringCheck adjRow3963 orders3963_4974 = true := by decide +kernel
noncomputable def orders3964_4975 : Rules.Star.Rows := [[6, 18, 17, 14, 15, 20, 19], [0, 16, 15, 13, 17, 22, 1], [9, 20, 13, 14, 16, 11, 10], [0, 12, 11, 15, 14], [13, 18, 21, 22, 14], [5, 21, 17, 13, 6], [6, 13, 20, 8, 7], [8, 19, 13, 15, 9], [3, 22, 17, 18, 5, 4], [1, 14, 17, 21, 3, 2]]
theorem checkedRing3964_4975 : ReverseStar.ringCheck adjRow3964 orders3964_4975 = true := by decide +kernel
noncomputable def orders3965_4976 : Rules.Star.Rows := [[6, 7, 16, 15, 14, 18, 17], [13, 15, 19, 21, 18], [12, 19, 14, 13, 16, 20], [7, 8, 9, 22, 20, 15, 13], [4, 5, 6, 13, 18], [2, 3, 4, 17, 13, 14, 21], [0, 1, 21, 14, 15, 12], [11, 12, 15, 16, 22], [1, 2, 18, 14, 19], [9, 10, 11, 20, 16]]
theorem checkedRing3965_4976 : ReverseStar.ringCheck adjRow3965 orders3965_4976 = true := by decide +kernel
noncomputable def orders3966_4977 : Rules.Star.Rows := [[10, 11, 18, 17, 15, 14, 16], [7, 8, 16, 13, 15, 21, 22], [2, 3, 21, 14, 13, 17, 20], [8, 9, 10, 13, 14], [13, 18, 19, 20, 15], [11, 12, 19, 17, 13], [0, 20, 17, 18, 12], [0, 1, 2, 15, 17, 19], [3, 4, 5, 22, 14, 15], [5, 6, 7, 14, 21]]
theorem checkedRing3966_4977 : ReverseStar.ringCheck adjRow3966 orders3966_4977 = true := by decide +kernel
noncomputable def orders3967_4978 : Rules.Star.Rows := [[14, 15, 16, 17, 18, 19, 20], [10, 15, 13, 20, 22], [9, 16, 13, 14, 10], [8, 17, 13, 15, 9], [6, 18, 13, 16, 8, 7], [5, 21, 19, 13, 17, 6], [1, 20, 13, 18, 21, 3, 2], [0, 12, 22, 14, 13, 19, 1], [3, 19, 18, 5, 4], [10, 14, 20, 12, 11]]
theorem checkedRing3967_4978 : ReverseStar.ringCheck adjRow3967 orders3967_4978 = true := by decide +kernel
end DFlat.Cartwheel.Cover
