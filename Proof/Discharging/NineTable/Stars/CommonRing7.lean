import ReverseStar
import AdjProbeRows7
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders448_5919 : Rules.Star.Rows := [[8, 9, 17, 16, 13], [6, 7, 8, 12, 16, 19], [3, 4, 16, 15, 18], [14, 16, 17, 20, 18], [4, 19, 13, 12, 17, 15, 14], [9, 10, 11, 20, 15, 16, 12], [1, 2, 3, 14, 15, 20], [4, 5, 6, 13, 16], [0, 1, 18, 15, 17, 11]]
theorem checkedRing448_5919 : ReverseStar.ringCheck adjRow448 orders448_5919 = true := by decide +kernel
noncomputable def orders449_5920 : Rules.Star.Rows := [[9, 10, 11, 20, 19], [5, 6, 7, 18, 19, 16, 15], [1, 2, 17, 16, 19, 20], [3, 4, 5, 13, 16, 17], [13, 19, 14, 17, 15], [2, 3, 15, 16, 14], [7, 8, 9, 19, 13], [9, 12, 20, 14, 16, 13, 18], [0, 1, 14, 19, 12, 11]]
theorem checkedRing449_5920 : ReverseStar.ringCheck adjRow449 orders449_5920 = true := by decide +kernel
noncomputable def orders450_5921 : Rules.Star.Rows := [[0, 1, 18, 19, 13, 11], [9, 10, 11, 12, 19, 17, 15], [3, 4, 5, 16, 17], [7, 8, 9, 13, 17, 16], [5, 6, 7, 15, 17, 14], [3, 14, 16, 15, 13, 19, 20], [1, 2, 20, 19, 12], [12, 18, 20, 17, 13], [2, 3, 17, 19, 18]]
theorem checkedRing450_5921 : ReverseStar.ringCheck adjRow450 orders450_5921 = true := by decide +kernel
noncomputable def orders451_5922 : Rules.Star.Rows := [[4, 5, 6, 18, 17, 16], [7, 8, 9, 17, 18], [10, 11, 12, 21, 20, 16, 17], [3, 4, 13, 17, 15, 20], [9, 10, 15, 16, 13, 18, 14], [6, 7, 14, 17, 13], [1, 2, 3, 20, 21], [3, 16, 15, 21, 19], [0, 1, 19, 20, 15, 12]]
theorem checkedRing451_5922 : ReverseStar.ringCheck adjRow451 orders451_5922 = true := by decide +kernel
noncomputable def orders452_5923 : Rules.Star.Rows := [[5, 6, 7, 16, 19, 14], [5, 13, 19, 20, 15], [3, 4, 5, 14, 20], [7, 8, 17, 18, 19, 13], [8, 9, 10, 18, 16], [10, 11, 12, 19, 16, 17], [12, 21, 20, 14, 13, 16, 18], [1, 2, 3, 15, 14, 19, 21], [0, 1, 20, 19, 12]]
theorem checkedRing452_5923 : ReverseStar.ringCheck adjRow452 orders452_5923 = true := by decide +kernel
noncomputable def orders453_5924 : Rules.Star.Rows := [[10, 11, 12, 15, 14], [8, 9, 10, 13, 15, 17], [12, 21, 17, 14, 13], [6, 7, 8, 17, 20], [8, 14, 15, 21, 19, 20, 16], [2, 3, 4, 20, 19], [1, 2, 18, 20, 17, 21], [4, 5, 6, 16, 17, 19, 18], [0, 1, 19, 17, 15, 12]]
theorem checkedRing453_5924 : ReverseStar.ringCheck adjRow453 orders453_5924 = true := by decide +kernel
noncomputable def orders454_5925 : Rules.Star.Rows := [[7, 8, 9, 15, 19, 14, 20], [4, 5, 20, 13, 19], [9, 10, 16, 17, 18, 19, 13], [10, 11, 12, 21, 17, 15], [1, 18, 15, 16, 21], [1, 2, 3, 19, 15, 17], [3, 4, 14, 13, 15, 18], [5, 6, 7, 13, 14], [0, 1, 17, 16, 12]]
theorem checkedRing454_5925 : ReverseStar.ringCheck adjRow454 orders454_5925 = true := by decide +kernel
noncomputable def orders455_5926 : Rules.Star.Rows := [[7, 8, 9, 20, 18, 16], [1, 2, 3, 18, 20, 15], [1, 14, 20, 17, 21], [6, 7, 13, 18, 19], [10, 11, 12, 21, 15, 20], [3, 4, 19, 16, 13, 20, 14], [4, 5, 6, 16, 18], [9, 10, 17, 15, 14, 18, 13], [0, 1, 15, 17, 12]]
theorem checkedRing455_5926 : ReverseStar.ringCheck adjRow455 orders455_5926 = true := by decide +kernel
noncomputable def orders456_5927 : Rules.Star.Rows := [[3, 4, 5, 18, 17, 16, 20], [7, 8, 9, 15, 17], [9, 10, 11, 16, 17, 14], [11, 12, 21, 20, 13, 17, 15], [7, 14, 15, 16, 13, 18], [5, 6, 7, 17, 13], [1, 2, 3, 20, 21], [3, 13, 16, 21, 19], [0, 1, 19, 20, 16, 12]]
theorem checkedRing456_5927 : ReverseStar.ringCheck adjRow456 orders456_5927 = true := by decide +kernel
noncomputable def orders457_5928 : Rules.Star.Rows := [[6, 7, 8, 15, 17, 14], [4, 5, 6, 13, 17, 18, 16], [8, 9, 10, 17, 13], [3, 4, 14, 18, 21, 20], [10, 18, 14, 13, 15], [10, 11, 12, 21, 16, 14, 17], [0, 1, 20, 21, 12], [1, 2, 3, 16, 21, 19], [12, 19, 20, 16, 18]]
theorem checkedRing457_5928 : ReverseStar.ringCheck adjRow457 orders457_5928 = true := by decide +kernel
noncomputable def orders458_5929 : Rules.Star.Rows := [[6, 7, 8, 17, 14, 15], [10, 16, 18, 15, 13, 17], [5, 6, 13, 14, 18], [10, 11, 12, 21, 20, 18, 14], [8, 9, 10, 14, 13], [3, 4, 5, 15, 14, 16, 20], [1, 2, 3, 20, 21], [3, 18, 16, 21, 19], [0, 1, 19, 20, 16, 12]]
theorem checkedRing458_5929 : ReverseStar.ringCheck adjRow458 orders458_5929 = true := by decide +kernel
noncomputable def orders459_5930 : Rules.Star.Rows := [[9, 10, 11, 20, 17], [5, 6, 7, 18, 17, 15], [3, 4, 5, 14, 17, 20, 16], [3, 15, 20, 21, 19], [9, 13, 20, 15, 14, 18], [7, 8, 9, 17, 14], [1, 2, 3, 16, 21], [11, 12, 21, 16, 15, 17, 13], [0, 1, 19, 16, 20, 12]]
theorem checkedRing459_5930 : ReverseStar.ringCheck adjRow459 orders459_5930 = true := by decide +kernel
noncomputable def orders460_5931 : Rules.Star.Rows := [[4, 19, 14, 15, 18, 21], [8, 15, 13, 19, 20], [8, 9, 10, 17, 18, 13, 14], [0, 1, 18, 17, 12], [10, 11, 12, 16, 18, 15], [1, 2, 21, 13, 15, 17, 16], [4, 5, 6, 20, 14, 13], [6, 7, 8, 14, 19], [2, 3, 4, 13, 18]]
theorem checkedRing460_5931 : ReverseStar.ringCheck adjRow460 orders460_5931 = true := by decide +kernel
noncomputable def orders461_5932 : Rules.Star.Rows := [[9, 10, 11, 14, 16], [11, 15, 17, 16, 13], [11, 12, 21, 19, 20, 17, 14], [7, 8, 9, 13, 14, 17], [5, 6, 7, 16, 14, 15, 20], [2, 3, 4, 20, 19], [1, 2, 18, 20, 15, 21], [4, 5, 17, 15, 19, 18], [0, 1, 19, 15, 12]]
theorem checkedRing461_5932 : ReverseStar.ringCheck adjRow461 orders461_5932 = true := by decide +kernel
noncomputable def orders462_5933 : Rules.Star.Rows := [[8, 9, 10, 15, 14], [6, 7, 8, 13, 15, 17], [10, 16, 17, 14, 13], [10, 11, 20, 18, 19, 17, 15], [4, 5, 6, 14, 15, 16, 19], [1, 2, 19, 16, 20, 21], [2, 3, 4, 17, 16, 18], [11, 12, 21, 18, 16], [0, 1, 18, 20, 12]]
theorem checkedRing462_5933 : ReverseStar.ringCheck adjRow462 orders462_5933 = true := by decide +kernel
noncomputable def orders463_5934 : Rules.Star.Rows := [[3, 4, 5, 14, 19, 16, 15], [5, 6, 7, 20, 19, 13], [2, 3, 13, 16, 17], [9, 10, 18, 17, 15, 13, 19], [1, 2, 15, 16, 18, 21], [10, 11, 12, 21, 17, 16], [9, 16, 13, 14, 20], [7, 8, 9, 19, 14], [0, 1, 17, 18, 12]]
theorem checkedRing463_5934 : ReverseStar.ringCheck adjRow463 orders463_5934 = true := by decide +kernel
noncomputable def orders464_5935 : Rules.Star.Rows := [[4, 5, 6, 19, 14, 16], [1, 15, 16, 13, 19, 18, 20], [1, 2, 3, 16, 14], [3, 4, 13, 14, 15], [10, 11, 12, 21, 20, 18], [8, 9, 10, 17, 20, 14, 19], [6, 7, 8, 18, 14, 13], [1, 14, 18, 17, 21], [0, 1, 20, 17, 12]]
theorem checkedRing464_5935 : ReverseStar.ringCheck adjRow464 orders464_5935 = true := by decide +kernel
noncomputable def orders465_5936 : Rules.Star.Rows := [[6, 7, 8, 17, 19, 14], [4, 5, 6, 13, 19, 15, 16], [10, 20, 21, 18, 16, 14, 19], [3, 4, 14, 15, 18], [8, 9, 10, 19, 13], [1, 2, 3, 16, 15, 21], [10, 15, 14, 13, 17], [10, 11, 12, 21, 15], [0, 1, 18, 15, 20, 12]]
theorem checkedRing465_5936 : ReverseStar.ringCheck adjRow465 orders465_5936 = true := by decide +kernel
noncomputable def orders466_5937 : Rules.Star.Rows := [[9, 10, 11, 18, 15, 14, 19], [4, 5, 17, 19, 13, 15, 16], [2, 16, 14, 13, 18, 20], [2, 3, 4, 14, 15], [5, 6, 7, 19, 14], [11, 12, 21, 20, 15, 13], [7, 8, 9, 13, 14, 17], [1, 2, 15, 18, 21], [0, 1, 20, 18, 12]]
theorem checkedRing466_5937 : ReverseStar.ringCheck adjRow466 orders466_5937 = true := by decide +kernel
noncomputable def orders467_5938 : Rules.Star.Rows := [[9, 10, 15, 16, 14], [7, 8, 9, 13, 16], [10, 11, 12, 19, 17, 16, 13], [5, 6, 7, 14, 13, 15, 17], [4, 5, 16, 15, 19, 18], [2, 3, 4, 17, 19, 21], [12, 20, 21, 18, 17, 15], [0, 1, 21, 19, 12], [1, 2, 18, 19, 20]]
theorem checkedRing467_5938 : ReverseStar.ringCheck adjRow467 orders467_5938 = true := by decide +kernel
noncomputable def orders468_5939 : Rules.Star.Rows := [[8, 9, 10, 17, 20], [4, 5, 6, 19, 20, 15, 18], [1, 16, 18, 14, 20, 21], [1, 2, 3, 18, 15], [10, 11, 12, 21, 20, 13], [3, 4, 14, 15, 16], [6, 7, 8, 20, 14], [8, 13, 17, 21, 15, 14, 19], [0, 1, 15, 20, 17, 12]]
theorem checkedRing468_5939 : ReverseStar.ringCheck adjRow468 orders468_5939 = true := by decide +kernel
noncomputable def orders469_5940 : Rules.Star.Rows := [[7, 8, 18, 14, 16], [4, 5, 16, 13, 18, 17], [10, 11, 19, 17, 18], [5, 6, 7, 13, 14], [3, 4, 14, 18, 15, 19, 20], [8, 9, 10, 15, 17, 14, 13], [11, 12, 21, 20, 17, 15], [1, 2, 3, 17, 19, 21], [0, 1, 20, 19, 12]]
theorem checkedRing469_5940 : ReverseStar.ringCheck adjRow469 orders469_5940 = true := by decide +kernel
noncomputable def orders470_5941 : Rules.Star.Rows := [[6, 7, 8, 15, 14], [5, 6, 13, 15, 16, 18], [8, 9, 16, 14, 13], [9, 10, 11, 21, 18, 14, 15], [3, 4, 5, 18, 20], [5, 14, 16, 21, 19, 20, 17], [0, 1, 20, 18, 21, 12], [1, 2, 3, 17, 18, 19], [11, 12, 19, 18, 16]]
theorem checkedRing470_5941 : ReverseStar.ringCheck adjRow470 orders470_5941 = true := by decide +kernel
noncomputable def orders471_5942 : Rules.Star.Rows := [[11, 12, 21, 19, 18, 14], [9, 10, 11, 13, 18], [3, 4, 5, 16, 20], [5, 6, 17, 20, 15], [6, 7, 8, 18, 19, 20, 16], [8, 9, 14, 13, 19, 17], [1, 2, 20, 17, 18, 13, 21], [2, 3, 15, 16, 17, 19], [0, 1, 19, 13, 12]]
theorem checkedRing471_5942 : ReverseStar.ringCheck adjRow471 orders471_5942 = true := by decide +kernel
noncomputable def orders472_5943 : Rules.Star.Rows := [[3, 15, 16, 20, 14, 21], [1, 21, 13, 20, 17, 19, 18], [3, 4, 5, 16, 13], [5, 6, 20, 13, 15], [8, 9, 10, 19, 14, 20], [0, 1, 14, 19, 12], [10, 11, 12, 18, 14, 17], [6, 7, 8, 17, 14, 13, 16], [1, 2, 3, 13, 14]]
theorem checkedRing472_5943 : ReverseStar.ringCheck adjRow472 orders472_5943 = true := by decide +kernel
noncomputable def orders473_5944 : Rules.Star.Rows := [[8, 9, 15, 20, 19], [4, 5, 6, 20, 17], [9, 10, 18, 16, 17, 20, 13], [1, 2, 17, 15, 18, 21], [2, 3, 4, 14, 20, 15, 16], [10, 11, 12, 21, 16, 15], [6, 7, 8, 13, 20], [6, 19, 13, 15, 17, 14], [0, 1, 16, 18, 12]]
theorem checkedRing473_5944 : ReverseStar.ringCheck adjRow473 orders473_5944 = true := by decide +kernel
noncomputable def orders474_5945 : Rules.Star.Rows := [[8, 9, 10, 21, 15, 14], [7, 8, 13, 15, 20, 17, 18], [12, 19, 20, 14, 13, 21], [4, 5, 6, 18, 17], [3, 4, 16, 18, 14, 20], [6, 7, 14, 17, 16], [0, 1, 20, 15, 12], [1, 2, 3, 17, 14, 15, 19], [10, 11, 12, 15, 13]]
theorem checkedRing474_5945 : ReverseStar.ringCheck adjRow474 orders474_5945 = true := by decide +kernel
noncomputable def orders475_5946 : Rules.Star.Rows := [[6, 7, 8, 16, 17], [9, 10, 15, 20, 19, 17, 16], [10, 11, 12, 21, 20, 14], [8, 9, 14, 17, 13], [5, 6, 13, 16, 14, 19], [2, 3, 4, 19, 20], [4, 5, 17, 14, 20, 18], [1, 2, 18, 19, 14, 15, 21], [0, 1, 20, 15, 12]]
theorem checkedRing475_5946 : ReverseStar.ringCheck adjRow475 orders475_5946 = true := by decide +kernel
noncomputable def orders476_5947 : Rules.Star.Rows := [[3, 4, 5, 20, 18, 15], [9, 10, 11, 16, 15, 18], [2, 3, 13, 18, 14, 16, 17], [11, 12, 21, 17, 15, 14], [1, 2, 15, 16, 21], [8, 9, 14, 15, 13, 20, 19], [6, 7, 8, 18, 20], [5, 6, 19, 18, 13], [0, 1, 17, 16, 12]]
theorem checkedRing476_5947 : ReverseStar.ringCheck adjRow476 orders476_5947 = true := by decide +kernel
noncomputable def orders477_5948 : Rules.Star.Rows := [[3, 4, 5, 19, 18, 20, 15], [9, 10, 11, 16, 15, 20], [2, 3, 13, 20, 14, 16, 17], [11, 12, 21, 17, 15, 14], [1, 2, 15, 16, 21], [7, 8, 20, 13, 19], [5, 6, 7, 18, 13], [8, 9, 14, 15, 13, 18], [0, 1, 17, 16, 12]]
theorem checkedRing477_5948 : ReverseStar.ringCheck adjRow477 orders477_5948 = true := by decide +kernel
noncomputable def orders478_5949 : Rules.Star.Rows := [[9, 14, 17, 20, 19], [9, 10, 18, 16, 17, 13], [6, 7, 8, 19, 20], [1, 2, 17, 14, 18, 21], [2, 3, 4, 20, 13, 14, 16], [10, 11, 12, 21, 16, 14], [8, 9, 13, 20, 15], [4, 5, 6, 15, 19, 13, 17], [0, 1, 16, 18, 12]]
theorem checkedRing478_5949 : ReverseStar.ringCheck adjRow478 orders478_5949 = true := by decide +kernel
noncomputable def orders479_5950 : Rules.Star.Rows := [[5, 6, 7, 18, 20], [1, 2, 3, 20, 17, 19, 21], [10, 11, 12, 21, 19, 16], [8, 9, 10, 15, 19], [8, 19, 14, 20, 18], [7, 8, 17, 20, 13], [8, 16, 15, 21, 14, 17], [3, 4, 5, 13, 18, 17, 14], [0, 1, 14, 19, 15, 12]]
theorem checkedRing479_5950 : ReverseStar.ringCheck adjRow479 orders479_5950 = true := by decide +kernel
noncomputable def orders480_5951 : Rules.Star.Rows := [[2, 17, 20, 19, 18], [7, 8, 9, 20, 15, 16], [4, 5, 16, 14, 20, 17], [5, 6, 7, 14, 15], [2, 3, 4, 15, 20, 13], [1, 2, 13, 19, 21], [10, 11, 12, 21, 18, 13, 20], [9, 10, 19, 13, 17, 15, 14], [0, 1, 18, 19, 12]]
theorem checkedRing480_5951 : ReverseStar.ringCheck adjRow480 orders480_5951 = true := by decide +kernel
noncomputable def orders481_5952 : Rules.Star.Rows := [[8, 9, 10, 17, 20], [1, 18, 15, 16, 19, 20, 21], [3, 4, 16, 14, 18], [4, 5, 19, 14, 15], [10, 11, 12, 21, 20, 13], [1, 2, 3, 15, 14], [5, 6, 7, 20, 14, 16], [7, 8, 13, 17, 21, 14, 19], [0, 1, 14, 20, 17, 12]]
theorem checkedRing481_5952 : ReverseStar.ringCheck adjRow481 orders481_5952 = true := by decide +kernel
noncomputable def orders482_5953 : Rules.Star.Rows := [[5, 6, 7, 16, 14], [4, 5, 13, 16, 17, 18, 15], [3, 4, 14, 18, 20, 19], [7, 8, 17, 14, 13], [8, 9, 18, 14, 16], [9, 10, 11, 20, 15, 14, 17], [1, 2, 3, 15, 20, 21], [11, 12, 21, 19, 15, 18], [0, 1, 19, 20, 12]]
theorem checkedRing482_5953 : ReverseStar.ringCheck adjRow482 orders482_5953 = true := by decide +kernel
noncomputable def orders483_5954 : Rules.Star.Rows := [[9, 10, 15, 16, 14], [8, 9, 13, 16, 18], [10, 11, 12, 21, 17, 16, 13], [5, 6, 18, 14, 13, 15, 17], [5, 16, 15, 21, 19, 20], [6, 7, 8, 14, 16], [1, 2, 3, 20, 17, 21], [3, 4, 5, 17, 19], [0, 1, 19, 17, 15, 12]]
theorem checkedRing483_5954 : ReverseStar.ringCheck adjRow483 orders483_5954 = true := by decide +kernel
noncomputable def orders484_5955 : Rules.Star.Rows := [[5, 6, 7, 19, 15], [9, 10, 18, 16, 17, 15, 20], [4, 5, 13, 19, 20, 14, 17], [1, 2, 17, 14, 18, 21], [2, 3, 4, 15, 14, 16], [10, 11, 12, 21, 16, 14], [7, 8, 20, 15, 13], [8, 9, 14, 15, 19], [0, 1, 16, 18, 12]]
theorem checkedRing484_5955 : ReverseStar.ringCheck adjRow484 orders484_5955 = true := by decide +kernel
noncomputable def orders485_5956 : Rules.Star.Rows := [[8, 9, 16, 14, 15], [5, 6, 15, 13, 16, 18, 17], [6, 7, 8, 13, 14], [9, 10, 21, 18, 14, 13], [3, 4, 5, 14, 18, 20], [12, 19, 20, 17, 14, 16, 21], [0, 1, 20, 18, 12], [1, 2, 3, 17, 18, 19], [10, 11, 12, 18, 16]]
theorem checkedRing485_5956 : ReverseStar.ringCheck adjRow485 orders485_5956 = true := by decide +kernel
noncomputable def orders486_5957 : Rules.Star.Rows := [[10, 11, 14, 18, 17], [11, 12, 20, 15, 18, 13], [1, 2, 3, 18, 14, 20], [4, 5, 6, 21, 19, 17, 18], [9, 10, 13, 18, 16, 19], [3, 4, 16, 17, 13, 14, 15], [8, 9, 17, 16, 21], [0, 1, 15, 14, 12], [6, 7, 8, 19, 16]]
theorem checkedRing486_5957 : ReverseStar.ringCheck adjRow486 orders486_5957 = true := by decide +kernel
noncomputable def orders487_5958 : Rules.Star.Rows := [[10, 11, 21, 18, 16, 14], [9, 10, 13, 16, 15], [7, 8, 9, 14, 16], [5, 6, 7, 15, 14, 13, 18], [3, 4, 5, 18, 20], [5, 16, 13, 21, 19, 20, 17], [0, 1, 20, 18, 21, 12], [1, 2, 3, 17, 18, 19], [11, 12, 19, 18, 13]]
theorem checkedRing487_5958 : ReverseStar.ringCheck adjRow487 orders487_5958 = true := by decide +kernel
noncomputable def orders488_5959 : Rules.Star.Rows := [[9, 10, 18, 15, 14], [7, 8, 9, 13, 15], [6, 7, 14, 13, 18, 17, 16], [4, 5, 6, 15, 17], [3, 4, 16, 15, 18, 20, 19], [10, 11, 20, 17, 15, 13], [1, 2, 3, 17, 20, 21], [11, 12, 21, 19, 17, 18], [0, 1, 19, 20, 12]]
theorem checkedRing488_5959 : ReverseStar.ringCheck adjRow488 orders488_5959 = true := by decide +kernel
noncomputable def orders489_5960 : Rules.Star.Rows := [[7, 8, 14, 20, 15], [8, 9, 10, 18, 17, 20, 13], [5, 6, 7, 13, 20, 16], [3, 4, 5, 15, 20], [2, 3, 20, 14, 18, 19], [10, 11, 12, 21, 19, 17, 14], [1, 2, 17, 18, 21], [3, 16, 15, 13, 14, 17], [0, 1, 19, 18, 12]]
theorem checkedRing489_5960 : ReverseStar.ringCheck adjRow489 orders489_5960 = true := by decide +kernel
noncomputable def orders490_5961 : Rules.Star.Rows := [[7, 8, 9, 15, 14, 18], [1, 19, 18, 13, 15, 17, 21], [9, 10, 17, 14, 13], [5, 6, 18, 19, 20], [10, 11, 12, 21, 14, 15], [6, 7, 13, 14, 19, 16], [1, 2, 3, 20, 16, 18, 14], [3, 4, 5, 16, 19], [0, 1, 14, 17, 12]]
theorem checkedRing490_5961 : ReverseStar.ringCheck adjRow490 orders490_5961 = true := by decide +kernel
noncomputable def orders491_5962 : Rules.Star.Rows := [[7, 8, 9, 15, 14, 18], [1, 19, 18, 13, 15, 17, 21], [9, 10, 11, 17, 14, 13], [5, 6, 18, 19, 20], [11, 12, 21, 14, 15], [6, 7, 13, 14, 19, 16], [1, 2, 3, 20, 16, 18, 14], [3, 4, 5, 16, 19], [0, 1, 14, 17, 12]]
theorem checkedRing491_5962 : ReverseStar.ringCheck adjRow491 orders491_5962 = true := by decide +kernel
noncomputable def orders492_5963 : Rules.Star.Rows := [[2, 3, 4, 15, 18], [6, 7, 8, 17, 15, 16], [4, 16, 14, 17, 18, 13], [4, 5, 6, 14, 15], [8, 9, 10, 19, 18, 15, 14], [2, 13, 15, 17, 19, 20], [10, 11, 12, 21, 20, 18, 17], [1, 2, 18, 19, 21], [0, 1, 20, 19, 12]]
theorem checkedRing492_5963 : ReverseStar.ringCheck adjRow492 orders492_5963 = true := by decide +kernel
noncomputable def orders493_5964 : Rules.Star.Rows := [[9, 10, 11, 14, 16], [11, 12, 15, 16, 13], [12, 21, 19, 18, 16, 14], [9, 13, 14, 15, 18, 17, 20], [5, 6, 7, 20, 16, 18], [3, 4, 5, 17, 16, 15, 19], [1, 2, 3, 18, 15, 21], [7, 8, 9, 16, 17], [0, 1, 19, 15, 12]]
theorem checkedRing493_5964 : ReverseStar.ringCheck adjRow493 orders493_5964 = true := by decide +kernel
noncomputable def orders494_5965 : Rules.Star.Rows := [[2, 17, 15, 14, 18, 19], [8, 9, 10, 18, 13, 15, 20], [6, 20, 14, 13, 17, 16], [4, 5, 6, 15, 17], [2, 3, 4, 16, 15, 13], [10, 11, 12, 21, 19, 13, 14], [1, 2, 13, 18, 21], [6, 7, 8, 14, 15], [0, 1, 19, 18, 12]]
theorem checkedRing494_5965 : ReverseStar.ringCheck adjRow494 orders494_5965 = true := by decide +kernel
noncomputable def orders495_5966 : Rules.Star.Rows := [[5, 6, 7, 16, 17], [4, 17, 15, 20, 19], [9, 10, 11, 20, 14, 17, 16], [7, 8, 9, 15, 17, 13], [4, 5, 13, 16, 15, 14], [1, 2, 19, 20, 21], [2, 3, 4, 14, 20, 18], [11, 12, 21, 18, 19, 14, 15], [0, 1, 18, 20, 12]]
theorem checkedRing495_5966 : ReverseStar.ringCheck adjRow495 orders495_5966 = true := by decide +kernel
noncomputable def orders496_5967 : Rules.Star.Rows := [[7, 8, 9, 14, 15, 16], [9, 10, 11, 15, 13], [11, 12, 20, 16, 13, 14], [5, 6, 7, 13, 15, 20, 17], [4, 5, 16, 20, 19], [1, 2, 19, 20, 21], [2, 3, 4, 17, 20, 18], [12, 21, 18, 19, 17, 16, 15], [0, 1, 18, 20, 12]]
theorem checkedRing496_5967 : ReverseStar.ringCheck adjRow496 orders496_5967 = true := by decide +kernel
noncomputable def orders497_5968 : Rules.Star.Rows := [[10, 11, 14, 16, 15], [11, 12, 21, 19, 17, 16, 13], [8, 9, 10, 13, 16, 18], [5, 20, 18, 15, 13, 14, 17], [3, 4, 5, 16, 14, 19], [7, 8, 15, 16, 20], [1, 2, 3, 17, 14, 21], [5, 6, 7, 18, 16], [0, 1, 19, 14, 12]]
theorem checkedRing497_5968 : ReverseStar.ringCheck adjRow497 orders497_5968 = true := by decide +kernel
noncomputable def orders498_5969 : Rules.Star.Rows := [[4, 5, 20, 19, 18], [1, 2, 18, 19, 16, 21], [9, 10, 11, 17, 16], [8, 9, 15, 17, 21, 14, 19], [11, 12, 21, 16, 15], [2, 3, 4, 13, 19, 14], [7, 8, 16, 14, 18, 13, 20], [5, 6, 7, 19, 13], [0, 1, 14, 16, 17, 12]]
theorem checkedRing498_5969 : ReverseStar.ringCheck adjRow498 orders498_5969 = true := by decide +kernel
noncomputable def orders499_5970 : Rules.Star.Rows := [[11, 12, 21, 15, 17, 19, 18], [7, 8, 9, 18, 20], [1, 2, 17, 13, 21], [4, 5, 6, 20, 19], [2, 3, 4, 19, 13, 15], [9, 10, 11, 13, 19, 20, 14], [4, 16, 20, 18, 13, 17], [6, 7, 14, 18, 19, 16], [0, 1, 15, 13, 12]]
theorem checkedRing499_5970 : ReverseStar.ringCheck adjRow499 orders499_5970 = true := by decide +kernel
noncomputable def orders500_5971 : Rules.Star.Rows := [[6, 7, 8, 17, 16, 14], [4, 5, 6, 13, 16], [2, 3, 4, 16, 19, 18], [4, 14, 13, 17, 19, 15], [8, 9, 10, 21, 19, 16, 13], [1, 2, 15, 19, 20], [12, 20, 18, 15, 16, 17, 21], [0, 1, 18, 19, 12], [10, 11, 12, 19, 17]]
theorem checkedRing500_5971 : ReverseStar.ringCheck adjRow500 orders500_5971 = true := by decide +kernel
noncomputable def orders501_5972 : Rules.Star.Rows := [[7, 8, 9, 14, 15], [9, 10, 17, 15, 13], [6, 7, 13, 14, 17, 16, 19], [12, 21, 20, 18, 19, 15, 17], [10, 11, 12, 16, 15, 14], [2, 3, 4, 19, 16, 20], [4, 5, 6, 15, 16, 18], [1, 2, 18, 16, 21], [0, 1, 20, 16, 12]]
theorem checkedRing501_5972 : ReverseStar.ringCheck adjRow501 orders501_5972 = true := by decide +kernel
noncomputable def orders502_5973 : Rules.Star.Rows := [[10, 11, 12, 14, 15], [12, 21, 20, 16, 17, 15, 13], [10, 13, 14, 17, 19, 18], [2, 3, 4, 17, 14, 20], [4, 5, 6, 19, 15, 14, 16], [8, 9, 10, 15, 19], [6, 7, 8, 18, 15, 17], [1, 2, 16, 14, 21], [0, 1, 20, 14, 12]]
theorem checkedRing502_5973 : ReverseStar.ringCheck adjRow502 orders502_5973 = true := by decide +kernel
noncomputable def orders503_5974 : Rules.Star.Rows := [[7, 8, 9, 15, 14], [5, 6, 7, 13, 15, 16], [9, 10, 17, 16, 14, 13], [4, 5, 14, 15, 17, 19, 18], [10, 11, 19, 16, 15], [2, 3, 4, 16, 19, 20], [11, 12, 21, 20, 18, 16, 17], [1, 2, 18, 19, 21], [0, 1, 20, 19, 12]]
theorem checkedRing503_5974 : ReverseStar.ringCheck adjRow503 orders503_5974 = true := by decide +kernel
noncomputable def orders504_5975 : Rules.Star.Rows := [[1, 2, 19, 14, 21], [8, 15, 16, 21, 13, 19, 18], [8, 9, 10, 16, 14], [10, 11, 12, 21, 14, 15], [3, 4, 5, 20, 19], [6, 7, 8, 14, 19, 20], [2, 3, 17, 20, 18, 14, 13], [5, 6, 18, 19, 17], [0, 1, 13, 14, 16, 12]]
theorem checkedRing504_5975 : ReverseStar.ringCheck adjRow504 orders504_5975 = true := by decide +kernel
noncomputable def orders505_5976 : Rules.Star.Rows := [[4, 5, 17, 18, 16, 14, 15], [12, 21, 15, 13, 16, 20], [3, 4, 13, 14, 21, 19], [8, 9, 10, 20, 14, 13, 18], [5, 6, 7, 18, 13], [7, 8, 16, 13, 17], [1, 2, 3, 15, 21], [10, 11, 12, 14, 16], [0, 1, 19, 15, 14, 12]]
theorem checkedRing505_5976 : ReverseStar.ringCheck adjRow505 orders505_5976 = true := by decide +kernel
noncomputable def orders506_5977 : Rules.Star.Rows := [[7, 8, 9, 14, 16], [9, 10, 15, 16, 13], [10, 11, 18, 20, 17, 16, 14], [5, 6, 7, 13, 14, 15, 17], [4, 5, 16, 15, 20], [11, 12, 21, 19, 20, 15], [1, 2, 3, 20, 18, 21], [3, 4, 17, 15, 18, 19], [0, 1, 19, 18, 12]]
theorem checkedRing506_5977 : ReverseStar.ringCheck adjRow506 orders506_5977 = true := by decide +kernel
noncomputable def orders507_5978 : Rules.Star.Rows := [[3, 4, 5, 14, 19, 15], [5, 6, 7, 20, 19, 13], [2, 3, 13, 19, 16, 18, 17], [9, 10, 18, 15, 19], [1, 2, 15, 18, 21], [10, 11, 12, 21, 17, 15, 16], [9, 16, 15, 13, 14, 20], [7, 8, 9, 19, 14], [0, 1, 17, 18, 12]]
theorem checkedRing507_5978 : ReverseStar.ringCheck adjRow507 orders507_5978 = true := by decide +kernel
noncomputable def orders508_5979 : Rules.Star.Rows := [[10, 11, 14, 15, 16], [11, 12, 21, 19, 20, 15, 13], [5, 6, 17, 16, 13, 14, 20], [8, 9, 10, 13, 15, 17], [6, 7, 8, 16, 15], [2, 3, 4, 20, 19], [1, 2, 18, 20, 14, 21], [4, 5, 15, 14, 19, 18], [0, 1, 19, 14, 12]]
theorem checkedRing508_5979 : ReverseStar.ringCheck adjRow508 orders508_5979 = true := by decide +kernel
noncomputable def orders509_5980 : Rules.Star.Rows := [[1, 2, 3, 18, 17, 20], [7, 8, 9, 15, 21], [9, 16, 17, 18, 21, 14], [9, 10, 11, 17, 15], [11, 12, 20, 13, 18, 15, 16], [3, 4, 19, 21, 15, 17, 13], [4, 5, 6, 21, 18], [0, 1, 13, 17, 12], [6, 7, 14, 15, 18, 19]]
theorem checkedRing509_5980 : ReverseStar.ringCheck adjRow509 orders509_5980 = true := by decide +kernel
noncomputable def orders510_5981 : Rules.Star.Rows := [[8, 9, 10, 14, 18], [10, 11, 12, 15, 16, 18, 13], [12, 19, 20, 17, 16, 14], [4, 5, 21, 18, 14, 15, 17], [3, 4, 16, 15, 20], [7, 8, 13, 14, 16, 21], [0, 1, 20, 15, 12], [1, 2, 3, 17, 15, 19], [5, 6, 7, 18, 16]]
theorem checkedRing510_5981 : ReverseStar.ringCheck adjRow510 orders510_5981 = true := by decide +kernel
noncomputable def orders511_5982 : Rules.Star.Rows := [[6, 7, 8, 21, 19, 14], [5, 6, 13, 19, 15], [4, 5, 14, 19, 20, 18], [0, 1, 20, 17, 12], [10, 11, 12, 16, 20, 19], [2, 3, 4, 15, 20], [10, 17, 20, 15, 14, 13, 21], [1, 2, 18, 15, 19, 17, 16], [8, 9, 10, 19, 13]]
theorem checkedRing511_5982 : ReverseStar.ringCheck adjRow511 orders511_5982 = true := by decide +kernel
end DFlat.Cartwheel.Cover
