import ReverseStar
import AdjProbeRows113
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders7232_699 : Rules.Star.Rows := [[2, 3, 20, 15, 17, 16, 22, 25], [6, 7, 8, 18, 17, 14, 20, 21], [10, 11, 12, 23, 22, 14, 17, 19], [14, 15, 18, 19, 16], [8, 9, 19, 17, 15], [9, 10, 16, 17, 18], [3, 4, 21, 15, 14], [4, 5, 6, 15, 20], [14, 16, 23, 24, 25], [12, 13, 24, 22, 16], [0, 25, 22, 23, 13], [0, 1, 2, 14, 22, 24]]
theorem checkedRing7232_699 : ReverseStar.ringCheck adjRow7232 orders7232_699 = true := by decide +kernel
noncomputable def orders7237_700 : Rules.Star.Rows := [[0, 12, 13, 14, 15, 16, 7, 17, 18], [0, 1, 2, 13, 11], [2, 3, 14, 11, 12], [3, 4, 15, 11, 13], [4, 5, 16, 11, 14], [5, 6, 7, 11, 15], [7, 8, 19, 18, 11], [0, 11, 17, 19, 10], [8, 9, 10, 18, 17]]
theorem checkedRing7237_700 : ReverseStar.ringCheck adjRow7237 orders7237_700 = true := by decide +kernel
noncomputable def orders7238_701 : Rules.Star.Rows := [[1, 2, 3, 12, 13, 14, 15, 16, 17], [3, 4, 5, 13, 11], [5, 6, 14, 11, 12], [6, 7, 15, 11, 13], [7, 18, 16, 11, 14], [9, 10, 17, 11, 15, 18], [0, 1, 11, 16, 10], [7, 8, 9, 16, 15]]
theorem checkedRing7238_701 : ReverseStar.ringCheck adjRow7238 orders7238_701 = true := by decide +kernel
noncomputable def orders7239_702 : Rules.Star.Rows := [[2, 13, 19, 14, 8, 15, 18, 16, 17], [0, 19, 12, 2, 1], [8, 12, 19, 20, 9], [6, 18, 12, 8, 7], [4, 17, 12, 18, 5], [2, 12, 16, 4, 3], [5, 16, 12, 15, 6], [0, 11, 20, 14, 12, 13], [9, 14, 19, 11, 10]]
theorem checkedRing7239_702 : ReverseStar.ringCheck adjRow7239 orders7239_702 = true := by decide +kernel
noncomputable def orders7240_703 : Rules.Star.Rows := [[0, 13, 14, 8, 19, 18, 21, 17, 16], [0, 11, 15, 14, 12], [8, 12, 13, 15, 9], [9, 14, 13, 11, 10], [0, 12, 17, 2, 1], [2, 16, 12, 21, 3], [5, 20, 21, 12, 19, 6], [6, 18, 12, 8, 7], [3, 21, 18, 5, 4], [3, 17, 12, 18, 20]]
theorem checkedRing7240_703 : ReverseStar.ringCheck adjRow7240 orders7240_703 = true := by decide +kernel
noncomputable def orders7241_704 : Rules.Star.Rows := [[1, 13, 16, 14, 15, 6, 21, 18, 17], [0, 20, 16, 12, 1], [8, 15, 12, 16, 9], [6, 12, 14, 8, 7], [9, 14, 12, 13, 20, 10], [1, 12, 18, 19, 2], [4, 19, 17, 12, 21], [2, 17, 18, 4, 3], [0, 11, 10, 16, 13], [4, 18, 12, 6, 5]]
theorem checkedRing7241_704 : ReverseStar.ringCheck adjRow7241 orders7241_704 = true := by decide +kernel
noncomputable def orders7242_705 : Rules.Star.Rows := [[1, 13, 16, 14, 15, 6, 21, 18, 17], [0, 20, 16, 12, 1], [8, 15, 12, 16, 9], [6, 12, 14, 8, 7], [9, 14, 12, 13, 20, 10], [1, 12, 18, 3, 2], [3, 17, 12, 21, 19], [3, 18, 21, 5, 4], [0, 11, 10, 16, 13], [5, 19, 18, 12, 6]]
theorem checkedRing7242_705 : ReverseStar.ringCheck adjRow7242 orders7242_705 = true := by decide +kernel
noncomputable def orders7243_706 : Rules.Star.Rows := [[5, 14, 13, 9, 16, 17, 18, 19, 20], [8, 9, 12, 14, 15], [5, 6, 15, 13, 12], [6, 7, 8, 13, 14], [9, 10, 11, 17, 12], [0, 18, 12, 16, 11], [0, 1, 21, 19, 12, 17], [3, 20, 12, 18, 21], [3, 4, 5, 12, 19], [1, 2, 3, 19, 18]]
theorem checkedRing7243_706 : ReverseStar.ringCheck adjRow7243 orders7243_706 = true := by decide +kernel
noncomputable def orders7244_707 : Rules.Star.Rows := [[0, 15, 14, 13, 20, 7, 18, 16, 21], [3, 17, 20, 12, 14], [2, 3, 13, 12, 15], [0, 1, 2, 14, 12], [10, 21, 12, 18, 19], [3, 4, 5, 20, 13], [7, 8, 19, 16, 12], [8, 9, 10, 16, 18], [5, 6, 7, 12, 13, 17], [0, 12, 16, 10, 11]]
theorem checkedRing7244_707 : ReverseStar.ringCheck adjRow7244 orders7244_707 = true := by decide +kernel
noncomputable def orders7245_708 : Rules.Star.Rows := [[0, 13, 14, 15, 16, 17, 8, 18, 19], [0, 1, 2, 14, 12], [2, 3, 15, 12, 13], [3, 4, 5, 16, 12, 14], [5, 20, 17, 12, 15], [7, 8, 12, 16, 20], [8, 9, 21, 19, 12], [0, 12, 18, 21, 11], [5, 6, 7, 17, 16], [9, 10, 11, 19, 18]]
theorem checkedRing7245_708 : ReverseStar.ringCheck adjRow7245 orders7245_708 = true := by decide +kernel
noncomputable def orders7246_709 : Rules.Star.Rows := [[2, 14, 18, 15, 16, 7, 13, 17, 19], [5, 17, 12, 7, 6], [0, 18, 12, 2, 1], [9, 16, 12, 18, 20], [7, 12, 15, 9, 8], [5, 21, 19, 12, 13], [0, 11, 20, 15, 12, 14], [2, 12, 17, 21, 3], [9, 15, 18, 11, 10], [3, 19, 17, 5, 4]]
theorem checkedRing7246_709 : ReverseStar.ringCheck adjRow7246 orders7246_709 = true := by decide +kernel
noncomputable def orders7247_710 : Rules.Star.Rows := [[2, 14, 18, 15, 16, 7, 13, 17, 19], [6, 21, 17, 12, 7], [0, 18, 12, 2, 1], [9, 16, 12, 18, 20], [7, 12, 15, 9, 8], [4, 19, 12, 13, 21], [0, 11, 20, 15, 12, 14], [2, 12, 17, 4, 3], [9, 15, 18, 11, 10], [4, 17, 13, 6, 5]]
theorem checkedRing7247_710 : ReverseStar.ringCheck adjRow7247 orders7247_710 = true := by decide +kernel
noncomputable def orders7248_711 : Rules.Star.Rows := [[0, 15, 14, 13, 20, 7, 18, 16, 21], [3, 17, 20, 12, 14], [2, 3, 13, 12, 15], [0, 1, 2, 14, 12], [9, 19, 21, 12, 18], [3, 4, 5, 20, 13], [7, 8, 9, 16, 12], [9, 10, 11, 21, 16], [5, 6, 7, 12, 13, 17], [0, 12, 16, 19, 11]]
theorem checkedRing7248_711 : ReverseStar.ringCheck adjRow7248 orders7248_711 = true := by decide +kernel
noncomputable def orders7249_712 : Rules.Star.Rows := [[0, 1, 13, 14, 15, 16, 17, 18, 19], [1, 2, 3, 14, 12], [3, 4, 15, 12, 13], [4, 5, 6, 16, 12, 14], [6, 7, 17, 12, 15], [7, 8, 9, 18, 12, 16], [9, 10, 19, 12, 17], [0, 12, 18, 10, 11]]
theorem checkedRing7249_712 : ReverseStar.ringCheck adjRow7249 orders7249_712 = true := by decide +kernel
noncomputable def orders7250_713 : Rules.Star.Rows := [[6, 7, 15, 17, 19, 16, 13, 14, 18], [2, 3, 14, 12, 16], [3, 4, 18, 12, 13], [7, 8, 20, 17, 12], [0, 1, 2, 13, 12, 19], [10, 11, 19, 12, 15, 20], [4, 5, 6, 12, 14], [0, 16, 12, 17, 11], [8, 9, 10, 17, 15]]
theorem checkedRing7250_713 : ReverseStar.ringCheck adjRow7250 orders7250_713 = true := by decide +kernel
noncomputable def orders7251_714 : Rules.Star.Rows := [[0, 14, 15, 18, 13, 19, 20, 17, 16], [5, 6, 19, 12, 18], [0, 1, 2, 15, 12], [2, 3, 18, 12, 14], [0, 12, 17, 10, 11], [9, 10, 16, 12, 20], [3, 4, 5, 13, 12, 15], [6, 7, 20, 12, 13], [7, 8, 9, 17, 12, 19]]
theorem checkedRing7251_714 : ReverseStar.ringCheck adjRow7251 orders7251_714 = true := by decide +kernel
noncomputable def orders7252_715 : Rules.Star.Rows := [[0, 14, 15, 16, 13, 18, 20, 19, 17], [5, 6, 18, 12, 16], [0, 1, 2, 15, 12], [2, 3, 4, 16, 12, 14], [4, 5, 13, 12, 15], [0, 12, 19, 10, 11], [6, 7, 20, 12, 13], [8, 9, 10, 17, 12, 20], [7, 8, 19, 12, 18]]
theorem checkedRing7252_715 : ReverseStar.ringCheck adjRow7252 orders7252_715 = true := by decide +kernel
noncomputable def orders7253_716 : Rules.Star.Rows := [[1, 2, 3, 17, 16, 15, 14, 13, 18], [9, 20, 18, 12, 14], [8, 9, 13, 12, 15], [7, 8, 14, 12, 16], [6, 7, 15, 12, 17, 19], [3, 4, 19, 16, 12], [0, 1, 12, 13, 20, 11], [4, 5, 6, 16, 17], [9, 10, 11, 18, 13]]
theorem checkedRing7253_716 : ReverseStar.ringCheck adjRow7253 orders7253_716 = true := by decide +kernel
noncomputable def orders7254_717 : Rules.Star.Rows := [[1, 2, 3, 16, 15, 14, 13, 18, 17], [8, 20, 18, 12, 14], [8, 13, 12, 15, 19], [5, 6, 19, 14, 12, 16], [3, 4, 5, 15, 12], [0, 1, 12, 18, 11], [10, 11, 17, 12, 13, 20], [6, 7, 8, 14, 15], [8, 9, 10, 18, 13]]
theorem checkedRing7254_717 : ReverseStar.ringCheck adjRow7254 orders7254_717 = true := by decide +kernel
noncomputable def orders7255_718 : Rules.Star.Rows := [[2, 3, 4, 13, 14, 15, 16, 17, 18], [4, 5, 6, 14, 12], [6, 7, 15, 12, 13], [7, 8, 16, 12, 14], [8, 9, 17, 12, 15], [9, 20, 19, 18, 12, 16], [1, 2, 12, 17, 19], [0, 1, 18, 17, 20, 11], [9, 10, 11, 19, 17]]
theorem checkedRing7255_718 : ReverseStar.ringCheck adjRow7255 orders7255_718 = true := by decide +kernel
noncomputable def orders7256_719 : Rules.Star.Rows := [[1, 2, 3, 15, 16, 17, 18, 13, 14], [10, 11, 14, 12, 18], [0, 1, 12, 13, 11], [3, 4, 5, 16, 12], [5, 6, 17, 12, 15], [6, 20, 19, 18, 12, 16], [9, 10, 13, 12, 17, 19], [8, 9, 18, 17, 20], [6, 7, 8, 19, 17]]
theorem checkedRing7256_719 : ReverseStar.ringCheck adjRow7256 orders7256_719 = true := by decide +kernel
noncomputable def orders7257_720 : Rules.Star.Rows := [[7, 8, 9, 18, 17, 16, 15, 14, 13], [5, 6, 7, 12, 14], [4, 5, 13, 12, 15], [3, 4, 14, 12, 16], [2, 3, 15, 12, 17], [1, 2, 16, 12, 18, 19], [9, 20, 19, 17, 12], [0, 1, 17, 18, 20, 11], [9, 10, 11, 19, 18]]
theorem checkedRing7257_720 : ReverseStar.ringCheck adjRow7257 orders7257_720 = true := by decide +kernel
noncomputable def orders7258_721 : Rules.Star.Rows := [[5, 15, 16, 18, 20, 13, 14, 17, 19], [0, 1, 14, 12, 20], [1, 2, 17, 12, 13], [5, 6, 7, 16, 12], [7, 8, 9, 18, 12, 15], [2, 3, 19, 12, 14], [9, 10, 20, 12, 16], [3, 4, 5, 12, 17], [0, 13, 12, 18, 10, 11]]
theorem checkedRing7258_721 : ReverseStar.ringCheck adjRow7258 orders7258_721 = true := by decide +kernel
noncomputable def orders7259_722 : Rules.Star.Rows := [[1, 2, 3, 17, 16, 15, 14, 13, 18], [9, 20, 18, 12, 14], [8, 9, 13, 12, 15], [7, 8, 14, 12, 16], [7, 15, 12, 17, 19], [3, 4, 5, 19, 16, 12], [0, 1, 12, 13, 20, 11], [5, 6, 7, 16, 17], [9, 10, 11, 18, 13]]
theorem checkedRing7259_722 : ReverseStar.ringCheck adjRow7259 orders7259_722 = true := by decide +kernel
noncomputable def orders7260_723 : Rules.Star.Rows := [[8, 9, 13, 14, 15, 16, 17, 18, 19], [9, 10, 11, 14, 12], [0, 15, 12, 13, 11], [0, 1, 20, 16, 12, 14], [3, 17, 12, 15, 20], [3, 4, 18, 12, 16], [4, 5, 6, 19, 12, 17], [6, 7, 8, 12, 18], [1, 2, 3, 16, 15]]
theorem checkedRing7260_723 : ReverseStar.ringCheck adjRow7260 orders7260_723 = true := by decide +kernel
noncomputable def orders7261_724 : Rules.Star.Rows := [[3, 4, 5, 17, 15, 13, 14, 16, 18], [10, 14, 12, 15, 19], [10, 11, 16, 12, 13], [7, 8, 19, 13, 12, 17], [0, 20, 18, 12, 14, 11], [5, 6, 7, 15, 12], [2, 3, 12, 16, 20], [8, 9, 10, 13, 15], [0, 1, 2, 18, 16]]
theorem checkedRing7261_724 : ReverseStar.ringCheck adjRow7261 orders7261_724 = true := by decide +kernel
noncomputable def orders7262_725 : Rules.Star.Rows := [[1, 2, 3, 13, 14, 15, 16, 17, 18], [3, 4, 5, 14, 12], [5, 19, 15, 12, 13], [7, 20, 16, 12, 14, 19], [9, 10, 17, 12, 15, 20], [10, 11, 18, 12, 16], [0, 1, 12, 17, 11], [5, 6, 7, 15, 14], [7, 8, 9, 16, 15]]
theorem checkedRing7262_725 : ReverseStar.ringCheck adjRow7262 orders7262_725 = true := by decide +kernel
noncomputable def orders7263_726 : Rules.Star.Rows := [[5, 6, 15, 17, 19, 16, 13, 14, 18], [1, 2, 14, 12, 16], [2, 3, 18, 12, 13], [6, 7, 8, 17, 12], [0, 1, 13, 12, 19, 20], [8, 9, 10, 19, 12, 15], [3, 4, 5, 12, 14], [10, 20, 16, 12, 17], [0, 16, 19, 10, 11]]
theorem checkedRing7263_726 : ReverseStar.ringCheck adjRow7263 orders7263_726 = true := by decide +kernel
noncomputable def orders7264_727 : Rules.Star.Rows := [[3, 16, 15, 14, 13, 9, 19, 18, 17], [7, 8, 9, 12, 14], [6, 7, 13, 12, 15], [5, 6, 14, 12, 16], [3, 4, 5, 15, 12], [1, 2, 3, 12, 18, 20], [12, 19, 21, 20, 17], [9, 10, 21, 18, 12], [0, 1, 17, 18, 21, 11], [10, 11, 20, 18, 19]]
theorem checkedRing7264_727 : ReverseStar.ringCheck adjRow7264 orders7264_727 = true := by decide +kernel
noncomputable def orders7265_728 : Rules.Star.Rows := [[4, 15, 14, 13, 19, 9, 18, 17, 16], [12, 14, 20, 21, 19], [2, 20, 13, 12, 15], [2, 14, 12, 4, 3], [4, 12, 17, 6, 5], [6, 16, 12, 18, 7], [7, 17, 12, 9, 8], [9, 12, 13, 21, 11, 10], [1, 21, 13, 14, 2], [0, 11, 19, 13, 20, 1]]
theorem checkedRing7265_728 : ReverseStar.ringCheck adjRow7265 orders7265_728 = true := by decide +kernel
noncomputable def orders7266_729 : Rules.Star.Rows := [[2, 15, 14, 13, 7, 19, 18, 17, 16], [5, 6, 7, 12, 14], [4, 5, 13, 12, 15], [2, 3, 4, 14, 12], [0, 1, 2, 12, 17, 20], [12, 18, 21, 20, 16], [9, 10, 21, 17, 12, 19], [7, 8, 9, 18, 12], [0, 16, 17, 21, 11], [10, 11, 20, 17, 18]]
theorem checkedRing7266_729 : ReverseStar.ringCheck adjRow7266 orders7266_729 = true := by decide +kernel
noncomputable def orders7267_730 : Rules.Star.Rows := [[2, 15, 18, 16, 17, 8, 14, 22, 19], [7, 21, 22, 13, 8], [0, 18, 13, 2, 1], [10, 17, 13, 18, 20], [8, 13, 16, 10, 9], [0, 12, 20, 16, 13, 15], [2, 13, 22, 4, 3], [10, 16, 18, 12, 11], [5, 22, 14, 7, 6], [4, 19, 13, 14, 21, 5]]
theorem checkedRing7267_730 : ReverseStar.ringCheck adjRow7267 orders7267_730 = true := by decide +kernel
noncomputable def orders7268_731 : Rules.Star.Rows := [[3, 17, 16, 15, 21, 14, 8, 18, 19], [8, 13, 21, 10, 9], [0, 22, 21, 13, 16], [0, 15, 13, 17, 1], [1, 16, 13, 3, 2], [6, 20, 19, 13, 8, 7], [3, 13, 18, 20, 4], [4, 19, 18, 6, 5], [10, 14, 13, 15, 22, 11], [0, 12, 11, 21, 15]]
theorem checkedRing7268_731 : ReverseStar.ringCheck adjRow7268 orders7268_731 = true := by decide +kernel
noncomputable def orders7269_732 : Rules.Star.Rows := [[3, 17, 16, 15, 14, 9, 20, 19, 18], [9, 13, 15, 11, 10], [11, 14, 13, 16, 12], [12, 15, 13, 17, 21], [1, 21, 16, 13, 3, 2], [3, 13, 19, 22, 5, 4], [7, 22, 18, 13, 20], [7, 19, 13, 9, 8], [0, 12, 16, 17, 1], [5, 18, 19, 7, 6]]
theorem checkedRing7269_732 : ReverseStar.ringCheck adjRow7269 orders7269_732 = true := by decide +kernel
noncomputable def orders7270_733 : Rules.Star.Rows := [[2, 15, 18, 16, 17, 8, 14, 22, 19], [6, 22, 13, 8, 7], [0, 18, 13, 2, 1], [10, 17, 13, 18, 20], [8, 13, 16, 10, 9], [0, 12, 20, 16, 13, 15], [2, 13, 22, 21, 3], [10, 16, 18, 12, 11], [3, 19, 22, 5, 4], [5, 21, 19, 13, 14, 6]]
theorem checkedRing7270_733 : ReverseStar.ringCheck adjRow7270 orders7270_733 = true := by decide +kernel
noncomputable def orders7271_734 : Rules.Star.Rows := [[0, 14, 15, 9, 21, 20, 19, 18, 17], [0, 12, 16, 15, 13], [9, 13, 14, 16, 10], [10, 15, 14, 12, 11], [0, 13, 18, 2, 1], [2, 17, 13, 19, 3], [3, 18, 13, 20, 22, 4], [6, 22, 19, 13, 21, 7], [7, 20, 13, 9, 8], [4, 19, 20, 6, 5]]
theorem checkedRing7271_734 : ReverseStar.ringCheck adjRow7271 orders7271_734 = true := by decide +kernel
noncomputable def orders7272_735 : Rules.Star.Rows := [[2, 18, 17, 16, 15, 14, 7, 20, 19], [7, 13, 15, 9, 8], [9, 14, 13, 16, 10], [10, 15, 13, 17, 11], [11, 16, 13, 18, 21, 12], [1, 21, 17, 13, 2], [2, 13, 20, 22, 3], [5, 22, 19, 13, 7, 6], [0, 12, 17, 18, 1], [3, 19, 20, 5, 4]]
theorem checkedRing7272_735 : ReverseStar.ringCheck adjRow7272 orders7272_735 = true := by decide +kernel
noncomputable def orders7273_736 : Rules.Star.Rows := [[4, 14, 15, 9, 21, 20, 19, 18, 17], [4, 5, 6, 16, 15, 13], [8, 9, 13, 14, 16], [6, 7, 8, 15, 14], [2, 3, 4, 13, 18], [2, 17, 13, 19, 22], [0, 22, 18, 13, 20, 12], [11, 12, 19, 13, 21], [9, 10, 11, 20, 13], [0, 1, 2, 18, 19]]
theorem checkedRing7273_736 : ReverseStar.ringCheck adjRow7273 orders7273_736 = true := by decide +kernel
noncomputable def orders7274_737 : Rules.Star.Rows := [[2, 14, 15, 16, 17, 18, 9, 19, 20], [2, 3, 4, 15, 13], [4, 5, 16, 13, 14], [5, 6, 17, 13, 15], [6, 7, 18, 13, 16], [7, 8, 9, 13, 17], [9, 10, 22, 21, 20, 13], [1, 2, 13, 19, 21], [0, 1, 20, 19, 22, 12], [10, 11, 12, 21, 19]]
theorem checkedRing7274_737 : ReverseStar.ringCheck adjRow7274 orders7274_737 = true := by decide +kernel
noncomputable def orders7275_738 : Rules.Star.Rows := [[0, 16, 17, 21, 18, 19, 8, 14, 22], [8, 9, 15, 22, 13], [9, 10, 11, 22, 14], [0, 1, 2, 17, 13], [2, 3, 21, 13, 16], [5, 6, 19, 13, 21, 20], [6, 7, 8, 13, 18], [3, 4, 5, 18, 21], [3, 20, 18, 13, 17], [0, 13, 14, 15, 11, 12]]
theorem checkedRing7275_738 : ReverseStar.ringCheck adjRow7275 orders7275_738 = true := by decide +kernel
noncomputable def orders7276_739 : Rules.Star.Rows := [[4, 18, 17, 16, 15, 14, 11, 20, 19], [9, 10, 11, 13, 15], [8, 9, 14, 13, 16], [7, 8, 15, 13, 17], [6, 7, 16, 13, 18], [4, 5, 6, 17, 13], [2, 3, 4, 13, 20, 21], [11, 12, 22, 21, 19, 13], [1, 2, 19, 20, 22], [0, 1, 21, 20, 12]]
theorem checkedRing7276_739 : ReverseStar.ringCheck adjRow7276 orders7276_739 = true := by decide +kernel
noncomputable def orders7277_740 : Rules.Star.Rows := [[0, 16, 15, 14, 19, 7, 18, 21, 20], [3, 17, 19, 13, 15], [2, 3, 14, 13, 16], [0, 1, 2, 15, 13], [3, 4, 5, 19, 14], [7, 8, 9, 21, 13], [5, 6, 7, 13, 14, 17], [0, 13, 21, 22, 12], [9, 10, 22, 20, 13, 18], [10, 11, 12, 20, 21]]
theorem checkedRing7277_740 : ReverseStar.ringCheck adjRow7277 orders7277_740 = true := by decide +kernel
noncomputable def orders7278_741 : Rules.Star.Rows := [[0, 16, 15, 14, 19, 7, 18, 21, 20], [3, 17, 19, 13, 15], [2, 3, 14, 13, 16], [0, 1, 2, 15, 13], [3, 4, 5, 19, 14], [7, 8, 22, 21, 13], [5, 6, 7, 13, 14, 17], [0, 13, 21, 11, 12], [10, 11, 20, 13, 18, 22], [8, 9, 10, 21, 18]]
theorem checkedRing7278_741 : ReverseStar.ringCheck adjRow7278 orders7278_741 = true := by decide +kernel
noncomputable def orders7279_742 : Rules.Star.Rows := [[4, 18, 17, 16, 15, 14, 9, 20, 19], [9, 13, 15, 11, 10], [11, 14, 13, 16, 12], [0, 12, 15, 13, 17, 1], [1, 16, 13, 18, 21], [3, 21, 17, 13, 4], [4, 13, 20, 22, 5], [7, 22, 19, 13, 9, 8], [1, 17, 18, 3, 2], [5, 19, 20, 7, 6]]
theorem checkedRing7279_742 : ReverseStar.ringCheck adjRow7279 orders7279_742 = true := by decide +kernel
noncomputable def orders7280_743 : Rules.Star.Rows := [[4, 18, 17, 16, 15, 14, 9, 20, 19], [9, 13, 15, 11, 10], [11, 14, 13, 16, 12], [0, 12, 15, 13, 17, 1], [1, 16, 13, 18, 21], [3, 21, 17, 13, 4], [4, 13, 20, 22, 6, 5], [8, 22, 19, 13, 9], [1, 17, 18, 3, 2], [6, 19, 20, 8, 7]]
theorem checkedRing7280_743 : ReverseStar.ringCheck adjRow7280 orders7280_743 = true := by decide +kernel
noncomputable def orders7281_744 : Rules.Star.Rows := [[1, 14, 17, 15, 16, 7, 20, 21, 18], [0, 19, 17, 13, 1], [9, 16, 13, 17, 10], [7, 13, 15, 9, 8], [10, 15, 13, 14, 19, 11], [1, 13, 21, 3, 2], [0, 12, 11, 17, 14], [6, 22, 21, 13, 7], [3, 18, 13, 20, 22, 4], [4, 21, 20, 6, 5]]
theorem checkedRing7281_744 : ReverseStar.ringCheck adjRow7281 orders7281_744 = true := by decide +kernel
noncomputable def orders7282_745 : Rules.Star.Rows := [[2, 15, 18, 16, 17, 9, 14, 19, 21], [8, 20, 19, 13, 9], [0, 18, 13, 2, 1], [11, 17, 13, 18, 12], [9, 13, 16, 11, 10], [0, 12, 16, 13, 15], [6, 22, 21, 13, 14, 20], [6, 19, 14, 8, 7], [2, 13, 19, 22, 4, 3], [4, 21, 19, 6, 5]]
theorem checkedRing7282_745 : ReverseStar.ringCheck adjRow7282 orders7282_745 = true := by decide +kernel
noncomputable def orders7283_746 : Rules.Star.Rows := [[2, 14, 20, 15, 8, 16, 19, 17, 18], [0, 20, 13, 2, 1], [8, 13, 20, 22, 21], [6, 19, 13, 8, 7], [4, 18, 13, 19, 5], [2, 13, 17, 4, 3], [5, 17, 13, 16, 6], [0, 12, 22, 15, 13, 14], [8, 15, 22, 10, 9], [10, 21, 15, 20, 12, 11]]
theorem checkedRing7283_746 : ReverseStar.ringCheck adjRow7283 orders7283_746 = true := by decide +kernel
noncomputable def orders7284_747 : Rules.Star.Rows := [[2, 14, 20, 15, 8, 16, 19, 17, 18], [0, 20, 13, 2, 1], [8, 13, 20, 22, 9], [6, 19, 13, 8, 7], [4, 18, 13, 19, 5], [2, 13, 17, 4, 3], [5, 17, 13, 16, 6], [0, 21, 22, 15, 13, 14], [0, 12, 11, 22, 20], [9, 15, 20, 21, 11, 10]]
theorem checkedRing7284_747 : ReverseStar.ringCheck adjRow7284 orders7284_747 = true := by decide +kernel
noncomputable def orders7285_748 : Rules.Star.Rows := [[2, 14, 15, 20, 8, 16, 19, 17, 18], [0, 15, 13, 2, 1], [0, 21, 20, 13, 14], [6, 19, 13, 8, 7], [4, 18, 13, 19, 5], [2, 13, 17, 4, 3], [5, 17, 13, 16, 6], [8, 13, 15, 21, 22, 9], [0, 12, 11, 22, 20, 15], [9, 20, 21, 11, 10]]
theorem checkedRing7285_748 : ReverseStar.ringCheck adjRow7285 orders7285_748 = true := by decide +kernel
noncomputable def orders7286_749 : Rules.Star.Rows := [[1, 14, 17, 15, 16, 7, 20, 21, 18], [0, 19, 17, 13, 1], [9, 16, 13, 17, 10], [7, 13, 15, 9, 8], [10, 15, 13, 14, 19, 11], [1, 13, 21, 22, 2], [0, 12, 11, 17, 14], [5, 21, 13, 7, 6], [4, 22, 18, 13, 20, 5], [2, 18, 21, 4, 3]]
theorem checkedRing7286_749 : ReverseStar.ringCheck adjRow7286 orders7286_749 = true := by decide +kernel
noncomputable def orders7287_750 : Rules.Star.Rows := [[3, 17, 16, 15, 14, 13, 7, 19, 18], [7, 12, 14, 9, 8], [9, 13, 12, 15, 10], [10, 14, 12, 16, 20], [12, 17, 21, 20, 15], [1, 21, 16, 12, 3, 2], [3, 12, 19, 22, 4], [6, 22, 18, 12, 7], [10, 15, 16, 21, 11], [0, 11, 20, 16, 17, 1], [4, 18, 19, 6, 5]]
theorem checkedRing7287_750 : ReverseStar.ringCheck adjRow7287 orders7287_750 = true := by decide +kernel
noncomputable def orders7288_751 : Rules.Star.Rows := [[0, 13, 14, 8, 20, 17, 19, 18, 16], [0, 11, 15, 14, 12], [8, 12, 13, 15, 9], [9, 14, 13, 11, 10], [0, 12, 18, 2, 1], [12, 20, 21, 22, 19], [2, 16, 12, 19, 3], [3, 18, 12, 17, 22, 4], [6, 21, 17, 12, 8, 7], [5, 22, 17, 20, 6], [4, 19, 17, 21, 5]]
theorem checkedRing7288_751 : ReverseStar.ringCheck adjRow7288 orders7288_751 = true := by decide +kernel
noncomputable def orders7289_752 : Rules.Star.Rows := [[6, 14, 13, 10, 16, 17, 18, 20, 19], [9, 10, 12, 14, 15], [6, 7, 15, 13, 12], [7, 8, 9, 13, 14], [0, 17, 12, 10, 11], [0, 22, 18, 12, 16], [12, 17, 22, 21, 20], [4, 5, 6, 12, 20], [3, 4, 19, 12, 18, 21], [1, 2, 3, 20, 18, 22], [0, 1, 21, 18, 17]]
theorem checkedRing7289_752 : ReverseStar.ringCheck adjRow7289 orders7289_752 = true := by decide +kernel
noncomputable def orders7290_753 : Rules.Star.Rows := [[3, 14, 13, 7, 16, 20, 17, 19, 18], [6, 7, 12, 14, 15], [3, 4, 15, 13, 12], [4, 5, 6, 13, 14], [7, 8, 9, 20, 12], [12, 20, 21, 22, 19], [1, 2, 3, 12, 19], [0, 1, 18, 12, 17, 22], [9, 10, 21, 17, 12, 16], [10, 11, 22, 17, 20], [0, 19, 17, 21, 11]]
theorem checkedRing7290_753 : ReverseStar.ringCheck adjRow7290 orders7290_753 = true := by decide +kernel
noncomputable def orders7291_754 : Rules.Star.Rows := [[0, 14, 15, 16, 18, 17, 8, 19, 20], [0, 1, 2, 15, 13], [2, 3, 16, 13, 14], [3, 4, 18, 13, 15], [7, 8, 13, 18, 23], [4, 5, 23, 17, 13, 16], [8, 9, 10, 21, 20, 13], [0, 13, 19, 21, 22], [10, 11, 22, 20, 19], [0, 20, 21, 11, 12], [5, 6, 7, 17, 18]]
theorem checkedRing7291_754 : ReverseStar.ringCheck adjRow7291 orders7291_754 = true := by decide +kernel
noncomputable def orders7292_755 : Rules.Star.Rows := [[6, 15, 14, 16, 11, 19, 21, 20, 18], [8, 17, 16, 13, 15], [6, 7, 8, 14, 13], [10, 11, 13, 14, 17], [8, 9, 10, 16, 14], [4, 5, 6, 13, 20], [0, 21, 13, 11, 12], [3, 4, 18, 13, 21, 22], [0, 23, 22, 20, 13, 19], [2, 3, 20, 21, 23], [0, 1, 2, 22, 21]]
theorem checkedRing7292_755 : ReverseStar.ringCheck adjRow7292 orders7292_755 = true := by decide +kernel
noncomputable def orders7293_756 : Rules.Star.Rows := [[3, 18, 17, 14, 15, 16, 11, 21, 20], [7, 8, 15, 13, 17], [8, 9, 16, 13, 14], [9, 10, 11, 13, 15], [7, 14, 13, 18, 19], [3, 4, 5, 19, 17, 13], [5, 6, 7, 17, 18], [1, 2, 3, 13, 21, 22], [11, 23, 22, 20, 13], [0, 1, 20, 21, 23], [0, 22, 21, 11, 12]]
theorem checkedRing7293_756 : ReverseStar.ringCheck adjRow7293 orders7293_756 = true := by decide +kernel
noncomputable def orders7294_757 : Rules.Star.Rows := [[1, 14, 15, 10, 23, 17, 19, 18, 21], [0, 16, 15, 13, 1], [10, 13, 14, 16, 11], [0, 12, 11, 15, 14], [7, 19, 13, 23, 20], [5, 22, 21, 13, 19], [5, 18, 13, 17, 7, 6], [7, 17, 23, 9, 8], [1, 13, 18, 22, 3, 2], [3, 21, 18, 5, 4], [9, 20, 17, 13, 10]]
theorem checkedRing7294_757 : ReverseStar.ringCheck adjRow7294 orders7294_757 = true := by decide +kernel
noncomputable def orders7295_758 : Rules.Star.Rows := [[0, 16, 15, 14, 17, 18, 5, 21, 20], [9, 17, 13, 15, 10], [10, 14, 13, 16, 11], [0, 12, 11, 15, 13], [9, 19, 18, 13, 14], [5, 13, 17, 19, 7, 6], [7, 18, 17, 9, 8], [0, 13, 21, 22, 2, 1], [5, 23, 22, 20, 13], [2, 20, 21, 23, 3], [3, 22, 21, 5, 4]]
theorem checkedRing7295_758 : ReverseStar.ringCheck adjRow7295 orders7295_758 = true := by decide +kernel
end DFlat.Cartwheel.Cover
