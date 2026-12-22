import ReverseStar
import AdjProbeRows88
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders5638_6467 : Rules.Star.Rows := [[10, 14, 15, 16, 17, 18, 19], [8, 15, 13, 10, 9], [7, 16, 13, 14, 8], [5, 17, 13, 15, 7, 6], [5, 20, 18, 13, 16], [1, 21, 19, 13, 17, 20, 22, 2], [10, 13, 18, 21, 12, 11], [4, 22, 18, 17, 5], [0, 12, 19, 18, 1], [2, 18, 20, 4, 3]]
theorem checkedRing5638_6467 : ReverseStar.ringCheck adjRow5638 orders5638_6467 = true := by decide +kernel
noncomputable def orders5640_6468 : Rules.Star.Rows := [[6, 7, 8, 16, 15, 14, 17, 18], [11, 20, 21, 19, 17, 13, 15], [10, 11, 14, 13, 16], [8, 9, 10, 15, 13], [3, 4, 18, 13, 14, 19], [4, 5, 6, 13, 17], [3, 17, 14, 21, 22], [0, 21, 14, 11, 12], [0, 1, 22, 19, 14, 20], [1, 2, 3, 19, 21]]
theorem checkedRing5640_6468 : ReverseStar.ringCheck adjRow5640 orders5640_6468 = true := by decide +kernel
noncomputable def orders5654_6469 : Rules.Star.Rows := [[0, 1, 21, 20, 17, 14, 15], [8, 9, 16, 15, 13, 17, 18, 19], [0, 13, 14, 16, 11, 12], [9, 10, 11, 15, 14], [5, 18, 14, 13, 20], [5, 6, 19, 14, 17], [6, 7, 8, 14, 18], [4, 5, 17, 13, 21, 22], [1, 2, 22, 20, 13], [2, 3, 4, 20, 21]]
theorem checkedRing5654_6469 : ReverseStar.ringCheck adjRow5654 orders5654_6469 = true := by decide +kernel
noncomputable def orders5655_6470 : Rules.Star.Rows := [[6, 17, 16, 15, 11, 20, 19, 18], [9, 10, 11, 14, 16], [8, 9, 15, 14, 17], [6, 7, 8, 16, 14], [4, 5, 6, 14, 19, 21], [1, 23, 21, 18, 14, 20, 22], [11, 12, 13, 22, 19, 14], [3, 4, 18, 19, 23], [0, 1, 19, 20, 13], [1, 2, 3, 21, 19]]
theorem checkedRing5655_6470 : ReverseStar.ringCheck adjRow5655 orders5655_6470 = true := by decide +kernel
noncomputable def orders5632_6471 : Rules.Star.Rows := [[2, 15, 14, 16, 18, 19, 20, 21], [0, 12, 11, 17, 16, 13, 15], [0, 14, 13, 2, 1], [8, 18, 13, 14, 17, 9], [9, 16, 14, 11, 10], [7, 19, 13, 16, 8], [6, 20, 13, 18, 7], [5, 22, 21, 13, 19, 6], [2, 13, 20, 22, 3], [3, 21, 20, 5, 4]]
theorem checkedRing5632_6471 : ReverseStar.ringCheck adjRow5632 orders5632_6471 = true := by decide +kernel
noncomputable def orders5633_6472 : Rules.Star.Rows := [[7, 17, 20, 19, 15, 14, 16, 18], [0, 22, 21, 16, 13, 15, 1], [1, 14, 13, 19, 2], [9, 18, 13, 14, 21], [5, 20, 13, 7, 6], [7, 13, 16, 9, 8], [2, 15, 13, 20, 4, 3], [4, 19, 13, 17, 5], [9, 16, 14, 22, 11, 10], [0, 12, 11, 21, 14]]
theorem checkedRing5633_6472 : ReverseStar.ringCheck adjRow5633 orders5633_6472 = true := by decide +kernel
noncomputable def orders5634_6473 : Rules.Star.Rows := [[0, 1, 2, 21, 20, 19, 15, 14], [0, 13, 15, 16, 17, 18, 12], [7, 8, 16, 14, 13, 19], [8, 9, 17, 14, 15], [9, 10, 18, 14, 16], [10, 11, 12, 14, 17], [6, 7, 15, 13, 20], [5, 6, 19, 13, 21, 22], [2, 3, 22, 20, 13], [3, 4, 5, 20, 21]]
theorem checkedRing5634_6473 : ReverseStar.ringCheck adjRow5634 orders5634_6473 = true := by decide +kernel
noncomputable def orders5635_6474 : Rules.Star.Rows := [[3, 4, 5, 16, 15, 14, 18, 17], [9, 20, 18, 13, 15], [9, 14, 13, 16, 19], [5, 6, 7, 19, 15, 13], [1, 2, 3, 13, 18], [1, 17, 13, 14, 20, 22, 21], [7, 8, 9, 15, 16], [9, 10, 11, 22, 18, 14], [0, 1, 18, 22, 12], [11, 12, 21, 18, 20]]
theorem checkedRing5635_6474 : ReverseStar.ringCheck adjRow5635 orders5635_6474 = true := by decide +kernel
noncomputable def orders5636_6475 : Rules.Star.Rows := [[1, 2, 3, 17, 18, 14, 15, 16], [11, 15, 13, 18, 20], [11, 12, 16, 13, 14], [0, 1, 13, 15, 12], [3, 4, 21, 19, 18, 13], [8, 22, 20, 14, 13, 17, 19], [6, 7, 8, 18, 17, 21], [10, 11, 14, 18, 22], [4, 5, 6, 19, 17], [8, 9, 10, 20, 18]]
theorem checkedRing5636_6475 : ReverseStar.ringCheck adjRow5636 orders5636_6475 = true := by decide +kernel
noncomputable def orders5639_6476 : Rules.Star.Rows := [[2, 3, 18, 17, 16, 15, 14, 19], [9, 20, 19, 13, 15], [8, 9, 14, 13, 16], [7, 8, 15, 13, 17], [5, 6, 7, 16, 13, 18], [3, 4, 5, 17, 13], [1, 2, 13, 14, 20, 22, 21], [9, 10, 11, 22, 19, 14], [0, 1, 19, 22, 12], [11, 12, 21, 19, 20]]
theorem checkedRing5639_6476 : ReverseStar.ringCheck adjRow5639 orders5639_6476 = true := by decide +kernel
noncomputable def orders5641_6477 : Rules.Star.Rows := [[3, 4, 19, 18, 17, 16, 15, 14], [1, 2, 3, 13, 15], [1, 14, 13, 16, 20], [9, 10, 22, 20, 15, 13, 17], [8, 9, 16, 13, 18], [7, 8, 17, 13, 19, 21], [4, 5, 21, 18, 13], [0, 1, 15, 16, 22, 12], [5, 6, 7, 18, 19], [10, 11, 12, 20, 16]]
theorem checkedRing5641_6477 : ReverseStar.ringCheck adjRow5641 orders5641_6477 = true := by decide +kernel
noncomputable def orders5642_6478 : Rules.Star.Rows := [[8, 9, 19, 18, 17, 16, 15, 14], [6, 7, 8, 13, 15], [5, 6, 14, 13, 16], [4, 5, 15, 13, 17], [2, 3, 4, 16, 13, 18], [2, 17, 13, 19, 20], [9, 10, 22, 21, 20, 18, 13], [1, 2, 18, 19, 21], [0, 1, 20, 19, 22, 12], [10, 11, 12, 21, 19]]
theorem checkedRing5642_6478 : ReverseStar.ringCheck adjRow5642 orders5642_6478 = true := by decide +kernel
noncomputable def orders5643_6479 : Rules.Star.Rows := [[7, 8, 19, 18, 17, 16, 15, 14], [5, 6, 7, 13, 15], [4, 5, 14, 13, 16], [2, 3, 4, 15, 13, 17], [1, 2, 16, 13, 18], [1, 17, 13, 19, 20, 22, 21], [8, 9, 20, 18, 13], [9, 10, 11, 22, 18, 19], [0, 1, 18, 22, 12], [11, 12, 21, 18, 20]]
theorem checkedRing5643_6479 : ReverseStar.ringCheck adjRow5643 orders5643_6479 = true := by decide +kernel
noncomputable def orders5644_6480 : Rules.Star.Rows := [[2, 3, 15, 14, 19, 18, 17, 16], [5, 6, 19, 13, 15], [3, 4, 5, 14, 13], [1, 2, 13, 17, 20], [10, 22, 20, 16, 13, 18], [10, 17, 13, 19, 21], [6, 7, 8, 21, 18, 13, 14], [0, 1, 16, 17, 22, 12], [8, 9, 10, 18, 19], [10, 11, 12, 20, 17]]
theorem checkedRing5644_6480 : ReverseStar.ringCheck adjRow5644 orders5644_6480 = true := by decide +kernel
noncomputable def orders5645_6481 : Rules.Star.Rows := [[4, 5, 17, 18, 19, 14, 15, 16], [1, 15, 13, 19, 21], [1, 2, 16, 13, 14], [2, 3, 4, 13, 15], [5, 6, 7, 20, 18, 13], [9, 19, 13, 17, 20], [9, 10, 22, 21, 14, 13, 18], [7, 8, 9, 18, 17], [0, 1, 14, 19, 22, 12], [10, 11, 12, 21, 19]]
theorem checkedRing5645_6481 : ReverseStar.ringCheck adjRow5645 orders5645_6481 = true := by decide +kernel
noncomputable def orders5646_6482 : Rules.Star.Rows := [[6, 7, 15, 14, 19, 18, 17, 16], [10, 19, 13, 15, 20], [7, 8, 20, 14, 13], [4, 5, 6, 13, 17], [3, 4, 16, 13, 18], [1, 2, 3, 17, 13, 19, 21], [10, 22, 21, 18, 13, 14], [8, 9, 10, 14, 15], [0, 1, 18, 19, 22, 12], [10, 11, 12, 21, 19]]
theorem checkedRing5646_6482 : ReverseStar.ringCheck adjRow5646 orders5646_6482 = true := by decide +kernel
noncomputable def orders5647_6483 : Rules.Star.Rows := [[0, 1, 2, 19, 17, 14, 15], [9, 16, 15, 13, 17, 18, 20, 21], [0, 13, 14, 16, 11, 12], [9, 10, 11, 15, 14], [4, 18, 14, 13, 19], [4, 5, 20, 14, 17], [2, 3, 4, 17, 13], [5, 6, 22, 21, 14, 18], [8, 9, 14, 20, 22], [6, 7, 8, 21, 20]]
theorem checkedRing5647_6483 : ReverseStar.ringCheck adjRow5647 orders5647_6483 = true := by decide +kernel
noncomputable def orders5648_6484 : Rules.Star.Rows := [[3, 4, 5, 16, 17, 18, 14, 15], [1, 15, 13, 18, 20], [1, 2, 3, 13, 14], [5, 6, 7, 17, 13], [7, 21, 19, 18, 13, 16], [10, 22, 20, 14, 13, 17, 19], [9, 10, 18, 17, 21], [0, 1, 14, 18, 22, 12], [7, 8, 9, 19, 17], [10, 11, 12, 20, 18]]
theorem checkedRing5648_6484 : ReverseStar.ringCheck adjRow5648 orders5648_6484 = true := by decide +kernel
noncomputable def orders5649_6485 : Rules.Star.Rows := [[9, 10, 21, 22, 20, 15, 14], [8, 9, 13, 15, 16, 17, 18, 19], [1, 2, 16, 14, 13, 20], [2, 3, 17, 14, 15], [3, 4, 18, 14, 16], [4, 5, 6, 19, 14, 17], [6, 7, 8, 14, 18], [0, 1, 15, 13, 22], [10, 11, 12, 22, 13], [0, 20, 13, 21, 12]]
theorem checkedRing5649_6485 : ReverseStar.ringCheck adjRow5649 orders5649_6485 = true := by decide +kernel
noncomputable def orders5651_6486 : Rules.Star.Rows := [[8, 9, 18, 19, 14, 15, 16, 17], [1, 2, 15, 13, 19], [2, 3, 16, 13, 14], [3, 4, 20, 17, 13, 15], [8, 13, 16, 20, 21], [9, 10, 22, 19, 13], [0, 1, 14, 13, 18, 22, 12], [4, 5, 6, 21, 17, 16], [6, 7, 8, 17, 20], [10, 11, 12, 19, 18]]
theorem checkedRing5651_6486 : ReverseStar.ringCheck adjRow5651 orders5651_6486 = true := by decide +kernel
noncomputable def orders5652_6487 : Rules.Star.Rows := [[5, 6, 7, 15, 14, 16, 17, 18], [10, 21, 20, 16, 13, 15, 19], [7, 8, 19, 14, 13], [0, 22, 17, 13, 14, 20], [2, 3, 18, 13, 16, 22], [3, 4, 5, 13, 17], [8, 9, 10, 14, 15], [0, 16, 14, 21, 12], [10, 11, 12, 20, 14], [0, 1, 2, 17, 16]]
theorem checkedRing5652_6487 : ReverseStar.ringCheck adjRow5652 orders5652_6487 = true := by decide +kernel
noncomputable def orders5653_6488 : Rules.Star.Rows := [[4, 5, 6, 17, 14, 15, 19, 16], [9, 10, 21, 15, 13, 17, 18], [0, 19, 13, 14, 21, 22], [2, 3, 4, 13, 19, 20], [6, 7, 18, 14, 13], [7, 8, 9, 14, 17], [0, 20, 16, 13, 15], [0, 1, 2, 16, 19], [10, 11, 22, 15, 14], [0, 15, 21, 11, 12]]
theorem checkedRing5653_6488 : ReverseStar.ringCheck adjRow5653 orders5653_6488 = true := by decide +kernel
noncomputable def orders5656_6489 : Rules.Star.Rows := [[2, 18, 17, 16, 15, 11, 20, 19], [9, 10, 11, 14, 16], [8, 9, 15, 14, 17], [7, 8, 16, 14, 18, 21], [2, 3, 4, 23, 21, 17, 14], [1, 2, 14, 20, 22], [11, 12, 13, 22, 19, 14], [6, 7, 17, 18, 23], [0, 1, 19, 20, 13], [4, 5, 6, 21, 18]]
theorem checkedRing5656_6489 : ReverseStar.ringCheck adjRow5656 orders5656_6489 = true := by decide +kernel
noncomputable def orders5657_6490 : Rules.Star.Rows := [[6, 16, 15, 11, 21, 20, 18, 19], [9, 10, 11, 14, 16, 17], [6, 7, 17, 15, 14], [7, 8, 9, 15, 16], [3, 4, 19, 14, 20], [4, 5, 6, 14, 18], [2, 3, 18, 14, 21, 22, 23], [11, 12, 13, 22, 20, 14], [0, 23, 20, 21, 13], [0, 1, 2, 20, 22]]
theorem checkedRing5657_6490 : ReverseStar.ringCheck adjRow5657 orders5657_6490 = true := by decide +kernel
noncomputable def orders5658_6491 : Rules.Star.Rows := [[2, 15, 16, 17, 18, 10, 19, 20], [2, 3, 4, 16, 14], [4, 5, 17, 14, 15], [5, 6, 7, 21, 18, 14, 16], [9, 10, 14, 17, 21], [10, 11, 23, 22, 20, 14], [1, 2, 14, 19, 22], [7, 8, 9, 18, 17], [0, 1, 20, 19, 23, 13], [11, 12, 13, 22, 19]]
theorem checkedRing5658_6491 : ReverseStar.ringCheck adjRow5658 orders5658_6491 = true := by decide +kernel
noncomputable def orders5659_6492 : Rules.Star.Rows := [[2, 18, 17, 16, 15, 10, 20, 19], [8, 9, 10, 14, 16], [7, 8, 15, 14, 17], [5, 6, 7, 16, 14, 18, 21], [2, 3, 21, 17, 14], [1, 2, 14, 20, 22], [10, 11, 23, 22, 19, 14], [3, 4, 5, 17, 18], [0, 1, 19, 20, 23, 13], [11, 12, 13, 22, 20]]
theorem checkedRing5659_6492 : ReverseStar.ringCheck adjRow5659 orders5659_6492 = true := by decide +kernel
noncomputable def orders5660_6493 : Rules.Star.Rows := [[0, 18, 15, 16, 7, 23, 22, 20], [10, 17, 16, 14, 18, 19, 11], [7, 14, 15, 17, 8], [8, 16, 15, 10, 9], [0, 13, 19, 15, 14], [11, 15, 18, 13, 12], [0, 14, 22, 2, 1], [3, 22, 23, 5, 4], [2, 20, 14, 23, 21, 3], [5, 21, 22, 14, 7, 6]]
theorem checkedRing5660_6493 : ReverseStar.ringCheck adjRow5660 orders5660_6493 = true := by decide +kernel
noncomputable def orders5661_6494 : Rules.Star.Rows := [[2, 15, 16, 11, 23, 22, 21], [2, 3, 4, 20, 18, 17, 16, 14], [10, 11, 14, 15, 17, 19], [7, 8, 19, 16, 15, 18], [6, 7, 17, 15, 20], [8, 9, 10, 16, 17], [4, 5, 6, 18, 15], [0, 1, 2, 14, 22], [0, 21, 14, 23, 13], [11, 12, 13, 22, 14]]
theorem checkedRing5661_6494 : ReverseStar.ringCheck adjRow5661 orders5661_6494 = true := by decide +kernel
noncomputable def orders5662_6495 : Rules.Star.Rows := [[3, 19, 18, 17, 10, 16, 15, 20], [8, 22, 20, 14, 16], [8, 15, 14, 10, 9], [10, 14, 18, 12, 11], [12, 17, 14, 19, 21, 13], [1, 21, 18, 14, 3, 2], [3, 14, 15, 22, 23, 5, 4], [0, 13, 18, 19, 1], [7, 23, 20, 15, 8], [5, 20, 22, 7, 6]]
theorem checkedRing5662_6495 : ReverseStar.ringCheck adjRow5662 orders5662_6495 = true := by decide +kernel
noncomputable def orders5663_6496 : Rules.Star.Rows := [[6, 15, 16, 11, 21, 20, 18, 19], [6, 7, 8, 17, 16, 14], [10, 11, 14, 15, 17], [8, 9, 10, 16, 15], [3, 4, 19, 14, 20], [4, 5, 6, 14, 18], [2, 3, 18, 14, 21, 22, 23], [11, 12, 13, 22, 20, 14], [0, 23, 20, 21, 13], [0, 1, 2, 20, 22]]
theorem checkedRing5663_6496 : ReverseStar.ringCheck adjRow5663 orders5663_6496 = true := by decide +kernel
noncomputable def orders5664_6497 : Rules.Star.Rows := [[2, 17, 18, 22, 10, 16, 19, 20], [4, 20, 19, 6, 5], [9, 21, 19, 14, 10], [0, 18, 14, 2, 1], [0, 23, 22, 14, 17], [6, 15, 20, 14, 16, 21, 7], [2, 14, 19, 15, 4, 3], [7, 19, 16, 9, 8], [10, 14, 18, 23, 12, 11], [0, 13, 12, 22, 18]]
theorem checkedRing5664_6497 : ReverseStar.ringCheck adjRow5664 orders5664_6497 = true := by decide +kernel
noncomputable def orders5665_6498 : Rules.Star.Rows := [[3, 15, 16, 17, 8, 18, 19, 20], [3, 4, 5, 16, 14], [5, 6, 17, 14, 15], [6, 7, 8, 14, 16], [8, 9, 10, 23, 21, 19, 14], [13, 22, 20, 14, 18, 21], [1, 2, 3, 14, 19, 22], [12, 13, 19, 18, 23], [0, 1, 20, 19, 13], [10, 11, 12, 21, 18]]
theorem checkedRing5665_6498 : ReverseStar.ringCheck adjRow5665 orders5665_6498 = true := by decide +kernel
noncomputable def orders5666_6499 : Rules.Star.Rows := [[2, 18, 17, 16, 15, 8, 20, 19], [6, 7, 8, 14, 16], [5, 6, 15, 14, 17], [4, 5, 16, 14, 18], [2, 3, 4, 17, 14], [1, 2, 14, 20, 21, 23, 22], [8, 9, 21, 19, 14], [9, 10, 11, 23, 19, 20], [0, 1, 19, 23, 13], [11, 12, 13, 22, 19, 21]]
theorem checkedRing5666_6499 : ReverseStar.ringCheck adjRow5666 orders5666_6499 = true := by decide +kernel
noncomputable def orders5667_6500 : Rules.Star.Rows := [[3, 17, 16, 15, 8, 20, 19, 18], [6, 7, 8, 14, 16], [5, 6, 15, 14, 17], [3, 4, 5, 16, 14], [1, 2, 3, 14, 19, 21], [10, 23, 22, 21, 18, 14, 20], [8, 9, 10, 19, 14], [0, 1, 18, 19, 22, 13], [12, 13, 21, 19, 23], [10, 11, 12, 22, 19]]
theorem checkedRing5667_6500 : ReverseStar.ringCheck adjRow5667 orders5667_6500 = true := by decide +kernel
noncomputable def orders5668_6501 : Rules.Star.Rows := [[6, 16, 15, 20, 19, 12, 18, 17], [3, 20, 14, 16, 4], [4, 15, 14, 6, 5], [6, 14, 18, 21, 23, 7], [10, 21, 17, 14, 12, 11], [12, 14, 20, 22, 13], [1, 22, 19, 14, 15, 3, 2], [9, 23, 17, 18, 10], [0, 13, 19, 20, 1], [7, 17, 21, 9, 8]]
theorem checkedRing5668_6501 : ReverseStar.ringCheck adjRow5668 orders5668_6501 = true := by decide +kernel
noncomputable def orders5669_6502 : Rules.Star.Rows := [[4, 19, 18, 17, 11, 16, 15, 20], [9, 22, 20, 14, 16], [9, 15, 14, 11, 10], [11, 14, 18, 21, 13, 12], [1, 21, 17, 14, 19, 2], [2, 18, 14, 4, 3], [4, 14, 15, 22, 23, 6, 5], [0, 13, 17, 18, 1], [8, 23, 20, 15, 9], [6, 20, 22, 8, 7]]
theorem checkedRing5669_6502 : ReverseStar.ringCheck adjRow5669 orders5669_6502 = true := by decide +kernel
noncomputable def orders5670_6503 : Rules.Star.Rows := [[5, 18, 17, 16, 15, 10, 20, 19], [10, 14, 16, 12, 11], [12, 15, 14, 17, 21, 13], [1, 21, 16, 14, 18, 22, 2], [4, 22, 17, 14, 5], [5, 14, 20, 23, 7, 6], [9, 23, 19, 14, 10], [0, 13, 16, 17, 1], [2, 17, 18, 4, 3], [7, 19, 20, 9, 8]]
theorem checkedRing5670_6503 : ReverseStar.ringCheck adjRow5670 orders5670_6503 = true := by decide +kernel
noncomputable def orders5671_6504 : Rules.Star.Rows := [[3, 4, 5, 16, 15, 14, 13], [2, 3, 12, 14, 18, 19, 21, 22], [12, 15, 17, 18, 13], [7, 17, 14, 12, 16], [5, 6, 7, 15, 12], [7, 8, 18, 14, 15], [8, 20, 19, 13, 14, 17], [10, 21, 13, 18, 20], [8, 9, 10, 19, 18], [0, 22, 13, 19, 10, 11], [0, 1, 2, 13, 21]]
theorem checkedRing5671_6504 : ReverseStar.ringCheck adjRow5671 orders5671_6504 = true := by decide +kernel
noncomputable def orders5672_6505 : Rules.Star.Rows := [[1, 2, 17, 18, 13, 14, 15, 16], [12, 18, 22, 19, 14], [9, 15, 12, 13, 19], [9, 10, 20, 16, 12, 14], [1, 12, 15, 20, 21], [2, 3, 4, 18, 12], [4, 5, 6, 22, 13, 12, 17], [8, 9, 14, 13, 22], [10, 11, 21, 16, 15], [0, 1, 16, 20, 11], [6, 7, 8, 19, 13, 18]]
theorem checkedRing5672_6505 : ReverseStar.ringCheck adjRow5672 orders5672_6505 = true := by decide +kernel
noncomputable def orders5673_6506 : Rules.Star.Rows := [[7, 8, 19, 18, 17, 16, 15, 14], [6, 7, 13, 15, 20], [4, 20, 14, 13, 16], [3, 4, 15, 13, 17, 21], [0, 1, 21, 16, 13, 18, 12], [11, 12, 17, 13, 19, 22], [8, 23, 22, 18, 13], [4, 5, 6, 14, 15], [1, 2, 3, 16, 17], [10, 11, 18, 19, 23], [8, 9, 10, 22, 19]]
theorem checkedRing5673_6506 : ReverseStar.ringCheck adjRow5673 orders5673_6506 = true := by decide +kernel
noncomputable def orders5674_6507 : Rules.Star.Rows := [[3, 16, 15, 14, 10, 19, 18, 17], [10, 13, 15, 20, 11], [13, 16, 21, 20, 14], [1, 21, 15, 13, 3, 2], [3, 13, 18, 5, 4], [5, 17, 13, 19, 22, 23, 6], [9, 22, 18, 13, 10], [11, 14, 15, 21, 12], [0, 12, 20, 15, 16, 1], [8, 23, 18, 19, 9], [6, 18, 22, 8, 7]]
theorem checkedRing5674_6507 : ReverseStar.ringCheck adjRow5674 orders5674_6507 = true := by decide +kernel
noncomputable def orders5675_6508 : Rules.Star.Rows := [[3, 16, 15, 14, 10, 19, 18, 17], [10, 13, 15, 20, 11], [13, 16, 21, 20, 14], [1, 21, 15, 13, 3, 2], [3, 13, 18, 22, 23, 5, 4], [8, 22, 17, 13, 19], [8, 18, 13, 10, 9], [11, 14, 15, 21, 12], [0, 12, 20, 15, 16, 1], [7, 23, 17, 18, 8], [5, 17, 22, 7, 6]]
theorem checkedRing5675_6508 : ReverseStar.ringCheck adjRow5675 orders5675_6508 = true := by decide +kernel
noncomputable def orders5676_6509 : Rules.Star.Rows := [[2, 14, 15, 10, 16, 17, 18, 19], [1, 20, 15, 13, 2], [10, 13, 14, 20, 12, 11], [8, 21, 17, 13, 10, 9], [13, 16, 21, 22, 18], [4, 19, 13, 17, 22, 23, 5], [2, 13, 18, 4, 3], [0, 12, 15, 14, 1], [7, 22, 17, 16, 8], [7, 23, 18, 17, 21], [5, 18, 22, 7, 6]]
theorem checkedRing5676_6509 : ReverseStar.ringCheck adjRow5676 orders5676_6509 = true := by decide +kernel
noncomputable def orders5677_6510 : Rules.Star.Rows := [[5, 6, 17, 18, 19, 14, 15, 16], [1, 15, 13, 19, 22], [1, 20, 16, 13, 14], [3, 4, 5, 13, 15, 20], [6, 7, 21, 18, 13], [9, 19, 13, 17, 21], [9, 10, 23, 22, 14, 13, 18], [1, 2, 3, 16, 15], [7, 8, 9, 18, 17], [0, 1, 14, 19, 23, 12], [10, 11, 12, 22, 19]]
theorem checkedRing5677_6510 : ReverseStar.ringCheck adjRow5677 orders5677_6510 = true := by decide +kernel
noncomputable def orders5678_6511 : Rules.Star.Rows := [[1, 2, 3, 18, 17, 16, 15, 14], [1, 13, 15, 19, 22], [11, 19, 14, 13, 16, 20], [7, 8, 23, 20, 15, 13, 17], [6, 7, 16, 13, 18, 21], [3, 4, 21, 17, 13], [11, 12, 22, 14, 15], [10, 11, 15, 16, 23], [4, 5, 6, 17, 18], [0, 1, 14, 19, 12], [8, 9, 10, 20, 16]]
theorem checkedRing5678_6511 : ReverseStar.ringCheck adjRow5678 orders5678_6511 = true := by decide +kernel
noncomputable def orders5679_6512 : Rules.Star.Rows := [[3, 14, 15, 16, 10, 17, 18, 19], [2, 20, 15, 13, 3], [13, 14, 20, 21, 16], [10, 13, 15, 21, 12, 11], [9, 22, 18, 13, 10], [5, 19, 13, 17, 22, 23, 6], [3, 13, 18, 5, 4], [1, 21, 15, 14, 2], [0, 12, 16, 15, 20, 1], [8, 23, 18, 17, 9], [6, 18, 22, 8, 7]]
theorem checkedRing5679_6512 : ReverseStar.ringCheck adjRow5679 orders5679_6512 = true := by decide +kernel
noncomputable def orders5680_6513 : Rules.Star.Rows := [[1, 14, 15, 10, 20, 19, 21, 17], [0, 16, 15, 13, 1], [10, 13, 14, 16, 11], [0, 12, 11, 15, 14], [1, 13, 21, 18, 3, 2], [3, 17, 21, 5, 4], [13, 20, 23, 22, 21], [9, 23, 19, 13, 10], [5, 18, 17, 13, 19, 22, 6], [6, 21, 19, 23, 8, 7], [8, 22, 19, 20, 9]]
theorem checkedRing5680_6513 : ReverseStar.ringCheck adjRow5680 orders5680_6513 = true := by decide +kernel
noncomputable def orders5681_6514 : Rules.Star.Rows := [[3, 16, 14, 15, 10, 22, 18, 19], [0, 17, 15, 13, 16, 1], [10, 13, 14, 17, 11], [1, 14, 13, 3, 2], [0, 12, 11, 15, 14], [13, 22, 23, 20, 19], [3, 13, 18, 20, 4], [4, 19, 18, 23, 5], [6, 23, 22, 8, 7], [8, 21, 23, 18, 13, 10, 9], [5, 20, 18, 22, 21, 6]]
theorem checkedRing5681_6514 : ReverseStar.ringCheck adjRow5681 orders5681_6514 = true := by decide +kernel
noncomputable def orders5682_6515 : Rules.Star.Rows := [[7, 8, 22, 21, 20, 17, 14, 15], [4, 16, 15, 13, 17, 18, 19], [6, 7, 13, 14, 16], [4, 5, 6, 15, 14], [0, 1, 18, 14, 13, 20], [1, 2, 19, 14, 17], [2, 3, 4, 14, 18], [0, 17, 13, 21, 12], [11, 12, 20, 13, 22, 23], [8, 9, 23, 21, 13], [9, 10, 11, 21, 22]]
theorem checkedRing5682_6515 : ReverseStar.ringCheck adjRow5682 orders5682_6515 = true := by decide +kernel
noncomputable def orders5683_6516 : Rules.Star.Rows := [[2, 14, 15, 11, 16, 17, 18, 19], [1, 20, 15, 13, 2], [11, 13, 14, 20, 12], [9, 17, 13, 11, 10], [8, 21, 18, 13, 16, 9], [13, 17, 21, 22, 19], [2, 13, 18, 22, 23, 4, 3], [0, 12, 15, 14, 1], [7, 22, 18, 17, 8], [6, 23, 19, 18, 21, 7], [4, 19, 22, 6, 5]]
theorem checkedRing5683_6516 : ReverseStar.ringCheck adjRow5683 orders5683_6516 = true := by decide +kernel
noncomputable def orders5684_6517 : Rules.Star.Rows := [[3, 18, 14, 15, 20, 21, 23], [11, 17, 16, 15, 13, 18, 19, 12], [7, 20, 13, 14, 16, 8], [8, 15, 14, 17, 9], [9, 16, 14, 11, 10], [2, 22, 19, 14, 13, 3], [0, 12, 14, 18, 22], [6, 21, 13, 15, 7], [5, 23, 13, 20, 6], [0, 19, 18, 2, 1], [3, 13, 21, 5, 4]]
theorem checkedRing5684_6517 : ReverseStar.ringCheck adjRow5684 orders5684_6517 = true := by decide +kernel
noncomputable def orders5687_6518 : Rules.Star.Rows := [[10, 16, 15, 14, 18, 19, 20], [1, 18, 13, 15, 17, 21, 3, 2], [8, 17, 14, 13, 16], [8, 15, 13, 10, 9], [8, 22, 21, 14, 15], [0, 19, 13, 14, 1], [0, 12, 20, 13, 18], [10, 13, 19, 12, 11], [3, 14, 17, 22, 23, 4], [6, 23, 21, 17, 8, 7], [4, 21, 22, 6, 5]]
theorem checkedRing5687_6518 : ReverseStar.ringCheck adjRow5687 orders5687_6518 = true := by decide +kernel
noncomputable def orders5688_6519 : Rules.Star.Rows := [[4, 14, 15, 16, 17, 10, 18, 19], [2, 15, 13, 4, 3], [2, 20, 16, 13, 14], [13, 15, 20, 21, 17], [10, 13, 16, 21, 12, 11], [9, 22, 19, 13, 10], [4, 13, 18, 22, 23, 6, 5], [1, 21, 16, 15, 2], [0, 12, 17, 16, 20, 1], [8, 23, 19, 18, 9], [6, 19, 22, 8, 7]]
theorem checkedRing5688_6519 : ReverseStar.ringCheck adjRow5688 orders5688_6519 = true := by decide +kernel
noncomputable def orders5689_6520 : Rules.Star.Rows := [[3, 16, 15, 14, 10, 19, 18, 17], [10, 13, 15, 12, 11], [12, 14, 13, 16, 20], [1, 20, 15, 13, 3, 2], [3, 13, 18, 21, 23, 5, 4], [13, 19, 22, 21, 17], [9, 22, 18, 13, 10], [0, 12, 15, 16, 1], [7, 23, 17, 18, 22, 8], [8, 21, 18, 19, 9], [5, 17, 21, 7, 6]]
theorem checkedRing5689_6520 : ReverseStar.ringCheck adjRow5689 orders5689_6520 = true := by decide +kernel
noncomputable def orders5690_6521 : Rules.Star.Rows := [[3, 4, 17, 18, 19, 14, 15, 16], [12, 15, 13, 19, 22], [0, 1, 16, 13, 14, 12], [1, 2, 3, 13, 15], [4, 20, 21, 18, 13], [7, 8, 19, 13, 17, 21], [8, 9, 23, 22, 14, 13, 18], [4, 5, 6, 21, 17], [6, 7, 18, 17, 20], [11, 12, 14, 19, 23], [9, 10, 11, 22, 19]]
theorem checkedRing5690_6521 : ReverseStar.ringCheck adjRow5690 orders5690_6521 = true := by decide +kernel
noncomputable def orders5691_6522 : Rules.Star.Rows := [[6, 14, 15, 16, 17, 18, 19, 20], [4, 15, 13, 6, 5], [3, 16, 13, 14, 4], [1, 17, 13, 15, 3, 2], [1, 21, 18, 13, 16], [9, 19, 13, 17, 21, 23, 10], [9, 22, 20, 13, 18], [6, 13, 19, 22, 7], [0, 12, 23, 18, 17, 1], [7, 20, 19, 9, 8], [10, 18, 21, 12, 11]]
theorem checkedRing5691_6522 : ReverseStar.ringCheck adjRow5691 orders5691_6522 = true := by decide +kernel
noncomputable def orders5692_6523 : Rules.Star.Rows := [[2, 17, 16, 15, 14, 10, 19, 18], [8, 9, 10, 13, 15], [8, 14, 13, 16, 20], [13, 17, 21, 20, 15], [2, 3, 4, 23, 21, 16, 13], [1, 2, 13, 19, 22], [10, 11, 12, 22, 18, 13], [7, 8, 15, 16, 21], [6, 7, 20, 16, 17, 23], [0, 1, 18, 19, 12], [4, 5, 6, 21, 17]]
theorem checkedRing5692_6523 : ReverseStar.ringCheck adjRow5692 orders5692_6523 = true := by decide +kernel
noncomputable def orders5693_6524 : Rules.Star.Rows := [[3, 14, 15, 16, 10, 17, 18, 19], [1, 15, 13, 3, 2], [1, 20, 16, 13, 14], [10, 13, 15, 20, 12, 11], [9, 21, 18, 13, 10], [13, 17, 21, 22, 19], [3, 13, 18, 22, 23, 5, 4], [0, 12, 16, 15, 1], [8, 22, 18, 17, 9], [7, 23, 19, 18, 21, 8], [5, 19, 22, 7, 6]]
theorem checkedRing5693_6524 : ReverseStar.ringCheck adjRow5693 orders5693_6524 = true := by decide +kernel
noncomputable def orders5694_6525 : Rules.Star.Rows := [[2, 16, 15, 6, 20, 19, 18, 17], [5, 6, 14, 16, 21], [2, 3, 21, 15, 14], [1, 2, 14, 18, 22, 23], [9, 10, 24, 22, 17, 14, 19], [8, 9, 18, 14, 20], [6, 7, 8, 19, 14], [3, 4, 5, 15, 16], [12, 13, 23, 17, 18, 24], [0, 1, 17, 22, 13], [10, 11, 12, 22, 18]]
theorem checkedRing5694_6525 : ReverseStar.ringCheck adjRow5694 orders5694_6525 = true := by decide +kernel
noncomputable def orders5695_6526 : Rules.Star.Rows := [[4, 18, 17, 16, 15, 10, 20, 19], [10, 14, 16, 12, 11], [12, 15, 14, 17, 13], [13, 16, 14, 18, 21], [3, 23, 21, 17, 14, 4], [4, 14, 20, 22, 24, 6, 5], [9, 22, 19, 14, 10], [0, 13, 17, 18, 23, 1], [8, 24, 19, 20, 9], [1, 21, 18, 3, 2], [6, 19, 22, 8, 7]]
theorem checkedRing5695_6526 : ReverseStar.ringCheck adjRow5695 orders5695_6526 = true := by decide +kernel
end DFlat.Cartwheel.Cover
