import ReverseStar
import AdjProbeRows55
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders3520_4555 : Rules.Star.Rows := [[5, 19, 18, 17, 16, 15, 20], [9, 22, 20, 14, 16], [9, 15, 14, 17, 11, 10], [11, 16, 14, 18, 21, 23], [1, 21, 17, 14, 19, 3, 2], [3, 18, 14, 5, 4], [5, 14, 15, 22, 7, 6], [0, 13, 23, 17, 18, 1], [7, 20, 15, 9, 8], [11, 17, 21, 13, 12]]
theorem checkedRing3520_4555 : ReverseStar.ringCheck adjRow3520 orders3520_4555 = true := by decide +kernel
noncomputable def orders3522_4556 : Rules.Star.Rows := [[10, 18, 17, 15, 16, 21, 22], [2, 16, 14, 17, 20, 23, 19], [0, 21, 14, 15, 2, 1], [7, 20, 15, 14, 18, 8], [8, 17, 14, 10, 9], [2, 15, 23, 4, 3], [6, 23, 15, 17, 7], [0, 13, 12, 22, 14, 16], [10, 14, 21, 12, 11], [4, 19, 15, 20, 6, 5]]
theorem checkedRing3522_4556 : ReverseStar.ringCheck adjRow3522 orders3522_4556 = true := by decide +kernel
noncomputable def orders3523_4557 : Rules.Star.Rows := [[7, 8, 19, 18, 17, 16, 15], [6, 7, 14, 16, 20, 22], [2, 3, 20, 15, 14, 17], [1, 2, 16, 14, 18, 21], [10, 11, 23, 21, 17, 14, 19], [8, 9, 10, 18, 14], [3, 4, 22, 15, 16], [0, 1, 17, 18, 23, 13], [4, 5, 6, 15, 20], [11, 12, 13, 21, 18]]
theorem checkedRing3523_4557 : ReverseStar.ringCheck adjRow3523 orders3523_4557 = true := by decide +kernel
noncomputable def orders3524_4558 : Rules.Star.Rows := [[1, 2, 16, 22, 23, 17, 15], [0, 1, 14, 17, 18, 19, 20], [2, 3, 4, 22, 14], [7, 8, 18, 15, 14, 23], [8, 9, 19, 15, 17], [9, 10, 21, 20, 15, 18], [0, 15, 19, 21, 12, 13], [10, 11, 12, 20, 19], [4, 5, 23, 14, 16], [5, 6, 7, 17, 14, 22]]
theorem checkedRing3524_4558 : ReverseStar.ringCheck adjRow3524 orders3524_4558 = true := by decide +kernel
noncomputable def orders3525_4559 : Rules.Star.Rows := [[2, 3, 15, 16, 17, 18, 19], [3, 4, 5, 16, 14], [5, 6, 7, 17, 14, 15], [7, 22, 20, 18, 14, 16], [11, 23, 21, 19, 14, 17, 20], [1, 2, 14, 18, 21], [9, 10, 11, 18, 17, 22], [0, 1, 19, 18, 23, 13], [7, 8, 9, 20, 17], [11, 12, 13, 21, 18]]
theorem checkedRing3525_4559 : ReverseStar.ringCheck adjRow3525 orders3525_4559 = true := by decide +kernel
noncomputable def orders3526_4560 : Rules.Star.Rows := [[9, 10, 17, 18, 19, 15, 16], [5, 20, 16, 14, 19], [7, 8, 9, 14, 15, 20], [10, 11, 23, 21, 18, 14], [1, 22, 19, 14, 17, 21], [3, 4, 5, 15, 14, 18, 22], [5, 6, 7, 16, 15], [0, 1, 18, 17, 23, 13], [1, 2, 3, 19, 18], [11, 12, 13, 21, 17]]
theorem checkedRing3526_4560 : ReverseStar.ringCheck adjRow3526 orders3526_4560 = true := by decide +kernel
noncomputable def orders3527_4561 : Rules.Star.Rows := [[2, 15, 20, 19, 18, 17, 16], [1, 22, 20, 14, 2], [2, 14, 17, 4, 3], [4, 16, 14, 18, 21, 5], [7, 21, 17, 14, 19, 8], [8, 18, 14, 20, 10, 9], [10, 19, 14, 15, 22, 23, 11], [5, 17, 18, 7, 6], [0, 13, 23, 20, 15, 1], [11, 20, 22, 13, 12]]
theorem checkedRing3527_4561 : ReverseStar.ringCheck adjRow3527 orders3527_4561 = true := by decide +kernel
noncomputable def orders3528_4562 : Rules.Star.Rows := [[3, 4, 17, 16, 15, 19, 18], [9, 21, 19, 14, 16], [8, 9, 15, 14, 17, 20], [4, 5, 6, 20, 16, 14], [1, 2, 3, 14, 19], [1, 18, 14, 15, 21, 23, 22], [6, 7, 8, 16, 17], [9, 10, 11, 23, 19, 15], [0, 1, 19, 23, 13], [11, 12, 13, 22, 19, 21]]
theorem checkedRing3528_4562 : ReverseStar.ringCheck adjRow3528 orders3528_4562 = true := by decide +kernel
noncomputable def orders3529_4563 : Rules.Star.Rows := [[3, 18, 15, 16, 23, 20, 19], [6, 7, 8, 16, 14, 18, 17], [8, 9, 23, 14, 15], [4, 5, 6, 15, 18], [3, 4, 17, 15, 14], [2, 3, 14, 20, 22, 21], [11, 12, 22, 19, 14, 23], [0, 1, 2, 19, 22], [0, 21, 19, 20, 12, 13], [9, 10, 11, 20, 14, 16]]
theorem checkedRing3529_4563 : ReverseStar.ringCheck adjRow3529 orders3529_4563 = true := by decide +kernel
noncomputable def orders3530_4564 : Rules.Star.Rows := [[2, 15, 16, 17, 18, 19, 20], [2, 3, 4, 16, 14], [4, 5, 6, 17, 14, 15], [6, 7, 21, 18, 14, 16], [9, 10, 19, 14, 17, 21], [10, 11, 23, 22, 20, 14, 18], [1, 2, 14, 19, 22], [7, 8, 9, 18, 17], [0, 1, 20, 19, 23, 13], [11, 12, 13, 22, 19]]
theorem checkedRing3530_4564 : ReverseStar.ringCheck adjRow3530 orders3530_4564 = true := by decide +kernel
noncomputable def orders3531_4565 : Rules.Star.Rows := [[9, 10, 19, 18, 17, 16, 15], [7, 8, 9, 14, 16], [6, 7, 15, 14, 17, 20], [1, 2, 22, 20, 16, 14, 18], [1, 17, 14, 19, 21], [10, 11, 23, 21, 18, 14], [4, 5, 6, 16, 17, 22], [0, 1, 18, 19, 23, 13], [2, 3, 4, 20, 17], [11, 12, 13, 21, 19]]
theorem checkedRing3531_4565 : ReverseStar.ringCheck adjRow3531 orders3531_4565 = true := by decide +kernel
noncomputable def orders3532_4566 : Rules.Star.Rows := [[2, 3, 4, 17, 16, 15, 18], [9, 20, 18, 14, 16], [9, 15, 14, 17, 19, 21], [4, 5, 19, 16, 14], [1, 2, 14, 15, 20, 23, 22], [5, 6, 7, 21, 16, 17], [9, 10, 11, 23, 18, 15], [7, 8, 9, 16, 19], [0, 1, 18, 23, 13], [11, 12, 13, 22, 18, 20]]
theorem checkedRing3532_4566 : ReverseStar.ringCheck adjRow3532 orders3532_4566 = true := by decide +kernel
noncomputable def orders3533_4567 : Rules.Star.Rows := [[10, 15, 16, 17, 18, 19, 20], [8, 16, 14, 10, 9], [6, 17, 14, 15, 8, 7], [5, 21, 18, 14, 16, 6], [1, 19, 14, 17, 21, 3, 2], [1, 22, 20, 14, 18], [10, 14, 19, 22, 23, 11], [3, 18, 17, 5, 4], [0, 13, 23, 20, 19, 1], [11, 20, 22, 13, 12]]
theorem checkedRing3533_4567 : ReverseStar.ringCheck adjRow3533 orders3533_4567 = true := by decide +kernel
noncomputable def orders3534_4568 : Rules.Star.Rows := [[8, 9, 10, 16, 15, 17, 18], [12, 22, 20, 19, 17, 14, 16], [10, 11, 12, 15, 14], [5, 6, 18, 14, 15, 19], [6, 7, 8, 14, 17], [4, 5, 17, 15, 20, 23], [0, 21, 23, 19, 15, 22], [0, 1, 2, 23, 20], [0, 20, 15, 12, 13], [2, 3, 4, 19, 20, 21]]
theorem checkedRing3534_4568 : ReverseStar.ringCheck adjRow3534 orders3534_4568 = true := by decide +kernel
noncomputable def orders3535_4569 : Rules.Star.Rows := [[8, 9, 22, 15, 23, 18, 19], [2, 23, 14, 22, 17, 20, 16], [0, 1, 2, 15, 20], [11, 21, 20, 15, 22], [4, 5, 6, 19, 14, 23], [6, 7, 8, 14, 18], [0, 16, 15, 17, 21, 13], [11, 12, 13, 20, 17], [9, 10, 11, 17, 15, 14], [2, 3, 4, 18, 14, 15]]
theorem checkedRing3535_4569 : ReverseStar.ringCheck adjRow3535 orders3535_4569 = true := by decide +kernel
noncomputable def orders3536_4570 : Rules.Star.Rows := [[8, 9, 10, 15, 16, 17, 18], [10, 19, 23, 20, 16, 14], [1, 21, 17, 14, 15, 20], [3, 4, 22, 18, 14, 16, 21], [6, 7, 8, 14, 17, 22], [10, 11, 12, 23, 15], [0, 1, 16, 15, 23, 13], [1, 2, 3, 17, 16], [4, 5, 6, 18, 17], [12, 13, 20, 15, 19]]
theorem checkedRing3536_4570 : ReverseStar.ringCheck adjRow3536 orders3536_4570 = true := by decide +kernel
noncomputable def orders3537_4571 : Rules.Star.Rows := [[2, 3, 15, 16, 17, 18, 19], [3, 4, 5, 16, 14], [5, 6, 20, 17, 14, 15], [10, 18, 14, 16, 20, 22], [10, 11, 23, 21, 19, 14, 17], [1, 2, 14, 18, 21], [6, 7, 8, 22, 17, 16], [0, 1, 19, 18, 23, 13], [8, 9, 10, 17, 20], [11, 12, 13, 21, 18]]
theorem checkedRing3537_4571 : ReverseStar.ringCheck adjRow3537 orders3537_4571 = true := by decide +kernel
noncomputable def orders3539_4572 : Rules.Star.Rows := [[8, 9, 15, 16, 17, 18, 19], [9, 10, 11, 16, 14], [11, 23, 20, 17, 14, 15], [1, 21, 18, 14, 16, 20], [3, 4, 22, 19, 14, 17, 21], [6, 7, 8, 14, 18, 22], [0, 1, 17, 16, 23, 13], [1, 2, 3, 18, 17], [4, 5, 6, 19, 18], [11, 12, 13, 20, 16]]
theorem checkedRing3539_4572 : ReverseStar.ringCheck adjRow3539 orders3539_4572 = true := by decide +kernel
noncomputable def orders3540_4573 : Rules.Star.Rows := [[5, 6, 19, 18, 17, 16, 15], [3, 4, 5, 14, 16, 20], [1, 20, 15, 14, 17, 21], [12, 13, 21, 16, 14, 18], [11, 12, 17, 14, 19, 22], [6, 7, 8, 23, 22, 18, 14], [1, 2, 3, 15, 16], [0, 1, 16, 17, 13], [10, 11, 18, 19, 23], [8, 9, 10, 22, 19]]
theorem checkedRing3540_4573 : ReverseStar.ringCheck adjRow3540 orders3540_4573 = true := by decide +kernel
noncomputable def orders3541_4574 : Rules.Star.Rows := [[0, 1, 21, 17, 18, 16, 15], [0, 14, 16, 19, 20, 22, 23], [6, 7, 19, 15, 14, 18], [3, 4, 18, 14, 21], [4, 5, 6, 16, 14, 17], [7, 8, 9, 20, 15, 16], [9, 10, 11, 22, 15, 19], [1, 2, 3, 17, 14], [11, 12, 23, 15, 20], [0, 15, 22, 12, 13]]
theorem checkedRing3541_4574 : ReverseStar.ringCheck adjRow3541 orders3541_4574 = true := by decide +kernel
noncomputable def orders3542_4575 : Rules.Star.Rows := [[8, 9, 18, 19, 15, 16, 17], [1, 2, 16, 14, 19], [2, 22, 20, 17, 14, 15], [6, 7, 8, 14, 16, 20], [9, 10, 23, 21, 19, 14], [0, 1, 15, 14, 18, 21, 13], [4, 5, 6, 17, 16, 22], [12, 13, 19, 18, 23], [2, 3, 4, 20, 16], [10, 11, 12, 21, 18]]
theorem checkedRing3542_4575 : ReverseStar.ringCheck adjRow3542 orders3542_4575 = true := by decide +kernel
noncomputable def orders3543_4576 : Rules.Star.Rows := [[0, 1, 21, 22, 23, 18, 15], [0, 14, 18, 17, 16, 12, 13], [11, 12, 15, 17, 19, 20], [7, 8, 19, 16, 15, 18], [6, 7, 17, 15, 14, 23], [8, 9, 20, 16, 17], [9, 10, 11, 16, 19], [1, 2, 3, 22, 14], [3, 4, 23, 14, 21], [4, 5, 6, 18, 14, 22]]
theorem checkedRing3543_4576 : ReverseStar.ringCheck adjRow3543 orders3543_4576 = true := by decide +kernel
noncomputable def orders3544_4577 : Rules.Star.Rows := [[3, 17, 16, 15, 20, 19, 18], [7, 22, 20, 14, 16], [5, 6, 7, 15, 14, 17], [3, 4, 5, 16, 14], [1, 2, 3, 14, 19, 21], [10, 11, 23, 21, 18, 14, 20], [9, 10, 19, 14, 15, 22], [0, 1, 18, 19, 23, 13], [7, 8, 9, 20, 15], [11, 12, 13, 21, 19]]
theorem checkedRing3544_4577 : ReverseStar.ringCheck adjRow3544 orders3544_4577 = true := by decide +kernel
noncomputable def orders3545_4578 : Rules.Star.Rows := [[3, 4, 15, 16, 17, 18, 19], [4, 5, 6, 16, 14], [6, 7, 22, 20, 17, 14, 15], [10, 11, 18, 14, 16, 20], [11, 23, 21, 19, 14, 17], [1, 2, 3, 14, 18, 21], [9, 10, 17, 16, 22], [0, 1, 19, 18, 23, 13], [7, 8, 9, 20, 16], [11, 12, 13, 21, 18]]
theorem checkedRing3545_4578 : ReverseStar.ringCheck adjRow3545 orders3545_4578 = true := by decide +kernel
noncomputable def orders3546_4579 : Rules.Star.Rows := [[2, 17, 15, 16, 19, 20, 21], [0, 13, 12, 18, 16, 14, 17], [9, 19, 14, 15, 18, 10], [0, 15, 14, 2, 1], [10, 16, 15, 12, 11], [8, 23, 20, 14, 16, 9], [6, 22, 21, 14, 19, 23], [2, 14, 20, 22, 4, 3], [4, 21, 20, 6, 5], [6, 20, 19, 8, 7]]
theorem checkedRing3546_4579 : ReverseStar.ringCheck adjRow3546 orders3546_4579 = true := by decide +kernel
noncomputable def orders3548_4580 : Rules.Star.Rows := [[7, 8, 15, 16, 17, 18, 19], [8, 9, 20, 16, 14], [11, 23, 21, 17, 14, 15, 20], [1, 2, 18, 14, 16, 21], [2, 3, 22, 19, 14, 17], [5, 6, 7, 14, 18, 22], [9, 10, 11, 16, 15], [0, 1, 17, 16, 23, 13], [3, 4, 5, 19, 18], [11, 12, 13, 21, 16]]
theorem checkedRing3548_4580 : ReverseStar.ringCheck adjRow3548 orders3548_4580 = true := by decide +kernel
noncomputable def orders3549_4581 : Rules.Star.Rows := [[6, 7, 15, 16, 17, 18, 19], [7, 8, 23, 20, 16, 14], [11, 12, 17, 14, 15, 20], [12, 13, 21, 18, 14, 16], [1, 2, 22, 19, 14, 17, 21], [4, 5, 6, 14, 18, 22], [10, 11, 16, 15, 23], [0, 1, 18, 17, 13], [2, 3, 4, 19, 18], [8, 9, 10, 20, 15]]
theorem checkedRing3549_4581 : ReverseStar.ringCheck adjRow3549 orders3549_4581 = true := by decide +kernel
noncomputable def orders3550_4582 : Rules.Star.Rows := [[7, 8, 19, 15, 16, 17, 18], [13, 16, 14, 19, 21], [0, 1, 17, 14, 15, 13], [1, 2, 20, 18, 14, 16], [6, 7, 14, 17, 20, 22], [8, 9, 10, 23, 21, 15, 14], [2, 3, 4, 22, 18, 17], [12, 13, 15, 19, 23], [4, 5, 6, 18, 20], [10, 11, 12, 21, 19]]
theorem checkedRing3550_4582 : ReverseStar.ringCheck adjRow3550 orders3550_4582 = true := by decide +kernel
noncomputable def orders3551_4583 : Rules.Star.Rows := [[4, 16, 20, 19, 12, 18, 17], [4, 5, 6, 20, 15], [3, 4, 15, 18, 21, 23], [12, 13, 14, 21, 17, 15], [10, 11, 12, 15, 20, 22], [6, 7, 24, 22, 19, 15, 16], [0, 1, 23, 17, 18, 14], [9, 10, 19, 20, 24], [1, 2, 3, 17, 21], [7, 8, 9, 22, 20]]
theorem checkedRing3551_4583 : ReverseStar.ringCheck adjRow3551 orders3551_4583 = true := by decide +kernel
noncomputable def orders3552_4584 : Rules.Star.Rows := [[3, 17, 16, 19, 10, 21, 22], [0, 14, 20, 19, 15, 17, 18], [2, 18, 16, 15, 3], [0, 16, 17, 2, 1], [10, 15, 16, 20, 12, 11], [12, 19, 16, 14, 13], [9, 24, 23, 22, 15, 10], [3, 15, 21, 23, 5, 4], [5, 22, 21, 24, 7, 6], [7, 23, 21, 9, 8]]
theorem checkedRing3552_4584 : ReverseStar.ringCheck adjRow3552 orders3552_4584 = true := by decide +kernel
noncomputable def orders3553_4585 : Rules.Star.Rows := [[3, 17, 16, 19, 10, 21, 22], [0, 14, 20, 19, 15, 17, 18], [2, 18, 16, 15, 3], [0, 16, 17, 2, 1], [10, 15, 16, 20, 12, 11], [12, 19, 16, 14, 13], [8, 23, 22, 15, 10, 9], [3, 15, 21, 23, 24, 4], [6, 24, 22, 21, 8, 7], [4, 22, 23, 6, 5]]
theorem checkedRing3553_4585 : ReverseStar.ringCheck adjRow3553 orders3553_4585 = true := by decide +kernel
noncomputable def orders3554_4586 : Rules.Star.Rows := [[3, 16, 17, 8, 18, 19, 20], [3, 4, 21, 17, 15], [6, 7, 8, 15, 16, 21], [8, 9, 10, 22, 19, 15], [12, 24, 23, 20, 15, 18, 22], [1, 2, 3, 15, 19, 23], [4, 5, 6, 17, 16], [10, 11, 12, 19, 18], [0, 1, 20, 19, 24, 14], [12, 13, 14, 23, 19]]
theorem checkedRing3554_4586 : ReverseStar.ringCheck adjRow3554 orders3554_4586 = true := by decide +kernel
noncomputable def orders3555_4587 : Rules.Star.Rows := [[6, 16, 15, 14, 18, 20, 21], [0, 19, 18, 13, 15, 11, 12], [10, 11, 14, 13, 16, 17], [6, 7, 8, 17, 15, 13], [8, 9, 10, 15, 16], [2, 23, 20, 13, 14, 19], [0, 1, 2, 18, 14], [13, 18, 23, 22, 21], [5, 6, 13, 20, 22], [4, 5, 21, 20, 23], [2, 3, 4, 22, 20, 18]]
theorem checkedRing3555_4587 : ReverseStar.ringCheck adjRow3555 orders3555_4587 = true := by decide +kernel
noncomputable def orders3557_4588 : Rules.Star.Rows := [[1, 2, 23, 22, 21, 20, 14], [0, 1, 13, 20, 15, 16, 18], [8, 17, 16, 14, 20], [14, 15, 17, 19, 18], [8, 9, 19, 16, 15], [0, 14, 16, 19, 11, 12], [9, 10, 11, 18, 16, 17], [7, 8, 15, 14, 13, 21], [6, 7, 20, 13, 22], [4, 5, 6, 21, 13, 23], [2, 3, 4, 22, 13]]
theorem checkedRing3557_4588 : ReverseStar.ringCheck adjRow3557 orders3557_4588 = true := by decide +kernel
noncomputable def orders3558_4589 : Rules.Star.Rows := [[10, 11, 15, 14, 16, 17, 18], [4, 5, 16, 13, 15, 19], [11, 12, 21, 20, 19, 14, 13], [5, 6, 17, 13, 14], [6, 7, 8, 18, 13, 16], [8, 9, 10, 13, 17], [3, 4, 14, 15, 20, 23], [15, 21, 22, 23, 19], [0, 22, 20, 15, 12], [0, 1, 23, 20, 21], [1, 2, 3, 19, 20, 22]]
theorem checkedRing3558_4589 : ReverseStar.ringCheck adjRow3558 orders3558_4589 = true := by decide +kernel
noncomputable def orders3560_4590 : Rules.Star.Rows := [[1, 2, 17, 18, 14, 15, 16], [13, 18, 22, 19, 15], [9, 20, 16, 13, 14, 19], [1, 13, 15, 20, 23, 21], [2, 3, 4, 18, 13], [4, 5, 6, 22, 14, 13, 17], [8, 9, 15, 14, 22], [9, 10, 11, 23, 16, 15], [0, 1, 16, 23, 12], [6, 7, 8, 19, 14, 18], [11, 12, 21, 16, 20]]
theorem checkedRing3560_4590 : ReverseStar.ringCheck adjRow3560 orders3560_4590 = true := by decide +kernel
noncomputable def orders3561_4591 : Rules.Star.Rows := [[6, 7, 20, 14, 23, 18, 19], [1, 23, 13, 20, 15, 16, 17], [9, 10, 22, 16, 14, 20], [14, 15, 22, 21, 17], [0, 1, 14, 16, 21], [2, 3, 4, 19, 13, 23], [4, 5, 6, 13, 18], [7, 8, 9, 15, 14, 13], [0, 17, 16, 22, 12], [10, 11, 12, 21, 16, 15], [1, 2, 18, 13, 14]]
theorem checkedRing3561_4591 : ReverseStar.ringCheck adjRow3561 orders3561_4591 = true := by decide +kernel
noncomputable def orders3563_4592 : Rules.Star.Rows := [[5, 16, 15, 9, 19, 18, 17], [8, 9, 14, 16, 20], [5, 6, 20, 15, 14], [3, 4, 5, 14, 18, 21], [14, 19, 22, 23, 21, 17], [9, 10, 11, 24, 22, 18, 14], [6, 7, 8, 15, 16], [1, 2, 3, 17, 18, 23], [13, 23, 18, 19, 24], [0, 1, 21, 18, 22, 13], [11, 12, 13, 22, 19]]
theorem checkedRing3563_4592 : ReverseStar.ringCheck adjRow3563 orders3563_4592 = true := by decide +kernel
noncomputable def orders3564_4593 : Rules.Star.Rows := [[3, 19, 17, 15, 16, 20, 22], [10, 21, 16, 14, 17, 24, 18], [7, 20, 14, 15, 21, 23], [0, 24, 15, 14, 19, 1], [10, 15, 24, 12, 11], [1, 17, 14, 3, 2], [5, 22, 14, 16, 7, 6], [9, 23, 16, 15, 10], [3, 14, 20, 5, 4], [7, 16, 21, 9, 8], [0, 13, 12, 18, 15, 17]]
theorem checkedRing3564_4593 : ReverseStar.ringCheck adjRow3564 orders3564_4593 = true := by decide +kernel
noncomputable def orders3567_4594 : Rules.Star.Rows := [[0, 1, 2, 20, 19, 23, 15], [0, 14, 23, 24, 17, 18, 16], [0, 15, 18, 21, 22, 13], [7, 8, 9, 18, 15, 24], [9, 10, 21, 16, 15, 17], [4, 5, 23, 14, 20], [2, 3, 4, 19, 14], [10, 11, 22, 16, 18], [11, 12, 13, 16, 21], [5, 6, 24, 15, 14, 19], [6, 7, 17, 15, 23]]
theorem checkedRing3567_4594 : ReverseStar.ringCheck adjRow3567 orders3567_4594 = true := by decide +kernel
noncomputable def orders3568_4595 : Rules.Star.Rows := [[1, 2, 18, 17, 19, 15, 16], [7, 8, 9, 21, 16, 14, 19], [0, 1, 14, 15, 21, 22], [4, 5, 20, 19, 14, 18], [2, 3, 4, 17, 14], [7, 15, 14, 17, 20], [5, 6, 7, 19, 17], [9, 24, 23, 22, 16, 15], [0, 16, 21, 23, 13], [11, 12, 13, 22, 21, 24], [9, 10, 11, 23, 21]]
theorem checkedRing3568_4595 : ReverseStar.ringCheck adjRow3568 orders3568_4595 = true := by decide +kernel
noncomputable def orders3569_4596 : Rules.Star.Rows := [[1, 16, 15, 17, 21, 22, 23], [8, 17, 14, 16, 18, 9], [0, 20, 19, 18, 15, 14, 1], [7, 21, 14, 15, 8], [9, 15, 16, 19, 10], [10, 18, 16, 20, 12, 11], [0, 13, 12, 19, 16], [6, 22, 14, 17, 7], [5, 24, 23, 14, 21, 6], [1, 14, 22, 24, 3, 2], [3, 23, 22, 5, 4]]
theorem checkedRing3569_4596 : ReverseStar.ringCheck adjRow3569 orders3569_4596 = true := by decide +kernel
noncomputable def orders3570_4597 : Rules.Star.Rows := [[0, 17, 15, 16, 18, 20, 21], [9, 16, 14, 17, 19, 11, 10], [7, 18, 14, 15, 9, 8], [0, 13, 19, 15, 14], [6, 20, 14, 16, 7], [11, 15, 17, 13, 12], [5, 23, 21, 14, 18, 6], [0, 14, 20, 23, 24, 22], [0, 21, 24, 2, 1], [4, 24, 21, 20, 5], [2, 22, 21, 23, 4, 3]]
theorem checkedRing3570_4597 : ReverseStar.ringCheck adjRow3570 orders3570_4597 = true := by decide +kernel
noncomputable def orders3572_4598 : Rules.Star.Rows := [[2, 15, 16, 12, 17, 18, 19], [1, 20, 16, 14, 2], [12, 14, 15, 20, 13], [10, 21, 18, 14, 12, 11], [14, 17, 21, 23, 24, 22, 19], [2, 14, 18, 22, 4, 3], [0, 13, 16, 15, 1], [9, 23, 18, 17, 10], [4, 19, 18, 24, 6, 5], [8, 24, 18, 21, 9], [6, 22, 18, 23, 8, 7]]
theorem checkedRing3572_4598 : ReverseStar.ringCheck adjRow3572 orders3572_4598 = true := by decide +kernel
noncomputable def orders3573_4599 : Rules.Star.Rows := [[8, 9, 19, 18, 17, 16, 15], [6, 7, 8, 14, 16], [4, 5, 6, 15, 14, 17], [4, 16, 14, 18, 20, 23, 22], [13, 20, 17, 14, 19, 21], [9, 10, 24, 21, 18, 14], [0, 1, 23, 17, 18, 13], [12, 13, 18, 19, 24], [2, 3, 4, 17, 23], [1, 2, 22, 17, 20], [10, 11, 12, 21, 19]]
theorem checkedRing3573_4599 : ReverseStar.ringCheck adjRow3573 orders3573_4599 = true := by decide +kernel
noncomputable def orders3574_4600 : Rules.Star.Rows := [[8, 9, 19, 18, 16, 15, 17], [5, 6, 17, 14, 16, 20, 21], [13, 20, 15, 14, 18], [6, 7, 8, 14, 15], [11, 12, 13, 16, 14, 19], [9, 10, 11, 18, 14], [0, 23, 21, 15, 16, 13], [5, 15, 20, 23, 22, 24], [1, 2, 3, 24, 21, 23], [0, 1, 22, 21, 20], [3, 4, 5, 21, 22]]
theorem checkedRing3574_4600 : ReverseStar.ringCheck adjRow3574 orders3574_4600 = true := by decide +kernel
noncomputable def orders3575_4601 : Rules.Star.Rows := [[1, 17, 15, 16, 8, 20, 19], [14, 17, 22, 18, 16], [8, 14, 15, 18, 10, 9], [0, 22, 15, 14, 1], [10, 16, 15, 22, 12, 11], [1, 14, 20, 23, 21, 3, 2], [8, 24, 23, 19, 14], [3, 19, 23, 5, 4], [0, 13, 12, 18, 15, 17], [5, 21, 19, 20, 24, 6], [6, 23, 20, 8, 7]]
theorem checkedRing3575_4601 : ReverseStar.ringCheck adjRow3575 orders3575_4601 = true := by decide +kernel
noncomputable def orders3576_4602 : Rules.Star.Rows := [[11, 18, 23, 17, 15, 16, 20], [1, 16, 14, 17, 19, 24, 21], [0, 22, 20, 14, 15, 1], [6, 19, 15, 14, 23, 7], [9, 23, 14, 11, 10], [5, 24, 15, 17, 6], [11, 14, 16, 22, 12], [1, 15, 24, 3, 2], [0, 13, 12, 20, 16], [7, 17, 14, 18, 9, 8], [3, 21, 15, 19, 5, 4]]
theorem checkedRing3576_4602 : ReverseStar.ringCheck adjRow3576 orders3576_4602 = true := by decide +kernel
noncomputable def orders3577_4603 : Rules.Star.Rows := [[8, 18, 17, 15, 16, 19, 20], [0, 16, 14, 17, 21, 2, 1], [0, 13, 22, 19, 14, 15], [4, 21, 15, 14, 18, 24], [6, 24, 17, 14, 8, 7], [11, 23, 20, 14, 16, 22], [8, 14, 19, 23, 9], [2, 15, 17, 4, 3], [11, 19, 16, 13, 12], [9, 20, 19, 11, 10], [4, 17, 18, 6, 5]]
theorem checkedRing3577_4603 : ReverseStar.ringCheck adjRow3577 orders3577_4603 = true := by decide +kernel
noncomputable def orders3579_4604 : Rules.Star.Rows := [[2, 3, 4, 17, 16, 15, 18], [10, 21, 18, 14, 16], [9, 10, 15, 14, 17, 19], [4, 20, 22, 19, 16, 14], [1, 2, 14, 15, 21, 24, 23], [8, 9, 16, 17, 22], [4, 5, 6, 22, 17], [10, 11, 24, 18, 15], [6, 7, 8, 19, 17, 20], [0, 1, 18, 24, 13], [11, 12, 13, 23, 18, 21]]
theorem checkedRing3579_4604 : ReverseStar.ringCheck adjRow3579 orders3579_4604 = true := by decide +kernel
noncomputable def orders3580_4605 : Rules.Star.Rows := [[6, 16, 15, 10, 19, 18, 17], [9, 10, 14, 16, 20], [6, 7, 20, 15, 14], [4, 5, 6, 14, 18, 21], [14, 19, 22, 21, 17], [10, 11, 24, 23, 22, 18, 14], [7, 8, 9, 15, 16], [2, 3, 4, 17, 18, 22], [1, 2, 21, 18, 19, 23], [0, 1, 22, 19, 24, 13], [11, 12, 13, 23, 19]]
theorem checkedRing3580_4605 : ReverseStar.ringCheck adjRow3580 orders3580_4605 = true := by decide +kernel
noncomputable def orders3581_4606 : Rules.Star.Rows := [[4, 5, 6, 17, 16, 15, 19], [11, 21, 20, 19, 14, 16, 18], [8, 9, 18, 15, 14, 17], [6, 7, 8, 16, 14], [9, 10, 11, 15, 16], [4, 14, 15, 20, 23, 24], [0, 23, 19, 15, 21, 22], [11, 12, 22, 20, 15], [0, 20, 21, 12, 13], [0, 1, 2, 24, 19, 20], [2, 3, 4, 19, 23]]
theorem checkedRing3581_4606 : ReverseStar.ringCheck adjRow3581 orders3581_4606 = true := by decide +kernel
noncomputable def orders3582_4607 : Rules.Star.Rows := [[5, 18, 17, 16, 11, 15, 19], [10, 22, 19, 14, 11], [11, 14, 17, 20, 13, 12], [14, 18, 21, 23, 20, 16], [3, 21, 17, 14, 5, 4], [5, 14, 15, 22, 24, 7, 6], [0, 13, 16, 17, 23, 1], [2, 23, 17, 18, 3], [9, 24, 19, 15, 10], [1, 20, 17, 21, 2], [7, 19, 22, 9, 8]]
theorem checkedRing3582_4607 : ReverseStar.ringCheck adjRow3582 orders3582_4607 = true := by decide +kernel
noncomputable def orders3578_4608 : Rules.Star.Rows := [[6, 7, 8, 15, 18], [8, 16, 19, 22, 21, 18, 14], [8, 17, 20, 24, 23, 19, 15], [8, 9, 10, 20, 16], [4, 5, 6, 14, 15, 21], [1, 22, 15, 16, 23], [10, 11, 12, 24, 16, 17], [3, 4, 18, 15, 22], [1, 2, 3, 21, 15, 19], [0, 1, 19, 16, 24, 13], [12, 13, 23, 16, 20]]
theorem checkedRing3578_4608 : ReverseStar.ringCheck adjRow3578 orders3578_4608 = true := by decide +kernel
end DFlat.Cartwheel.Cover
