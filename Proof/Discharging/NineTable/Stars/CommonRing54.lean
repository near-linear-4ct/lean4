import ReverseStar
import AdjProbeRows54
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders3456_4496 : Rules.Star.Rows := [[2, 3, 4, 19, 20, 17, 15], [0, 1, 2, 14, 17, 16, 18], [9, 10, 22, 18, 15, 17], [9, 16, 15, 14, 20, 21], [0, 15, 16, 22, 23, 13], [4, 5, 6, 20, 14], [6, 7, 21, 17, 14, 19], [7, 8, 9, 17, 20], [10, 11, 23, 18, 16], [11, 12, 13, 18, 22]]
theorem checkedRing3456_4496 : ReverseStar.ringCheck adjRow3456 orders3456_4496 = true := by decide +kernel
noncomputable def orders3457_4497 : Rules.Star.Rows := [[2, 3, 18, 17, 16, 15, 19], [9, 21, 19, 14, 16], [7, 8, 9, 15, 14, 17], [6, 7, 16, 14, 18, 20], [3, 4, 20, 17, 14], [1, 2, 14, 15, 21, 23, 22], [4, 5, 6, 17, 18], [9, 10, 11, 23, 19, 15], [0, 1, 19, 23, 13], [11, 12, 13, 22, 19, 21]]
theorem checkedRing3457_4497 : ReverseStar.ringCheck adjRow3457 orders3457_4497 = true := by decide +kernel
noncomputable def orders3458_4498 : Rules.Star.Rows := [[2, 3, 19, 18, 17, 16, 15], [1, 2, 14, 16, 20], [10, 23, 22, 20, 15, 14, 17], [8, 9, 10, 16, 14, 18], [7, 8, 17, 14, 19, 21], [3, 4, 5, 21, 18, 14], [0, 1, 15, 16, 22, 13], [5, 6, 7, 18, 19], [12, 13, 20, 16, 23], [10, 11, 12, 22, 16]]
theorem checkedRing3458_4498 : ReverseStar.ringCheck adjRow3458 orders3458_4498 = true := by decide +kernel
noncomputable def orders3459_4499 : Rules.Star.Rows := [[2, 3, 4, 17, 16, 15, 18], [10, 20, 18, 14, 16], [9, 10, 15, 14, 17, 19], [4, 5, 21, 19, 16, 14], [1, 2, 14, 15, 20, 23, 22], [7, 8, 9, 16, 17, 21], [10, 11, 12, 23, 18, 15], [5, 6, 7, 19, 17], [0, 1, 18, 23, 13], [12, 13, 22, 18, 20]]
theorem checkedRing3459_4499 : ReverseStar.ringCheck adjRow3459 orders3459_4499 = true := by decide +kernel
noncomputable def orders3460_4500 : Rules.Star.Rows := [[7, 8, 16, 15, 19, 18, 17], [12, 13, 19, 14, 16, 20], [8, 9, 23, 20, 15, 14], [5, 6, 7, 14, 18, 21], [3, 21, 17, 14, 19, 22], [0, 1, 22, 18, 14, 15, 13], [11, 12, 15, 16, 23], [3, 4, 5, 17, 18], [1, 2, 3, 18, 19], [9, 10, 11, 20, 16]]
theorem checkedRing3460_4500 : ReverseStar.ringCheck adjRow3460 orders3460_4500 = true := by decide +kernel
noncomputable def orders3461_4501 : Rules.Star.Rows := [[10, 11, 19, 17, 15, 18, 20], [2, 22, 21, 18, 14, 17, 16], [0, 1, 2, 15, 17], [0, 16, 15, 14, 19, 13], [7, 8, 20, 14, 15, 21], [11, 12, 13, 17, 14], [8, 9, 10, 14, 18], [6, 7, 18, 15, 22, 23], [2, 3, 4, 23, 21, 15], [4, 5, 6, 21, 22]]
theorem checkedRing3461_4501 : ReverseStar.ringCheck adjRow3461 orders3461_4501 = true := by decide +kernel
noncomputable def orders3462_4502 : Rules.Star.Rows := [[5, 6, 18, 19, 15, 16, 17], [12, 13, 16, 14, 19], [13, 22, 20, 17, 14, 15], [3, 4, 5, 14, 16, 20], [6, 7, 8, 23, 21, 19, 14], [11, 12, 15, 14, 18, 21], [1, 2, 3, 17, 16, 22], [10, 11, 19, 18, 23], [0, 1, 20, 16, 13], [8, 9, 10, 21, 18]]
theorem checkedRing3462_4502 : ReverseStar.ringCheck adjRow3462 orders3462_4502 = true := by decide +kernel
noncomputable def orders3463_4503 : Rules.Star.Rows := [[8, 9, 19, 18, 17, 16, 15], [6, 7, 8, 14, 16], [4, 5, 6, 15, 14, 17], [3, 4, 16, 14, 18, 20], [1, 20, 17, 14, 19, 21], [9, 10, 23, 22, 21, 18, 14], [1, 2, 3, 17, 18], [0, 1, 18, 19, 22, 13], [12, 13, 21, 19, 23], [10, 11, 12, 22, 19]]
theorem checkedRing3463_4503 : ReverseStar.ringCheck adjRow3463 orders3463_4503 = true := by decide +kernel
noncomputable def orders3464_4504 : Rules.Star.Rows := [[5, 6, 15, 16, 17, 18, 19], [6, 7, 20, 16, 14], [9, 10, 11, 17, 14, 15, 20], [11, 23, 21, 18, 14, 16], [1, 22, 19, 14, 17, 21], [3, 4, 5, 14, 18, 22], [7, 8, 9, 16, 15], [0, 1, 18, 17, 23, 13], [1, 2, 3, 19, 18], [11, 12, 13, 21, 17]]
theorem checkedRing3464_4504 : ReverseStar.ringCheck adjRow3464 orders3464_4504 = true := by decide +kernel
noncomputable def orders3465_4505 : Rules.Star.Rows := [[7, 8, 19, 15, 16, 17, 18], [13, 16, 14, 19, 21], [0, 1, 17, 14, 15, 13], [1, 22, 20, 18, 14, 16], [5, 6, 7, 14, 17, 20], [8, 9, 10, 23, 21, 15, 14], [3, 4, 5, 18, 17, 22], [12, 13, 15, 19, 23], [1, 2, 3, 20, 17], [10, 11, 12, 21, 19]]
theorem checkedRing3465_4505 : ReverseStar.ringCheck adjRow3465 orders3465_4505 = true := by decide +kernel
noncomputable def orders3466_4506 : Rules.Star.Rows := [[3, 4, 19, 18, 17, 16, 15], [1, 2, 3, 14, 16], [1, 15, 14, 17, 20, 23, 22], [9, 10, 20, 16, 14, 18], [8, 9, 17, 14, 19, 21], [4, 5, 6, 21, 18, 14], [10, 11, 12, 23, 16, 17], [6, 7, 8, 18, 19], [0, 1, 16, 23, 13], [12, 13, 22, 16, 20]]
theorem checkedRing3466_4506 : ReverseStar.ringCheck adjRow3466 orders3466_4506 = true := by decide +kernel
noncomputable def orders3467_4507 : Rules.Star.Rows := [[3, 4, 15, 16, 17, 18, 19], [4, 5, 20, 16, 14], [7, 21, 17, 14, 15, 20], [9, 10, 11, 18, 14, 16, 21], [11, 23, 22, 19, 14, 17], [1, 2, 3, 14, 18, 22], [5, 6, 7, 16, 15], [7, 8, 9, 17, 16], [0, 1, 19, 18, 23, 13], [11, 12, 13, 22, 18]]
theorem checkedRing3467_4507 : ReverseStar.ringCheck adjRow3467 orders3467_4507 = true := by decide +kernel
noncomputable def orders3468_4508 : Rules.Star.Rows := [[0, 1, 2, 16, 15, 21, 23], [7, 8, 21, 14, 16, 19, 20], [2, 17, 19, 15, 14], [2, 3, 4, 19, 16], [8, 9, 10, 22, 21], [4, 5, 20, 15, 16, 17], [5, 6, 7, 15, 19], [8, 18, 22, 23, 14, 15], [10, 11, 12, 23, 21, 18], [0, 14, 21, 22, 12, 13]]
theorem checkedRing3468_4508 : ReverseStar.ringCheck adjRow3468 orders3468_4508 = true := by decide +kernel
noncomputable def orders3469_4509 : Rules.Star.Rows := [[1, 2, 15, 16, 17, 18, 19], [2, 3, 4, 20, 16, 14], [6, 21, 17, 14, 15, 20], [8, 9, 18, 14, 16, 21], [9, 10, 23, 22, 19, 14, 17], [0, 1, 14, 18, 22, 13], [4, 5, 6, 16, 15], [6, 7, 8, 17, 16], [12, 13, 19, 18, 23], [10, 11, 12, 22, 18]]
theorem checkedRing3469_4509 : ReverseStar.ringCheck adjRow3469 orders3469_4509 = true := by decide +kernel
noncomputable def orders3470_4510 : Rules.Star.Rows := [[7, 8, 9, 15, 18, 17, 16], [9, 10, 20, 18, 14], [5, 6, 7, 14, 17, 19], [1, 21, 19, 16, 14, 18], [1, 17, 14, 15, 20, 23, 22], [3, 4, 5, 16, 17, 21], [10, 11, 12, 23, 18, 15], [1, 2, 3, 19, 17], [0, 1, 18, 23, 13], [12, 13, 22, 18, 20]]
theorem checkedRing3470_4510 : ReverseStar.ringCheck adjRow3470 orders3470_4510 = true := by decide +kernel
noncomputable def orders3471_4511 : Rules.Star.Rows := [[3, 4, 5, 18, 15, 16, 17], [10, 11, 16, 14, 18, 21], [11, 12, 19, 17, 14, 15], [3, 14, 16, 19, 22, 20], [5, 6, 7, 23, 21, 15, 14], [12, 13, 22, 17, 16], [1, 2, 3, 17, 22], [9, 10, 15, 18, 23], [0, 1, 20, 17, 19, 13], [7, 8, 9, 21, 18]]
theorem checkedRing3471_4511 : ReverseStar.ringCheck adjRow3471 orders3471_4511 = true := by decide +kernel
noncomputable def orders3472_4512 : Rules.Star.Rows := [[8, 9, 10, 18, 17, 16, 15], [6, 7, 8, 14, 16, 19], [3, 4, 19, 15, 14, 17], [2, 3, 16, 14, 18, 20], [10, 21, 23, 22, 20, 17, 14], [4, 5, 6, 15, 16], [1, 2, 17, 18, 22], [10, 11, 12, 23, 18], [0, 1, 20, 18, 23, 13], [12, 13, 22, 18, 21]]
theorem checkedRing3472_4512 : ReverseStar.ringCheck adjRow3472 orders3472_4512 = true := by decide +kernel
noncomputable def orders3473_4513 : Rules.Star.Rows := [[9, 10, 19, 18, 17, 16, 15], [7, 8, 9, 14, 16], [7, 15, 14, 17, 20, 22], [1, 2, 3, 20, 16, 14, 18], [1, 17, 14, 19, 21], [10, 11, 23, 21, 18, 14], [3, 4, 5, 22, 16, 17], [0, 1, 18, 19, 23, 13], [5, 6, 7, 16, 20], [11, 12, 13, 21, 19]]
theorem checkedRing3473_4513 : ReverseStar.ringCheck adjRow3473 orders3473_4513 = true := by decide +kernel
noncomputable def orders3474_4514 : Rules.Star.Rows := [[3, 18, 15, 16, 22, 20, 19], [5, 6, 7, 17, 16, 14, 18], [9, 22, 14, 15, 17], [7, 8, 9, 16, 15], [3, 4, 5, 15, 14], [2, 3, 14, 20, 23, 21], [11, 12, 23, 19, 14, 22], [0, 1, 2, 19, 23], [9, 10, 11, 20, 14, 16], [0, 21, 19, 20, 12, 13]]
theorem checkedRing3474_4514 : ReverseStar.ringCheck adjRow3474 orders3474_4514 = true := by decide +kernel
noncomputable def orders3475_4515 : Rules.Star.Rows := [[1, 2, 18, 19, 15, 16, 17], [8, 16, 14, 19, 22], [8, 9, 20, 17, 14, 15], [1, 14, 16, 20, 23, 21], [2, 3, 4, 19, 14], [4, 5, 6, 22, 15, 14, 18], [9, 10, 11, 23, 17, 16], [0, 1, 17, 23, 13], [6, 7, 8, 15, 19], [11, 12, 13, 21, 17, 20]]
theorem checkedRing3475_4515 : ReverseStar.ringCheck adjRow3475 orders3475_4515 = true := by decide +kernel
noncomputable def orders3476_4516 : Rules.Star.Rows := [[5, 6, 16, 15, 19, 18, 17], [10, 19, 14, 16, 20], [6, 7, 8, 20, 15, 14], [3, 4, 5, 14, 18, 21], [1, 21, 17, 14, 19, 22], [10, 11, 23, 22, 18, 14, 15], [8, 9, 10, 15, 16], [1, 2, 3, 17, 18], [0, 1, 18, 19, 23, 13], [11, 12, 13, 22, 19]]
theorem checkedRing3476_4516 : ReverseStar.ringCheck adjRow3476 orders3476_4516 = true := by decide +kernel
noncomputable def orders3477_4517 : Rules.Star.Rows := [[6, 7, 8, 18, 17, 16, 15], [5, 6, 14, 16, 19, 22], [1, 19, 15, 14, 17, 20], [13, 20, 16, 14, 18, 21], [8, 9, 10, 23, 21, 17, 14], [1, 2, 3, 22, 15, 16], [0, 1, 16, 17, 13], [12, 13, 17, 18, 23], [3, 4, 5, 15, 19], [10, 11, 12, 21, 18]]
theorem checkedRing3477_4517 : ReverseStar.ringCheck adjRow3477 orders3477_4517 = true := by decide +kernel
noncomputable def orders3478_4518 : Rules.Star.Rows := [[10, 18, 17, 15, 16, 21, 22], [2, 16, 14, 17, 23, 20, 19], [0, 21, 14, 15, 2, 1], [7, 23, 15, 14, 18, 8], [8, 17, 14, 10, 9], [2, 15, 20, 4, 3], [4, 19, 15, 23, 5], [0, 13, 12, 22, 14, 16], [10, 14, 21, 12, 11], [5, 20, 15, 17, 7, 6]]
theorem checkedRing3478_4518 : ReverseStar.ringCheck adjRow3478 orders3478_4518 = true := by decide +kernel
noncomputable def orders3479_4519 : Rules.Star.Rows := [[8, 9, 10, 18, 17, 16, 15], [6, 7, 8, 14, 16], [5, 6, 15, 14, 17, 19], [3, 19, 16, 14, 18, 20], [10, 21, 23, 22, 20, 17, 14], [3, 4, 5, 16, 17], [1, 2, 3, 17, 18, 22], [10, 11, 12, 23, 18], [0, 1, 20, 18, 23, 13], [12, 13, 22, 18, 21]]
theorem checkedRing3479_4519 : ReverseStar.ringCheck adjRow3479 orders3479_4519 = true := by decide +kernel
noncomputable def orders3480_4520 : Rules.Star.Rows := [[10, 19, 18, 17, 16, 15, 20], [6, 22, 20, 14, 16], [4, 5, 6, 15, 14, 17], [3, 4, 16, 14, 18], [1, 2, 3, 17, 14, 19, 21], [10, 11, 23, 21, 18, 14], [8, 9, 10, 14, 15, 22], [0, 1, 18, 19, 23, 13], [6, 7, 8, 20, 15], [11, 12, 13, 21, 19]]
theorem checkedRing3480_4520 : ReverseStar.ringCheck adjRow3480 orders3480_4520 = true := by decide +kernel
noncomputable def orders3481_4521 : Rules.Star.Rows := [[7, 8, 9, 18, 17, 16, 15], [5, 6, 7, 14, 16], [5, 15, 14, 17, 19, 21], [1, 19, 16, 14, 18, 20], [9, 10, 23, 22, 20, 17, 14], [1, 2, 3, 21, 16, 17], [0, 1, 17, 18, 22, 13], [3, 4, 5, 16, 19], [12, 13, 20, 18, 23], [10, 11, 12, 22, 18]]
theorem checkedRing3481_4521 : ReverseStar.ringCheck adjRow3481 orders3481_4521 = true := by decide +kernel
noncomputable def orders3483_4522 : Rules.Star.Rows := [[0, 1, 21, 20, 19, 16, 15], [0, 14, 16, 17, 22, 18, 13], [7, 8, 17, 15, 14, 19], [8, 23, 22, 15, 16], [11, 12, 13, 15, 22], [5, 6, 7, 16, 14, 20], [3, 4, 5, 19, 14, 21], [1, 2, 3, 20, 14], [10, 11, 18, 15, 17, 23], [8, 9, 10, 22, 17]]
theorem checkedRing3483_4522 : ReverseStar.ringCheck adjRow3483 orders3483_4522 = true := by decide +kernel
noncomputable def orders3484_4523 : Rules.Star.Rows := [[6, 7, 19, 18, 17, 16, 15], [4, 5, 6, 14, 16, 20], [1, 22, 20, 15, 14, 17], [0, 1, 16, 14, 18, 13], [12, 13, 17, 14, 19, 21], [7, 8, 9, 23, 21, 18, 14], [3, 4, 15, 16, 22], [11, 12, 18, 19, 23], [1, 2, 3, 20, 16], [9, 10, 11, 21, 19]]
theorem checkedRing3484_4523 : ReverseStar.ringCheck adjRow3484 orders3484_4523 = true := by decide +kernel
noncomputable def orders3485_4524 : Rules.Star.Rows := [[0, 13, 12, 16, 15, 18, 19], [6, 20, 18, 14, 16, 17, 21], [10, 17, 15, 14, 12, 11], [8, 21, 15, 16, 10, 9], [4, 22, 19, 14, 15, 20], [0, 14, 18, 22, 23], [4, 18, 15, 6, 5], [6, 15, 17, 8, 7], [2, 23, 19, 18, 4, 3], [0, 19, 22, 2, 1]]
theorem checkedRing3485_4524 : ReverseStar.ringCheck adjRow3485 orders3485_4524 = true := by decide +kernel
noncomputable def orders3486_4525 : Rules.Star.Rows := [[3, 16, 15, 19, 8, 18, 17], [14, 16, 20, 22, 19], [1, 20, 15, 14, 3, 2], [3, 14, 18, 21, 5, 4], [7, 21, 17, 14, 8], [8, 14, 15, 22, 23, 10, 9], [0, 13, 22, 15, 16, 1], [5, 17, 18, 7, 6], [12, 23, 19, 15, 20, 13], [10, 19, 22, 12, 11]]
theorem checkedRing3486_4525 : ReverseStar.ringCheck adjRow3486 orders3486_4525 = true := by decide +kernel
noncomputable def orders3487_4526 : Rules.Star.Rows := [[0, 13, 12, 16, 15, 17, 18], [8, 19, 23, 17, 14, 16, 20], [10, 20, 15, 14, 12, 11], [4, 21, 18, 14, 15, 23], [0, 14, 17, 21, 22], [6, 23, 15, 8, 7], [8, 15, 16, 10, 9], [2, 22, 18, 17, 4, 3], [0, 18, 21, 2, 1], [4, 17, 15, 19, 6, 5]]
theorem checkedRing3487_4526 : ReverseStar.ringCheck adjRow3487 orders3487_4526 = true := by decide +kernel
noncomputable def orders3489_4527 : Rules.Star.Rows := [[0, 1, 21, 20, 19, 16, 15], [0, 14, 16, 23, 17, 22, 18], [7, 8, 23, 15, 14, 19], [10, 11, 22, 15, 23], [0, 15, 22, 12, 13], [5, 6, 7, 16, 14, 20], [3, 4, 5, 19, 14, 21], [1, 2, 3, 20, 14], [11, 12, 18, 15, 17], [8, 9, 10, 17, 15, 16]]
theorem checkedRing3489_4527 : ReverseStar.ringCheck adjRow3489 orders3489_4527 = true := by decide +kernel
noncomputable def orders3490_4528 : Rules.Star.Rows := [[7, 8, 9, 15, 18, 17, 16], [9, 10, 20, 18, 14], [5, 6, 7, 14, 17, 19], [1, 21, 19, 16, 14, 18], [1, 17, 14, 15, 20, 23, 22], [3, 4, 5, 16, 17, 21], [10, 11, 23, 18, 15], [1, 2, 3, 19, 17], [0, 1, 18, 23, 13], [11, 12, 13, 22, 18, 20]]
theorem checkedRing3490_4528 : ReverseStar.ringCheck adjRow3490 orders3490_4528 = true := by decide +kernel
noncomputable def orders3491_4529 : Rules.Star.Rows := [[2, 3, 4, 17, 16, 15, 18], [10, 20, 18, 14, 16], [10, 15, 14, 17, 19, 21], [4, 5, 6, 19, 16, 14], [1, 2, 14, 15, 20, 23, 22], [6, 7, 8, 21, 16, 17], [10, 11, 12, 23, 18, 15], [8, 9, 10, 16, 19], [0, 1, 18, 23, 13], [12, 13, 22, 18, 20]]
theorem checkedRing3491_4529 : ReverseStar.ringCheck adjRow3491 orders3491_4529 = true := by decide +kernel
noncomputable def orders3492_4530 : Rules.Star.Rows := [[2, 3, 17, 16, 15, 19, 18], [9, 10, 19, 14, 16], [8, 9, 15, 14, 17, 20], [3, 4, 22, 20, 16, 14], [1, 2, 14, 19, 21], [10, 11, 23, 21, 18, 14, 15], [6, 7, 8, 16, 17, 22], [0, 1, 18, 19, 23, 13], [4, 5, 6, 20, 17], [11, 12, 13, 21, 19]]
theorem checkedRing3492_4530 : ReverseStar.ringCheck adjRow3492 orders3492_4530 = true := by decide +kernel
noncomputable def orders3493_4531 : Rules.Star.Rows := [[7, 8, 19, 18, 17, 16, 15], [5, 6, 7, 14, 16, 20], [3, 20, 15, 14, 17], [1, 2, 3, 16, 14, 18], [1, 17, 14, 19, 21, 23, 22], [8, 9, 10, 21, 18, 14], [3, 4, 5, 15, 16], [10, 11, 12, 23, 18, 19], [0, 1, 18, 23, 13], [12, 13, 22, 18, 21]]
theorem checkedRing3493_4531 : ReverseStar.ringCheck adjRow3493 orders3493_4531 = true := by decide +kernel
noncomputable def orders3494_4532 : Rules.Star.Rows := [[5, 20, 19, 16, 15, 17, 21], [0, 18, 17, 14, 16, 23, 22], [9, 10, 23, 15, 14, 19], [2, 3, 21, 14, 15, 18], [0, 1, 2, 17, 15], [7, 8, 9, 16, 14, 20], [5, 6, 7, 19, 14], [3, 4, 5, 14, 17], [0, 15, 23, 12, 13], [10, 11, 12, 22, 15, 16]]
theorem checkedRing3494_4532 : ReverseStar.ringCheck adjRow3494 orders3494_4532 = true := by decide +kernel
noncomputable def orders3495_4533 : Rules.Star.Rows := [[1, 2, 15, 16, 17, 18, 19], [2, 3, 4, 20, 16, 14], [6, 21, 17, 14, 15, 20], [8, 9, 10, 18, 14, 16, 21], [10, 23, 22, 19, 14, 17], [0, 1, 14, 18, 22, 13], [4, 5, 6, 16, 15], [6, 7, 8, 17, 16], [12, 13, 19, 18, 23], [10, 11, 12, 22, 18]]
theorem checkedRing3495_4533 : ReverseStar.ringCheck adjRow3495 orders3495_4533 = true := by decide +kernel
noncomputable def orders3496_4534 : Rules.Star.Rows := [[3, 4, 17, 16, 15, 19, 18], [10, 19, 14, 16, 20], [6, 22, 20, 15, 14, 17], [4, 5, 6, 16, 14], [1, 2, 3, 14, 19, 21], [10, 11, 23, 21, 18, 14, 15], [8, 9, 10, 15, 16, 22], [0, 1, 18, 19, 23, 13], [6, 7, 8, 20, 16], [11, 12, 13, 21, 19]]
theorem checkedRing3496_4534 : ReverseStar.ringCheck adjRow3496 orders3496_4534 = true := by decide +kernel
noncomputable def orders3498_4535 : Rules.Star.Rows := [[0, 13, 21, 15, 16, 17, 18], [7, 20, 16, 14, 21, 23, 8], [5, 17, 14, 15, 20], [4, 19, 18, 14, 16, 5], [0, 14, 17, 19, 2, 1], [2, 18, 17, 4, 3], [5, 16, 15, 7, 6], [12, 22, 23, 15, 14, 13], [10, 23, 21, 12, 11], [8, 15, 21, 22, 10, 9]]
theorem checkedRing3498_4535 : ReverseStar.ringCheck adjRow3498 orders3498_4535 = true := by decide +kernel
noncomputable def orders3499_4536 : Rules.Star.Rows := [[8, 15, 16, 17, 18, 19, 20], [6, 16, 14, 8, 7], [4, 17, 14, 15, 6, 5], [2, 18, 14, 16, 4, 3], [1, 21, 19, 14, 17, 2], [10, 20, 14, 18, 21, 22, 23], [8, 14, 19, 10, 9], [0, 13, 22, 19, 18, 1], [12, 23, 19, 21, 13], [10, 19, 22, 12, 11]]
theorem checkedRing3499_4536 : ReverseStar.ringCheck adjRow3499 orders3499_4536 = true := by decide +kernel
noncomputable def orders3500_4537 : Rules.Star.Rows := [[5, 15, 16, 17, 18, 19, 20], [5, 6, 7, 16, 14], [7, 8, 21, 17, 14, 15], [10, 11, 18, 14, 16, 21], [11, 23, 22, 19, 14, 17], [1, 2, 3, 20, 14, 18, 22], [3, 4, 5, 14, 19], [8, 9, 10, 17, 16], [0, 1, 19, 18, 23, 13], [11, 12, 13, 22, 18]]
theorem checkedRing3500_4537 : ReverseStar.ringCheck adjRow3500 orders3500_4537 = true := by decide +kernel
noncomputable def orders3501_4538 : Rules.Star.Rows := [[7, 18, 23, 17, 15, 16, 20], [0, 19, 21, 16, 14, 17, 1], [11, 22, 20, 14, 15, 21], [1, 15, 14, 23, 3, 2], [5, 23, 14, 7, 6], [0, 13, 12, 21, 15], [7, 14, 16, 22, 9, 8], [11, 16, 15, 19, 12], [9, 20, 16, 11, 10], [3, 17, 14, 18, 5, 4]]
theorem checkedRing3501_4538 : ReverseStar.ringCheck adjRow3501 orders3501_4538 = true := by decide +kernel
noncomputable def orders3502_4539 : Rules.Star.Rows := [[1, 2, 15, 16, 17, 18, 19], [2, 3, 4, 20, 16, 14], [6, 21, 17, 14, 15, 20], [8, 22, 18, 14, 16, 21], [10, 11, 23, 19, 14, 17, 22], [0, 1, 14, 18, 23, 13], [4, 5, 6, 16, 15], [6, 7, 8, 17, 16], [8, 9, 10, 18, 17], [11, 12, 13, 19, 18]]
theorem checkedRing3502_4539 : ReverseStar.ringCheck adjRow3502 orders3502_4539 = true := by decide +kernel
noncomputable def orders3503_4540 : Rules.Star.Rows := [[1, 18, 17, 16, 15, 20, 19], [8, 9, 20, 14, 16], [6, 7, 8, 15, 14, 17], [5, 6, 16, 14, 18, 21], [1, 2, 3, 21, 17, 14], [0, 1, 14, 20, 22, 13], [9, 10, 23, 22, 19, 14, 15], [3, 4, 5, 17, 18], [12, 13, 19, 20, 23], [10, 11, 12, 22, 20]]
theorem checkedRing3503_4540 : ReverseStar.ringCheck adjRow3503 orders3503_4540 = true := by decide +kernel
noncomputable def orders3505_4541 : Rules.Star.Rows := [[4, 5, 6, 17, 16, 15, 20], [12, 21, 20, 14, 16, 18, 19], [8, 18, 15, 14, 17], [6, 7, 8, 16, 14], [8, 9, 10, 19, 15, 16], [10, 11, 12, 15, 18], [4, 14, 15, 21, 22, 23], [0, 22, 20, 15, 12, 13], [0, 1, 2, 23, 20, 21], [2, 3, 4, 20, 22]]
theorem checkedRing3505_4541 : ReverseStar.ringCheck adjRow3505 orders3505_4541 = true := by decide +kernel
noncomputable def orders3506_4542 : Rules.Star.Rows := [[4, 5, 17, 16, 15, 19, 18], [10, 11, 19, 14, 16], [9, 10, 15, 14, 17, 20], [5, 6, 7, 20, 16, 14], [3, 4, 14, 19, 21], [11, 23, 22, 21, 18, 14, 15], [7, 8, 9, 16, 17], [1, 2, 3, 18, 19, 22], [0, 1, 21, 19, 23, 13], [11, 12, 13, 22, 19]]
theorem checkedRing3506_4542 : ReverseStar.ringCheck adjRow3506 orders3506_4542 = true := by decide +kernel
noncomputable def orders3507_4543 : Rules.Star.Rows := [[13, 16, 15, 18, 19, 20, 23], [2, 3, 22, 18, 14, 16, 17], [0, 17, 15, 14, 13], [0, 1, 2, 15, 16], [5, 6, 19, 14, 15, 22], [6, 7, 8, 20, 14, 18], [8, 9, 21, 23, 14, 19], [9, 10, 11, 23, 20], [3, 4, 5, 18, 15], [11, 12, 13, 14, 20, 21]]
theorem checkedRing3507_4543 : ReverseStar.ringCheck adjRow3507 orders3507_4543 = true := by decide +kernel
noncomputable def orders3508_4544 : Rules.Star.Rows := [[2, 3, 4, 16, 15, 18, 17], [9, 18, 14, 16, 19], [4, 5, 21, 19, 15, 14], [1, 2, 14, 18, 20, 22], [9, 10, 23, 20, 17, 14, 15], [7, 8, 9, 15, 16, 21], [12, 13, 22, 17, 18, 23], [5, 6, 7, 19, 16], [0, 1, 17, 20, 13], [10, 11, 12, 20, 18]]
theorem checkedRing3508_4544 : ReverseStar.ringCheck adjRow3508 orders3508_4544 = true := by decide +kernel
noncomputable def orders3509_4545 : Rules.Star.Rows := [[7, 8, 18, 17, 16, 15, 19], [3, 21, 19, 14, 16], [1, 2, 3, 15, 14, 17], [1, 16, 14, 18, 20, 23, 22], [8, 9, 20, 17, 14], [5, 6, 7, 14, 15, 21], [9, 10, 11, 23, 17, 18], [3, 4, 5, 19, 15], [0, 1, 17, 23, 13], [11, 12, 13, 22, 17, 20]]
theorem checkedRing3509_4545 : ReverseStar.ringCheck adjRow3509 orders3509_4545 = true := by decide +kernel
noncomputable def orders3510_4546 : Rules.Star.Rows := [[5, 21, 18, 17, 15, 16, 22], [0, 1, 16, 14, 17, 19, 20], [1, 23, 22, 14, 15], [9, 10, 19, 15, 14, 18], [7, 8, 9, 17, 14, 21], [10, 11, 12, 20, 15, 17], [0, 15, 19, 12, 13], [5, 6, 7, 18, 14], [3, 4, 5, 14, 16, 23], [1, 2, 3, 22, 16]]
theorem checkedRing3510_4546 : ReverseStar.ringCheck adjRow3510 orders3510_4546 = true := by decide +kernel
noncomputable def orders3511_4547 : Rules.Star.Rows := [[1, 2, 15, 16, 17, 18, 19], [2, 3, 4, 20, 16, 14], [6, 21, 17, 14, 15, 20], [8, 9, 22, 18, 14, 16, 21], [11, 23, 19, 14, 17, 22], [0, 1, 14, 18, 23, 13], [4, 5, 6, 16, 15], [6, 7, 8, 17, 16], [9, 10, 11, 18, 17], [11, 12, 13, 19, 18]]
theorem checkedRing3511_4547 : ReverseStar.ringCheck adjRow3511 orders3511_4547 = true := by decide +kernel
noncomputable def orders3512_4548 : Rules.Star.Rows := [[1, 2, 17, 16, 15, 19, 18], [8, 9, 19, 14, 16], [7, 8, 15, 14, 17, 20], [2, 3, 22, 20, 16, 14], [0, 1, 14, 19, 21, 13], [9, 10, 23, 21, 18, 14, 15], [5, 6, 7, 16, 17, 22], [12, 13, 18, 19, 23], [3, 4, 5, 20, 17], [10, 11, 12, 21, 19]]
theorem checkedRing3512_4548 : ReverseStar.ringCheck adjRow3512 orders3512_4548 = true := by decide +kernel
noncomputable def orders3513_4549 : Rules.Star.Rows := [[7, 18, 17, 21, 16, 15, 23], [0, 19, 20, 22, 23, 14, 16], [0, 15, 14, 21, 12, 13], [9, 10, 21, 14, 18], [7, 8, 9, 17, 14], [0, 1, 2, 20, 15], [2, 3, 22, 15, 19], [10, 11, 12, 16, 14, 17], [3, 4, 5, 23, 15, 20], [5, 6, 7, 14, 15, 22]]
theorem checkedRing3513_4549 : ReverseStar.ringCheck adjRow3513 orders3513_4549 = true := by decide +kernel
noncomputable def orders3514_4550 : Rules.Star.Rows := [[12, 16, 15, 18, 19, 20, 23], [0, 1, 17, 22, 18, 14, 16], [0, 15, 14, 12, 13], [1, 2, 3, 22, 15], [4, 5, 19, 14, 15, 22], [5, 6, 7, 20, 14, 18], [7, 8, 21, 23, 14, 19], [8, 9, 10, 23, 20], [3, 4, 18, 15, 17], [10, 11, 12, 14, 20, 21]]
theorem checkedRing3514_4550 : ReverseStar.ringCheck adjRow3514 orders3514_4550 = true := by decide +kernel
noncomputable def orders3515_4551 : Rules.Star.Rows := [[4, 5, 6, 18, 17, 16, 15], [3, 4, 14, 16, 19, 22], [13, 19, 15, 14, 17, 20], [10, 23, 20, 16, 14, 18, 21], [6, 7, 8, 21, 17, 14], [0, 1, 22, 15, 16, 13], [12, 13, 16, 17, 23], [8, 9, 10, 17, 18], [1, 2, 3, 15, 19], [10, 11, 12, 20, 17]]
theorem checkedRing3515_4551 : ReverseStar.ringCheck adjRow3515 orders3515_4551 = true := by decide +kernel
noncomputable def orders3516_4552 : Rules.Star.Rows := [[1, 2, 3, 16, 17, 18, 15], [1, 14, 18, 21, 19], [3, 4, 22, 20, 17, 14], [8, 9, 18, 14, 16, 20], [9, 10, 23, 21, 15, 14, 17], [0, 1, 15, 21, 13], [6, 7, 8, 17, 16, 22], [12, 13, 19, 15, 18, 23], [4, 5, 6, 20, 16], [10, 11, 12, 21, 18]]
theorem checkedRing3516_4552 : ReverseStar.ringCheck adjRow3516 orders3516_4552 = true := by decide +kernel
noncomputable def orders3517_4553 : Rules.Star.Rows := [[2, 3, 4, 16, 15, 20, 22], [9, 10, 21, 20, 14, 16, 17], [4, 18, 17, 15, 14], [8, 9, 15, 16, 18, 19], [4, 5, 6, 19, 17, 16], [6, 7, 8, 17, 18], [0, 22, 14, 15, 21, 23], [10, 11, 12, 23, 20, 15], [0, 1, 2, 14, 20], [0, 20, 21, 12, 13]]
theorem checkedRing3517_4553 : ReverseStar.ringCheck adjRow3517 orders3517_4553 = true := by decide +kernel
noncomputable def orders3518_4554 : Rules.Star.Rows := [[5, 6, 19, 18, 17, 16, 15], [3, 4, 5, 14, 16], [3, 15, 14, 17, 20, 22], [12, 13, 20, 16, 14, 18], [11, 12, 17, 14, 19, 21], [6, 7, 8, 23, 21, 18, 14], [0, 1, 22, 16, 17, 13], [10, 11, 18, 19, 23], [1, 2, 3, 16, 20], [8, 9, 10, 21, 19]]
theorem checkedRing3518_4554 : ReverseStar.ringCheck adjRow3518 orders3518_4554 = true := by decide +kernel
end DFlat.Cartwheel.Cover
