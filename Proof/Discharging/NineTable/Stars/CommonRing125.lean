import ReverseStar
import AdjProbeRows125
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders8024_1465 : Rules.Star.Rows := [[0, 15, 14, 16, 13, 17, 5, 18, 20, 19], [7, 17, 12, 16, 8], [9, 16, 12, 15, 22], [0, 11, 22, 14, 12], [8, 13, 12, 14, 9], [5, 12, 13, 7, 6], [3, 20, 12, 5, 4], [0, 12, 20, 21, 1], [3, 21, 19, 12, 18], [1, 19, 20, 3, 2], [9, 14, 15, 11, 10]]
theorem checkedRing8024_1465 : ReverseStar.ringCheck adjRow8024 orders8024_1465 = true := by decide +kernel
noncomputable def orders8025_1466 : Rules.Star.Rows := [[0, 15, 14, 16, 13, 17, 5, 18, 20, 19], [8, 22, 17, 12, 16], [9, 16, 12, 15, 10], [0, 11, 10, 14, 12], [8, 13, 12, 14, 9], [5, 12, 13, 22, 6], [3, 20, 12, 5, 4], [0, 12, 20, 21, 1], [3, 21, 19, 12, 18], [1, 19, 20, 3, 2], [6, 17, 13, 8, 7]]
theorem checkedRing8025_1466 : ReverseStar.ringCheck adjRow8025 orders8025_1466 = true := by decide +kernel
noncomputable def orders8026_1467 : Rules.Star.Rows := [[2, 3, 4, 13, 14, 15, 16, 17, 18, 19], [4, 5, 6, 14, 12], [6, 7, 15, 12, 13], [7, 8, 16, 12, 14], [8, 9, 10, 17, 12, 15], [10, 11, 18, 12, 16], [0, 19, 12, 17, 11], [0, 1, 2, 12, 18]]
theorem checkedRing8026_1467 : ReverseStar.ringCheck adjRow8026 orders8026_1467 = true := by decide +kernel
noncomputable def orders8027_1468 : Rules.Star.Rows := [[6, 7, 13, 17, 16, 18, 14, 15, 19, 20], [7, 8, 9, 17, 12], [0, 1, 15, 12, 18], [1, 2, 19, 12, 14], [10, 11, 18, 12, 17], [9, 10, 16, 12, 13], [0, 14, 12, 16, 11], [2, 3, 4, 20, 12, 15], [4, 5, 6, 12, 19]]
theorem checkedRing8027_1468 : ReverseStar.ringCheck adjRow8027 orders8027_1468 = true := by decide +kernel
noncomputable def orders8028_1469 : Rules.Star.Rows := [[0, 1, 2, 19, 13, 14, 15, 16, 17, 18], [6, 14, 12, 19, 20], [6, 7, 15, 12, 13], [7, 8, 16, 12, 14], [8, 9, 17, 12, 15], [9, 10, 18, 12, 16], [0, 12, 17, 10, 11], [2, 3, 4, 20, 13, 12], [4, 5, 6, 13, 19]]
theorem checkedRing8028_1469 : ReverseStar.ringCheck adjRow8028 orders8028_1469 = true := by decide +kernel
noncomputable def orders8029_1470 : Rules.Star.Rows := [[7, 8, 9, 18, 17, 16, 15, 14, 19, 13], [5, 6, 7, 12, 19], [2, 20, 19, 12, 15], [1, 2, 14, 12, 16], [0, 1, 15, 12, 17], [0, 16, 12, 18, 21], [9, 10, 21, 17, 12], [4, 5, 13, 12, 14, 20], [2, 3, 4, 19, 14], [0, 17, 18, 10, 11]]
theorem checkedRing8029_1470 : ReverseStar.ringCheck adjRow8029 orders8029_1470 = true := by decide +kernel
noncomputable def orders8030_1471 : Rules.Star.Rows := [[0, 17, 16, 21, 15, 7, 14, 18, 19, 20], [7, 8, 9, 18, 13], [6, 7, 13, 21, 22], [2, 23, 21, 13, 17], [0, 1, 2, 16, 13], [9, 10, 19, 13, 14], [10, 11, 20, 13, 18], [0, 13, 19, 11, 12], [4, 22, 15, 13, 16, 23], [4, 5, 6, 15, 21], [2, 3, 4, 21, 16]]
theorem checkedRing8030_1471 : ReverseStar.ringCheck adjRow8030 orders8030_1471 = true := by decide +kernel
noncomputable def orders8031_1472 : Rules.Star.Rows := [[4, 14, 15, 16, 9, 21, 20, 19, 18, 22], [4, 5, 6, 15, 13], [6, 17, 16, 13, 14], [8, 9, 13, 15, 17], [6, 7, 8, 16, 15], [0, 23, 22, 13, 19], [0, 18, 13, 20, 12], [11, 12, 19, 13, 21], [9, 10, 11, 20, 13], [2, 3, 4, 13, 18, 23], [0, 1, 2, 22, 18]]
theorem checkedRing8031_1472 : ReverseStar.ringCheck adjRow8031 orders8031_1472 = true := by decide +kernel
noncomputable def orders8032_1473 : Rules.Star.Rows := [[2, 18, 17, 16, 15, 19, 8, 14, 20, 21], [7, 23, 20, 13, 8], [11, 24, 19, 13, 16], [11, 15, 13, 17, 12], [0, 12, 16, 13, 18], [0, 17, 13, 2, 1], [8, 13, 15, 24, 9], [5, 22, 21, 13, 14, 23], [2, 13, 20, 22, 3], [3, 21, 20, 5, 4], [5, 20, 14, 7, 6], [9, 19, 15, 11, 10]]
theorem checkedRing8032_1473 : ReverseStar.ringCheck adjRow8032 orders8032_1473 = true := by decide +kernel
noncomputable def orders8033_1474 : Rules.Star.Rows := [[2, 14, 17, 15, 22, 16, 7, 20, 19, 18], [0, 17, 13, 2, 1], [12, 23, 22, 13, 17], [7, 13, 22, 24, 8], [0, 12, 15, 13, 14], [2, 13, 19, 4, 3], [4, 18, 13, 20, 21], [6, 21, 19, 13, 7], [4, 19, 20, 6, 5], [10, 24, 16, 13, 15, 23], [10, 22, 15, 12, 11], [8, 16, 22, 10, 9]]
theorem checkedRing8033_1474 : ReverseStar.ringCheck adjRow8033 orders8033_1474 = true := by decide +kernel
noncomputable def orders8034_1475 : Rules.Star.Rows := [[0, 14, 15, 16, 17, 6, 21, 20, 19, 22], [0, 1, 2, 15, 13], [2, 18, 16, 13, 14], [4, 17, 13, 15, 18], [4, 5, 6, 13, 16], [2, 3, 4, 16, 15], [9, 23, 22, 13, 20], [9, 19, 13, 21, 24], [6, 7, 24, 20, 13], [0, 13, 19, 23, 11, 12], [9, 10, 11, 22, 19], [7, 8, 9, 20, 21]]
theorem checkedRing8034_1475 : ReverseStar.ringCheck adjRow8034 orders8034_1475 = true := by decide +kernel
noncomputable def orders8035_1476 : Rules.Star.Rows := [[1, 2, 3, 14, 15, 16, 17, 18, 19, 20], [3, 4, 5, 15, 13], [5, 6, 16, 13, 14], [6, 7, 17, 13, 15], [7, 8, 18, 13, 16], [8, 9, 19, 13, 17], [9, 10, 21, 20, 13, 18], [0, 1, 13, 19, 21, 12], [10, 11, 12, 20, 19]]
theorem checkedRing8035_1476 : ReverseStar.ringCheck adjRow8035 orders8035_1476 = true := by decide +kernel
noncomputable def orders8036_1477 : Rules.Star.Rows := [[0, 1, 2, 14, 15, 16, 17, 18, 19, 20], [2, 3, 4, 15, 13], [4, 5, 16, 13, 14], [5, 6, 17, 13, 15], [6, 7, 18, 13, 16], [7, 8, 9, 19, 13, 17], [9, 21, 20, 13, 18], [0, 13, 19, 21, 11, 12], [9, 10, 11, 20, 19]]
theorem checkedRing8036_1477 : ReverseStar.ringCheck adjRow8036 orders8036_1477 = true := by decide +kernel
noncomputable def orders8037_1478 : Rules.Star.Rows := [[2, 3, 20, 18, 16, 14, 15, 17, 19, 21], [7, 8, 9, 15, 13, 16], [9, 10, 11, 17, 13, 14], [6, 7, 14, 13, 18], [11, 12, 19, 13, 15], [5, 6, 16, 13, 20], [0, 21, 13, 17, 12], [3, 4, 5, 18, 13], [0, 1, 2, 13, 19]]
theorem checkedRing8037_1478 : ReverseStar.ringCheck adjRow8037 orders8037_1478 = true := by decide +kernel
noncomputable def orders8038_1479 : Rules.Star.Rows := [[0, 1, 2, 14, 15, 16, 17, 18, 19, 20], [2, 3, 4, 15, 13], [4, 5, 16, 13, 14], [5, 6, 7, 17, 13, 15], [7, 21, 18, 13, 16], [9, 10, 19, 13, 17, 21], [10, 11, 20, 13, 18], [0, 13, 19, 11, 12], [7, 8, 9, 18, 17]]
theorem checkedRing8038_1479 : ReverseStar.ringCheck adjRow8038 orders8038_1479 = true := by decide +kernel
noncomputable def orders8039_1480 : Rules.Star.Rows := [[7, 8, 9, 13, 14, 18, 15, 16, 19, 17], [9, 10, 11, 14, 12], [0, 18, 12, 13, 11], [1, 21, 16, 12, 18], [12, 15, 21, 20, 19], [5, 6, 7, 12, 19], [0, 1, 15, 12, 14], [4, 5, 17, 12, 16, 20], [2, 3, 4, 19, 16, 21], [1, 2, 20, 16, 15]]
theorem checkedRing8039_1480 : ReverseStar.ringCheck adjRow8039 orders8039_1480 = true := by decide +kernel
noncomputable def orders8040_1481 : Rules.Star.Rows := [[0, 1, 2, 19, 13, 14, 15, 16, 17, 18], [12, 19, 21, 20, 14], [7, 15, 12, 13, 20], [7, 8, 16, 12, 14], [8, 9, 17, 12, 15], [9, 10, 18, 12, 16], [0, 12, 17, 10, 11], [2, 3, 4, 21, 13, 12], [6, 7, 14, 13, 21], [4, 5, 6, 20, 13, 19]]
theorem checkedRing8040_1481 : ReverseStar.ringCheck adjRow8040 orders8040_1481 = true := by decide +kernel
noncomputable def orders8041_1482 : Rules.Star.Rows := [[0, 14, 22, 15, 16, 17, 18, 20, 19, 21], [0, 1, 2, 22, 13], [3, 4, 5, 16, 13, 22], [5, 6, 17, 13, 15], [6, 7, 18, 13, 16], [7, 8, 20, 13, 17], [10, 11, 21, 13, 20], [8, 9, 10, 19, 13, 18], [0, 13, 19, 11, 12], [2, 3, 15, 13, 14]]
theorem checkedRing8041_1482 : ReverseStar.ringCheck adjRow8041 orders8041_1482 = true := by decide +kernel
noncomputable def orders8042_1483 : Rules.Star.Rows := [[7, 8, 19, 20, 18, 17, 16, 15, 21, 14], [5, 6, 7, 13, 21], [2, 22, 21, 13, 16], [1, 2, 15, 13, 17], [0, 1, 16, 13, 18], [0, 17, 13, 20, 12], [8, 9, 10, 20, 13], [10, 11, 12, 18, 13, 19], [4, 5, 14, 13, 15, 22], [2, 3, 4, 21, 15]]
theorem checkedRing8042_1483 : ReverseStar.ringCheck adjRow8042 orders8042_1483 = true := by decide +kernel
noncomputable def orders8043_1484 : Rules.Star.Rows := [[0, 1, 2, 20, 19, 18, 17, 16, 15, 14], [0, 13, 15, 11, 12], [10, 11, 14, 13, 16], [9, 10, 15, 13, 17, 22], [7, 22, 16, 13, 18], [6, 7, 17, 13, 19], [6, 18, 13, 20, 21], [2, 3, 4, 21, 19, 13], [4, 5, 6, 19, 20], [7, 8, 9, 16, 17]]
theorem checkedRing8043_1484 : ReverseStar.ringCheck adjRow8043 orders8043_1484 = true := by decide +kernel
noncomputable def orders8044_1485 : Rules.Star.Rows := [[0, 12, 11, 14, 15, 16, 18, 19, 20, 21], [9, 15, 13, 11, 10], [8, 17, 16, 13, 14, 9], [6, 18, 13, 15, 17], [6, 16, 15, 8, 7], [5, 19, 13, 16, 6], [4, 20, 13, 18, 5], [3, 22, 21, 13, 19, 4], [0, 13, 20, 22, 1], [1, 21, 20, 3, 2]]
theorem checkedRing8044_1485 : ReverseStar.ringCheck adjRow8044 orders8044_1485 = true := by decide +kernel
noncomputable def orders8045_1486 : Rules.Star.Rows := [[8, 9, 21, 20, 16, 15, 14, 18, 17, 19], [1, 2, 22, 18, 13, 15], [0, 1, 14, 13, 16], [0, 15, 13, 20, 12], [4, 5, 6, 19, 13, 18], [4, 17, 13, 14, 22], [6, 7, 8, 13, 17], [11, 12, 16, 13, 21], [9, 10, 11, 20, 13], [2, 3, 4, 18, 14]]
theorem checkedRing8045_1486 : ReverseStar.ringCheck adjRow8045 orders8045_1486 = true := by decide +kernel
noncomputable def orders8046_1487 : Rules.Star.Rows := [[9, 18, 21, 17, 22, 16, 15, 20, 14, 19], [11, 19, 13, 20, 12], [0, 20, 13, 16, 2, 1], [2, 15, 13, 22, 3], [5, 22, 13, 21, 6], [7, 21, 13, 9, 8], [9, 13, 14, 11, 10], [0, 12, 14, 13, 15], [6, 17, 13, 18, 7], [3, 16, 13, 17, 5, 4]]
theorem checkedRing8046_1487 : ReverseStar.ringCheck adjRow8046 orders8046_1487 = true := by decide +kernel
noncomputable def orders8047_1488 : Rules.Star.Rows := [[8, 18, 21, 17, 22, 16, 15, 20, 14, 19], [10, 19, 13, 20, 11], [0, 20, 13, 16, 1], [1, 15, 13, 22, 2], [4, 22, 13, 21, 5], [6, 21, 13, 8, 7], [8, 13, 14, 10, 9], [0, 12, 11, 14, 13, 15], [5, 17, 13, 18, 6], [2, 16, 13, 17, 4, 3]]
theorem checkedRing8047_1488 : ReverseStar.ringCheck adjRow8047 orders8047_1488 = true := by decide +kernel
noncomputable def orders8048_1489 : Rules.Star.Rows := [[6, 7, 18, 17, 16, 14, 15, 19, 20, 21], [0, 15, 13, 16, 12], [0, 22, 19, 13, 14], [11, 12, 14, 13, 17], [9, 10, 11, 16, 13, 18], [7, 8, 9, 17, 13], [2, 3, 20, 13, 15, 22], [3, 4, 21, 13, 19], [4, 5, 6, 13, 20], [0, 1, 2, 19, 15]]
theorem checkedRing8048_1489 : ReverseStar.ringCheck adjRow8048 orders8048_1489 = true := by decide +kernel
noncomputable def orders8049_1490 : Rules.Star.Rows := [[6, 18, 20, 16, 15, 19, 14, 17, 21, 22], [11, 17, 13, 19, 12], [0, 19, 13, 16, 1], [1, 15, 13, 20, 2], [10, 21, 13, 14, 11], [4, 20, 13, 6, 5], [0, 12, 14, 13, 15], [2, 16, 13, 18, 4, 3], [8, 22, 13, 17, 10, 9], [6, 13, 21, 8, 7]]
theorem checkedRing8049_1490 : ReverseStar.ringCheck adjRow8049 orders8049_1490 = true := by decide +kernel
noncomputable def orders8050_1491 : Rules.Star.Rows := [[0, 18, 17, 14, 19, 21, 20, 15, 16, 22], [4, 5, 19, 13, 17], [9, 10, 16, 13, 20], [10, 11, 22, 13, 15], [2, 3, 4, 14, 13, 18], [0, 1, 2, 17, 13], [5, 6, 7, 21, 13, 14], [8, 9, 15, 13, 21], [7, 8, 20, 13, 19], [0, 13, 16, 11, 12]]
theorem checkedRing8050_1491 : ReverseStar.ringCheck adjRow8050 orders8050_1491 = true := by decide +kernel
noncomputable def orders8051_1492 : Rules.Star.Rows := [[7, 8, 9, 19, 18, 17, 16, 15, 20, 14], [5, 6, 7, 13, 20], [2, 21, 20, 13, 16], [1, 2, 15, 13, 17], [0, 1, 16, 13, 18], [0, 17, 13, 19, 22], [9, 10, 11, 22, 18, 13], [4, 5, 14, 13, 15, 21], [2, 3, 4, 20, 15], [0, 18, 19, 11, 12]]
theorem checkedRing8051_1492 : ReverseStar.ringCheck adjRow8051 orders8051_1492 = true := by decide +kernel
noncomputable def orders8052_1493 : Rules.Star.Rows := [[3, 4, 20, 18, 16, 14, 15, 17, 19, 22], [9, 10, 15, 13, 16], [10, 11, 17, 13, 14], [8, 9, 14, 13, 18], [11, 12, 19, 13, 15], [7, 8, 16, 13, 20, 21], [0, 23, 22, 13, 17, 12], [4, 5, 21, 18, 13], [5, 6, 7, 18, 20], [2, 3, 13, 19, 23], [0, 1, 2, 22, 19]]
theorem checkedRing8052_1493 : ReverseStar.ringCheck adjRow8052 orders8052_1493 = true := by decide +kernel
noncomputable def orders8053_1494 : Rules.Star.Rows := [[3, 17, 16, 15, 18, 19, 12, 23, 21, 22], [8, 9, 18, 14, 16, 20], [5, 6, 20, 15, 14, 17], [3, 4, 5, 16, 14], [9, 10, 19, 14, 15], [10, 11, 12, 14, 18], [6, 7, 8, 15, 16], [0, 24, 22, 14, 23], [2, 3, 14, 21, 24], [0, 21, 14, 12, 13], [0, 1, 2, 22, 21]]
theorem checkedRing8053_1494 : ReverseStar.ringCheck adjRow8053 orders8053_1494 = true := by decide +kernel
noncomputable def orders8054_1495 : Rules.Star.Rows := [[5, 15, 14, 9, 19, 18, 17, 22, 20, 23], [8, 9, 13, 15, 16], [5, 6, 16, 14, 13], [6, 7, 8, 14, 15], [0, 22, 13, 18, 12], [11, 12, 17, 13, 19], [9, 10, 11, 18, 13], [13, 22, 21, 24, 23], [1, 2, 24, 20, 22], [0, 1, 21, 20, 13, 17], [3, 4, 5, 13, 20, 24], [2, 3, 23, 20, 21]]
theorem checkedRing8054_1495 : ReverseStar.ringCheck adjRow8054 orders8054_1495 = true := by decide +kernel
noncomputable def orders8055_1496 : Rules.Star.Rows := [[2, 18, 15, 14, 16, 8, 20, 21, 22, 23], [10, 16, 13, 15, 17], [13, 18, 19, 17, 14], [8, 13, 14, 10, 9], [10, 14, 15, 19, 11], [0, 19, 15, 13, 2, 1], [0, 12, 11, 17, 15, 18], [7, 24, 21, 13, 8], [5, 22, 13, 20, 24], [4, 23, 13, 21, 5], [2, 13, 22, 4, 3], [5, 21, 20, 7, 6]]
theorem checkedRing8055_1496 : ReverseStar.ringCheck adjRow8055 orders8055_1496 = true := by decide +kernel
noncomputable def orders8056_1497 : Rules.Star.Rows := [[0, 14, 16, 17, 18, 19, 7, 23, 15, 21], [0, 1, 2, 16, 13], [13, 23, 24, 22, 21], [2, 3, 17, 13, 14], [3, 4, 18, 13, 16], [4, 20, 19, 13, 17], [6, 7, 13, 18, 20], [4, 5, 6, 19, 18], [0, 13, 15, 22, 11, 12], [10, 11, 21, 15, 24], [7, 8, 9, 24, 15, 13], [9, 10, 22, 15, 23]]
theorem checkedRing8056_1497 : ReverseStar.ringCheck adjRow8056 orders8056_1497 = true := by decide +kernel
noncomputable def orders8057_1498 : Rules.Star.Rows := [[5, 15, 14, 16, 19, 12, 23, 22, 20, 21], [7, 8, 17, 16, 13, 15], [5, 6, 7, 14, 13], [13, 14, 17, 18, 19], [8, 9, 18, 16, 14], [9, 10, 19, 16, 17], [10, 11, 12, 13, 16, 18], [2, 3, 21, 13, 22], [3, 4, 5, 13, 20], [2, 20, 13, 23, 24], [0, 24, 22, 13, 12], [0, 1, 2, 22, 23]]
theorem checkedRing8057_1498 : ReverseStar.ringCheck adjRow8057 orders8057_1498 = true := by decide +kernel
noncomputable def orders8058_1499 : Rules.Star.Rows := [[0, 14, 15, 16, 17, 18, 19, 9, 23, 22], [0, 1, 2, 15, 13], [2, 3, 20, 16, 13, 14], [13, 15, 20, 21, 17], [5, 6, 18, 13, 16, 21], [6, 7, 19, 13, 17], [7, 8, 9, 13, 18], [3, 4, 21, 16, 15], [4, 5, 17, 16, 20], [0, 13, 23, 24, 12], [9, 10, 24, 22, 13], [10, 11, 12, 22, 23]]
theorem checkedRing8058_1499 : ReverseStar.ringCheck adjRow8058 orders8058_1499 = true := by decide +kernel
noncomputable def orders8059_1500 : Rules.Star.Rows := [[0, 20, 19, 18, 17, 6, 15, 14, 16, 22], [13, 15, 23, 25, 16], [6, 7, 23, 14, 13], [10, 24, 22, 13, 14, 25], [4, 5, 6, 13, 18], [4, 17, 13, 19, 21], [2, 21, 18, 13, 20], [0, 1, 2, 19, 13], [2, 3, 4, 18, 19], [0, 13, 16, 24, 12], [7, 8, 25, 14, 15], [10, 11, 12, 22, 16], [8, 9, 10, 16, 14, 23]]
theorem checkedRing8059_1500 : ReverseStar.ringCheck adjRow8059 orders8059_1500 = true := by decide +kernel
noncomputable def orders8060_1501 : Rules.Star.Rows := [[0, 16, 15, 17, 18, 19, 6, 23, 26, 22], [11, 20, 17, 14, 16, 21], [0, 13, 21, 15, 14], [9, 18, 14, 15, 20], [8, 19, 14, 17, 9], [6, 14, 18, 8, 7], [9, 17, 15, 11, 10], [11, 15, 16, 13, 12], [0, 14, 26, 25, 1], [5, 24, 26, 14, 6], [3, 26, 23, 5, 4], [1, 22, 26, 3, 2], [3, 25, 22, 14, 23, 24]]
theorem checkedRing8060_1501 : ReverseStar.ringCheck adjRow8060 orders8060_1501 = true := by decide +kernel
noncomputable def orders8061_1502 : Rules.Star.Rows := [[5, 6, 7, 20, 15, 14, 16, 17, 18, 19], [13, 15, 21, 22, 16], [9, 10, 21, 14, 13, 20], [0, 1, 17, 13, 14, 22], [1, 2, 18, 13, 16], [2, 3, 19, 13, 17], [3, 4, 5, 13, 18], [7, 8, 9, 15, 13], [10, 11, 12, 22, 14, 15], [0, 16, 14, 21, 12]]
theorem checkedRing8061_1502 : ReverseStar.ringCheck adjRow8061 orders8061_1502 = true := by decide +kernel
noncomputable def orders8062_1503 : Rules.Star.Rows := [[0, 1, 2, 22, 19, 14, 15, 16, 17, 18], [6, 7, 15, 13, 19, 20], [7, 8, 9, 16, 13, 14], [9, 10, 17, 13, 15], [10, 11, 18, 13, 16], [0, 13, 17, 11, 12], [13, 22, 21, 20, 14], [5, 6, 14, 19, 21], [4, 5, 20, 19, 22], [2, 3, 4, 21, 19, 13]]
theorem checkedRing8062_1503 : ReverseStar.ringCheck adjRow8062 orders8062_1503 = true := by decide +kernel
noncomputable def orders8063_1504 : Rules.Star.Rows := [[8, 9, 10, 14, 15, 19, 16, 17, 20, 18], [10, 11, 12, 15, 13], [0, 19, 13, 14, 12], [2, 22, 17, 13, 19], [13, 16, 22, 21, 20], [6, 7, 8, 13, 20], [0, 1, 2, 16, 13, 15], [5, 6, 18, 13, 17, 21], [3, 4, 5, 20, 17, 22], [2, 3, 21, 17, 16]]
theorem checkedRing8063_1504 : ReverseStar.ringCheck adjRow8063 orders8063_1504 = true := by decide +kernel
noncomputable def orders8000_1505 : Rules.Star.Rows := [[9, 21, 19, 17, 16, 18, 20, 22, 25], [0, 1, 2, 18, 15, 17, 23], [15, 19, 24, 23, 16], [2, 3, 20, 15, 16], [11, 12, 13, 24, 17, 15, 21], [3, 4, 5, 27, 22, 15, 18], [9, 10, 11, 19, 15], [15, 20, 27, 26, 25], [0, 16, 17, 24, 14], [13, 14, 23, 17, 19], [8, 9, 15, 22, 26], [7, 8, 25, 22, 27], [5, 6, 7, 26, 22, 20]]
theorem checkedRing8000_1505 : ReverseStar.ringCheck adjRow8000 orders8000_1505 = true := by decide +kernel
noncomputable def orders8001_1506 : Rules.Star.Rows := [[3, 25, 17, 19, 16, 20, 18, 27, 28], [10, 11, 21, 20, 15, 19, 24], [6, 7, 23, 19, 15, 25, 26], [0, 27, 15, 20, 22, 13, 14], [15, 17, 23, 24, 16], [15, 16, 21, 22, 18], [11, 12, 22, 20, 16], [12, 13, 18, 20, 21], [7, 8, 24, 19, 17], [8, 9, 10, 16, 19, 23], [3, 4, 26, 17, 15], [4, 5, 6, 17, 25], [0, 1, 28, 15, 18], [1, 2, 3, 15, 27]]
theorem checkedRing8001_1506 : ReverseStar.ringCheck adjRow8001 orders8001_1506 = true := by decide +kernel
noncomputable def orders8003_1507 : Rules.Star.Rows := [[0, 1, 17, 16, 15, 14, 19, 18, 12], [5, 6, 19, 13, 15], [4, 5, 14, 13, 16], [3, 4, 15, 13, 17], [1, 2, 3, 16, 13], [11, 12, 13, 19, 20], [6, 7, 8, 21, 20, 18, 13, 14], [10, 11, 18, 19, 21], [8, 9, 10, 20, 19]]
theorem checkedRing8003_1507 : ReverseStar.ringCheck adjRow8003 orders8003_1507 = true := by decide +kernel
noncomputable def orders8004_1508 : Rules.Star.Rows := [[10, 11, 16, 14, 15, 17, 18, 19, 20], [0, 1, 15, 13, 16], [1, 2, 17, 13, 14], [0, 14, 13, 11, 12], [2, 3, 18, 13, 15], [3, 22, 19, 13, 17], [5, 6, 7, 21, 20, 13, 18, 22], [9, 10, 13, 19, 21], [7, 8, 9, 20, 19], [3, 4, 5, 19, 18]]
theorem checkedRing8004_1508 : ReverseStar.ringCheck adjRow8004 orders8004_1508 = true := by decide +kernel
noncomputable def orders8005_1509 : Rules.Star.Rows := [[0, 1, 2, 17, 16, 14, 15, 20], [7, 8, 23, 22, 15, 13, 16, 19, 18], [13, 14, 22, 21, 20], [4, 19, 14, 13, 17], [2, 3, 4, 16, 13], [5, 6, 7, 14, 19], [4, 5, 18, 14, 16], [0, 13, 15, 21, 12], [11, 12, 20, 15, 22], [10, 11, 21, 15, 14, 23], [8, 9, 10, 22, 14]]
theorem checkedRing8005_1509 : ReverseStar.ringCheck adjRow8005 orders8005_1509 = true := by decide +kernel
noncomputable def orders8008_1510 : Rules.Star.Rows := [[9, 10, 11, 16, 15, 14, 19, 22], [2, 3, 4, 23, 21, 19, 13, 15, 18], [13, 16, 17, 18, 14], [11, 12, 17, 15, 13], [0, 18, 15, 16, 12], [0, 1, 2, 14, 15, 17], [13, 14, 21, 20, 22], [7, 8, 22, 19, 21], [6, 7, 20, 19, 14, 23], [8, 9, 13, 19, 20], [4, 5, 6, 21, 14]]
theorem checkedRing8008_1510 : ReverseStar.ringCheck adjRow8008 orders8008_1510 = true := by decide +kernel
noncomputable def orders8014_1511 : Rules.Star.Rows := [[7, 8, 24, 23, 19, 18, 15, 16, 17], [1, 2, 3, 22, 16, 14, 18, 20], [5, 17, 14, 15, 22], [5, 6, 7, 14, 16], [14, 19, 21, 20, 15], [13, 21, 18, 14, 23, 26], [0, 1, 15, 18, 21], [0, 20, 18, 19, 13], [3, 4, 5, 16, 15], [11, 26, 19, 14, 24, 25], [8, 9, 25, 23, 14], [9, 10, 11, 23, 24], [11, 12, 13, 19, 23]]
theorem checkedRing8014_1511 : ReverseStar.ringCheck adjRow8014 orders8014_1511 = true := by decide +kernel
noncomputable def orders8017_1512 : Rules.Star.Rows := [[0, 1, 2, 23, 20, 18, 15, 16, 25], [8, 9, 10, 17, 16, 14, 18, 19], [14, 15, 17, 24, 25], [10, 11, 24, 16, 15], [6, 19, 15, 14, 20, 21], [6, 7, 8, 15, 18], [14, 23, 22, 21, 18], [5, 6, 18, 20, 22], [4, 5, 21, 20, 23], [2, 3, 4, 22, 20, 14], [11, 12, 25, 16, 17], [0, 14, 16, 24, 12, 13]]
theorem checkedRing8017_1512 : ReverseStar.ringCheck adjRow8017 orders8017_1512 = true := by decide +kernel
noncomputable def orders8021_1513 : Rules.Star.Rows := [[7, 8, 25, 24, 20, 19, 16, 17, 18], [1, 2, 3, 23, 17, 15, 19, 21], [5, 18, 15, 16, 23], [5, 6, 7, 15, 17], [15, 20, 22, 21, 16], [14, 22, 19, 15, 24, 27], [0, 1, 16, 19, 22], [0, 21, 19, 20, 14], [3, 4, 5, 17, 16], [12, 27, 20, 15, 25, 26], [8, 9, 10, 26, 24, 15], [10, 11, 12, 24, 25], [12, 13, 14, 20, 24]]
theorem checkedRing8021_1513 : ReverseStar.ringCheck adjRow8021 orders8021_1513 = true := by decide +kernel
noncomputable def orders8022_1514 : Rules.Star.Rows := [[0, 13, 12, 22, 21, 16, 17, 15, 20], [3, 24, 20, 14, 17, 18, 23, 25], [7, 19, 17, 14, 21, 9, 8], [14, 16, 19, 18, 15], [6, 23, 15, 17, 19], [6, 18, 17, 16, 7], [0, 14, 15, 24, 1], [9, 16, 14, 22, 10], [10, 21, 14, 12, 11], [5, 25, 15, 18, 6], [1, 20, 15, 3, 2], [3, 15, 23, 5, 4]]
theorem checkedRing8022_1514 : ReverseStar.ringCheck adjRow8022 orders8022_1514 = true := by decide +kernel
noncomputable def orders8023_1515 : Rules.Star.Rows := [[0, 13, 12, 21, 20, 15, 17, 16, 24], [7, 18, 17, 14, 20, 23, 8], [3, 25, 24, 14, 17, 19, 26, 4], [14, 15, 18, 19, 16], [6, 19, 17, 15, 7], [6, 26, 16, 17, 18], [14, 21, 22, 23, 15], [11, 22, 20, 14, 12], [10, 23, 20, 21, 11], [8, 15, 20, 22, 10, 9], [0, 14, 16, 25, 1], [1, 24, 16, 3, 2], [4, 16, 19, 6, 5]]
theorem checkedRing8023_1515 : ReverseStar.ringCheck adjRow8023 orders8023_1515 = true := by decide +kernel
end DFlat.Cartwheel.Cover
