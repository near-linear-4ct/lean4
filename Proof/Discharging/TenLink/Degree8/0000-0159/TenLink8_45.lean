import TenBalance
import TenNet8_1440
import NineAskedPack8_45
import TenNet8_1441
import TenNet8_1442
import TenNet8_1443
import TenNet8_1444
import TenNet8_1445
import TenNet8_1446
import TenNet8_1447
import TenNet8_1448
import TenNet8_1449
import TenNet8_1450
import TenNet8_1451
import TenNet8_1452
import TenNet8_1453
import TenNet8_1454
import TenNet8_1455
import TenNet8_1456
import TenNet8_1457
import TenNet8_1458
import TenNet8_1459
import TenNet8_1460
import TenNet8_1461
import TenNet8_1462
import TenNet8_1463
import TenNet8_1464
import TenNet8_1465
import TenNet8_1466
import TenNet8_1467
import TenNet8_1468
import TenNet8_1469
import TenNet8_1470
import TenNet8_1471

namespace DFlat.Cartwheel.Tree
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def cluster8_45 : List (List (List Nat)) := [pack8_1440,pack8_1441,pack8_1442,pack8_1443,pack8_1444,pack8_1445,pack8_1446,pack8_1447,pack8_1448,pack8_1449,pack8_1450,pack8_1451,pack8_1452,pack8_1453,pack8_1454,pack8_1455,pack8_1456,pack8_1457,pack8_1458,pack8_1459,pack8_1460,pack8_1461,pack8_1462,pack8_1463,pack8_1464,pack8_1465,pack8_1466,pack8_1467,pack8_1468,pack8_1469,pack8_1470,pack8_1471]

theorem net8_45 : ∀ w ∈ cluster8_45.flatten, Impossible w :=
    (netCons (netChecked asked8_1440 verified8_1440)
    (netCons (netChecked asked8_1441 verified8_1441)
    (netCons (netChecked asked8_1442 verified8_1442)
    (netCons (netChecked asked8_1443 verified8_1443)
    (netCons (netChecked asked8_1444 verified8_1444)
    (netCons (netChecked asked8_1445 verified8_1445)
    (netCons (netChecked asked8_1446 verified8_1446)
    (netCons (netChecked asked8_1447 verified8_1447)
    (netCons (netChecked asked8_1448 verified8_1448)
    (netCons (netChecked asked8_1449 verified8_1449)
    (netCons (netChecked asked8_1450 verified8_1450)
    (netCons (netChecked asked8_1451 verified8_1451)
    (netCons (netChecked asked8_1452 verified8_1452)
    (netCons (netChecked asked8_1453 verified8_1453)
    (netCons (netChecked asked8_1454 verified8_1454)
    (netCons (netChecked asked8_1455 verified8_1455)
    (netCons (netChecked asked8_1456 verified8_1456)
    (netCons (netChecked asked8_1457 verified8_1457)
    (netCons (netChecked asked8_1458 verified8_1458)
    (netCons (netChecked asked8_1459 verified8_1459)
    (netCons (netChecked asked8_1460 verified8_1460)
    (netCons (netChecked asked8_1461 verified8_1461)
    (netCons (netChecked asked8_1462 verified8_1462)
    (netCons (netChecked asked8_1463 verified8_1463)
    (netCons (netChecked asked8_1464 verified8_1464)
    (netCons (netChecked asked8_1465 verified8_1465)
    (netCons (netChecked asked8_1466 verified8_1466)
    (netCons (netChecked asked8_1467 verified8_1467)
    (netCons (netChecked asked8_1468 verified8_1468)
    (netCons (netChecked asked8_1469 verified8_1469)
    (netCons (netChecked asked8_1470 verified8_1470)
    (netCons (netChecked asked8_1471 verified8_1471)
    netNil))))))))))))))))))))))))))))))))
end DFlat.Cartwheel.Tree
