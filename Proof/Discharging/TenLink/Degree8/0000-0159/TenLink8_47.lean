import TenBalance
import TenNet8_1504
import NineAskedPack8_47
import TenNet8_1505
import TenNet8_1506
import TenNet8_1507
import TenNet8_1508
import TenNet8_1509
import TenNet8_1510
import TenNet8_1511
import TenNet8_1512
import TenNet8_1513
import TenNet8_1514
import TenNet8_1515
import TenNet8_1516
import TenNet8_1517
import TenNet8_1518
import TenNet8_1519
import TenNet8_1520
import TenNet8_1521
import TenNet8_1522
import TenNet8_1523
import TenNet8_1524
import TenNet8_1525
import TenNet8_1526
import TenNet8_1527
import TenNet8_1528

namespace DFlat.Cartwheel.Tree
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def cluster8_47 : List (List (List Nat)) := [pack8_1504,pack8_1505,pack8_1506,pack8_1507,pack8_1508,pack8_1509,pack8_1510,pack8_1511,pack8_1512,pack8_1513,pack8_1514,pack8_1515,pack8_1516,pack8_1517,pack8_1518,pack8_1519,pack8_1520,pack8_1521,pack8_1522,pack8_1523,pack8_1524,pack8_1525,pack8_1526,pack8_1527,pack8_1528]

theorem net8_47 : ∀ w ∈ cluster8_47.flatten, Impossible w :=
    (netCons (netChecked asked8_1504 verified8_1504)
    (netCons (netChecked asked8_1505 verified8_1505)
    (netCons (netChecked asked8_1506 verified8_1506)
    (netCons (netChecked asked8_1507 verified8_1507)
    (netCons (netChecked asked8_1508 verified8_1508)
    (netCons (netChecked asked8_1509 verified8_1509)
    (netCons (netChecked asked8_1510 verified8_1510)
    (netCons (netChecked asked8_1511 verified8_1511)
    (netCons (netChecked asked8_1512 verified8_1512)
    (netCons (netChecked asked8_1513 verified8_1513)
    (netCons (netChecked asked8_1514 verified8_1514)
    (netCons (netChecked asked8_1515 verified8_1515)
    (netCons (netChecked asked8_1516 verified8_1516)
    (netCons (netChecked asked8_1517 verified8_1517)
    (netCons (netChecked asked8_1518 verified8_1518)
    (netCons (netChecked asked8_1519 verified8_1519)
    (netCons (netChecked asked8_1520 verified8_1520)
    (netCons (netChecked asked8_1521 verified8_1521)
    (netCons (netChecked asked8_1522 verified8_1522)
    (netCons (netChecked asked8_1523 verified8_1523)
    (netCons (netChecked asked8_1524 verified8_1524)
    (netCons (netChecked asked8_1525 verified8_1525)
    (netCons (netChecked asked8_1526 verified8_1526)
    (netCons (netChecked asked8_1527 verified8_1527)
    (netCons (netChecked asked8_1528 verified8_1528)
    netNil)))))))))))))))))))))))))
end DFlat.Cartwheel.Tree
