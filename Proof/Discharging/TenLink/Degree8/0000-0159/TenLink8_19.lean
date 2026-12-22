import TenBalance
import TenNet8_608
import NineAskedPack8_19
import TenNet8_609
import TenNet8_610
import TenNet8_611
import TenNet8_612
import TenNet8_613
import TenNet8_614
import TenNet8_615
import TenNet8_616
import TenNet8_617
import TenNet8_618
import TenNet8_619
import TenNet8_620
import TenNet8_621
import TenNet8_622
import TenNet8_623
import TenNet8_624
import TenNet8_625
import TenNet8_626
import TenNet8_627
import TenNet8_628
import TenNet8_629
import TenNet8_630
import TenNet8_631
import TenNet8_632
import TenNet8_633
import TenNet8_634
import TenNet8_635
import TenNet8_636
import TenNet8_637
import TenNet8_638
import TenNet8_639

namespace DFlat.Cartwheel.Tree
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def cluster8_19 : List (List (List Nat)) := [pack8_608,pack8_609,pack8_610,pack8_611,pack8_612,pack8_613,pack8_614,pack8_615,pack8_616,pack8_617,pack8_618,pack8_619,pack8_620,pack8_621,pack8_622,pack8_623,pack8_624,pack8_625,pack8_626,pack8_627,pack8_628,pack8_629,pack8_630,pack8_631,pack8_632,pack8_633,pack8_634,pack8_635,pack8_636,pack8_637,pack8_638,pack8_639]

theorem net8_19 : ∀ w ∈ cluster8_19.flatten, Impossible w :=
    (netCons (netChecked asked8_608 verified8_608)
    (netCons (netChecked asked8_609 verified8_609)
    (netCons (netChecked asked8_610 verified8_610)
    (netCons (netChecked asked8_611 verified8_611)
    (netCons (netChecked asked8_612 verified8_612)
    (netCons (netChecked asked8_613 verified8_613)
    (netCons (netChecked asked8_614 verified8_614)
    (netCons (netChecked asked8_615 verified8_615)
    (netCons (netChecked asked8_616 verified8_616)
    (netCons (netChecked asked8_617 verified8_617)
    (netCons (netChecked asked8_618 verified8_618)
    (netCons (netChecked asked8_619 verified8_619)
    (netCons (netChecked asked8_620 verified8_620)
    (netCons (netChecked asked8_621 verified8_621)
    (netCons (netChecked asked8_622 verified8_622)
    (netCons (netChecked asked8_623 verified8_623)
    (netCons (netChecked asked8_624 verified8_624)
    (netCons (netChecked asked8_625 verified8_625)
    (netCons (netChecked asked8_626 verified8_626)
    (netCons (netChecked asked8_627 verified8_627)
    (netCons (netChecked asked8_628 verified8_628)
    (netCons (netChecked asked8_629 verified8_629)
    (netCons (netChecked asked8_630 verified8_630)
    (netCons (netChecked asked8_631 verified8_631)
    (netCons (netChecked asked8_632 verified8_632)
    (netCons (netChecked asked8_633 verified8_633)
    (netCons (netChecked asked8_634 verified8_634)
    (netCons (netChecked asked8_635 verified8_635)
    (netCons (netChecked asked8_636 verified8_636)
    (netCons (netChecked asked8_637 verified8_637)
    (netCons (netChecked asked8_638 verified8_638)
    (netCons (netChecked asked8_639 verified8_639)
    netNil))))))))))))))))))))))))))))))))
end DFlat.Cartwheel.Tree
