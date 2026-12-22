import HullList
namespace DFlat.Flat
open Pair
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
theorem block24 : ∀ p ∈ pairs24, PairBlocked p := certified common_ok pairs24 3622149305939481791893113184229069736943182 (by decide +kernel)
theorem block25 : ∀ p ∈ pairs25, PairBlocked p := certified common_ok pairs25 3709517303082393281860139572573886147765843 (by decide +kernel)
theorem block26 : ∀ p ∈ pairs26, PairBlocked p := certified common_ok pairs26 3709602540477930228223362320859842192124502 (by decide +kernel)
theorem block27 : ∀ p ∈ pairs27, PairBlocked p := certified common_ok pairs27 3709517303082393281860158055417263328373333 (by decide +kernel)
theorem block28 : ∀ p ∈ pairs28, PairBlocked p := certified common_ok pairs28 3709517303083028349945468726358629802618455 (by decide +kernel)
theorem block29 : ∀ p ∈ pairs29, PairBlocked p := certified common_ok pairs29 3709517469235892754974632945021177728117333 (by decide +kernel)
theorem block30 : ∀ p ∈ pairs30, PairBlocked p := certified common_ok pairs30 3883997585506756520088193121994819218221653 (by decide +kernel)
theorem block31 : ∀ p ∈ pairs31, PairBlocked p := certified common_ok pairs31 4276769840004146649160387505526580785492569 (by decide +kernel)
end DFlat.Flat
