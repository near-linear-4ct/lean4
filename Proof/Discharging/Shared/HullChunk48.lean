import HullList
namespace DFlat.Flat
open Pair
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
theorem block48 : ∀ p ∈ pairs48, PairBlocked p := certified common_ok pairs48 7462675819721760615619939918844559334395045 (by decide +kernel)
theorem block49 : ∀ p ∈ pairs49, PairBlocked p := certified common_ok pairs49 7811806860011868218627986912840786899980968 (by decide +kernel)
theorem block50 : ∀ p ∈ pairs50, PairBlocked p := certified common_ok pairs50 7811721789094985602635719329040436395862708 (by decide +kernel)
theorem block51 : ∀ p ∈ pairs51, PairBlocked p := certified common_ok pairs51 8117466994082595539781674498974393363426484 (by decide +kernel)
theorem block52 : ∀ p ∈ pairs52, PairBlocked p := certified common_ok pairs52 8597351700339459184356331162101516795737276 (by decide +kernel)
theorem block53 : ∀ p ∈ pairs53, PairBlocked p := certified common_ok pairs53 9033680263957496567739040428419182780582084 (by decide +kernel)
theorem block54 : ∀ p ∈ pairs54, PairBlocked p := certified common_ok pairs54 9251972401534352006343734441523200873569998 (by decide +kernel)
theorem block55 : ∀ p ∈ pairs55, PairBlocked p := certified common_ok pairs55 9426452850762518232822879615320672666233044 (by decide +kernel)
end DFlat.Flat
