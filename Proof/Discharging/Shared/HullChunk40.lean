import HullList
namespace DFlat.Flat
open Pair
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
theorem block40 : ∀ p ∈ pairs40, PairBlocked p := certified common_ok pairs40 5629737858199338205302611471141896045527681 (by decide +kernel)
theorem block41 : ∀ p ∈ pairs41, PairBlocked p := certified common_ok pairs41 5717532206847657099304822541410889294742657 (by decide +kernel)
theorem block42 : ∀ p ∈ pairs42, PairBlocked p := certified common_ok pairs42 6022508780217837630948341533176917120059523 (by decide +kernel)
theorem block43 : ∀ p ∈ pairs43, PairBlocked p := certified common_ok pairs43 5935568631586959396909006328630608258209419 (by decide +kernel)
theorem block44 : ∀ p ∈ pairs44, PairBlocked p := certified common_ok pairs44 6240546871045540574797102547360656692417160 (by decide +kernel)
theorem block45 : ∀ p ∈ pairs45, PairBlocked p := certified common_ok pairs45 6458924245368258310914795388153607033004688 (by decide +kernel)
theorem block46 : ∀ p ∈ pairs46, PairBlocked p := certified common_ok pairs46 6851696832171378492839996427733697852157588 (by decide +kernel)
theorem block47 : ∀ p ∈ pairs47, PairBlocked p := certified common_ok pairs47 7113630182656170876036933270526708334542495 (by decide +kernel)
end DFlat.Flat
