import HullList
namespace DFlat.Flat
open Pair
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
theorem block0 : ∀ p ∈ pairs0, PairBlocked p := certified common_ok pairs0 174565520144418733409249655354030484094976 (by decide +kernel)
theorem block1 : ∀ p ∈ pairs1, PairBlocked p := certified common_ok pairs1 43641380036267171462692841784720419455489 (by decide +kernel)
theorem block2 : ∀ p ∈ pairs2, PairBlocked p := certified common_ok pairs2 43641380036263457642575021778452419183617 (by decide +kernel)
theorem block3 : ∀ p ∈ pairs3, PairBlocked p := certified common_ok pairs3 43897091247413431529365326403098015959557 (by decide +kernel)
theorem block4 : ∀ p ∈ pairs4, PairBlocked p := certified common_ok pairs4 392687183255986483536671501581305006785025 (by decide +kernel)
theorem block5 : ∀ p ∈ pairs5, PairBlocked p := certified common_ok pairs5 349131040290107602998602243016090034638856 (by decide +kernel)
theorem block6 : ∀ p ∈ pairs6, PairBlocked p := certified common_ok pairs6 480225487735856656101930502586289551839240 (by decide +kernel)
theorem block7 : ∀ p ∈ pairs7, PairBlocked p := certified common_ok pairs7 610723609296540802400398099728412594411019 (by decide +kernel)
end DFlat.Flat
