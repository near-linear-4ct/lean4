import HullList
namespace DFlat.Flat
open Pair
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
theorem block8 : ∀ p ∈ pairs8, PairBlocked p := certified common_ok pairs8 1047392954391034648470098498363959959100943 (by decide +kernel)
theorem block9 : ∀ p ∈ pairs9, PairBlocked p := certified common_ok pairs9 1352882614320359002232419039607790929980438 (by decide +kernel)
theorem block10 : ∀ p ∈ pairs10, PairBlocked p := certified common_ok pairs10 1614731061341112598205789485277316796137504 (by decide +kernel)
theorem block11 : ∀ p ∈ pairs11, PairBlocked p := certified common_ok pairs11 1745655201450538014993029679838578660363302 (by decide +kernel)
theorem block12 : ∀ p ∈ pairs12, PairBlocked p := certified common_ok pairs12 2051059623659806871142024515616107424666665 (by decide +kernel)
theorem block13 : ∀ p ∈ pairs13, PairBlocked p := certified common_ok pairs13 2094786074936838906234802633223557114256430 (by decide +kernel)
theorem block14 : ∀ p ∈ pairs14, PairBlocked p := certified common_ok pairs14 2094786241740645620404724247999139414564912 (by decide +kernel)
theorem block15 : ∀ p ∈ pairs15, PairBlocked p := certified common_ok pairs15 2094871478160086640738063393687298671927344 (by decide +kernel)
end DFlat.Flat
