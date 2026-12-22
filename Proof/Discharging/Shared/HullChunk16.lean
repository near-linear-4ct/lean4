import HullList
namespace DFlat.Flat
open Pair
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
theorem block16 : ∀ p ∈ pairs16, PairBlocked p := certified common_ok pairs16 2007503481668124919050343915908718275878960 (by decide +kernel)
theorem block17 : ∀ p ∈ pairs17, PairBlocked p := certified common_ok pairs17 2269351761886333244791028712319285409635886 (by decide +kernel)
theorem block18 : ∀ p ∈ pairs18, PairBlocked p := certified common_ok pairs18 2312907904851580780754265814735679778744372 (by decide +kernel)
theorem block19 : ∀ p ∈ pairs19, PairBlocked p := certified common_ok pairs19 2356634521958226320240565140358143877344310 (by decide +kernel)
theorem block20 : ∀ p ∈ pairs20, PairBlocked p := certified common_ok pairs20 2662038778337245365970688775629206936383031 (by decide +kernel)
theorem block21 : ∀ p ∈ pairs21, PairBlocked p := certified common_ok pairs21 2880245845323001916971173306987721283894846 (by decide +kernel)
theorem block22 : ∀ p ∈ pairs22, PairBlocked p := certified common_ok pairs22 3054811365142904579865092921766247756236354 (by decide +kernel)
theorem block23 : ∀ p ∈ pairs23, PairBlocked p := certified common_ok pairs23 3142179362614142512511156794244235985456710 (by decide +kernel)
end DFlat.Flat
