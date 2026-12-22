import HullList
namespace DFlat.Flat
open Pair
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
theorem block32 : ∀ p ∈ pairs32, PairBlocked p := certified common_ok pairs32 4145845866048855771150395777371455330764387 (by decide +kernel)
theorem block33 : ∀ p ∈ pairs33, PairBlocked p := certified common_ok pairs33 4582259500258625867446901097330856390344800 (by decide +kernel)
theorem block34 : ∀ p ∈ pairs34, PairBlocked p := certified common_ok pairs34 4756910257474064238782930588477954391331946 (by decide +kernel)
theorem block35 : ∀ p ∈ pairs35, PairBlocked p := certified common_ok pairs35 4756910423627562471539523794999783944411757 (by decide +kernel)
theorem block36 : ∀ p ∈ pairs36, PairBlocked p := certified common_ok pairs36 4800551803990884735791666686654748910737517 (by decide +kernel)
theorem block37 : ∀ p ∈ pairs37, PairBlocked p := certified common_ok pairs37 4931390540548098407205433131075381288820847 (by decide +kernel)
theorem block38 : ∀ p ∈ pairs38, PairBlocked p := certified common_ok pairs38 5193324224315350584909125267530394717707377 (by decide +kernel)
theorem block39 : ∀ p ∈ pairs39, PairBlocked p := certified common_ok pairs39 5586011240766896543506538137870838245421688 (by decide +kernel)
end DFlat.Flat
