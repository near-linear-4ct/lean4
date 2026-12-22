import PassOne
import StageCache
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block1_1248 : Stage tree1 (((pool1).drop 1248).take 48) ((end1.drop 402).take 24) := checkedCached 0x650556555054055066550500000004440000054440000000 (by decide +kernel)
theorem block1_1296 : Stage tree1 (((pool1).drop 1296).take 48) ((end1.drop 426).take 14) := checkedCached 0x333333777753003350707070704444400756707770677000 (by decide +kernel)
end DFlat.Flat
