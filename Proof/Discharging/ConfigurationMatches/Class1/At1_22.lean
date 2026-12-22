import PassOne
import StageCache
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block1_2112 : Stage tree1 (((pool1).drop 2112).take 48) ((end1.drop 686).take 10) := checkedCached 0x555555055555577757757757055800055500555555005550 (by decide +kernel)
theorem block1_2160 : Stage tree1 (((pool1).drop 2160).take 48) ((end1.drop 696).take 10) := checkedCached 0x44804488888088500887770088877707788800555665555 (by decide +kernel)
end DFlat.Flat
