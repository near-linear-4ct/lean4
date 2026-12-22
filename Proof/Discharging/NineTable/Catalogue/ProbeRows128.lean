import FastCatalogue
namespace DFlat.Cartwheel.Cover
open Structure AllD
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def probeRow8192 : ProbeRow := checkedRow 8192 Bench.D8192.D8192.patch ((15, 0), [(15, 1), (15, 2), (24, 2), (24, 3), (24, 4), (21, 4), (21, 5), (25, 5), (25, 6), (25, 7), (22, 7), (22, 8), (22, 9), (20, 9), (23, 9), (23, 10), (26, 10), (26, 11), (26, 12), (16, 12), (16, 13), (17, 13), (17, 14), (17, 0)]) rfl rfl
end DFlat.Cartwheel.Cover
