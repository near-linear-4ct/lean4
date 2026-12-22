import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_13

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_424_0 : manyTenRequests ledger ((pack8_424.zip asks8_424).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xa59900a7a5999a25413e00a62500a625a599413d,
  0x0,
  0x0,
  0x0,
  0x913d,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xa9250000ab2629a9254100003d00ac9aa799aa3d41a9250000af8d3aa92500a551a9253d00ab26ac9aa799a925aa3d41293e0000ad8ea68d3e00000000a8262a5199a68d3d00ab2600ad8eaa3da68dab263e41a925ae2939,
  0xa6512900000000aa3d8d3aa94129a55125000000a8514126a78d00ab41a78da6512900a94100009daa3da94129a78da5512539,
  0xa6512900a5512539,
  0x0,
  0xa5510000a89942a55129250000a9512600a799a6512900000000003d3e8d91ab3900aa2da799a5512a000000003e003d8d91ab39a799a551292541,
  0xa72a512600003d0000009d000000919d3d2d00009d00009d00009d913d2641a6512900003d00009da83d4100009d00009900009d913d000000008d3e91000000008d3e919da83d4129a55125,
  0x39] = true := by decide +kernel

theorem verified8_424 : Complete ledger (pack8_424.zip asks8_424) :=
    (severalTenRequests k8_424_0
    (endOf ledger))
end DFlat.Cartwheel
