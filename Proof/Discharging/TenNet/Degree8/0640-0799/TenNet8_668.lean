import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_20

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_668_0 : manyTenRequests ledger ((pack8_668.zip asks8_668).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xa63d813a36250000a5810000a93da84182a581253639000000a73a812500a58100aa42a93da841a581253935,
  0x3d390000003d3935000000a53d390000a53d39354125,
  0x0,
  0xb08d3e35390000a935393d000000a6993500a69900a581a699b08d3539000000ad8d3aa699350000af8136a699a935393d3e41000000aa423e0000aa42ae8d3e3539000000ad8d3a35ac393d000000a78d3a3da839ab354125,
  0xa581353900000000a841813a35000000a64181360000a74182a581353925,
  0x0,
  0x0,
  0x3d81a539354125,
  0x823525368d39,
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
  0x0,
  0x0,
  0xa5999a25413e000000a59925413d] = true := by decide +kernel

theorem verified8_668 : Complete ledger (pack8_668.zip asks8_668) :=
    (severalTenRequests k8_668_0
    (endOf ledger))
end DFlat.Cartwheel
