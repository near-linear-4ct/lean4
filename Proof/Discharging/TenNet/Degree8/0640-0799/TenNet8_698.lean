import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_21

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_698_0 : manyTenRequests ledger ((pack8_698.zip asks8_698).drop 0) [
  0x0,
  0x0,
  0xa699254200000000a88e3d91390000003e910000a7913e00a7913d398da599000000aa3d3991000000003d3e91a9398da5992541,
  0x3e9d00009900009d913d000000008d3e910000003900003900a5398d3e91000000008d3e91269d0000008d91000000a79a0026398da699000099000099a58d390000a58d3926919d3d41,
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
  0xa581413d39,
  0x0,
  0xaa2599420000b725ae99428d3e39000000a8998d3a0000a942990000b34225b0998ea58d393d000000b18d9aa6993e000000ab9a2500ad81ab9aac258d3aa6993d0000a699250000b48100b481b28e259aa69900a781b725b19aa6998d3e00ab9ab62500000000b8262ab5298235ab9aaf81b6258ea58da6993d3941,
  0xa5358100a781a63d8d39,
  0x0,
  0x0,
  0xa5992541,
  0x39,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_698 : Complete ledger (pack8_698.zip asks8_698) :=
    (severalTenRequests k8_698_0
    (endOf ledger))
end DFlat.Cartwheel
