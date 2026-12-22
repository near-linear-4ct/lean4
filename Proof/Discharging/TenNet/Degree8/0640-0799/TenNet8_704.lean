import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_22

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_704_0 : manyTenRequests ledger ((pack8_704.zip asks8_704).drop 0) [
  0x0,
  0x3d009941,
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
  0xa5993e410000a599413d,
  0x0,
  0x0,
  0x0,
  0x9941,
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
  0xa9992542000000a8752500a875a9259942393600a5750000008d91000000003d8d912500a73da575a92599420000b4913eaf3da5750000af3daa8d91a57500003d00af3daa8d91a5752500b33e00b33e8da73da9259942393500000000003e8d910000b13d91b28da8753936a69900000000003d3e8d910000b63d91ad8d0000b13d91ad8da8753639a6992500b03d0000b53e91b03d8d00b03d00a57500ae3e8db03d9125a6990000000000005155262aac298daf3d00b43eaa8daf3d91a575ab25a699393541] = true := by decide +kernel

theorem verified8_704 : Complete ledger (pack8_704.zip asks8_704) :=
    (severalTenRequests k8_704_0
    (endOf ledger))
end DFlat.Cartwheel
