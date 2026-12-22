import Load
import Advance
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Wires6
noncomputable def cnv0 : Nat := routingMask% conversion 6 0
noncomputable def cnv1 : Nat := routingMask% conversion 6 1
noncomputable def cnv2 : Nat := routingMask% conversion 6 2
noncomputable def cnv3 : Nat := routingMask% conversion 6 3
noncomputable def cnv4 : Nat := routingMask% conversion 6 4
noncomputable def cnv5 : Nat := routingMask% conversion 6 5
noncomputable def cnv6 : Nat := routingMask% conversion 6 6
noncomputable def cnv7 : Nat := routingMask% conversion 6 7
noncomputable def cnv8 : Nat := routingMask% conversion 6 8
noncomputable def cnv9 : Nat := routingMask% conversion 6 9
noncomputable def cnv10 : Nat := routingMask% conversion 6 10
noncomputable def cnv11 : Nat := routingMask% conversion 6 11
noncomputable def cnv12 : Nat := routingMask% conversion 6 12
noncomputable def cnv13 : Nat := routingMask% conversion 6 13
noncomputable def cnv14 : Nat := routingMask% conversion 6 14
noncomputable def cnv : List Probe.Layer := [(128, cnv0), (64, cnv1), (32, cnv2), (16, cnv3), (8, cnv4), (4, cnv5), (2, cnv6), (1, cnv7), (2, cnv8), (4, cnv9), (8, cnv10), (16, cnv11), (32, cnv12), (64, cnv13), (128, cnv14)]
noncomputable def net0 : Nat := routingMask% permutation 6 0
noncomputable def net1 : Nat := routingMask% permutation 6 1
noncomputable def net2 : Nat := routingMask% permutation 6 2
noncomputable def net3 : Nat := routingMask% permutation 6 3
noncomputable def net4 : Nat := routingMask% permutation 6 4
noncomputable def net5 : Nat := routingMask% permutation 6 5
noncomputable def net6 : Nat := routingMask% permutation 6 6
noncomputable def net7 : Nat := routingMask% permutation 6 7
noncomputable def net8 : Nat := routingMask% permutation 6 8
noncomputable def net9 : Nat := routingMask% permutation 6 9
noncomputable def net10 : Nat := routingMask% permutation 6 10
noncomputable def net11 : Nat := routingMask% permutation 6 11
noncomputable def net12 : Nat := routingMask% permutation 6 12
noncomputable def net13 : Nat := routingMask% permutation 6 13
noncomputable def net14 : Nat := routingMask% permutation 6 14
noncomputable def net : List Probe.Layer := [(128, net0), (64, net1), (32, net2), (16, net3), (8, net4), (4, net5), (2, net6), (1, net7), (2, net8), (4, net9), (8, net10), (16, net11), (32, net12), (64, net13), (128, net14)]
noncomputable def col0_1 : Nat := routingPlane% 6 0 1
noncomputable def col1_1 : Nat := routingPlane% 6 1 1
noncomputable def col2_1 : Nat := routingPlane% 6 2 1
noncomputable def col3_1 : Nat := routingPlane% 6 3 1
noncomputable def col4_1 : Nat := routingPlane% 6 4 1
noncomputable def col5_1 : Nat := routingPlane% 6 5 1
noncomputable def col0_2 : Nat := routingPlane% 6 0 2
noncomputable def col1_2 : Nat := routingPlane% 6 1 2
noncomputable def col2_2 : Nat := routingPlane% 6 2 2
noncomputable def col3_2 : Nat := routingPlane% 6 3 2
noncomputable def col4_2 : Nat := routingPlane% 6 4 2
noncomputable def col5_2 : Nat := routingPlane% 6 5 2
noncomputable def col0 := (col0_1,col0_2)
noncomputable def col1 := (col1_1,col1_2)
noncomputable def col2 := (col2_1,col2_2)
noncomputable def col3 := (col3_1,col3_2)
noncomputable def col4 := (col4_1,col4_2)
noncomputable def col5 := (col5_1,col5_2)
noncomputable def cs := [col0, col1, col2, col3, col4, col5]
end Wires6
