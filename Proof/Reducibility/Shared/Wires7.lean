import Load
import Advance
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Wires7
noncomputable def cnv0 : Nat := routingMask% conversion 7 0
noncomputable def cnv1 : Nat := routingMask% conversion 7 1
noncomputable def cnv2 : Nat := routingMask% conversion 7 2
noncomputable def cnv3 : Nat := routingMask% conversion 7 3
noncomputable def cnv4 : Nat := routingMask% conversion 7 4
noncomputable def cnv5 : Nat := routingMask% conversion 7 5
noncomputable def cnv6 : Nat := routingMask% conversion 7 6
noncomputable def cnv7 : Nat := routingMask% conversion 7 7
noncomputable def cnv8 : Nat := routingMask% conversion 7 8
noncomputable def cnv9 : Nat := routingMask% conversion 7 9
noncomputable def cnv10 : Nat := routingMask% conversion 7 10
noncomputable def cnv11 : Nat := routingMask% conversion 7 11
noncomputable def cnv12 : Nat := routingMask% conversion 7 12
noncomputable def cnv13 : Nat := routingMask% conversion 7 13
noncomputable def cnv14 : Nat := routingMask% conversion 7 14
noncomputable def cnv15 : Nat := routingMask% conversion 7 15
noncomputable def cnv16 : Nat := routingMask% conversion 7 16
noncomputable def cnv17 : Nat := routingMask% conversion 7 17
noncomputable def cnv18 : Nat := routingMask% conversion 7 18
noncomputable def cnv : List Probe.Layer := [(512, cnv0), (256, cnv1), (128, cnv2), (64, cnv3), (32, cnv4), (16, cnv5), (8, cnv6), (4, cnv7), (2, cnv8), (1, cnv9), (2, cnv10), (4, cnv11), (8, cnv12), (16, cnv13), (32, cnv14), (64, cnv15), (128, cnv16), (256, cnv17), (512, cnv18)]
noncomputable def net0 : Nat := routingMask% permutation 7 0
noncomputable def net1 : Nat := routingMask% permutation 7 1
noncomputable def net2 : Nat := routingMask% permutation 7 2
noncomputable def net3 : Nat := routingMask% permutation 7 3
noncomputable def net4 : Nat := routingMask% permutation 7 4
noncomputable def net5 : Nat := routingMask% permutation 7 5
noncomputable def net6 : Nat := routingMask% permutation 7 6
noncomputable def net7 : Nat := routingMask% permutation 7 7
noncomputable def net8 : Nat := routingMask% permutation 7 8
noncomputable def net9 : Nat := routingMask% permutation 7 9
noncomputable def net10 : Nat := routingMask% permutation 7 10
noncomputable def net11 : Nat := routingMask% permutation 7 11
noncomputable def net12 : Nat := routingMask% permutation 7 12
noncomputable def net13 : Nat := routingMask% permutation 7 13
noncomputable def net14 : Nat := routingMask% permutation 7 14
noncomputable def net15 : Nat := routingMask% permutation 7 15
noncomputable def net16 : Nat := routingMask% permutation 7 16
noncomputable def net17 : Nat := routingMask% permutation 7 17
noncomputable def net18 : Nat := routingMask% permutation 7 18
noncomputable def net : List Probe.Layer := [(512, net0), (256, net1), (128, net2), (64, net3), (32, net4), (16, net5), (8, net6), (4, net7), (2, net8), (1, net9), (2, net10), (4, net11), (8, net12), (16, net13), (32, net14), (64, net15), (128, net16), (256, net17), (512, net18)]
noncomputable def col0_1 : Nat := routingPlane% 7 0 1
noncomputable def col1_1 : Nat := routingPlane% 7 1 1
noncomputable def col2_1 : Nat := routingPlane% 7 2 1
noncomputable def col3_1 : Nat := routingPlane% 7 3 1
noncomputable def col4_1 : Nat := routingPlane% 7 4 1
noncomputable def col5_1 : Nat := routingPlane% 7 5 1
noncomputable def col6_1 : Nat := routingPlane% 7 6 1
noncomputable def col0_2 : Nat := routingPlane% 7 0 2
noncomputable def col1_2 : Nat := routingPlane% 7 1 2
noncomputable def col2_2 : Nat := routingPlane% 7 2 2
noncomputable def col3_2 : Nat := routingPlane% 7 3 2
noncomputable def col4_2 : Nat := routingPlane% 7 4 2
noncomputable def col5_2 : Nat := routingPlane% 7 5 2
noncomputable def col6_2 : Nat := routingPlane% 7 6 2
noncomputable def col0 := (col0_1,col0_2)
noncomputable def col1 := (col1_1,col1_2)
noncomputable def col2 := (col2_1,col2_2)
noncomputable def col3 := (col3_1,col3_2)
noncomputable def col4 := (col4_1,col4_2)
noncomputable def col5 := (col5_1,col5_2)
noncomputable def col6 := (col6_1,col6_2)
noncomputable def cs := [col0, col1, col2, col3, col4, col5, col6]
end Wires7
