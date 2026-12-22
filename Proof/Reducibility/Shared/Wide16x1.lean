import Routes16
import Snapshot
import DFlat.Generic.Interleave

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave Wires16 Routes16
namespace Wide16x1
def mask0 : Nat := snapshot% (weave 24 net0 net0)
theorem bit0 : LayerOK (8388608,net0) (16777216,mask0) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask1 : Nat := snapshot% (weave 24 net1 net1)
theorem bit1 : LayerOK (4194304,net1) (8388608,mask1) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask2 : Nat := snapshot% (weave 24 net2 net2)
theorem bit2 : LayerOK (2097152,net2) (4194304,mask2) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask3 : Nat := snapshot% (weave 24 net3 net3)
theorem bit3 : LayerOK (1048576,net3) (2097152,mask3) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask4 : Nat := snapshot% (weave 24 net4 net4)
theorem bit4 : LayerOK (524288,net4) (1048576,mask4) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask5 : Nat := snapshot% (weave 24 net5 net5)
theorem bit5 : LayerOK (262144,net5) (524288,mask5) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask6 : Nat := snapshot% (weave 24 net6 net6)
theorem bit6 : LayerOK (131072,net6) (262144,mask6) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask7 : Nat := snapshot% (weave 24 net7 net7)
theorem bit7 : LayerOK (65536,net7) (131072,mask7) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask8 : Nat := snapshot% (weave 24 net8 net8)
theorem bit8 : LayerOK (32768,net8) (65536,mask8) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask9 : Nat := snapshot% (weave 24 net9 net9)
theorem bit9 : LayerOK (16384,net9) (32768,mask9) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask10 : Nat := snapshot% (weave 24 net10 net10)
theorem bit10 : LayerOK (8192,net10) (16384,mask10) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask11 : Nat := snapshot% (weave 24 net11 net11)
theorem bit11 : LayerOK (4096,net11) (8192,mask11) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask12 : Nat := snapshot% (weave 24 net12 net12)
theorem bit12 : LayerOK (2048,net12) (4096,mask12) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask13 : Nat := snapshot% (weave 24 net13 net13)
theorem bit13 : LayerOK (1024,net13) (2048,mask13) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask14 : Nat := snapshot% (weave 24 net14 net14)
theorem bit14 : LayerOK (512,net14) (1024,mask14) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask15 : Nat := snapshot% (weave 24 net15 net15)
theorem bit15 : LayerOK (256,net15) (512,mask15) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask16 : Nat := snapshot% (weave 24 net16 net16)
theorem bit16 : LayerOK (128,net16) (256,mask16) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask17 : Nat := snapshot% (weave 24 net17 net17)
theorem bit17 : LayerOK (64,net17) (128,mask17) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask18 : Nat := snapshot% (weave 24 net18 net18)
theorem bit18 : LayerOK (32,net18) (64,mask18) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask19 : Nat := snapshot% (weave 24 net19 net19)
theorem bit19 : LayerOK (16,net19) (32,mask19) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask20 : Nat := snapshot% (weave 24 net20 net20)
theorem bit20 : LayerOK (8,net20) (16,mask20) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask21 : Nat := snapshot% (weave 24 net21 net21)
theorem bit21 : LayerOK (4,net21) (8,mask21) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask22 : Nat := snapshot% (weave 24 net22 net22)
theorem bit22 : LayerOK (2,net22) (4,mask22) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask23 : Nat := snapshot% (weave 24 net23 net23)
theorem bit23 : LayerOK (1,net23) (2,mask23) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask24 : Nat := snapshot% (weave 24 net24 net24)
theorem bit24 : LayerOK (2,net24) (4,mask24) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask25 : Nat := snapshot% (weave 24 net25 net25)
theorem bit25 : LayerOK (4,net25) (8,mask25) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask26 : Nat := snapshot% (weave 24 net26 net26)
theorem bit26 : LayerOK (8,net26) (16,mask26) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask27 : Nat := snapshot% (weave 24 net27 net27)
theorem bit27 : LayerOK (16,net27) (32,mask27) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask28 : Nat := snapshot% (weave 24 net28 net28)
theorem bit28 : LayerOK (32,net28) (64,mask28) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask29 : Nat := snapshot% (weave 24 net29 net29)
theorem bit29 : LayerOK (64,net29) (128,mask29) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask30 : Nat := snapshot% (weave 24 net30 net30)
theorem bit30 : LayerOK (128,net30) (256,mask30) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask31 : Nat := snapshot% (weave 24 net31 net31)
theorem bit31 : LayerOK (256,net31) (512,mask31) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask32 : Nat := snapshot% (weave 24 net32 net32)
theorem bit32 : LayerOK (512,net32) (1024,mask32) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask33 : Nat := snapshot% (weave 24 net33 net33)
theorem bit33 : LayerOK (1024,net33) (2048,mask33) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask34 : Nat := snapshot% (weave 24 net34 net34)
theorem bit34 : LayerOK (2048,net34) (4096,mask34) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask35 : Nat := snapshot% (weave 24 net35 net35)
theorem bit35 : LayerOK (4096,net35) (8192,mask35) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask36 : Nat := snapshot% (weave 24 net36 net36)
theorem bit36 : LayerOK (8192,net36) (16384,mask36) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask37 : Nat := snapshot% (weave 24 net37 net37)
theorem bit37 : LayerOK (16384,net37) (32768,mask37) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask38 : Nat := snapshot% (weave 24 net38 net38)
theorem bit38 : LayerOK (32768,net38) (65536,mask38) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask39 : Nat := snapshot% (weave 24 net39 net39)
theorem bit39 : LayerOK (65536,net39) (131072,mask39) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask40 : Nat := snapshot% (weave 24 net40 net40)
theorem bit40 : LayerOK (131072,net40) (262144,mask40) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask41 : Nat := snapshot% (weave 24 net41 net41)
theorem bit41 : LayerOK (262144,net41) (524288,mask41) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask42 : Nat := snapshot% (weave 24 net42 net42)
theorem bit42 : LayerOK (524288,net42) (1048576,mask42) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask43 : Nat := snapshot% (weave 24 net43 net43)
theorem bit43 : LayerOK (1048576,net43) (2097152,mask43) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask44 : Nat := snapshot% (weave 24 net44 net44)
theorem bit44 : LayerOK (2097152,net44) (4194304,mask44) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask45 : Nat := snapshot% (weave 24 net45 net45)
theorem bit45 : LayerOK (4194304,net45) (8388608,mask45) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def mask46 : Nat := snapshot% (weave 24 net46 net46)
theorem bit46 : LayerOK (8388608,net46) (16777216,mask46) :=
  layer_ok (n:=24) (by decide +kernel) (by decide +kernel)
def wires : List Probe.Layer := [(16777216,mask0),(8388608,mask1),(4194304,mask2),(2097152,mask3),(1048576,mask4),(524288,mask5),(262144,mask6),(131072,mask7),(65536,mask8),(32768,mask9),(16384,mask10),(8192,mask11),(4096,mask12),(2048,mask13),(1024,mask14),(512,mask15),(256,mask16),(128,mask17),(64,mask18),(32,mask19),(16,mask20),(8,mask21),(4,mask22),(2,mask23),(4,mask24),(8,mask25),(16,mask26),(32,mask27),(64,mask28),(128,mask29),(256,mask30),(512,mask31),(1024,mask32),(2048,mask33),(4096,mask34),(8192,mask35),(16384,mask36),(32768,mask37),(65536,mask38),(131072,mask39),(262144,mask40),(524288,mask41),(1048576,mask42),(2097152,mask43),(4194304,mask44),(8388608,mask45),(16777216,mask46)]
def dims := scale gs
theorem good : Good dims := by decide +kernel
theorem perm : disjoint wires = true := by decide +kernel
theorem mapped : Network net wires := by
  refine Network.cons bit0 ?_
  refine Network.cons bit1 ?_
  refine Network.cons bit2 ?_
  refine Network.cons bit3 ?_
  refine Network.cons bit4 ?_
  refine Network.cons bit5 ?_
  refine Network.cons bit6 ?_
  refine Network.cons bit7 ?_
  refine Network.cons bit8 ?_
  refine Network.cons bit9 ?_
  refine Network.cons bit10 ?_
  refine Network.cons bit11 ?_
  refine Network.cons bit12 ?_
  refine Network.cons bit13 ?_
  refine Network.cons bit14 ?_
  refine Network.cons bit15 ?_
  refine Network.cons bit16 ?_
  refine Network.cons bit17 ?_
  refine Network.cons bit18 ?_
  refine Network.cons bit19 ?_
  refine Network.cons bit20 ?_
  refine Network.cons bit21 ?_
  refine Network.cons bit22 ?_
  refine Network.cons bit23 ?_
  refine Network.cons bit24 ?_
  refine Network.cons bit25 ?_
  refine Network.cons bit26 ?_
  refine Network.cons bit27 ?_
  refine Network.cons bit28 ?_
  refine Network.cons bit29 ?_
  refine Network.cons bit30 ?_
  refine Network.cons bit31 ?_
  refine Network.cons bit32 ?_
  refine Network.cons bit33 ?_
  refine Network.cons bit34 ?_
  refine Network.cons bit35 ?_
  refine Network.cons bit36 ?_
  refine Network.cons bit37 ?_
  refine Network.cons bit38 ?_
  refine Network.cons bit39 ?_
  refine Network.cons bit40 ?_
  refine Network.cons bit41 ?_
  refine Network.cons bit42 ?_
  refine Network.cons bit43 ?_
  refine Network.cons bit44 ?_
  refine Network.cons bit45 ?_
  refine Network.cons bit46 ?_
  exact Network.nil
#print axioms mapped
end Wide16x1
