import Routes14
import Snapshot
import DFlat.Generic.Interleave

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave Wires14 Routes14
namespace Wide14x1
def mask0 : Nat := snapshot% (weave 21 net0 net0)
theorem bit0 : LayerOK (1048576,net0) (2097152,mask0) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask1 : Nat := snapshot% (weave 21 net1 net1)
theorem bit1 : LayerOK (524288,net1) (1048576,mask1) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask2 : Nat := snapshot% (weave 21 net2 net2)
theorem bit2 : LayerOK (262144,net2) (524288,mask2) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask3 : Nat := snapshot% (weave 21 net3 net3)
theorem bit3 : LayerOK (131072,net3) (262144,mask3) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask4 : Nat := snapshot% (weave 21 net4 net4)
theorem bit4 : LayerOK (65536,net4) (131072,mask4) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask5 : Nat := snapshot% (weave 21 net5 net5)
theorem bit5 : LayerOK (32768,net5) (65536,mask5) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask6 : Nat := snapshot% (weave 21 net6 net6)
theorem bit6 : LayerOK (16384,net6) (32768,mask6) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask7 : Nat := snapshot% (weave 21 net7 net7)
theorem bit7 : LayerOK (8192,net7) (16384,mask7) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask8 : Nat := snapshot% (weave 21 net8 net8)
theorem bit8 : LayerOK (4096,net8) (8192,mask8) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask9 : Nat := snapshot% (weave 21 net9 net9)
theorem bit9 : LayerOK (2048,net9) (4096,mask9) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask10 : Nat := snapshot% (weave 21 net10 net10)
theorem bit10 : LayerOK (1024,net10) (2048,mask10) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask11 : Nat := snapshot% (weave 21 net11 net11)
theorem bit11 : LayerOK (512,net11) (1024,mask11) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask12 : Nat := snapshot% (weave 21 net12 net12)
theorem bit12 : LayerOK (256,net12) (512,mask12) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask13 : Nat := snapshot% (weave 21 net13 net13)
theorem bit13 : LayerOK (128,net13) (256,mask13) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask14 : Nat := snapshot% (weave 21 net14 net14)
theorem bit14 : LayerOK (64,net14) (128,mask14) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask15 : Nat := snapshot% (weave 21 net15 net15)
theorem bit15 : LayerOK (32,net15) (64,mask15) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask16 : Nat := snapshot% (weave 21 net16 net16)
theorem bit16 : LayerOK (16,net16) (32,mask16) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask17 : Nat := snapshot% (weave 21 net17 net17)
theorem bit17 : LayerOK (8,net17) (16,mask17) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask18 : Nat := snapshot% (weave 21 net18 net18)
theorem bit18 : LayerOK (4,net18) (8,mask18) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask19 : Nat := snapshot% (weave 21 net19 net19)
theorem bit19 : LayerOK (2,net19) (4,mask19) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask20 : Nat := snapshot% (weave 21 net20 net20)
theorem bit20 : LayerOK (1,net20) (2,mask20) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask21 : Nat := snapshot% (weave 21 net21 net21)
theorem bit21 : LayerOK (2,net21) (4,mask21) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask22 : Nat := snapshot% (weave 21 net22 net22)
theorem bit22 : LayerOK (4,net22) (8,mask22) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask23 : Nat := snapshot% (weave 21 net23 net23)
theorem bit23 : LayerOK (8,net23) (16,mask23) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask24 : Nat := snapshot% (weave 21 net24 net24)
theorem bit24 : LayerOK (16,net24) (32,mask24) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask25 : Nat := snapshot% (weave 21 net25 net25)
theorem bit25 : LayerOK (32,net25) (64,mask25) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask26 : Nat := snapshot% (weave 21 net26 net26)
theorem bit26 : LayerOK (64,net26) (128,mask26) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask27 : Nat := snapshot% (weave 21 net27 net27)
theorem bit27 : LayerOK (128,net27) (256,mask27) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask28 : Nat := snapshot% (weave 21 net28 net28)
theorem bit28 : LayerOK (256,net28) (512,mask28) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask29 : Nat := snapshot% (weave 21 net29 net29)
theorem bit29 : LayerOK (512,net29) (1024,mask29) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask30 : Nat := snapshot% (weave 21 net30 net30)
theorem bit30 : LayerOK (1024,net30) (2048,mask30) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask31 : Nat := snapshot% (weave 21 net31 net31)
theorem bit31 : LayerOK (2048,net31) (4096,mask31) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask32 : Nat := snapshot% (weave 21 net32 net32)
theorem bit32 : LayerOK (4096,net32) (8192,mask32) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask33 : Nat := snapshot% (weave 21 net33 net33)
theorem bit33 : LayerOK (8192,net33) (16384,mask33) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask34 : Nat := snapshot% (weave 21 net34 net34)
theorem bit34 : LayerOK (16384,net34) (32768,mask34) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask35 : Nat := snapshot% (weave 21 net35 net35)
theorem bit35 : LayerOK (32768,net35) (65536,mask35) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask36 : Nat := snapshot% (weave 21 net36 net36)
theorem bit36 : LayerOK (65536,net36) (131072,mask36) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask37 : Nat := snapshot% (weave 21 net37 net37)
theorem bit37 : LayerOK (131072,net37) (262144,mask37) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask38 : Nat := snapshot% (weave 21 net38 net38)
theorem bit38 : LayerOK (262144,net38) (524288,mask38) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask39 : Nat := snapshot% (weave 21 net39 net39)
theorem bit39 : LayerOK (524288,net39) (1048576,mask39) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask40 : Nat := snapshot% (weave 21 net40 net40)
theorem bit40 : LayerOK (1048576,net40) (2097152,mask40) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def wires : List Probe.Layer := [(2097152,mask0),(1048576,mask1),(524288,mask2),(262144,mask3),(131072,mask4),(65536,mask5),(32768,mask6),(16384,mask7),(8192,mask8),(4096,mask9),(2048,mask10),(1024,mask11),(512,mask12),(256,mask13),(128,mask14),(64,mask15),(32,mask16),(16,mask17),(8,mask18),(4,mask19),(2,mask20),(4,mask21),(8,mask22),(16,mask23),(32,mask24),(64,mask25),(128,mask26),(256,mask27),(512,mask28),(1024,mask29),(2048,mask30),(4096,mask31),(8192,mask32),(16384,mask33),(32768,mask34),(65536,mask35),(131072,mask36),(262144,mask37),(524288,mask38),(1048576,mask39),(2097152,mask40)]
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
  exact Network.nil
#print axioms mapped
end Wide14x1
