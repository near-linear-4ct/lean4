import Routes13
import Snapshot
import DFlat.Generic.Interleave

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave Wires13 Routes13
namespace Wide13x1
def mask0 : Nat := snapshot% (weave 19 net0 net0)
theorem bit0 : LayerOK (262144,net0) (524288,mask0) :=
  layer_ok (n:=19) (by decide +kernel) (by decide +kernel)
def mask1 : Nat := snapshot% (weave 19 net1 net1)
theorem bit1 : LayerOK (131072,net1) (262144,mask1) :=
  layer_ok (n:=19) (by decide +kernel) (by decide +kernel)
def mask2 : Nat := snapshot% (weave 19 net2 net2)
theorem bit2 : LayerOK (65536,net2) (131072,mask2) :=
  layer_ok (n:=19) (by decide +kernel) (by decide +kernel)
def mask3 : Nat := snapshot% (weave 19 net3 net3)
theorem bit3 : LayerOK (32768,net3) (65536,mask3) :=
  layer_ok (n:=19) (by decide +kernel) (by decide +kernel)
def mask4 : Nat := snapshot% (weave 19 net4 net4)
theorem bit4 : LayerOK (16384,net4) (32768,mask4) :=
  layer_ok (n:=19) (by decide +kernel) (by decide +kernel)
def mask5 : Nat := snapshot% (weave 19 net5 net5)
theorem bit5 : LayerOK (8192,net5) (16384,mask5) :=
  layer_ok (n:=19) (by decide +kernel) (by decide +kernel)
def mask6 : Nat := snapshot% (weave 19 net6 net6)
theorem bit6 : LayerOK (4096,net6) (8192,mask6) :=
  layer_ok (n:=19) (by decide +kernel) (by decide +kernel)
def mask7 : Nat := snapshot% (weave 19 net7 net7)
theorem bit7 : LayerOK (2048,net7) (4096,mask7) :=
  layer_ok (n:=19) (by decide +kernel) (by decide +kernel)
def mask8 : Nat := snapshot% (weave 19 net8 net8)
theorem bit8 : LayerOK (1024,net8) (2048,mask8) :=
  layer_ok (n:=19) (by decide +kernel) (by decide +kernel)
def mask9 : Nat := snapshot% (weave 19 net9 net9)
theorem bit9 : LayerOK (512,net9) (1024,mask9) :=
  layer_ok (n:=19) (by decide +kernel) (by decide +kernel)
def mask10 : Nat := snapshot% (weave 19 net10 net10)
theorem bit10 : LayerOK (256,net10) (512,mask10) :=
  layer_ok (n:=19) (by decide +kernel) (by decide +kernel)
def mask11 : Nat := snapshot% (weave 19 net11 net11)
theorem bit11 : LayerOK (128,net11) (256,mask11) :=
  layer_ok (n:=19) (by decide +kernel) (by decide +kernel)
def mask12 : Nat := snapshot% (weave 19 net12 net12)
theorem bit12 : LayerOK (64,net12) (128,mask12) :=
  layer_ok (n:=19) (by decide +kernel) (by decide +kernel)
def mask13 : Nat := snapshot% (weave 19 net13 net13)
theorem bit13 : LayerOK (32,net13) (64,mask13) :=
  layer_ok (n:=19) (by decide +kernel) (by decide +kernel)
def mask14 : Nat := snapshot% (weave 19 net14 net14)
theorem bit14 : LayerOK (16,net14) (32,mask14) :=
  layer_ok (n:=19) (by decide +kernel) (by decide +kernel)
def mask15 : Nat := snapshot% (weave 19 net15 net15)
theorem bit15 : LayerOK (8,net15) (16,mask15) :=
  layer_ok (n:=19) (by decide +kernel) (by decide +kernel)
def mask16 : Nat := snapshot% (weave 19 net16 net16)
theorem bit16 : LayerOK (4,net16) (8,mask16) :=
  layer_ok (n:=19) (by decide +kernel) (by decide +kernel)
def mask17 : Nat := snapshot% (weave 19 net17 net17)
theorem bit17 : LayerOK (2,net17) (4,mask17) :=
  layer_ok (n:=19) (by decide +kernel) (by decide +kernel)
def mask18 : Nat := snapshot% (weave 19 net18 net18)
theorem bit18 : LayerOK (1,net18) (2,mask18) :=
  layer_ok (n:=19) (by decide +kernel) (by decide +kernel)
def mask19 : Nat := snapshot% (weave 19 net19 net19)
theorem bit19 : LayerOK (2,net19) (4,mask19) :=
  layer_ok (n:=19) (by decide +kernel) (by decide +kernel)
def mask20 : Nat := snapshot% (weave 19 net20 net20)
theorem bit20 : LayerOK (4,net20) (8,mask20) :=
  layer_ok (n:=19) (by decide +kernel) (by decide +kernel)
def mask21 : Nat := snapshot% (weave 19 net21 net21)
theorem bit21 : LayerOK (8,net21) (16,mask21) :=
  layer_ok (n:=19) (by decide +kernel) (by decide +kernel)
def mask22 : Nat := snapshot% (weave 19 net22 net22)
theorem bit22 : LayerOK (16,net22) (32,mask22) :=
  layer_ok (n:=19) (by decide +kernel) (by decide +kernel)
def mask23 : Nat := snapshot% (weave 19 net23 net23)
theorem bit23 : LayerOK (32,net23) (64,mask23) :=
  layer_ok (n:=19) (by decide +kernel) (by decide +kernel)
def mask24 : Nat := snapshot% (weave 19 net24 net24)
theorem bit24 : LayerOK (64,net24) (128,mask24) :=
  layer_ok (n:=19) (by decide +kernel) (by decide +kernel)
def mask25 : Nat := snapshot% (weave 19 net25 net25)
theorem bit25 : LayerOK (128,net25) (256,mask25) :=
  layer_ok (n:=19) (by decide +kernel) (by decide +kernel)
def mask26 : Nat := snapshot% (weave 19 net26 net26)
theorem bit26 : LayerOK (256,net26) (512,mask26) :=
  layer_ok (n:=19) (by decide +kernel) (by decide +kernel)
def mask27 : Nat := snapshot% (weave 19 net27 net27)
theorem bit27 : LayerOK (512,net27) (1024,mask27) :=
  layer_ok (n:=19) (by decide +kernel) (by decide +kernel)
def mask28 : Nat := snapshot% (weave 19 net28 net28)
theorem bit28 : LayerOK (1024,net28) (2048,mask28) :=
  layer_ok (n:=19) (by decide +kernel) (by decide +kernel)
def mask29 : Nat := snapshot% (weave 19 net29 net29)
theorem bit29 : LayerOK (2048,net29) (4096,mask29) :=
  layer_ok (n:=19) (by decide +kernel) (by decide +kernel)
def mask30 : Nat := snapshot% (weave 19 net30 net30)
theorem bit30 : LayerOK (4096,net30) (8192,mask30) :=
  layer_ok (n:=19) (by decide +kernel) (by decide +kernel)
def mask31 : Nat := snapshot% (weave 19 net31 net31)
theorem bit31 : LayerOK (8192,net31) (16384,mask31) :=
  layer_ok (n:=19) (by decide +kernel) (by decide +kernel)
def mask32 : Nat := snapshot% (weave 19 net32 net32)
theorem bit32 : LayerOK (16384,net32) (32768,mask32) :=
  layer_ok (n:=19) (by decide +kernel) (by decide +kernel)
def mask33 : Nat := snapshot% (weave 19 net33 net33)
theorem bit33 : LayerOK (32768,net33) (65536,mask33) :=
  layer_ok (n:=19) (by decide +kernel) (by decide +kernel)
def mask34 : Nat := snapshot% (weave 19 net34 net34)
theorem bit34 : LayerOK (65536,net34) (131072,mask34) :=
  layer_ok (n:=19) (by decide +kernel) (by decide +kernel)
def mask35 : Nat := snapshot% (weave 19 net35 net35)
theorem bit35 : LayerOK (131072,net35) (262144,mask35) :=
  layer_ok (n:=19) (by decide +kernel) (by decide +kernel)
def mask36 : Nat := snapshot% (weave 19 net36 net36)
theorem bit36 : LayerOK (262144,net36) (524288,mask36) :=
  layer_ok (n:=19) (by decide +kernel) (by decide +kernel)
def wires : List Probe.Layer := [(524288,mask0),(262144,mask1),(131072,mask2),(65536,mask3),(32768,mask4),(16384,mask5),(8192,mask6),(4096,mask7),(2048,mask8),(1024,mask9),(512,mask10),(256,mask11),(128,mask12),(64,mask13),(32,mask14),(16,mask15),(8,mask16),(4,mask17),(2,mask18),(4,mask19),(8,mask20),(16,mask21),(32,mask22),(64,mask23),(128,mask24),(256,mask25),(512,mask26),(1024,mask27),(2048,mask28),(4096,mask29),(8192,mask30),(16384,mask31),(32768,mask32),(65536,mask33),(131072,mask34),(262144,mask35),(524288,mask36)]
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
  exact Network.nil
#print axioms mapped
end Wide13x1
