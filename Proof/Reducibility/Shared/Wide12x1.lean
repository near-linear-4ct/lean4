import Routes12
import Snapshot
import DFlat.Generic.Interleave

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave Wires12 Routes12
namespace Wide12x1
def mask0 : Nat := snapshot% (weave 18 net0 net0)
theorem bit0 : LayerOK (131072,net0) (262144,mask0) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask1 : Nat := snapshot% (weave 18 net1 net1)
theorem bit1 : LayerOK (65536,net1) (131072,mask1) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask2 : Nat := snapshot% (weave 18 net2 net2)
theorem bit2 : LayerOK (32768,net2) (65536,mask2) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask3 : Nat := snapshot% (weave 18 net3 net3)
theorem bit3 : LayerOK (16384,net3) (32768,mask3) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask4 : Nat := snapshot% (weave 18 net4 net4)
theorem bit4 : LayerOK (8192,net4) (16384,mask4) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask5 : Nat := snapshot% (weave 18 net5 net5)
theorem bit5 : LayerOK (4096,net5) (8192,mask5) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask6 : Nat := snapshot% (weave 18 net6 net6)
theorem bit6 : LayerOK (2048,net6) (4096,mask6) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask7 : Nat := snapshot% (weave 18 net7 net7)
theorem bit7 : LayerOK (1024,net7) (2048,mask7) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask8 : Nat := snapshot% (weave 18 net8 net8)
theorem bit8 : LayerOK (512,net8) (1024,mask8) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask9 : Nat := snapshot% (weave 18 net9 net9)
theorem bit9 : LayerOK (256,net9) (512,mask9) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask10 : Nat := snapshot% (weave 18 net10 net10)
theorem bit10 : LayerOK (128,net10) (256,mask10) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask11 : Nat := snapshot% (weave 18 net11 net11)
theorem bit11 : LayerOK (64,net11) (128,mask11) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask12 : Nat := snapshot% (weave 18 net12 net12)
theorem bit12 : LayerOK (32,net12) (64,mask12) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask13 : Nat := snapshot% (weave 18 net13 net13)
theorem bit13 : LayerOK (16,net13) (32,mask13) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask14 : Nat := snapshot% (weave 18 net14 net14)
theorem bit14 : LayerOK (8,net14) (16,mask14) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask15 : Nat := snapshot% (weave 18 net15 net15)
theorem bit15 : LayerOK (4,net15) (8,mask15) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask16 : Nat := snapshot% (weave 18 net16 net16)
theorem bit16 : LayerOK (2,net16) (4,mask16) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask17 : Nat := snapshot% (weave 18 net17 net17)
theorem bit17 : LayerOK (1,net17) (2,mask17) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask18 : Nat := snapshot% (weave 18 net18 net18)
theorem bit18 : LayerOK (2,net18) (4,mask18) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask19 : Nat := snapshot% (weave 18 net19 net19)
theorem bit19 : LayerOK (4,net19) (8,mask19) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask20 : Nat := snapshot% (weave 18 net20 net20)
theorem bit20 : LayerOK (8,net20) (16,mask20) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask21 : Nat := snapshot% (weave 18 net21 net21)
theorem bit21 : LayerOK (16,net21) (32,mask21) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask22 : Nat := snapshot% (weave 18 net22 net22)
theorem bit22 : LayerOK (32,net22) (64,mask22) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask23 : Nat := snapshot% (weave 18 net23 net23)
theorem bit23 : LayerOK (64,net23) (128,mask23) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask24 : Nat := snapshot% (weave 18 net24 net24)
theorem bit24 : LayerOK (128,net24) (256,mask24) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask25 : Nat := snapshot% (weave 18 net25 net25)
theorem bit25 : LayerOK (256,net25) (512,mask25) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask26 : Nat := snapshot% (weave 18 net26 net26)
theorem bit26 : LayerOK (512,net26) (1024,mask26) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask27 : Nat := snapshot% (weave 18 net27 net27)
theorem bit27 : LayerOK (1024,net27) (2048,mask27) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask28 : Nat := snapshot% (weave 18 net28 net28)
theorem bit28 : LayerOK (2048,net28) (4096,mask28) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask29 : Nat := snapshot% (weave 18 net29 net29)
theorem bit29 : LayerOK (4096,net29) (8192,mask29) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask30 : Nat := snapshot% (weave 18 net30 net30)
theorem bit30 : LayerOK (8192,net30) (16384,mask30) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask31 : Nat := snapshot% (weave 18 net31 net31)
theorem bit31 : LayerOK (16384,net31) (32768,mask31) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask32 : Nat := snapshot% (weave 18 net32 net32)
theorem bit32 : LayerOK (32768,net32) (65536,mask32) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask33 : Nat := snapshot% (weave 18 net33 net33)
theorem bit33 : LayerOK (65536,net33) (131072,mask33) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask34 : Nat := snapshot% (weave 18 net34 net34)
theorem bit34 : LayerOK (131072,net34) (262144,mask34) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def wires : List Probe.Layer := [(262144,mask0),(131072,mask1),(65536,mask2),(32768,mask3),(16384,mask4),(8192,mask5),(4096,mask6),(2048,mask7),(1024,mask8),(512,mask9),(256,mask10),(128,mask11),(64,mask12),(32,mask13),(16,mask14),(8,mask15),(4,mask16),(2,mask17),(4,mask18),(8,mask19),(16,mask20),(32,mask21),(64,mask22),(128,mask23),(256,mask24),(512,mask25),(1024,mask26),(2048,mask27),(4096,mask28),(8192,mask29),(16384,mask30),(32768,mask31),(65536,mask32),(131072,mask33),(262144,mask34)]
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
  exact Network.nil
#print axioms mapped
end Wide12x1
