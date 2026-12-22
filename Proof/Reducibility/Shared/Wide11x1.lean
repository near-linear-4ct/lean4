import Routes11
import Snapshot
import DFlat.Generic.Interleave

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave Wires11 Routes11
namespace Wide11x1
def mask0 : Nat := snapshot% (weave 16 net0 net0)
theorem bit0 : LayerOK (32768,net0) (65536,mask0) :=
  layer_ok (n:=16) (by decide +kernel) (by decide +kernel)
def mask1 : Nat := snapshot% (weave 16 net1 net1)
theorem bit1 : LayerOK (16384,net1) (32768,mask1) :=
  layer_ok (n:=16) (by decide +kernel) (by decide +kernel)
def mask2 : Nat := snapshot% (weave 16 net2 net2)
theorem bit2 : LayerOK (8192,net2) (16384,mask2) :=
  layer_ok (n:=16) (by decide +kernel) (by decide +kernel)
def mask3 : Nat := snapshot% (weave 16 net3 net3)
theorem bit3 : LayerOK (4096,net3) (8192,mask3) :=
  layer_ok (n:=16) (by decide +kernel) (by decide +kernel)
def mask4 : Nat := snapshot% (weave 16 net4 net4)
theorem bit4 : LayerOK (2048,net4) (4096,mask4) :=
  layer_ok (n:=16) (by decide +kernel) (by decide +kernel)
def mask5 : Nat := snapshot% (weave 16 net5 net5)
theorem bit5 : LayerOK (1024,net5) (2048,mask5) :=
  layer_ok (n:=16) (by decide +kernel) (by decide +kernel)
def mask6 : Nat := snapshot% (weave 16 net6 net6)
theorem bit6 : LayerOK (512,net6) (1024,mask6) :=
  layer_ok (n:=16) (by decide +kernel) (by decide +kernel)
def mask7 : Nat := snapshot% (weave 16 net7 net7)
theorem bit7 : LayerOK (256,net7) (512,mask7) :=
  layer_ok (n:=16) (by decide +kernel) (by decide +kernel)
def mask8 : Nat := snapshot% (weave 16 net8 net8)
theorem bit8 : LayerOK (128,net8) (256,mask8) :=
  layer_ok (n:=16) (by decide +kernel) (by decide +kernel)
def mask9 : Nat := snapshot% (weave 16 net9 net9)
theorem bit9 : LayerOK (64,net9) (128,mask9) :=
  layer_ok (n:=16) (by decide +kernel) (by decide +kernel)
def mask10 : Nat := snapshot% (weave 16 net10 net10)
theorem bit10 : LayerOK (32,net10) (64,mask10) :=
  layer_ok (n:=16) (by decide +kernel) (by decide +kernel)
def mask11 : Nat := snapshot% (weave 16 net11 net11)
theorem bit11 : LayerOK (16,net11) (32,mask11) :=
  layer_ok (n:=16) (by decide +kernel) (by decide +kernel)
def mask12 : Nat := snapshot% (weave 16 net12 net12)
theorem bit12 : LayerOK (8,net12) (16,mask12) :=
  layer_ok (n:=16) (by decide +kernel) (by decide +kernel)
def mask13 : Nat := snapshot% (weave 16 net13 net13)
theorem bit13 : LayerOK (4,net13) (8,mask13) :=
  layer_ok (n:=16) (by decide +kernel) (by decide +kernel)
def mask14 : Nat := snapshot% (weave 16 net14 net14)
theorem bit14 : LayerOK (2,net14) (4,mask14) :=
  layer_ok (n:=16) (by decide +kernel) (by decide +kernel)
def mask15 : Nat := snapshot% (weave 16 net15 net15)
theorem bit15 : LayerOK (1,net15) (2,mask15) :=
  layer_ok (n:=16) (by decide +kernel) (by decide +kernel)
def mask16 : Nat := snapshot% (weave 16 net16 net16)
theorem bit16 : LayerOK (2,net16) (4,mask16) :=
  layer_ok (n:=16) (by decide +kernel) (by decide +kernel)
def mask17 : Nat := snapshot% (weave 16 net17 net17)
theorem bit17 : LayerOK (4,net17) (8,mask17) :=
  layer_ok (n:=16) (by decide +kernel) (by decide +kernel)
def mask18 : Nat := snapshot% (weave 16 net18 net18)
theorem bit18 : LayerOK (8,net18) (16,mask18) :=
  layer_ok (n:=16) (by decide +kernel) (by decide +kernel)
def mask19 : Nat := snapshot% (weave 16 net19 net19)
theorem bit19 : LayerOK (16,net19) (32,mask19) :=
  layer_ok (n:=16) (by decide +kernel) (by decide +kernel)
def mask20 : Nat := snapshot% (weave 16 net20 net20)
theorem bit20 : LayerOK (32,net20) (64,mask20) :=
  layer_ok (n:=16) (by decide +kernel) (by decide +kernel)
def mask21 : Nat := snapshot% (weave 16 net21 net21)
theorem bit21 : LayerOK (64,net21) (128,mask21) :=
  layer_ok (n:=16) (by decide +kernel) (by decide +kernel)
def mask22 : Nat := snapshot% (weave 16 net22 net22)
theorem bit22 : LayerOK (128,net22) (256,mask22) :=
  layer_ok (n:=16) (by decide +kernel) (by decide +kernel)
def mask23 : Nat := snapshot% (weave 16 net23 net23)
theorem bit23 : LayerOK (256,net23) (512,mask23) :=
  layer_ok (n:=16) (by decide +kernel) (by decide +kernel)
def mask24 : Nat := snapshot% (weave 16 net24 net24)
theorem bit24 : LayerOK (512,net24) (1024,mask24) :=
  layer_ok (n:=16) (by decide +kernel) (by decide +kernel)
def mask25 : Nat := snapshot% (weave 16 net25 net25)
theorem bit25 : LayerOK (1024,net25) (2048,mask25) :=
  layer_ok (n:=16) (by decide +kernel) (by decide +kernel)
def mask26 : Nat := snapshot% (weave 16 net26 net26)
theorem bit26 : LayerOK (2048,net26) (4096,mask26) :=
  layer_ok (n:=16) (by decide +kernel) (by decide +kernel)
def mask27 : Nat := snapshot% (weave 16 net27 net27)
theorem bit27 : LayerOK (4096,net27) (8192,mask27) :=
  layer_ok (n:=16) (by decide +kernel) (by decide +kernel)
def mask28 : Nat := snapshot% (weave 16 net28 net28)
theorem bit28 : LayerOK (8192,net28) (16384,mask28) :=
  layer_ok (n:=16) (by decide +kernel) (by decide +kernel)
def mask29 : Nat := snapshot% (weave 16 net29 net29)
theorem bit29 : LayerOK (16384,net29) (32768,mask29) :=
  layer_ok (n:=16) (by decide +kernel) (by decide +kernel)
def mask30 : Nat := snapshot% (weave 16 net30 net30)
theorem bit30 : LayerOK (32768,net30) (65536,mask30) :=
  layer_ok (n:=16) (by decide +kernel) (by decide +kernel)
def wires : List Probe.Layer := [(65536,mask0),(32768,mask1),(16384,mask2),(8192,mask3),(4096,mask4),(2048,mask5),(1024,mask6),(512,mask7),(256,mask8),(128,mask9),(64,mask10),(32,mask11),(16,mask12),(8,mask13),(4,mask14),(2,mask15),(4,mask16),(8,mask17),(16,mask18),(32,mask19),(64,mask20),(128,mask21),(256,mask22),(512,mask23),(1024,mask24),(2048,mask25),(4096,mask26),(8192,mask27),(16384,mask28),(32768,mask29),(65536,mask30)]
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
  exact Network.nil
#print axioms mapped
end Wide11x1
