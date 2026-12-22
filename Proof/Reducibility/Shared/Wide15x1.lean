import Routes15
import Snapshot
import DFlat.Generic.Interleave

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave Wires15 Routes15
namespace Wide15x1
def mask0 : Nat := snapshot% (weave 22 net0 net0)
theorem bit0 : LayerOK (2097152,net0) (4194304,mask0) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask1 : Nat := snapshot% (weave 22 net1 net1)
theorem bit1 : LayerOK (1048576,net1) (2097152,mask1) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask2 : Nat := snapshot% (weave 22 net2 net2)
theorem bit2 : LayerOK (524288,net2) (1048576,mask2) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask3 : Nat := snapshot% (weave 22 net3 net3)
theorem bit3 : LayerOK (262144,net3) (524288,mask3) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask4 : Nat := snapshot% (weave 22 net4 net4)
theorem bit4 : LayerOK (131072,net4) (262144,mask4) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask5 : Nat := snapshot% (weave 22 net5 net5)
theorem bit5 : LayerOK (65536,net5) (131072,mask5) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask6 : Nat := snapshot% (weave 22 net6 net6)
theorem bit6 : LayerOK (32768,net6) (65536,mask6) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask7 : Nat := snapshot% (weave 22 net7 net7)
theorem bit7 : LayerOK (16384,net7) (32768,mask7) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask8 : Nat := snapshot% (weave 22 net8 net8)
theorem bit8 : LayerOK (8192,net8) (16384,mask8) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask9 : Nat := snapshot% (weave 22 net9 net9)
theorem bit9 : LayerOK (4096,net9) (8192,mask9) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask10 : Nat := snapshot% (weave 22 net10 net10)
theorem bit10 : LayerOK (2048,net10) (4096,mask10) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask11 : Nat := snapshot% (weave 22 net11 net11)
theorem bit11 : LayerOK (1024,net11) (2048,mask11) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask12 : Nat := snapshot% (weave 22 net12 net12)
theorem bit12 : LayerOK (512,net12) (1024,mask12) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask13 : Nat := snapshot% (weave 22 net13 net13)
theorem bit13 : LayerOK (256,net13) (512,mask13) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask14 : Nat := snapshot% (weave 22 net14 net14)
theorem bit14 : LayerOK (128,net14) (256,mask14) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask15 : Nat := snapshot% (weave 22 net15 net15)
theorem bit15 : LayerOK (64,net15) (128,mask15) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask16 : Nat := snapshot% (weave 22 net16 net16)
theorem bit16 : LayerOK (32,net16) (64,mask16) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask17 : Nat := snapshot% (weave 22 net17 net17)
theorem bit17 : LayerOK (16,net17) (32,mask17) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask18 : Nat := snapshot% (weave 22 net18 net18)
theorem bit18 : LayerOK (8,net18) (16,mask18) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask19 : Nat := snapshot% (weave 22 net19 net19)
theorem bit19 : LayerOK (4,net19) (8,mask19) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask20 : Nat := snapshot% (weave 22 net20 net20)
theorem bit20 : LayerOK (2,net20) (4,mask20) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask21 : Nat := snapshot% (weave 22 net21 net21)
theorem bit21 : LayerOK (1,net21) (2,mask21) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask22 : Nat := snapshot% (weave 22 net22 net22)
theorem bit22 : LayerOK (2,net22) (4,mask22) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask23 : Nat := snapshot% (weave 22 net23 net23)
theorem bit23 : LayerOK (4,net23) (8,mask23) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask24 : Nat := snapshot% (weave 22 net24 net24)
theorem bit24 : LayerOK (8,net24) (16,mask24) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask25 : Nat := snapshot% (weave 22 net25 net25)
theorem bit25 : LayerOK (16,net25) (32,mask25) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask26 : Nat := snapshot% (weave 22 net26 net26)
theorem bit26 : LayerOK (32,net26) (64,mask26) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask27 : Nat := snapshot% (weave 22 net27 net27)
theorem bit27 : LayerOK (64,net27) (128,mask27) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask28 : Nat := snapshot% (weave 22 net28 net28)
theorem bit28 : LayerOK (128,net28) (256,mask28) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask29 : Nat := snapshot% (weave 22 net29 net29)
theorem bit29 : LayerOK (256,net29) (512,mask29) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask30 : Nat := snapshot% (weave 22 net30 net30)
theorem bit30 : LayerOK (512,net30) (1024,mask30) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask31 : Nat := snapshot% (weave 22 net31 net31)
theorem bit31 : LayerOK (1024,net31) (2048,mask31) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask32 : Nat := snapshot% (weave 22 net32 net32)
theorem bit32 : LayerOK (2048,net32) (4096,mask32) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask33 : Nat := snapshot% (weave 22 net33 net33)
theorem bit33 : LayerOK (4096,net33) (8192,mask33) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask34 : Nat := snapshot% (weave 22 net34 net34)
theorem bit34 : LayerOK (8192,net34) (16384,mask34) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask35 : Nat := snapshot% (weave 22 net35 net35)
theorem bit35 : LayerOK (16384,net35) (32768,mask35) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask36 : Nat := snapshot% (weave 22 net36 net36)
theorem bit36 : LayerOK (32768,net36) (65536,mask36) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask37 : Nat := snapshot% (weave 22 net37 net37)
theorem bit37 : LayerOK (65536,net37) (131072,mask37) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask38 : Nat := snapshot% (weave 22 net38 net38)
theorem bit38 : LayerOK (131072,net38) (262144,mask38) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask39 : Nat := snapshot% (weave 22 net39 net39)
theorem bit39 : LayerOK (262144,net39) (524288,mask39) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask40 : Nat := snapshot% (weave 22 net40 net40)
theorem bit40 : LayerOK (524288,net40) (1048576,mask40) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask41 : Nat := snapshot% (weave 22 net41 net41)
theorem bit41 : LayerOK (1048576,net41) (2097152,mask41) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask42 : Nat := snapshot% (weave 22 net42 net42)
theorem bit42 : LayerOK (2097152,net42) (4194304,mask42) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def wires : List Probe.Layer := [(4194304,mask0),(2097152,mask1),(1048576,mask2),(524288,mask3),(262144,mask4),(131072,mask5),(65536,mask6),(32768,mask7),(16384,mask8),(8192,mask9),(4096,mask10),(2048,mask11),(1024,mask12),(512,mask13),(256,mask14),(128,mask15),(64,mask16),(32,mask17),(16,mask18),(8,mask19),(4,mask20),(2,mask21),(4,mask22),(8,mask23),(16,mask24),(32,mask25),(64,mask26),(128,mask27),(256,mask28),(512,mask29),(1024,mask30),(2048,mask31),(4096,mask32),(8192,mask33),(16384,mask34),(32768,mask35),(65536,mask36),(131072,mask37),(262144,mask38),(524288,mask39),(1048576,mask40),(2097152,mask41),(4194304,mask42)]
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
  exact Network.nil
#print axioms mapped
end Wide15x1
