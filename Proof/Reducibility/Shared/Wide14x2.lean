import Wide14x1

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave Wires14 Routes14
namespace Wide14x2
def mask0 : Nat := snapshot% (weave 22 Wide14x1.mask0 Wide14x1.mask0)
theorem bit0 : LayerOK (2097152,Wide14x1.mask0) (4194304,mask0) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask1 : Nat := snapshot% (weave 22 Wide14x1.mask1 Wide14x1.mask1)
theorem bit1 : LayerOK (1048576,Wide14x1.mask1) (2097152,mask1) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask2 : Nat := snapshot% (weave 22 Wide14x1.mask2 Wide14x1.mask2)
theorem bit2 : LayerOK (524288,Wide14x1.mask2) (1048576,mask2) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask3 : Nat := snapshot% (weave 22 Wide14x1.mask3 Wide14x1.mask3)
theorem bit3 : LayerOK (262144,Wide14x1.mask3) (524288,mask3) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask4 : Nat := snapshot% (weave 22 Wide14x1.mask4 Wide14x1.mask4)
theorem bit4 : LayerOK (131072,Wide14x1.mask4) (262144,mask4) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask5 : Nat := snapshot% (weave 22 Wide14x1.mask5 Wide14x1.mask5)
theorem bit5 : LayerOK (65536,Wide14x1.mask5) (131072,mask5) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask6 : Nat := snapshot% (weave 22 Wide14x1.mask6 Wide14x1.mask6)
theorem bit6 : LayerOK (32768,Wide14x1.mask6) (65536,mask6) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask7 : Nat := snapshot% (weave 22 Wide14x1.mask7 Wide14x1.mask7)
theorem bit7 : LayerOK (16384,Wide14x1.mask7) (32768,mask7) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask8 : Nat := snapshot% (weave 22 Wide14x1.mask8 Wide14x1.mask8)
theorem bit8 : LayerOK (8192,Wide14x1.mask8) (16384,mask8) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask9 : Nat := snapshot% (weave 22 Wide14x1.mask9 Wide14x1.mask9)
theorem bit9 : LayerOK (4096,Wide14x1.mask9) (8192,mask9) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask10 : Nat := snapshot% (weave 22 Wide14x1.mask10 Wide14x1.mask10)
theorem bit10 : LayerOK (2048,Wide14x1.mask10) (4096,mask10) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask11 : Nat := snapshot% (weave 22 Wide14x1.mask11 Wide14x1.mask11)
theorem bit11 : LayerOK (1024,Wide14x1.mask11) (2048,mask11) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask12 : Nat := snapshot% (weave 22 Wide14x1.mask12 Wide14x1.mask12)
theorem bit12 : LayerOK (512,Wide14x1.mask12) (1024,mask12) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask13 : Nat := snapshot% (weave 22 Wide14x1.mask13 Wide14x1.mask13)
theorem bit13 : LayerOK (256,Wide14x1.mask13) (512,mask13) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask14 : Nat := snapshot% (weave 22 Wide14x1.mask14 Wide14x1.mask14)
theorem bit14 : LayerOK (128,Wide14x1.mask14) (256,mask14) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask15 : Nat := snapshot% (weave 22 Wide14x1.mask15 Wide14x1.mask15)
theorem bit15 : LayerOK (64,Wide14x1.mask15) (128,mask15) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask16 : Nat := snapshot% (weave 22 Wide14x1.mask16 Wide14x1.mask16)
theorem bit16 : LayerOK (32,Wide14x1.mask16) (64,mask16) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask17 : Nat := snapshot% (weave 22 Wide14x1.mask17 Wide14x1.mask17)
theorem bit17 : LayerOK (16,Wide14x1.mask17) (32,mask17) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask18 : Nat := snapshot% (weave 22 Wide14x1.mask18 Wide14x1.mask18)
theorem bit18 : LayerOK (8,Wide14x1.mask18) (16,mask18) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask19 : Nat := snapshot% (weave 22 Wide14x1.mask19 Wide14x1.mask19)
theorem bit19 : LayerOK (4,Wide14x1.mask19) (8,mask19) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask20 : Nat := snapshot% (weave 22 Wide14x1.mask20 Wide14x1.mask20)
theorem bit20 : LayerOK (2,Wide14x1.mask20) (4,mask20) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask21 : Nat := snapshot% (weave 22 Wide14x1.mask21 Wide14x1.mask21)
theorem bit21 : LayerOK (4,Wide14x1.mask21) (8,mask21) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask22 : Nat := snapshot% (weave 22 Wide14x1.mask22 Wide14x1.mask22)
theorem bit22 : LayerOK (8,Wide14x1.mask22) (16,mask22) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask23 : Nat := snapshot% (weave 22 Wide14x1.mask23 Wide14x1.mask23)
theorem bit23 : LayerOK (16,Wide14x1.mask23) (32,mask23) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask24 : Nat := snapshot% (weave 22 Wide14x1.mask24 Wide14x1.mask24)
theorem bit24 : LayerOK (32,Wide14x1.mask24) (64,mask24) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask25 : Nat := snapshot% (weave 22 Wide14x1.mask25 Wide14x1.mask25)
theorem bit25 : LayerOK (64,Wide14x1.mask25) (128,mask25) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask26 : Nat := snapshot% (weave 22 Wide14x1.mask26 Wide14x1.mask26)
theorem bit26 : LayerOK (128,Wide14x1.mask26) (256,mask26) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask27 : Nat := snapshot% (weave 22 Wide14x1.mask27 Wide14x1.mask27)
theorem bit27 : LayerOK (256,Wide14x1.mask27) (512,mask27) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask28 : Nat := snapshot% (weave 22 Wide14x1.mask28 Wide14x1.mask28)
theorem bit28 : LayerOK (512,Wide14x1.mask28) (1024,mask28) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask29 : Nat := snapshot% (weave 22 Wide14x1.mask29 Wide14x1.mask29)
theorem bit29 : LayerOK (1024,Wide14x1.mask29) (2048,mask29) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask30 : Nat := snapshot% (weave 22 Wide14x1.mask30 Wide14x1.mask30)
theorem bit30 : LayerOK (2048,Wide14x1.mask30) (4096,mask30) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask31 : Nat := snapshot% (weave 22 Wide14x1.mask31 Wide14x1.mask31)
theorem bit31 : LayerOK (4096,Wide14x1.mask31) (8192,mask31) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask32 : Nat := snapshot% (weave 22 Wide14x1.mask32 Wide14x1.mask32)
theorem bit32 : LayerOK (8192,Wide14x1.mask32) (16384,mask32) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask33 : Nat := snapshot% (weave 22 Wide14x1.mask33 Wide14x1.mask33)
theorem bit33 : LayerOK (16384,Wide14x1.mask33) (32768,mask33) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask34 : Nat := snapshot% (weave 22 Wide14x1.mask34 Wide14x1.mask34)
theorem bit34 : LayerOK (32768,Wide14x1.mask34) (65536,mask34) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask35 : Nat := snapshot% (weave 22 Wide14x1.mask35 Wide14x1.mask35)
theorem bit35 : LayerOK (65536,Wide14x1.mask35) (131072,mask35) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask36 : Nat := snapshot% (weave 22 Wide14x1.mask36 Wide14x1.mask36)
theorem bit36 : LayerOK (131072,Wide14x1.mask36) (262144,mask36) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask37 : Nat := snapshot% (weave 22 Wide14x1.mask37 Wide14x1.mask37)
theorem bit37 : LayerOK (262144,Wide14x1.mask37) (524288,mask37) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask38 : Nat := snapshot% (weave 22 Wide14x1.mask38 Wide14x1.mask38)
theorem bit38 : LayerOK (524288,Wide14x1.mask38) (1048576,mask38) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask39 : Nat := snapshot% (weave 22 Wide14x1.mask39 Wide14x1.mask39)
theorem bit39 : LayerOK (1048576,Wide14x1.mask39) (2097152,mask39) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def mask40 : Nat := snapshot% (weave 22 Wide14x1.mask40 Wide14x1.mask40)
theorem bit40 : LayerOK (2097152,Wide14x1.mask40) (4194304,mask40) :=
  layer_ok (n:=22) (by decide +kernel) (by decide +kernel)
def wires : List Probe.Layer := [(4194304,mask0),(2097152,mask1),(1048576,mask2),(524288,mask3),(262144,mask4),(131072,mask5),(65536,mask6),(32768,mask7),(16384,mask8),(8192,mask9),(4096,mask10),(2048,mask11),(1024,mask12),(512,mask13),(256,mask14),(128,mask15),(64,mask16),(32,mask17),(16,mask18),(8,mask19),(4,mask20),(8,mask21),(16,mask22),(32,mask23),(64,mask24),(128,mask25),(256,mask26),(512,mask27),(1024,mask28),(2048,mask29),(4096,mask30),(8192,mask31),(16384,mask32),(32768,mask33),(65536,mask34),(131072,mask35),(262144,mask36),(524288,mask37),(1048576,mask38),(2097152,mask39),(4194304,mask40)]
def dims := scale Wide14x1.dims
theorem good : Good dims := by decide +kernel
theorem perm : disjoint wires = true := by decide +kernel
theorem mapped : Network Wide14x1.wires wires := by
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
end Wide14x2
