import Wide13x2

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave Wires13 Routes13
namespace Wide13x3
def mask0 : Nat := snapshot% (weave 21 Wide13x2.mask0 Wide13x2.mask0)
theorem bit0 : LayerOK (1048576,Wide13x2.mask0) (2097152,mask0) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask1 : Nat := snapshot% (weave 21 Wide13x2.mask1 Wide13x2.mask1)
theorem bit1 : LayerOK (524288,Wide13x2.mask1) (1048576,mask1) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask2 : Nat := snapshot% (weave 21 Wide13x2.mask2 Wide13x2.mask2)
theorem bit2 : LayerOK (262144,Wide13x2.mask2) (524288,mask2) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask3 : Nat := snapshot% (weave 21 Wide13x2.mask3 Wide13x2.mask3)
theorem bit3 : LayerOK (131072,Wide13x2.mask3) (262144,mask3) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask4 : Nat := snapshot% (weave 21 Wide13x2.mask4 Wide13x2.mask4)
theorem bit4 : LayerOK (65536,Wide13x2.mask4) (131072,mask4) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask5 : Nat := snapshot% (weave 21 Wide13x2.mask5 Wide13x2.mask5)
theorem bit5 : LayerOK (32768,Wide13x2.mask5) (65536,mask5) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask6 : Nat := snapshot% (weave 21 Wide13x2.mask6 Wide13x2.mask6)
theorem bit6 : LayerOK (16384,Wide13x2.mask6) (32768,mask6) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask7 : Nat := snapshot% (weave 21 Wide13x2.mask7 Wide13x2.mask7)
theorem bit7 : LayerOK (8192,Wide13x2.mask7) (16384,mask7) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask8 : Nat := snapshot% (weave 21 Wide13x2.mask8 Wide13x2.mask8)
theorem bit8 : LayerOK (4096,Wide13x2.mask8) (8192,mask8) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask9 : Nat := snapshot% (weave 21 Wide13x2.mask9 Wide13x2.mask9)
theorem bit9 : LayerOK (2048,Wide13x2.mask9) (4096,mask9) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask10 : Nat := snapshot% (weave 21 Wide13x2.mask10 Wide13x2.mask10)
theorem bit10 : LayerOK (1024,Wide13x2.mask10) (2048,mask10) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask11 : Nat := snapshot% (weave 21 Wide13x2.mask11 Wide13x2.mask11)
theorem bit11 : LayerOK (512,Wide13x2.mask11) (1024,mask11) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask12 : Nat := snapshot% (weave 21 Wide13x2.mask12 Wide13x2.mask12)
theorem bit12 : LayerOK (256,Wide13x2.mask12) (512,mask12) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask13 : Nat := snapshot% (weave 21 Wide13x2.mask13 Wide13x2.mask13)
theorem bit13 : LayerOK (128,Wide13x2.mask13) (256,mask13) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask14 : Nat := snapshot% (weave 21 Wide13x2.mask14 Wide13x2.mask14)
theorem bit14 : LayerOK (64,Wide13x2.mask14) (128,mask14) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask15 : Nat := snapshot% (weave 21 Wide13x2.mask15 Wide13x2.mask15)
theorem bit15 : LayerOK (32,Wide13x2.mask15) (64,mask15) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask16 : Nat := snapshot% (weave 21 Wide13x2.mask16 Wide13x2.mask16)
theorem bit16 : LayerOK (16,Wide13x2.mask16) (32,mask16) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask17 : Nat := snapshot% (weave 21 Wide13x2.mask17 Wide13x2.mask17)
theorem bit17 : LayerOK (8,Wide13x2.mask17) (16,mask17) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask18 : Nat := snapshot% (weave 21 Wide13x2.mask18 Wide13x2.mask18)
theorem bit18 : LayerOK (4,Wide13x2.mask18) (8,mask18) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask19 : Nat := snapshot% (weave 21 Wide13x2.mask19 Wide13x2.mask19)
theorem bit19 : LayerOK (8,Wide13x2.mask19) (16,mask19) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask20 : Nat := snapshot% (weave 21 Wide13x2.mask20 Wide13x2.mask20)
theorem bit20 : LayerOK (16,Wide13x2.mask20) (32,mask20) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask21 : Nat := snapshot% (weave 21 Wide13x2.mask21 Wide13x2.mask21)
theorem bit21 : LayerOK (32,Wide13x2.mask21) (64,mask21) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask22 : Nat := snapshot% (weave 21 Wide13x2.mask22 Wide13x2.mask22)
theorem bit22 : LayerOK (64,Wide13x2.mask22) (128,mask22) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask23 : Nat := snapshot% (weave 21 Wide13x2.mask23 Wide13x2.mask23)
theorem bit23 : LayerOK (128,Wide13x2.mask23) (256,mask23) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask24 : Nat := snapshot% (weave 21 Wide13x2.mask24 Wide13x2.mask24)
theorem bit24 : LayerOK (256,Wide13x2.mask24) (512,mask24) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask25 : Nat := snapshot% (weave 21 Wide13x2.mask25 Wide13x2.mask25)
theorem bit25 : LayerOK (512,Wide13x2.mask25) (1024,mask25) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask26 : Nat := snapshot% (weave 21 Wide13x2.mask26 Wide13x2.mask26)
theorem bit26 : LayerOK (1024,Wide13x2.mask26) (2048,mask26) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask27 : Nat := snapshot% (weave 21 Wide13x2.mask27 Wide13x2.mask27)
theorem bit27 : LayerOK (2048,Wide13x2.mask27) (4096,mask27) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask28 : Nat := snapshot% (weave 21 Wide13x2.mask28 Wide13x2.mask28)
theorem bit28 : LayerOK (4096,Wide13x2.mask28) (8192,mask28) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask29 : Nat := snapshot% (weave 21 Wide13x2.mask29 Wide13x2.mask29)
theorem bit29 : LayerOK (8192,Wide13x2.mask29) (16384,mask29) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask30 : Nat := snapshot% (weave 21 Wide13x2.mask30 Wide13x2.mask30)
theorem bit30 : LayerOK (16384,Wide13x2.mask30) (32768,mask30) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask31 : Nat := snapshot% (weave 21 Wide13x2.mask31 Wide13x2.mask31)
theorem bit31 : LayerOK (32768,Wide13x2.mask31) (65536,mask31) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask32 : Nat := snapshot% (weave 21 Wide13x2.mask32 Wide13x2.mask32)
theorem bit32 : LayerOK (65536,Wide13x2.mask32) (131072,mask32) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask33 : Nat := snapshot% (weave 21 Wide13x2.mask33 Wide13x2.mask33)
theorem bit33 : LayerOK (131072,Wide13x2.mask33) (262144,mask33) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask34 : Nat := snapshot% (weave 21 Wide13x2.mask34 Wide13x2.mask34)
theorem bit34 : LayerOK (262144,Wide13x2.mask34) (524288,mask34) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask35 : Nat := snapshot% (weave 21 Wide13x2.mask35 Wide13x2.mask35)
theorem bit35 : LayerOK (524288,Wide13x2.mask35) (1048576,mask35) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def mask36 : Nat := snapshot% (weave 21 Wide13x2.mask36 Wide13x2.mask36)
theorem bit36 : LayerOK (1048576,Wide13x2.mask36) (2097152,mask36) :=
  layer_ok (n:=21) (by decide +kernel) (by decide +kernel)
def wires : List Probe.Layer := [(2097152,mask0),(1048576,mask1),(524288,mask2),(262144,mask3),(131072,mask4),(65536,mask5),(32768,mask6),(16384,mask7),(8192,mask8),(4096,mask9),(2048,mask10),(1024,mask11),(512,mask12),(256,mask13),(128,mask14),(64,mask15),(32,mask16),(16,mask17),(8,mask18),(16,mask19),(32,mask20),(64,mask21),(128,mask22),(256,mask23),(512,mask24),(1024,mask25),(2048,mask26),(4096,mask27),(8192,mask28),(16384,mask29),(32768,mask30),(65536,mask31),(131072,mask32),(262144,mask33),(524288,mask34),(1048576,mask35),(2097152,mask36)]
def dims := scale Wide13x2.dims
theorem good : Good dims := by decide +kernel
theorem perm : disjoint wires = true := by decide +kernel
theorem mapped : Network Wide13x2.wires wires := by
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
end Wide13x3
