import Wide12x2

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave Wires12 Routes12
namespace Wide12x3
def mask0 : Nat := snapshot% (weave 20 Wide12x2.mask0 Wide12x2.mask0)
theorem bit0 : LayerOK (524288,Wide12x2.mask0) (1048576,mask0) :=
  layer_ok (n:=20) (by decide +kernel) (by decide +kernel)
def mask1 : Nat := snapshot% (weave 20 Wide12x2.mask1 Wide12x2.mask1)
theorem bit1 : LayerOK (262144,Wide12x2.mask1) (524288,mask1) :=
  layer_ok (n:=20) (by decide +kernel) (by decide +kernel)
def mask2 : Nat := snapshot% (weave 20 Wide12x2.mask2 Wide12x2.mask2)
theorem bit2 : LayerOK (131072,Wide12x2.mask2) (262144,mask2) :=
  layer_ok (n:=20) (by decide +kernel) (by decide +kernel)
def mask3 : Nat := snapshot% (weave 20 Wide12x2.mask3 Wide12x2.mask3)
theorem bit3 : LayerOK (65536,Wide12x2.mask3) (131072,mask3) :=
  layer_ok (n:=20) (by decide +kernel) (by decide +kernel)
def mask4 : Nat := snapshot% (weave 20 Wide12x2.mask4 Wide12x2.mask4)
theorem bit4 : LayerOK (32768,Wide12x2.mask4) (65536,mask4) :=
  layer_ok (n:=20) (by decide +kernel) (by decide +kernel)
def mask5 : Nat := snapshot% (weave 20 Wide12x2.mask5 Wide12x2.mask5)
theorem bit5 : LayerOK (16384,Wide12x2.mask5) (32768,mask5) :=
  layer_ok (n:=20) (by decide +kernel) (by decide +kernel)
def mask6 : Nat := snapshot% (weave 20 Wide12x2.mask6 Wide12x2.mask6)
theorem bit6 : LayerOK (8192,Wide12x2.mask6) (16384,mask6) :=
  layer_ok (n:=20) (by decide +kernel) (by decide +kernel)
def mask7 : Nat := snapshot% (weave 20 Wide12x2.mask7 Wide12x2.mask7)
theorem bit7 : LayerOK (4096,Wide12x2.mask7) (8192,mask7) :=
  layer_ok (n:=20) (by decide +kernel) (by decide +kernel)
def mask8 : Nat := snapshot% (weave 20 Wide12x2.mask8 Wide12x2.mask8)
theorem bit8 : LayerOK (2048,Wide12x2.mask8) (4096,mask8) :=
  layer_ok (n:=20) (by decide +kernel) (by decide +kernel)
def mask9 : Nat := snapshot% (weave 20 Wide12x2.mask9 Wide12x2.mask9)
theorem bit9 : LayerOK (1024,Wide12x2.mask9) (2048,mask9) :=
  layer_ok (n:=20) (by decide +kernel) (by decide +kernel)
def mask10 : Nat := snapshot% (weave 20 Wide12x2.mask10 Wide12x2.mask10)
theorem bit10 : LayerOK (512,Wide12x2.mask10) (1024,mask10) :=
  layer_ok (n:=20) (by decide +kernel) (by decide +kernel)
def mask11 : Nat := snapshot% (weave 20 Wide12x2.mask11 Wide12x2.mask11)
theorem bit11 : LayerOK (256,Wide12x2.mask11) (512,mask11) :=
  layer_ok (n:=20) (by decide +kernel) (by decide +kernel)
def mask12 : Nat := snapshot% (weave 20 Wide12x2.mask12 Wide12x2.mask12)
theorem bit12 : LayerOK (128,Wide12x2.mask12) (256,mask12) :=
  layer_ok (n:=20) (by decide +kernel) (by decide +kernel)
def mask13 : Nat := snapshot% (weave 20 Wide12x2.mask13 Wide12x2.mask13)
theorem bit13 : LayerOK (64,Wide12x2.mask13) (128,mask13) :=
  layer_ok (n:=20) (by decide +kernel) (by decide +kernel)
def mask14 : Nat := snapshot% (weave 20 Wide12x2.mask14 Wide12x2.mask14)
theorem bit14 : LayerOK (32,Wide12x2.mask14) (64,mask14) :=
  layer_ok (n:=20) (by decide +kernel) (by decide +kernel)
def mask15 : Nat := snapshot% (weave 20 Wide12x2.mask15 Wide12x2.mask15)
theorem bit15 : LayerOK (16,Wide12x2.mask15) (32,mask15) :=
  layer_ok (n:=20) (by decide +kernel) (by decide +kernel)
def mask16 : Nat := snapshot% (weave 20 Wide12x2.mask16 Wide12x2.mask16)
theorem bit16 : LayerOK (8,Wide12x2.mask16) (16,mask16) :=
  layer_ok (n:=20) (by decide +kernel) (by decide +kernel)
def mask17 : Nat := snapshot% (weave 20 Wide12x2.mask17 Wide12x2.mask17)
theorem bit17 : LayerOK (4,Wide12x2.mask17) (8,mask17) :=
  layer_ok (n:=20) (by decide +kernel) (by decide +kernel)
def mask18 : Nat := snapshot% (weave 20 Wide12x2.mask18 Wide12x2.mask18)
theorem bit18 : LayerOK (8,Wide12x2.mask18) (16,mask18) :=
  layer_ok (n:=20) (by decide +kernel) (by decide +kernel)
def mask19 : Nat := snapshot% (weave 20 Wide12x2.mask19 Wide12x2.mask19)
theorem bit19 : LayerOK (16,Wide12x2.mask19) (32,mask19) :=
  layer_ok (n:=20) (by decide +kernel) (by decide +kernel)
def mask20 : Nat := snapshot% (weave 20 Wide12x2.mask20 Wide12x2.mask20)
theorem bit20 : LayerOK (32,Wide12x2.mask20) (64,mask20) :=
  layer_ok (n:=20) (by decide +kernel) (by decide +kernel)
def mask21 : Nat := snapshot% (weave 20 Wide12x2.mask21 Wide12x2.mask21)
theorem bit21 : LayerOK (64,Wide12x2.mask21) (128,mask21) :=
  layer_ok (n:=20) (by decide +kernel) (by decide +kernel)
def mask22 : Nat := snapshot% (weave 20 Wide12x2.mask22 Wide12x2.mask22)
theorem bit22 : LayerOK (128,Wide12x2.mask22) (256,mask22) :=
  layer_ok (n:=20) (by decide +kernel) (by decide +kernel)
def mask23 : Nat := snapshot% (weave 20 Wide12x2.mask23 Wide12x2.mask23)
theorem bit23 : LayerOK (256,Wide12x2.mask23) (512,mask23) :=
  layer_ok (n:=20) (by decide +kernel) (by decide +kernel)
def mask24 : Nat := snapshot% (weave 20 Wide12x2.mask24 Wide12x2.mask24)
theorem bit24 : LayerOK (512,Wide12x2.mask24) (1024,mask24) :=
  layer_ok (n:=20) (by decide +kernel) (by decide +kernel)
def mask25 : Nat := snapshot% (weave 20 Wide12x2.mask25 Wide12x2.mask25)
theorem bit25 : LayerOK (1024,Wide12x2.mask25) (2048,mask25) :=
  layer_ok (n:=20) (by decide +kernel) (by decide +kernel)
def mask26 : Nat := snapshot% (weave 20 Wide12x2.mask26 Wide12x2.mask26)
theorem bit26 : LayerOK (2048,Wide12x2.mask26) (4096,mask26) :=
  layer_ok (n:=20) (by decide +kernel) (by decide +kernel)
def mask27 : Nat := snapshot% (weave 20 Wide12x2.mask27 Wide12x2.mask27)
theorem bit27 : LayerOK (4096,Wide12x2.mask27) (8192,mask27) :=
  layer_ok (n:=20) (by decide +kernel) (by decide +kernel)
def mask28 : Nat := snapshot% (weave 20 Wide12x2.mask28 Wide12x2.mask28)
theorem bit28 : LayerOK (8192,Wide12x2.mask28) (16384,mask28) :=
  layer_ok (n:=20) (by decide +kernel) (by decide +kernel)
def mask29 : Nat := snapshot% (weave 20 Wide12x2.mask29 Wide12x2.mask29)
theorem bit29 : LayerOK (16384,Wide12x2.mask29) (32768,mask29) :=
  layer_ok (n:=20) (by decide +kernel) (by decide +kernel)
def mask30 : Nat := snapshot% (weave 20 Wide12x2.mask30 Wide12x2.mask30)
theorem bit30 : LayerOK (32768,Wide12x2.mask30) (65536,mask30) :=
  layer_ok (n:=20) (by decide +kernel) (by decide +kernel)
def mask31 : Nat := snapshot% (weave 20 Wide12x2.mask31 Wide12x2.mask31)
theorem bit31 : LayerOK (65536,Wide12x2.mask31) (131072,mask31) :=
  layer_ok (n:=20) (by decide +kernel) (by decide +kernel)
def mask32 : Nat := snapshot% (weave 20 Wide12x2.mask32 Wide12x2.mask32)
theorem bit32 : LayerOK (131072,Wide12x2.mask32) (262144,mask32) :=
  layer_ok (n:=20) (by decide +kernel) (by decide +kernel)
def mask33 : Nat := snapshot% (weave 20 Wide12x2.mask33 Wide12x2.mask33)
theorem bit33 : LayerOK (262144,Wide12x2.mask33) (524288,mask33) :=
  layer_ok (n:=20) (by decide +kernel) (by decide +kernel)
def mask34 : Nat := snapshot% (weave 20 Wide12x2.mask34 Wide12x2.mask34)
theorem bit34 : LayerOK (524288,Wide12x2.mask34) (1048576,mask34) :=
  layer_ok (n:=20) (by decide +kernel) (by decide +kernel)
def wires : List Probe.Layer := [(1048576,mask0),(524288,mask1),(262144,mask2),(131072,mask3),(65536,mask4),(32768,mask5),(16384,mask6),(8192,mask7),(4096,mask8),(2048,mask9),(1024,mask10),(512,mask11),(256,mask12),(128,mask13),(64,mask14),(32,mask15),(16,mask16),(8,mask17),(16,mask18),(32,mask19),(64,mask20),(128,mask21),(256,mask22),(512,mask23),(1024,mask24),(2048,mask25),(4096,mask26),(8192,mask27),(16384,mask28),(32768,mask29),(65536,mask30),(131072,mask31),(262144,mask32),(524288,mask33),(1048576,mask34)]
def dims := scale Wide12x2.dims
theorem good : Good dims := by decide +kernel
theorem perm : disjoint wires = true := by decide +kernel
theorem mapped : Network Wide12x2.wires wires := by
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
end Wide12x3
