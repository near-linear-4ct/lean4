import Wide11x2

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave Wires11 Routes11
namespace Wide11x3
def mask0 : Nat := snapshot% (weave 18 Wide11x2.mask0 Wide11x2.mask0)
theorem bit0 : LayerOK (131072,Wide11x2.mask0) (262144,mask0) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask1 : Nat := snapshot% (weave 18 Wide11x2.mask1 Wide11x2.mask1)
theorem bit1 : LayerOK (65536,Wide11x2.mask1) (131072,mask1) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask2 : Nat := snapshot% (weave 18 Wide11x2.mask2 Wide11x2.mask2)
theorem bit2 : LayerOK (32768,Wide11x2.mask2) (65536,mask2) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask3 : Nat := snapshot% (weave 18 Wide11x2.mask3 Wide11x2.mask3)
theorem bit3 : LayerOK (16384,Wide11x2.mask3) (32768,mask3) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask4 : Nat := snapshot% (weave 18 Wide11x2.mask4 Wide11x2.mask4)
theorem bit4 : LayerOK (8192,Wide11x2.mask4) (16384,mask4) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask5 : Nat := snapshot% (weave 18 Wide11x2.mask5 Wide11x2.mask5)
theorem bit5 : LayerOK (4096,Wide11x2.mask5) (8192,mask5) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask6 : Nat := snapshot% (weave 18 Wide11x2.mask6 Wide11x2.mask6)
theorem bit6 : LayerOK (2048,Wide11x2.mask6) (4096,mask6) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask7 : Nat := snapshot% (weave 18 Wide11x2.mask7 Wide11x2.mask7)
theorem bit7 : LayerOK (1024,Wide11x2.mask7) (2048,mask7) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask8 : Nat := snapshot% (weave 18 Wide11x2.mask8 Wide11x2.mask8)
theorem bit8 : LayerOK (512,Wide11x2.mask8) (1024,mask8) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask9 : Nat := snapshot% (weave 18 Wide11x2.mask9 Wide11x2.mask9)
theorem bit9 : LayerOK (256,Wide11x2.mask9) (512,mask9) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask10 : Nat := snapshot% (weave 18 Wide11x2.mask10 Wide11x2.mask10)
theorem bit10 : LayerOK (128,Wide11x2.mask10) (256,mask10) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask11 : Nat := snapshot% (weave 18 Wide11x2.mask11 Wide11x2.mask11)
theorem bit11 : LayerOK (64,Wide11x2.mask11) (128,mask11) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask12 : Nat := snapshot% (weave 18 Wide11x2.mask12 Wide11x2.mask12)
theorem bit12 : LayerOK (32,Wide11x2.mask12) (64,mask12) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask13 : Nat := snapshot% (weave 18 Wide11x2.mask13 Wide11x2.mask13)
theorem bit13 : LayerOK (16,Wide11x2.mask13) (32,mask13) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask14 : Nat := snapshot% (weave 18 Wide11x2.mask14 Wide11x2.mask14)
theorem bit14 : LayerOK (8,Wide11x2.mask14) (16,mask14) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask15 : Nat := snapshot% (weave 18 Wide11x2.mask15 Wide11x2.mask15)
theorem bit15 : LayerOK (4,Wide11x2.mask15) (8,mask15) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask16 : Nat := snapshot% (weave 18 Wide11x2.mask16 Wide11x2.mask16)
theorem bit16 : LayerOK (8,Wide11x2.mask16) (16,mask16) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask17 : Nat := snapshot% (weave 18 Wide11x2.mask17 Wide11x2.mask17)
theorem bit17 : LayerOK (16,Wide11x2.mask17) (32,mask17) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask18 : Nat := snapshot% (weave 18 Wide11x2.mask18 Wide11x2.mask18)
theorem bit18 : LayerOK (32,Wide11x2.mask18) (64,mask18) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask19 : Nat := snapshot% (weave 18 Wide11x2.mask19 Wide11x2.mask19)
theorem bit19 : LayerOK (64,Wide11x2.mask19) (128,mask19) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask20 : Nat := snapshot% (weave 18 Wide11x2.mask20 Wide11x2.mask20)
theorem bit20 : LayerOK (128,Wide11x2.mask20) (256,mask20) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask21 : Nat := snapshot% (weave 18 Wide11x2.mask21 Wide11x2.mask21)
theorem bit21 : LayerOK (256,Wide11x2.mask21) (512,mask21) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask22 : Nat := snapshot% (weave 18 Wide11x2.mask22 Wide11x2.mask22)
theorem bit22 : LayerOK (512,Wide11x2.mask22) (1024,mask22) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask23 : Nat := snapshot% (weave 18 Wide11x2.mask23 Wide11x2.mask23)
theorem bit23 : LayerOK (1024,Wide11x2.mask23) (2048,mask23) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask24 : Nat := snapshot% (weave 18 Wide11x2.mask24 Wide11x2.mask24)
theorem bit24 : LayerOK (2048,Wide11x2.mask24) (4096,mask24) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask25 : Nat := snapshot% (weave 18 Wide11x2.mask25 Wide11x2.mask25)
theorem bit25 : LayerOK (4096,Wide11x2.mask25) (8192,mask25) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask26 : Nat := snapshot% (weave 18 Wide11x2.mask26 Wide11x2.mask26)
theorem bit26 : LayerOK (8192,Wide11x2.mask26) (16384,mask26) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask27 : Nat := snapshot% (weave 18 Wide11x2.mask27 Wide11x2.mask27)
theorem bit27 : LayerOK (16384,Wide11x2.mask27) (32768,mask27) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask28 : Nat := snapshot% (weave 18 Wide11x2.mask28 Wide11x2.mask28)
theorem bit28 : LayerOK (32768,Wide11x2.mask28) (65536,mask28) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask29 : Nat := snapshot% (weave 18 Wide11x2.mask29 Wide11x2.mask29)
theorem bit29 : LayerOK (65536,Wide11x2.mask29) (131072,mask29) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def mask30 : Nat := snapshot% (weave 18 Wide11x2.mask30 Wide11x2.mask30)
theorem bit30 : LayerOK (131072,Wide11x2.mask30) (262144,mask30) :=
  layer_ok (n:=18) (by decide +kernel) (by decide +kernel)
def wires : List Probe.Layer := [(262144,mask0),(131072,mask1),(65536,mask2),(32768,mask3),(16384,mask4),(8192,mask5),(4096,mask6),(2048,mask7),(1024,mask8),(512,mask9),(256,mask10),(128,mask11),(64,mask12),(32,mask13),(16,mask14),(8,mask15),(16,mask16),(32,mask17),(64,mask18),(128,mask19),(256,mask20),(512,mask21),(1024,mask22),(2048,mask23),(4096,mask24),(8192,mask25),(16384,mask26),(32768,mask27),(65536,mask28),(131072,mask29),(262144,mask30)]
def dims := scale Wide11x2.dims
theorem good : Good dims := by decide +kernel
theorem perm : disjoint wires = true := by decide +kernel
theorem mapped : Network Wide11x2.wires wires := by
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
end Wide11x3
