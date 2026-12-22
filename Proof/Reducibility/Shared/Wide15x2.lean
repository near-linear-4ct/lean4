import Wide15x1

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave Wires15 Routes15
namespace Wide15x2
def mask0 : Nat := snapshot% (weave 23 Wide15x1.mask0 Wide15x1.mask0)
theorem bit0 : LayerOK (4194304,Wide15x1.mask0) (8388608,mask0) :=
  layer_ok (n:=23) (by decide +kernel) (by decide +kernel)
def mask1 : Nat := snapshot% (weave 23 Wide15x1.mask1 Wide15x1.mask1)
theorem bit1 : LayerOK (2097152,Wide15x1.mask1) (4194304,mask1) :=
  layer_ok (n:=23) (by decide +kernel) (by decide +kernel)
def mask2 : Nat := snapshot% (weave 23 Wide15x1.mask2 Wide15x1.mask2)
theorem bit2 : LayerOK (1048576,Wide15x1.mask2) (2097152,mask2) :=
  layer_ok (n:=23) (by decide +kernel) (by decide +kernel)
def mask3 : Nat := snapshot% (weave 23 Wide15x1.mask3 Wide15x1.mask3)
theorem bit3 : LayerOK (524288,Wide15x1.mask3) (1048576,mask3) :=
  layer_ok (n:=23) (by decide +kernel) (by decide +kernel)
def mask4 : Nat := snapshot% (weave 23 Wide15x1.mask4 Wide15x1.mask4)
theorem bit4 : LayerOK (262144,Wide15x1.mask4) (524288,mask4) :=
  layer_ok (n:=23) (by decide +kernel) (by decide +kernel)
def mask5 : Nat := snapshot% (weave 23 Wide15x1.mask5 Wide15x1.mask5)
theorem bit5 : LayerOK (131072,Wide15x1.mask5) (262144,mask5) :=
  layer_ok (n:=23) (by decide +kernel) (by decide +kernel)
def mask6 : Nat := snapshot% (weave 23 Wide15x1.mask6 Wide15x1.mask6)
theorem bit6 : LayerOK (65536,Wide15x1.mask6) (131072,mask6) :=
  layer_ok (n:=23) (by decide +kernel) (by decide +kernel)
def mask7 : Nat := snapshot% (weave 23 Wide15x1.mask7 Wide15x1.mask7)
theorem bit7 : LayerOK (32768,Wide15x1.mask7) (65536,mask7) :=
  layer_ok (n:=23) (by decide +kernel) (by decide +kernel)
def mask8 : Nat := snapshot% (weave 23 Wide15x1.mask8 Wide15x1.mask8)
theorem bit8 : LayerOK (16384,Wide15x1.mask8) (32768,mask8) :=
  layer_ok (n:=23) (by decide +kernel) (by decide +kernel)
def mask9 : Nat := snapshot% (weave 23 Wide15x1.mask9 Wide15x1.mask9)
theorem bit9 : LayerOK (8192,Wide15x1.mask9) (16384,mask9) :=
  layer_ok (n:=23) (by decide +kernel) (by decide +kernel)
def mask10 : Nat := snapshot% (weave 23 Wide15x1.mask10 Wide15x1.mask10)
theorem bit10 : LayerOK (4096,Wide15x1.mask10) (8192,mask10) :=
  layer_ok (n:=23) (by decide +kernel) (by decide +kernel)
def mask11 : Nat := snapshot% (weave 23 Wide15x1.mask11 Wide15x1.mask11)
theorem bit11 : LayerOK (2048,Wide15x1.mask11) (4096,mask11) :=
  layer_ok (n:=23) (by decide +kernel) (by decide +kernel)
def mask12 : Nat := snapshot% (weave 23 Wide15x1.mask12 Wide15x1.mask12)
theorem bit12 : LayerOK (1024,Wide15x1.mask12) (2048,mask12) :=
  layer_ok (n:=23) (by decide +kernel) (by decide +kernel)
def mask13 : Nat := snapshot% (weave 23 Wide15x1.mask13 Wide15x1.mask13)
theorem bit13 : LayerOK (512,Wide15x1.mask13) (1024,mask13) :=
  layer_ok (n:=23) (by decide +kernel) (by decide +kernel)
def mask14 : Nat := snapshot% (weave 23 Wide15x1.mask14 Wide15x1.mask14)
theorem bit14 : LayerOK (256,Wide15x1.mask14) (512,mask14) :=
  layer_ok (n:=23) (by decide +kernel) (by decide +kernel)
def mask15 : Nat := snapshot% (weave 23 Wide15x1.mask15 Wide15x1.mask15)
theorem bit15 : LayerOK (128,Wide15x1.mask15) (256,mask15) :=
  layer_ok (n:=23) (by decide +kernel) (by decide +kernel)
def mask16 : Nat := snapshot% (weave 23 Wide15x1.mask16 Wide15x1.mask16)
theorem bit16 : LayerOK (64,Wide15x1.mask16) (128,mask16) :=
  layer_ok (n:=23) (by decide +kernel) (by decide +kernel)
def mask17 : Nat := snapshot% (weave 23 Wide15x1.mask17 Wide15x1.mask17)
theorem bit17 : LayerOK (32,Wide15x1.mask17) (64,mask17) :=
  layer_ok (n:=23) (by decide +kernel) (by decide +kernel)
def mask18 : Nat := snapshot% (weave 23 Wide15x1.mask18 Wide15x1.mask18)
theorem bit18 : LayerOK (16,Wide15x1.mask18) (32,mask18) :=
  layer_ok (n:=23) (by decide +kernel) (by decide +kernel)
def mask19 : Nat := snapshot% (weave 23 Wide15x1.mask19 Wide15x1.mask19)
theorem bit19 : LayerOK (8,Wide15x1.mask19) (16,mask19) :=
  layer_ok (n:=23) (by decide +kernel) (by decide +kernel)
def mask20 : Nat := snapshot% (weave 23 Wide15x1.mask20 Wide15x1.mask20)
theorem bit20 : LayerOK (4,Wide15x1.mask20) (8,mask20) :=
  layer_ok (n:=23) (by decide +kernel) (by decide +kernel)
def mask21 : Nat := snapshot% (weave 23 Wide15x1.mask21 Wide15x1.mask21)
theorem bit21 : LayerOK (2,Wide15x1.mask21) (4,mask21) :=
  layer_ok (n:=23) (by decide +kernel) (by decide +kernel)
def mask22 : Nat := snapshot% (weave 23 Wide15x1.mask22 Wide15x1.mask22)
theorem bit22 : LayerOK (4,Wide15x1.mask22) (8,mask22) :=
  layer_ok (n:=23) (by decide +kernel) (by decide +kernel)
def mask23 : Nat := snapshot% (weave 23 Wide15x1.mask23 Wide15x1.mask23)
theorem bit23 : LayerOK (8,Wide15x1.mask23) (16,mask23) :=
  layer_ok (n:=23) (by decide +kernel) (by decide +kernel)
def mask24 : Nat := snapshot% (weave 23 Wide15x1.mask24 Wide15x1.mask24)
theorem bit24 : LayerOK (16,Wide15x1.mask24) (32,mask24) :=
  layer_ok (n:=23) (by decide +kernel) (by decide +kernel)
def mask25 : Nat := snapshot% (weave 23 Wide15x1.mask25 Wide15x1.mask25)
theorem bit25 : LayerOK (32,Wide15x1.mask25) (64,mask25) :=
  layer_ok (n:=23) (by decide +kernel) (by decide +kernel)
def mask26 : Nat := snapshot% (weave 23 Wide15x1.mask26 Wide15x1.mask26)
theorem bit26 : LayerOK (64,Wide15x1.mask26) (128,mask26) :=
  layer_ok (n:=23) (by decide +kernel) (by decide +kernel)
def mask27 : Nat := snapshot% (weave 23 Wide15x1.mask27 Wide15x1.mask27)
theorem bit27 : LayerOK (128,Wide15x1.mask27) (256,mask27) :=
  layer_ok (n:=23) (by decide +kernel) (by decide +kernel)
def mask28 : Nat := snapshot% (weave 23 Wide15x1.mask28 Wide15x1.mask28)
theorem bit28 : LayerOK (256,Wide15x1.mask28) (512,mask28) :=
  layer_ok (n:=23) (by decide +kernel) (by decide +kernel)
def mask29 : Nat := snapshot% (weave 23 Wide15x1.mask29 Wide15x1.mask29)
theorem bit29 : LayerOK (512,Wide15x1.mask29) (1024,mask29) :=
  layer_ok (n:=23) (by decide +kernel) (by decide +kernel)
def mask30 : Nat := snapshot% (weave 23 Wide15x1.mask30 Wide15x1.mask30)
theorem bit30 : LayerOK (1024,Wide15x1.mask30) (2048,mask30) :=
  layer_ok (n:=23) (by decide +kernel) (by decide +kernel)
def mask31 : Nat := snapshot% (weave 23 Wide15x1.mask31 Wide15x1.mask31)
theorem bit31 : LayerOK (2048,Wide15x1.mask31) (4096,mask31) :=
  layer_ok (n:=23) (by decide +kernel) (by decide +kernel)
def mask32 : Nat := snapshot% (weave 23 Wide15x1.mask32 Wide15x1.mask32)
theorem bit32 : LayerOK (4096,Wide15x1.mask32) (8192,mask32) :=
  layer_ok (n:=23) (by decide +kernel) (by decide +kernel)
def mask33 : Nat := snapshot% (weave 23 Wide15x1.mask33 Wide15x1.mask33)
theorem bit33 : LayerOK (8192,Wide15x1.mask33) (16384,mask33) :=
  layer_ok (n:=23) (by decide +kernel) (by decide +kernel)
def mask34 : Nat := snapshot% (weave 23 Wide15x1.mask34 Wide15x1.mask34)
theorem bit34 : LayerOK (16384,Wide15x1.mask34) (32768,mask34) :=
  layer_ok (n:=23) (by decide +kernel) (by decide +kernel)
def mask35 : Nat := snapshot% (weave 23 Wide15x1.mask35 Wide15x1.mask35)
theorem bit35 : LayerOK (32768,Wide15x1.mask35) (65536,mask35) :=
  layer_ok (n:=23) (by decide +kernel) (by decide +kernel)
def mask36 : Nat := snapshot% (weave 23 Wide15x1.mask36 Wide15x1.mask36)
theorem bit36 : LayerOK (65536,Wide15x1.mask36) (131072,mask36) :=
  layer_ok (n:=23) (by decide +kernel) (by decide +kernel)
def mask37 : Nat := snapshot% (weave 23 Wide15x1.mask37 Wide15x1.mask37)
theorem bit37 : LayerOK (131072,Wide15x1.mask37) (262144,mask37) :=
  layer_ok (n:=23) (by decide +kernel) (by decide +kernel)
def mask38 : Nat := snapshot% (weave 23 Wide15x1.mask38 Wide15x1.mask38)
theorem bit38 : LayerOK (262144,Wide15x1.mask38) (524288,mask38) :=
  layer_ok (n:=23) (by decide +kernel) (by decide +kernel)
def mask39 : Nat := snapshot% (weave 23 Wide15x1.mask39 Wide15x1.mask39)
theorem bit39 : LayerOK (524288,Wide15x1.mask39) (1048576,mask39) :=
  layer_ok (n:=23) (by decide +kernel) (by decide +kernel)
def mask40 : Nat := snapshot% (weave 23 Wide15x1.mask40 Wide15x1.mask40)
theorem bit40 : LayerOK (1048576,Wide15x1.mask40) (2097152,mask40) :=
  layer_ok (n:=23) (by decide +kernel) (by decide +kernel)
def mask41 : Nat := snapshot% (weave 23 Wide15x1.mask41 Wide15x1.mask41)
theorem bit41 : LayerOK (2097152,Wide15x1.mask41) (4194304,mask41) :=
  layer_ok (n:=23) (by decide +kernel) (by decide +kernel)
def mask42 : Nat := snapshot% (weave 23 Wide15x1.mask42 Wide15x1.mask42)
theorem bit42 : LayerOK (4194304,Wide15x1.mask42) (8388608,mask42) :=
  layer_ok (n:=23) (by decide +kernel) (by decide +kernel)
def wires : List Probe.Layer := [(8388608,mask0),(4194304,mask1),(2097152,mask2),(1048576,mask3),(524288,mask4),(262144,mask5),(131072,mask6),(65536,mask7),(32768,mask8),(16384,mask9),(8192,mask10),(4096,mask11),(2048,mask12),(1024,mask13),(512,mask14),(256,mask15),(128,mask16),(64,mask17),(32,mask18),(16,mask19),(8,mask20),(4,mask21),(8,mask22),(16,mask23),(32,mask24),(64,mask25),(128,mask26),(256,mask27),(512,mask28),(1024,mask29),(2048,mask30),(4096,mask31),(8192,mask32),(16384,mask33),(32768,mask34),(65536,mask35),(131072,mask36),(262144,mask37),(524288,mask38),(1048576,mask39),(2097152,mask40),(4194304,mask41),(8388608,mask42)]
def dims := scale Wide15x1.dims
theorem good : Good dims := by decide +kernel
theorem perm : disjoint wires = true := by decide +kernel
theorem mapped : Network Wide15x1.wires wires := by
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
end Wide15x2
