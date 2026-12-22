import Wires7
import DFlat.Generic.Bridge
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open DFlat DFlat.Slice Wires7
namespace Routes7
def gs : List Probe.Feasible.Shape := [(0, 1, 32, 0), (2, 32, 64, 21), (4, 64, 512, 35), (6, 8, 256, 7)]
private theorem both {a b : Bool} (ha : a = true) (hb : b = true) :
    (a && b) = true := by simp [ha,hb]
private theorem link {a b : Pair} {xs ys : Planes} (ha : a = b) (hb : xs = ys) :
    a::xs = b::ys := by rw [ha,hb]
def dom := validMask gs
theorem fixed : net.foldl Probe.exchange dom == dom := by decide +kernel
theorem raw0_1 : (signal (table 7 cnv) 0).1 = col0_1 := by decide +kernel
theorem raw0_2 : (signal (table 7 cnv) 0).2 = col0_2 := by decide +kernel
theorem colEq0 : signal (table 7 cnv) 0 = col0 :=
  Prod.ext raw0_1 raw0_2
theorem rot0 : agrees dom (col0_1 ||| col0_2) dom &&
    agrees dom (net.foldl Probe.exchange col0_1) col0_2 &&
    agrees dom (net.foldl Probe.exchange col0_2) (col0_1 ^^^ col0_2) := by decide +kernel
theorem raw1_1 : (signal (table 7 cnv) 1).1 = col1_1 := by decide +kernel
theorem raw1_2 : (signal (table 7 cnv) 1).2 = col1_2 := by decide +kernel
theorem colEq1 : signal (table 7 cnv) 1 = col1 :=
  Prod.ext raw1_1 raw1_2
theorem rot1 : agrees dom (col1_1 ||| col1_2) dom &&
    agrees dom (net.foldl Probe.exchange col1_1) col1_2 &&
    agrees dom (net.foldl Probe.exchange col1_2) (col1_1 ^^^ col1_2) := by decide +kernel
theorem raw2_1 : (signal (table 7 cnv) 2).1 = col2_1 := by decide +kernel
theorem raw2_2 : (signal (table 7 cnv) 2).2 = col2_2 := by decide +kernel
theorem colEq2 : signal (table 7 cnv) 2 = col2 :=
  Prod.ext raw2_1 raw2_2
theorem rot2 : agrees dom (col2_1 ||| col2_2) dom &&
    agrees dom (net.foldl Probe.exchange col2_1) col2_2 &&
    agrees dom (net.foldl Probe.exchange col2_2) (col2_1 ^^^ col2_2) := by decide +kernel
theorem raw3_1 : (signal (table 7 cnv) 3).1 = col3_1 := by decide +kernel
theorem raw3_2 : (signal (table 7 cnv) 3).2 = col3_2 := by decide +kernel
theorem colEq3 : signal (table 7 cnv) 3 = col3 :=
  Prod.ext raw3_1 raw3_2
theorem rot3 : agrees dom (col3_1 ||| col3_2) dom &&
    agrees dom (net.foldl Probe.exchange col3_1) col3_2 &&
    agrees dom (net.foldl Probe.exchange col3_2) (col3_1 ^^^ col3_2) := by decide +kernel
theorem raw4_1 : (signal (table 7 cnv) 4).1 = col4_1 := by decide +kernel
theorem raw4_2 : (signal (table 7 cnv) 4).2 = col4_2 := by decide +kernel
theorem colEq4 : signal (table 7 cnv) 4 = col4 :=
  Prod.ext raw4_1 raw4_2
theorem rot4 : agrees dom (col4_1 ||| col4_2) dom &&
    agrees dom (net.foldl Probe.exchange col4_1) col4_2 &&
    agrees dom (net.foldl Probe.exchange col4_2) (col4_1 ^^^ col4_2) := by decide +kernel
theorem raw5_1 : (signal (table 7 cnv) 5).1 = col5_1 := by decide +kernel
theorem raw5_2 : (signal (table 7 cnv) 5).2 = col5_2 := by decide +kernel
theorem colEq5 : signal (table 7 cnv) 5 = col5 :=
  Prod.ext raw5_1 raw5_2
theorem rot5 : agrees dom (col5_1 ||| col5_2) dom &&
    agrees dom (net.foldl Probe.exchange col5_1) col5_2 &&
    agrees dom (net.foldl Probe.exchange col5_2) (col5_1 ^^^ col5_2) := by decide +kernel
theorem raw6_1 : (signal (table 7 cnv) 6).1 = col6_1 := by decide +kernel
theorem raw6_2 : (signal (table 7 cnv) 6).2 = col6_2 := by decide +kernel
theorem colEq6 : signal (table 7 cnv) 6 = col6 :=
  Prod.ext raw6_1 raw6_2
theorem rot6 : agrees dom (col6_1 ||| col6_2) dom &&
    agrees dom (net.foldl Probe.exchange col6_1) col6_2 &&
    agrees dom (net.foldl Probe.exchange col6_2) (col6_1 ^^^ col6_2) := by decide +kernel
theorem grade0 : checkGrade 7 0 1 0 (restrict 0 32 cs) = true := by decide +kernel
theorem grade2 : checkGrade 7 2 32 21 (restrict 32 64 cs) = true := by decide +kernel
theorem grade4 : checkGrade 7 4 64 35 (restrict 96 512 cs) = true := by decide +kernel
theorem grade6 : checkGrade 7 6 8 7 (restrict 608 256 cs) = true := by decide +kernel
theorem eqTable : table 7 cnv = cs :=
  (link colEq0 (link colEq1 (link colEq2 (link colEq3 (link colEq4 (link colEq5 (link colEq6 rfl)))))))
theorem shape_ok : checkShapes 7 cs 0 gs = true :=
  (both grade0 (both grade2 (both grade4 (both grade6 rfl))))
theorem cyc_ok : checkCycle dom net cs = true :=
  both fixed (both rot0 (both rot1 (both rot2 (both rot3 (both rot4 (both rot5 (both rot6 rfl)))))))
theorem routing : Routing 7 gs cnv net where
  layout := by decide +kernel
  conversion := by decide +kernel
  switches := by decide +kernel
  image := by decide +kernel
  lanes := by rw [eqTable]; exact shape_ok
  cycle := by rw [eqTable]; exact cyc_ok
#print axioms routing

end Routes7
