import Wires11
import DFlat.Generic.Bridge
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open DFlat DFlat.Slice Wires11
namespace Routes11
def gs : List Probe.Feasible.Shape := [(0, 1, 32, 0), (2, 64, 128, 55), (4, 352, 2816, 330), (6, 480, 15360, 462), (8, 256, 32768, 165), (10, 16, 8192, 11)]
private theorem both {a b : Bool} (ha : a = true) (hb : b = true) :
    (a && b) = true := by simp [ha,hb]
private theorem link {a b : Pair} {xs ys : Planes} (ha : a = b) (hb : xs = ys) :
    a::xs = b::ys := by rw [ha,hb]
def dom := validMask gs
theorem fixed : net.foldl Probe.exchange dom == dom := by decide +kernel
theorem raw0_1 : (signal (table 11 cnv) 0).1 = col0_1 := by decide +kernel
theorem raw0_2 : (signal (table 11 cnv) 0).2 = col0_2 := by decide +kernel
theorem colEq0 : signal (table 11 cnv) 0 = col0 :=
  Prod.ext raw0_1 raw0_2
theorem rot0 : agrees dom (col0_1 ||| col0_2) dom &&
    agrees dom (net.foldl Probe.exchange col0_1) col0_2 &&
    agrees dom (net.foldl Probe.exchange col0_2) (col0_1 ^^^ col0_2) := by decide +kernel
theorem raw1_1 : (signal (table 11 cnv) 1).1 = col1_1 := by decide +kernel
theorem raw1_2 : (signal (table 11 cnv) 1).2 = col1_2 := by decide +kernel
theorem colEq1 : signal (table 11 cnv) 1 = col1 :=
  Prod.ext raw1_1 raw1_2
theorem rot1 : agrees dom (col1_1 ||| col1_2) dom &&
    agrees dom (net.foldl Probe.exchange col1_1) col1_2 &&
    agrees dom (net.foldl Probe.exchange col1_2) (col1_1 ^^^ col1_2) := by decide +kernel
theorem raw2_1 : (signal (table 11 cnv) 2).1 = col2_1 := by decide +kernel
theorem raw2_2 : (signal (table 11 cnv) 2).2 = col2_2 := by decide +kernel
theorem colEq2 : signal (table 11 cnv) 2 = col2 :=
  Prod.ext raw2_1 raw2_2
theorem rot2 : agrees dom (col2_1 ||| col2_2) dom &&
    agrees dom (net.foldl Probe.exchange col2_1) col2_2 &&
    agrees dom (net.foldl Probe.exchange col2_2) (col2_1 ^^^ col2_2) := by decide +kernel
theorem raw3_1 : (signal (table 11 cnv) 3).1 = col3_1 := by decide +kernel
theorem raw3_2 : (signal (table 11 cnv) 3).2 = col3_2 := by decide +kernel
theorem colEq3 : signal (table 11 cnv) 3 = col3 :=
  Prod.ext raw3_1 raw3_2
theorem rot3 : agrees dom (col3_1 ||| col3_2) dom &&
    agrees dom (net.foldl Probe.exchange col3_1) col3_2 &&
    agrees dom (net.foldl Probe.exchange col3_2) (col3_1 ^^^ col3_2) := by decide +kernel
theorem raw4_1 : (signal (table 11 cnv) 4).1 = col4_1 := by decide +kernel
theorem raw4_2 : (signal (table 11 cnv) 4).2 = col4_2 := by decide +kernel
theorem colEq4 : signal (table 11 cnv) 4 = col4 :=
  Prod.ext raw4_1 raw4_2
theorem rot4 : agrees dom (col4_1 ||| col4_2) dom &&
    agrees dom (net.foldl Probe.exchange col4_1) col4_2 &&
    agrees dom (net.foldl Probe.exchange col4_2) (col4_1 ^^^ col4_2) := by decide +kernel
theorem raw5_1 : (signal (table 11 cnv) 5).1 = col5_1 := by decide +kernel
theorem raw5_2 : (signal (table 11 cnv) 5).2 = col5_2 := by decide +kernel
theorem colEq5 : signal (table 11 cnv) 5 = col5 :=
  Prod.ext raw5_1 raw5_2
theorem rot5 : agrees dom (col5_1 ||| col5_2) dom &&
    agrees dom (net.foldl Probe.exchange col5_1) col5_2 &&
    agrees dom (net.foldl Probe.exchange col5_2) (col5_1 ^^^ col5_2) := by decide +kernel
theorem raw6_1 : (signal (table 11 cnv) 6).1 = col6_1 := by decide +kernel
theorem raw6_2 : (signal (table 11 cnv) 6).2 = col6_2 := by decide +kernel
theorem colEq6 : signal (table 11 cnv) 6 = col6 :=
  Prod.ext raw6_1 raw6_2
theorem rot6 : agrees dom (col6_1 ||| col6_2) dom &&
    agrees dom (net.foldl Probe.exchange col6_1) col6_2 &&
    agrees dom (net.foldl Probe.exchange col6_2) (col6_1 ^^^ col6_2) := by decide +kernel
theorem raw7_1 : (signal (table 11 cnv) 7).1 = col7_1 := by decide +kernel
theorem raw7_2 : (signal (table 11 cnv) 7).2 = col7_2 := by decide +kernel
theorem colEq7 : signal (table 11 cnv) 7 = col7 :=
  Prod.ext raw7_1 raw7_2
theorem rot7 : agrees dom (col7_1 ||| col7_2) dom &&
    agrees dom (net.foldl Probe.exchange col7_1) col7_2 &&
    agrees dom (net.foldl Probe.exchange col7_2) (col7_1 ^^^ col7_2) := by decide +kernel
theorem raw8_1 : (signal (table 11 cnv) 8).1 = col8_1 := by decide +kernel
theorem raw8_2 : (signal (table 11 cnv) 8).2 = col8_2 := by decide +kernel
theorem colEq8 : signal (table 11 cnv) 8 = col8 :=
  Prod.ext raw8_1 raw8_2
theorem rot8 : agrees dom (col8_1 ||| col8_2) dom &&
    agrees dom (net.foldl Probe.exchange col8_1) col8_2 &&
    agrees dom (net.foldl Probe.exchange col8_2) (col8_1 ^^^ col8_2) := by decide +kernel
theorem raw9_1 : (signal (table 11 cnv) 9).1 = col9_1 := by decide +kernel
theorem raw9_2 : (signal (table 11 cnv) 9).2 = col9_2 := by decide +kernel
theorem colEq9 : signal (table 11 cnv) 9 = col9 :=
  Prod.ext raw9_1 raw9_2
theorem rot9 : agrees dom (col9_1 ||| col9_2) dom &&
    agrees dom (net.foldl Probe.exchange col9_1) col9_2 &&
    agrees dom (net.foldl Probe.exchange col9_2) (col9_1 ^^^ col9_2) := by decide +kernel
theorem raw10_1 : (signal (table 11 cnv) 10).1 = col10_1 := by decide +kernel
theorem raw10_2 : (signal (table 11 cnv) 10).2 = col10_2 := by decide +kernel
theorem colEq10 : signal (table 11 cnv) 10 = col10 :=
  Prod.ext raw10_1 raw10_2
theorem rot10 : agrees dom (col10_1 ||| col10_2) dom &&
    agrees dom (net.foldl Probe.exchange col10_1) col10_2 &&
    agrees dom (net.foldl Probe.exchange col10_2) (col10_1 ^^^ col10_2) := by decide +kernel
theorem grade0 : checkGrade 11 0 1 0 (restrict 0 32 cs) = true := by decide +kernel
theorem grade2 : checkGrade 11 2 64 55 (restrict 32 128 cs) = true := by decide +kernel
theorem grade4 : checkGrade 11 4 352 330 (restrict 160 2816 cs) = true := by decide +kernel
theorem grade6 : checkGrade 11 6 480 462 (restrict 2976 15360 cs) = true := by decide +kernel
theorem grade8 : checkGrade 11 8 256 165 (restrict 18336 32768 cs) = true := by decide +kernel
theorem grade10 : checkGrade 11 10 16 11 (restrict 51104 8192 cs) = true := by decide +kernel
theorem eqTable : table 11 cnv = cs :=
  (link colEq0 (link colEq1 (link colEq2 (link colEq3 (link colEq4 (link colEq5 (link colEq6 (link colEq7 (link colEq8 (link colEq9 (link colEq10 rfl)))))))))))
theorem shape_ok : checkShapes 11 cs 0 gs = true :=
  (both grade0 (both grade2 (both grade4 (both grade6 (both grade8 (both grade10 rfl))))))
theorem cyc_ok : checkCycle dom net cs = true :=
  both fixed (both rot0 (both rot1 (both rot2 (both rot3 (both rot4 (both rot5 (both rot6 (both rot7 (both rot8 (both rot9 (both rot10 rfl)))))))))))
theorem routing : Routing 11 gs cnv net where
  layout := by decide +kernel
  conversion := by decide +kernel
  switches := by decide +kernel
  image := by decide +kernel
  lanes := by rw [eqTable]; exact shape_ok
  cycle := by rw [eqTable]; exact cyc_ok
#print axioms routing

end Routes11
