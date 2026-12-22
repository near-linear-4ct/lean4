import Wires18
import DFlat.Generic.Bridge
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open DFlat DFlat.Slice Wires18
namespace Routes18
def gs : List Probe.Feasible.Shape := [(0, 1, 32, 1), (2, 256, 512, 153), (4, 3072, 24576, 3060), (6, 18592, 594944, 18564), (8, 43776, 5603328, 43758), (10, 43776, 22413312, 43758), (12, 18592, 38076416, 18564), (14, 3072, 25165824, 3060), (16, 256, 8388608, 153), (18, 1, 131072, 1)]
private theorem both {a b : Bool} (ha : a = true) (hb : b = true) :
    (a && b) = true := by simp [ha,hb]
private theorem link {a b : Pair} {xs ys : Planes} (ha : a = b) (hb : xs = ys) :
    a::xs = b::ys := by rw [ha,hb]
def dom := validMask gs
theorem fixed : net.foldl Probe.exchange dom == dom := by decide +kernel
theorem raw0_1 : (signal (table 18 cnv) 0).1 = col0_1 := by decide +kernel
theorem raw0_2 : (signal (table 18 cnv) 0).2 = col0_2 := by decide +kernel
theorem colEq0 : signal (table 18 cnv) 0 = col0 :=
  Prod.ext raw0_1 raw0_2
theorem rot0 : agrees dom (col0_1 ||| col0_2) dom &&
    agrees dom (net.foldl Probe.exchange col0_1) col0_2 &&
    agrees dom (net.foldl Probe.exchange col0_2) (col0_1 ^^^ col0_2) := by decide +kernel
theorem raw1_1 : (signal (table 18 cnv) 1).1 = col1_1 := by decide +kernel
theorem raw1_2 : (signal (table 18 cnv) 1).2 = col1_2 := by decide +kernel
theorem colEq1 : signal (table 18 cnv) 1 = col1 :=
  Prod.ext raw1_1 raw1_2
theorem rot1 : agrees dom (col1_1 ||| col1_2) dom &&
    agrees dom (net.foldl Probe.exchange col1_1) col1_2 &&
    agrees dom (net.foldl Probe.exchange col1_2) (col1_1 ^^^ col1_2) := by decide +kernel
theorem raw2_1 : (signal (table 18 cnv) 2).1 = col2_1 := by decide +kernel
theorem raw2_2 : (signal (table 18 cnv) 2).2 = col2_2 := by decide +kernel
theorem colEq2 : signal (table 18 cnv) 2 = col2 :=
  Prod.ext raw2_1 raw2_2
theorem rot2 : agrees dom (col2_1 ||| col2_2) dom &&
    agrees dom (net.foldl Probe.exchange col2_1) col2_2 &&
    agrees dom (net.foldl Probe.exchange col2_2) (col2_1 ^^^ col2_2) := by decide +kernel
theorem raw3_1 : (signal (table 18 cnv) 3).1 = col3_1 := by decide +kernel
theorem raw3_2 : (signal (table 18 cnv) 3).2 = col3_2 := by decide +kernel
theorem colEq3 : signal (table 18 cnv) 3 = col3 :=
  Prod.ext raw3_1 raw3_2
theorem rot3 : agrees dom (col3_1 ||| col3_2) dom &&
    agrees dom (net.foldl Probe.exchange col3_1) col3_2 &&
    agrees dom (net.foldl Probe.exchange col3_2) (col3_1 ^^^ col3_2) := by decide +kernel
theorem raw4_1 : (signal (table 18 cnv) 4).1 = col4_1 := by decide +kernel
theorem raw4_2 : (signal (table 18 cnv) 4).2 = col4_2 := by decide +kernel
theorem colEq4 : signal (table 18 cnv) 4 = col4 :=
  Prod.ext raw4_1 raw4_2
theorem rot4 : agrees dom (col4_1 ||| col4_2) dom &&
    agrees dom (net.foldl Probe.exchange col4_1) col4_2 &&
    agrees dom (net.foldl Probe.exchange col4_2) (col4_1 ^^^ col4_2) := by decide +kernel
theorem raw5_1 : (signal (table 18 cnv) 5).1 = col5_1 := by decide +kernel
theorem raw5_2 : (signal (table 18 cnv) 5).2 = col5_2 := by decide +kernel
theorem colEq5 : signal (table 18 cnv) 5 = col5 :=
  Prod.ext raw5_1 raw5_2
theorem rot5 : agrees dom (col5_1 ||| col5_2) dom &&
    agrees dom (net.foldl Probe.exchange col5_1) col5_2 &&
    agrees dom (net.foldl Probe.exchange col5_2) (col5_1 ^^^ col5_2) := by decide +kernel
theorem raw6_1 : (signal (table 18 cnv) 6).1 = col6_1 := by decide +kernel
theorem raw6_2 : (signal (table 18 cnv) 6).2 = col6_2 := by decide +kernel
theorem colEq6 : signal (table 18 cnv) 6 = col6 :=
  Prod.ext raw6_1 raw6_2
theorem rot6 : agrees dom (col6_1 ||| col6_2) dom &&
    agrees dom (net.foldl Probe.exchange col6_1) col6_2 &&
    agrees dom (net.foldl Probe.exchange col6_2) (col6_1 ^^^ col6_2) := by decide +kernel
theorem raw7_1 : (signal (table 18 cnv) 7).1 = col7_1 := by decide +kernel
theorem raw7_2 : (signal (table 18 cnv) 7).2 = col7_2 := by decide +kernel
theorem colEq7 : signal (table 18 cnv) 7 = col7 :=
  Prod.ext raw7_1 raw7_2
theorem rot7 : agrees dom (col7_1 ||| col7_2) dom &&
    agrees dom (net.foldl Probe.exchange col7_1) col7_2 &&
    agrees dom (net.foldl Probe.exchange col7_2) (col7_1 ^^^ col7_2) := by decide +kernel
theorem raw8_1 : (signal (table 18 cnv) 8).1 = col8_1 := by decide +kernel
theorem raw8_2 : (signal (table 18 cnv) 8).2 = col8_2 := by decide +kernel
theorem colEq8 : signal (table 18 cnv) 8 = col8 :=
  Prod.ext raw8_1 raw8_2
theorem rot8 : agrees dom (col8_1 ||| col8_2) dom &&
    agrees dom (net.foldl Probe.exchange col8_1) col8_2 &&
    agrees dom (net.foldl Probe.exchange col8_2) (col8_1 ^^^ col8_2) := by decide +kernel
theorem raw9_1 : (signal (table 18 cnv) 9).1 = col9_1 := by decide +kernel
theorem raw9_2 : (signal (table 18 cnv) 9).2 = col9_2 := by decide +kernel
theorem colEq9 : signal (table 18 cnv) 9 = col9 :=
  Prod.ext raw9_1 raw9_2
theorem rot9 : agrees dom (col9_1 ||| col9_2) dom &&
    agrees dom (net.foldl Probe.exchange col9_1) col9_2 &&
    agrees dom (net.foldl Probe.exchange col9_2) (col9_1 ^^^ col9_2) := by decide +kernel
theorem raw10_1 : (signal (table 18 cnv) 10).1 = col10_1 := by decide +kernel
theorem raw10_2 : (signal (table 18 cnv) 10).2 = col10_2 := by decide +kernel
theorem colEq10 : signal (table 18 cnv) 10 = col10 :=
  Prod.ext raw10_1 raw10_2
theorem rot10 : agrees dom (col10_1 ||| col10_2) dom &&
    agrees dom (net.foldl Probe.exchange col10_1) col10_2 &&
    agrees dom (net.foldl Probe.exchange col10_2) (col10_1 ^^^ col10_2) := by decide +kernel
theorem raw11_1 : (signal (table 18 cnv) 11).1 = col11_1 := by decide +kernel
theorem raw11_2 : (signal (table 18 cnv) 11).2 = col11_2 := by decide +kernel
theorem colEq11 : signal (table 18 cnv) 11 = col11 :=
  Prod.ext raw11_1 raw11_2
theorem rot11 : agrees dom (col11_1 ||| col11_2) dom &&
    agrees dom (net.foldl Probe.exchange col11_1) col11_2 &&
    agrees dom (net.foldl Probe.exchange col11_2) (col11_1 ^^^ col11_2) := by decide +kernel
theorem raw12_1 : (signal (table 18 cnv) 12).1 = col12_1 := by decide +kernel
theorem raw12_2 : (signal (table 18 cnv) 12).2 = col12_2 := by decide +kernel
theorem colEq12 : signal (table 18 cnv) 12 = col12 :=
  Prod.ext raw12_1 raw12_2
theorem rot12 : agrees dom (col12_1 ||| col12_2) dom &&
    agrees dom (net.foldl Probe.exchange col12_1) col12_2 &&
    agrees dom (net.foldl Probe.exchange col12_2) (col12_1 ^^^ col12_2) := by decide +kernel
theorem raw13_1 : (signal (table 18 cnv) 13).1 = col13_1 := by decide +kernel
theorem raw13_2 : (signal (table 18 cnv) 13).2 = col13_2 := by decide +kernel
theorem colEq13 : signal (table 18 cnv) 13 = col13 :=
  Prod.ext raw13_1 raw13_2
theorem rot13 : agrees dom (col13_1 ||| col13_2) dom &&
    agrees dom (net.foldl Probe.exchange col13_1) col13_2 &&
    agrees dom (net.foldl Probe.exchange col13_2) (col13_1 ^^^ col13_2) := by decide +kernel
theorem raw14_1 : (signal (table 18 cnv) 14).1 = col14_1 := by decide +kernel
theorem raw14_2 : (signal (table 18 cnv) 14).2 = col14_2 := by decide +kernel
theorem colEq14 : signal (table 18 cnv) 14 = col14 :=
  Prod.ext raw14_1 raw14_2
theorem rot14 : agrees dom (col14_1 ||| col14_2) dom &&
    agrees dom (net.foldl Probe.exchange col14_1) col14_2 &&
    agrees dom (net.foldl Probe.exchange col14_2) (col14_1 ^^^ col14_2) := by decide +kernel
theorem raw15_1 : (signal (table 18 cnv) 15).1 = col15_1 := by decide +kernel
theorem raw15_2 : (signal (table 18 cnv) 15).2 = col15_2 := by decide +kernel
theorem colEq15 : signal (table 18 cnv) 15 = col15 :=
  Prod.ext raw15_1 raw15_2
theorem rot15 : agrees dom (col15_1 ||| col15_2) dom &&
    agrees dom (net.foldl Probe.exchange col15_1) col15_2 &&
    agrees dom (net.foldl Probe.exchange col15_2) (col15_1 ^^^ col15_2) := by decide +kernel
theorem raw16_1 : (signal (table 18 cnv) 16).1 = col16_1 := by decide +kernel
theorem raw16_2 : (signal (table 18 cnv) 16).2 = col16_2 := by decide +kernel
theorem colEq16 : signal (table 18 cnv) 16 = col16 :=
  Prod.ext raw16_1 raw16_2
theorem rot16 : agrees dom (col16_1 ||| col16_2) dom &&
    agrees dom (net.foldl Probe.exchange col16_1) col16_2 &&
    agrees dom (net.foldl Probe.exchange col16_2) (col16_1 ^^^ col16_2) := by decide +kernel
theorem raw17_1 : (signal (table 18 cnv) 17).1 = col17_1 := by decide +kernel
theorem raw17_2 : (signal (table 18 cnv) 17).2 = col17_2 := by decide +kernel
theorem colEq17 : signal (table 18 cnv) 17 = col17 :=
  Prod.ext raw17_1 raw17_2
theorem rot17 : agrees dom (col17_1 ||| col17_2) dom &&
    agrees dom (net.foldl Probe.exchange col17_1) col17_2 &&
    agrees dom (net.foldl Probe.exchange col17_2) (col17_1 ^^^ col17_2) := by decide +kernel
theorem grade0 : checkGrade 18 0 1 1 (restrict 0 32 cs) = true := by decide +kernel
theorem grade2 : checkGrade 18 2 256 153 (restrict 32 512 cs) = true := by decide +kernel
theorem grade4 : checkGrade 18 4 3072 3060 (restrict 544 24576 cs) = true := by decide +kernel
theorem grade6 : checkGrade 18 6 18592 18564 (restrict 25120 594944 cs) = true := by decide +kernel
theorem grade8 : checkGrade 18 8 43776 43758 (restrict 620064 5603328 cs) = true := by decide +kernel
theorem grade10 : checkGrade 18 10 43776 43758 (restrict 6223392 22413312 cs) = true := by decide +kernel
theorem grade12 : checkGrade 18 12 18592 18564 (restrict 28636704 38076416 cs) = true := by decide +kernel
theorem grade14 : checkGrade 18 14 3072 3060 (restrict 66713120 25165824 cs) = true := by decide +kernel
theorem grade16 : checkGrade 18 16 256 153 (restrict 91878944 8388608 cs) = true := by decide +kernel
theorem grade18 : checkGrade 18 18 1 1 (restrict 100267552 131072 cs) = true := by decide +kernel
theorem eqTable : table 18 cnv = cs :=
  (link colEq0 (link colEq1 (link colEq2 (link colEq3 (link colEq4 (link colEq5 (link colEq6 (link colEq7 (link colEq8 (link colEq9 (link colEq10 (link colEq11 (link colEq12 (link colEq13 (link colEq14 (link colEq15 (link colEq16 (link colEq17 rfl))))))))))))))))))
theorem shape_ok : checkShapes 18 cs 0 gs = true :=
  (both grade0 (both grade2 (both grade4 (both grade6 (both grade8 (both grade10 (both grade12 (both grade14 (both grade16 (both grade18 rfl))))))))))
theorem cyc_ok : checkCycle dom net cs = true :=
  both fixed (both rot0 (both rot1 (both rot2 (both rot3 (both rot4 (both rot5 (both rot6 (both rot7 (both rot8 (both rot9 (both rot10 (both rot11 (both rot12 (both rot13 (both rot14 (both rot15 (both rot16 (both rot17 rfl))))))))))))))))))
theorem routing : Routing 18 gs cnv net where
  layout := by decide +kernel
  conversion := by decide +kernel
  switches := by decide +kernel
  image := by decide +kernel
  lanes := by rw [eqTable]; exact shape_ok
  cycle := by rw [eqTable]; exact cyc_ok
#print axioms routing

end Routes18
