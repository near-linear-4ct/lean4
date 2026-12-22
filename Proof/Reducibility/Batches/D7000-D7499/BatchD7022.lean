import Routes18
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires18 Routes18
namespace Bench.D7022
namespace D7022
noncomputable def patch : Patch := ⟨18, 17, [(0, 1), (0, 17), (0, 21), (0, 25), (0, 34), (1, 2), (1, 34), (2, 3), (2, 33), (2, 34), (3, 4), (3, 32), (3, 33), (4, 5), (4, 32), (5, 6), (5, 29), (5, 31), (5, 32), (6, 7), (6, 31), (7, 8), (7, 30), (7, 31), (8, 9), (8, 30), (9, 10), (9, 19), (9, 30), (10, 11), (10, 18), (10, 19), (10, 24), (11, 12), (11, 24), (11, 26), (12, 13), (12, 26), (13, 14), (13, 23), (13, 26), (13, 27), (14, 15), (14, 27), (15, 16), (15, 27), (15, 28), (16, 17), (16, 28), (17, 25), (17, 28), (18, 19), (18, 20), (18, 21), (18, 22), (18, 23), (18, 24), (19, 20), (19, 29), (19, 30), (19, 31), (20, 21), (20, 29), (20, 32), (21, 22), (21, 25), (21, 32), (21, 33), (21, 34), (22, 23), (22, 25), (22, 28), (23, 24), (23, 26), (23, 27), (23, 28), (24, 26), (25, 28), (27, 28), (29, 31), (29, 32), (30, 31), (32, 33), (33, 34)]⟩
def events : List Event := [
  ⟨[], 0, [70, 71, 77], [[70, 71, 77]]⟩,
  ⟨[(0, 2)], 1, [64, 65], [[64, 65, 70]]⟩,
  ⟨[(1, 3)], 1, [69, 75], [[69, 71, 75]]⟩,
  ⟨[(2, 4)], 2, [53, 55], [[54, 55, 69], [53, 54, 64]]⟩,
  ⟨[(0, 4)], 1, [49, 50], [[49, 50, 77]]⟩,
  ⟨[(4, 5)], 1, [3], [[1, 3, 49]]⟩,
  ⟨[(1, 4)], 2, [2], [[2, 3, 65]]⟩,
  ⟨[(3, 4)], 1, [52, 61], [[52, 53, 61]]⟩,
  ⟨[(3, 5)], 1, [4, 68], [[2, 4, 68]]⟩,
  ⟨[], 1, [67, 83], [[67, 68, 83]]⟩,
  ⟨[(3, 7)], 2, [63, 82], [[61, 63, 66], [66, 67, 82]]⟩,
  ⟨[(4, 7)], 1, [51, 57], [[51, 52, 57]]⟩,
  ⟨[(6, 7)], 2, [58, 80], [[62, 63, 80], [57, 58, 62]]⟩,
  ⟨[(4, 8)], 1, [11, 12], [[11, 12, 82]]⟩,
  ⟨[(3, 8)], 2, [7, 9], [[7, 8, 12], [8, 9, 83]]⟩,
  ⟨[(5, 8)], 2, [0, 5], [[0, 4, 6], [5, 6, 9]]⟩,
  ⟨[(6, 9)], 1, [30, 31], [[30, 31, 51]]⟩,
  ⟨[(0, 10)], 2, [32, 72], [[55, 56, 72], [30, 32, 56]]⟩,
  ⟨[], 1, [73, 76], [[72, 73, 76]]⟩,
  ⟨[(9, 10)], 2, [29, 35], [[29, 32, 34], [34, 35, 76]]⟩,
  ⟨[(7, 11)], 1, [60, 79], [[58, 60, 79]]⟩,
  ⟨[(4, 11)], 2, [17, 18], [[16, 18, 80], [16, 17, 79]]⟩,
  ⟨[(9, 12)], 1, [39, 40], [[39, 40, 73]]⟩,
  ⟨[(7, 12)], 2, [33, 36], [[36, 37, 40], [33, 35, 37]]⟩,
  ⟨[(2, 12), (7, 13)], 2, [41, 78], [[39, 41, 74], [74, 75, 78]]⟩,
  ⟨[], 1, [45, 46], [[45, 46, 78]]⟩,
  ⟨[(12, 14)], 2, [38, 42], [[42, 43, 45], [38, 41, 43]]⟩,
  ⟨[(3, 13), (9, 14)], 2, [10, 13], [[13, 14, 18], [10, 11, 14]]⟩,
  ⟨[(4, 14)], 1, [59, 81], [[59, 60, 81]]⟩,
  ⟨[(0, 15)], 2, [26, 28], [[26, 27, 31], [27, 28, 59]]⟩,
  ⟨[(1, 14), (12, 15)], 2, [44, 47], [[44, 46, 48], [47, 48, 50]]⟩,
  ⟨[(12, 15)], 1, [24, 25], [[24, 25, 28]]⟩,
  ⟨[(0, 15)], 2, [21, 23], [[22, 23, 81], [21, 22, 25]]⟩,
  ⟨[(11, 15)], 2, [15, 19], [[19, 20, 23], [15, 17, 20]]⟩,
  ⟨[(0, 8), (1, 6), (2, 5), (3, 13), (5, 15), (6, 16), (7, 11), (9, 16), (11, 15), (12, 15), (14, 16), (15, 16)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1160291489, 153658529, 4503600787661985, 4, 18014399669773473, 627688645793, 4381516961, 8, 34983158945, 2276956087457, 75119601427617, 74913, 4760737, 140449, 2209, 289, 16],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49], [], [], [], [], [29], [], [], [29, 30], [], [], [31], [], [11], [], [], [], [10, 11], [], [1], [], [], [0, 1], [], [3], [], [], [3, 4], [], [], [7], [], [], [23], [], [], [18], [], [], [17, 18], [], [], [13], [], [12, 13], [], [], [5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49], [5, 6], [7, 28], [], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 20, 21, 22, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41], [], [17, 18, 19, 23, 24, 25, 26, 27], [27], [7, 28, 36], [0, 1, 2, 3, 4, 8, 9, 21, 22], [3, 4, 8], [0, 1, 2, 3, 4, 8, 9], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 20, 21, 22, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [0, 1, 2, 3, 4, 7, 8, 9, 21, 22, 28, 35, 36], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 20, 21, 22, 28, 34, 35, 36], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 20, 21, 22, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 46], [42], [29, 30, 31, 32, 33, 38, 39, 40], [29, 30, 32, 39, 40], [40], [17, 18, 19, 23, 24, 25, 26, 27, 45], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 20, 21, 22, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 46, 48], [12, 13, 14, 15, 16, 17, 18, 19, 23, 24, 25, 26, 27, 45, 47], [17, 18, 19, 23, 24, 25], [17, 18, 19], [15], [12, 13, 14, 15, 16], [23, 24], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 45, 46, 47, 48, 49], [12, 13, 14], [21], [10, 11, 20], [0, 1, 2], [31, 33], [29, 30, 32]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7022


open D7022
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
def acts := DFlat.Cache.actions LocalDB.db empty events
def p0 : Nat := snapshot% ((acts.take 29).foldl Probe.triangleStep 1)
theorem p0_ok : (acts.take 29).foldl Probe.triangleStep 1 = p0 := by decide +kernel
def p1 : Nat := snapshot% (((acts.drop 29).take 2).foldl Probe.triangleStep p0)
theorem p1_ok : ((acts.drop 29).take 2).foldl Probe.triangleStep p0 = p1 := by decide +kernel
def p2 : Nat := snapshot% (((acts.drop 31).take 2).foldl Probe.triangleStep p1)
theorem p2_ok : ((acts.drop 31).take 2).foldl Probe.triangleStep p1 = p2 := by decide +kernel
def p3 : Nat := snapshot% (((acts.drop 33).take 1).foldl Probe.triangleStep p2)
theorem p3_ok : ((acts.drop 33).take 1).foldl Probe.triangleStep p2 = p3 := by decide +kernel
def p4 : Nat := snapshot% ((acts.drop 34).foldl Probe.triangleStep p3)
theorem p4_ok : (acts.drop 34).foldl Probe.triangleStep p3 = p4 := by decide +kernel
def x0 : Nat := snapshot% (cnv.foldl Probe.exchange p4)
theorem x0_ok : cnv.foldl Probe.exchange p4 = x0 := by decide +kernel
theorem start_eq : init = x0 := by
  unfold init DFlat.Cache.init Probe.initial
  refine Eq.trans (congrArg (fun z => cnv.foldl Probe.exchange z) ?_) x0_ok
  refine run_piece 29 p0_ok ?_
  refine run_piece 2 p1_ok ?_
  refine run_piece 2 p2_ok ?_
  refine run_piece 1 p3_ok ?_
  exact p4_ok
theorem v0 : Verified gs net init 0 x0 := start_eq ▸ start gs net init
def g1_0 : Nat := expandGrade 0 1 (snapshot% ((oneGrade 0 1 1 x0) &&& Probe.low (shortWidth 0 1)))
theorem g1_0_ok : oneGrade 0 1 1 x0 = g1_0 := by decide +kernel
def g1_2 : Nat := expandGrade 2 256 (snapshot% ((oneGrade 2 256 153 (x0 >>> 32)) &&& Probe.low (shortWidth 2 256)))
theorem g1_2_ok : oneGrade 2 256 153 (x0 >>> 32) = g1_2 := by decide +kernel
def g1_4 : Nat := expandGrade 4 3072 (snapshot% ((oneGrade 4 3072 3060 ((x0 >>> 32) >>> 512)) &&& Probe.low (shortWidth 4 3072)))
theorem g1_4_ok : oneGrade 4 3072 3060 ((x0 >>> 32) >>> 512) = g1_4 := by decide +kernel
def g1_6 : Nat := expandGrade 6 18592 (snapshot% ((oneGrade 6 18592 18564 (((x0 >>> 32) >>> 512) >>> 24576)) &&& Probe.low (shortWidth 6 18592)))
theorem g1_6_ok : oneGrade 6 18592 18564 (((x0 >>> 32) >>> 512) >>> 24576) = g1_6 := by decide +kernel
def g1_8 : Nat := expandGrade 8 43776 (snapshot% ((oneGrade 8 43776 43758 ((((x0 >>> 32) >>> 512) >>> 24576) >>> 594944)) &&& Probe.low (shortWidth 8 43776)))
theorem g1_8_ok : oneGrade 8 43776 43758 ((((x0 >>> 32) >>> 512) >>> 24576) >>> 594944) = g1_8 := by decide +kernel
def g1_10 : Nat := expandGrade 10 43776 (snapshot% ((oneGrade 10 43776 43758 (((((x0 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328)) &&& Probe.low (shortWidth 10 43776)))
theorem g1_10_ok : oneGrade 10 43776 43758 (((((x0 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) = g1_10 := by decide +kernel
def g1_12 : Nat := expandGrade 12 18592 (snapshot% ((oneGrade 12 18592 18564 ((((((x0 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312)) &&& Probe.low (shortWidth 12 18592)))
theorem g1_12_ok : oneGrade 12 18592 18564 ((((((x0 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) = g1_12 := by decide +kernel
def g1_14 : Nat := expandGrade 14 3072 (snapshot% ((oneGrade 14 3072 3060 (((((((x0 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416)) &&& Probe.low (shortWidth 14 3072)))
theorem g1_14_ok : oneGrade 14 3072 3060 (((((((x0 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) = g1_14 := by decide +kernel
def g1_16 : Nat := expandGrade 16 256 (snapshot% ((oneGrade 16 256 153 ((((((((x0 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824)) &&& Probe.low (shortWidth 16 256)))
theorem g1_16_ok : oneGrade 16 256 153 ((((((((x0 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) = g1_16 := by decide +kernel
def g1_18 : Nat := expandGrade 18 1 (snapshot% ((oneGrade 18 1 1 (((((((((x0 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) >>> 8388608)) &&& Probe.low (shortWidth 18 1)))
theorem g1_18_ok : oneGrade 18 1 1 (((((((((x0 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) >>> 8388608) = g1_18 := by decide +kernel
def y1 := (g1_0 ||| ((g1_2 ||| ((g1_4 ||| ((g1_6 ||| ((g1_8 ||| ((g1_10 ||| ((g1_12 ||| ((g1_14 ||| ((g1_16 ||| ((g1_18 ||| (0 <<< 131072)) <<< 8388608)) <<< 25165824)) <<< 38076416)) <<< 22413312)) <<< 5603328)) <<< 594944)) <<< 24576)) <<< 512)) <<< 32))
theorem grades1 : Probe.Feasible.grades gs x0 = y1 := by
  refine grade_piece g1_0_ok ?_
  refine grade_piece g1_2_ok ?_
  refine grade_piece g1_4_ok ?_
  refine grade_piece g1_6_ok ?_
  refine grade_piece g1_8_ok ?_
  refine grade_piece g1_10_ok ?_
  refine grade_piece g1_12_ok ?_
  refine grade_piece g1_14_ok ?_
  refine grade_piece g1_16_ok ?_
  refine grade_piece g1_18_ok ?_
  rfl
def x1 : Nat := expandRows gs (snapshot% (compressRows gs (closeStep net y1)))
theorem union1 : closeStep net y1 = x1 := by decide +kernel
theorem clean1 : clean gs x1 := by decide +kernel
theorem v1 : Verified gs net init 1 x1 :=
  close_verified good perm v0 grades1 union1 clean1
def g2_0 : Nat := expandGrade 0 1 (snapshot% ((oneGrade 0 1 1 x1) &&& Probe.low (shortWidth 0 1)))
theorem g2_0_ok : oneGrade 0 1 1 x1 = g2_0 := by decide +kernel
def g2_2 : Nat := expandGrade 2 256 (snapshot% ((oneGrade 2 256 153 (x1 >>> 32)) &&& Probe.low (shortWidth 2 256)))
theorem g2_2_ok : oneGrade 2 256 153 (x1 >>> 32) = g2_2 := by decide +kernel
def g2_4 : Nat := expandGrade 4 3072 (snapshot% ((oneGrade 4 3072 3060 ((x1 >>> 32) >>> 512)) &&& Probe.low (shortWidth 4 3072)))
theorem g2_4_ok : oneGrade 4 3072 3060 ((x1 >>> 32) >>> 512) = g2_4 := by decide +kernel
def g2_6 : Nat := expandGrade 6 18592 (snapshot% ((oneGrade 6 18592 18564 (((x1 >>> 32) >>> 512) >>> 24576)) &&& Probe.low (shortWidth 6 18592)))
theorem g2_6_ok : oneGrade 6 18592 18564 (((x1 >>> 32) >>> 512) >>> 24576) = g2_6 := by decide +kernel
def g2_8 : Nat := expandGrade 8 43776 (snapshot% ((oneGrade 8 43776 43758 ((((x1 >>> 32) >>> 512) >>> 24576) >>> 594944)) &&& Probe.low (shortWidth 8 43776)))
theorem g2_8_ok : oneGrade 8 43776 43758 ((((x1 >>> 32) >>> 512) >>> 24576) >>> 594944) = g2_8 := by decide +kernel
def g2_10 : Nat := expandGrade 10 43776 (snapshot% ((oneGrade 10 43776 43758 (((((x1 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328)) &&& Probe.low (shortWidth 10 43776)))
theorem g2_10_ok : oneGrade 10 43776 43758 (((((x1 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) = g2_10 := by decide +kernel
def g2_12 : Nat := expandGrade 12 18592 (snapshot% ((oneGrade 12 18592 18564 ((((((x1 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312)) &&& Probe.low (shortWidth 12 18592)))
theorem g2_12_ok : oneGrade 12 18592 18564 ((((((x1 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) = g2_12 := by decide +kernel
def g2_14 : Nat := expandGrade 14 3072 (snapshot% ((oneGrade 14 3072 3060 (((((((x1 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416)) &&& Probe.low (shortWidth 14 3072)))
theorem g2_14_ok : oneGrade 14 3072 3060 (((((((x1 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) = g2_14 := by decide +kernel
def g2_16 : Nat := expandGrade 16 256 (snapshot% ((oneGrade 16 256 153 ((((((((x1 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824)) &&& Probe.low (shortWidth 16 256)))
theorem g2_16_ok : oneGrade 16 256 153 ((((((((x1 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) = g2_16 := by decide +kernel
def g2_18 : Nat := expandGrade 18 1 (snapshot% ((oneGrade 18 1 1 (((((((((x1 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) >>> 8388608)) &&& Probe.low (shortWidth 18 1)))
theorem g2_18_ok : oneGrade 18 1 1 (((((((((x1 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) >>> 8388608) = g2_18 := by decide +kernel
def y2 := (g2_0 ||| ((g2_2 ||| ((g2_4 ||| ((g2_6 ||| ((g2_8 ||| ((g2_10 ||| ((g2_12 ||| ((g2_14 ||| ((g2_16 ||| ((g2_18 ||| (0 <<< 131072)) <<< 8388608)) <<< 25165824)) <<< 38076416)) <<< 22413312)) <<< 5603328)) <<< 594944)) <<< 24576)) <<< 512)) <<< 32))
theorem grades2 : Probe.Feasible.grades gs x1 = y2 := by
  refine grade_piece g2_0_ok ?_
  refine grade_piece g2_2_ok ?_
  refine grade_piece g2_4_ok ?_
  refine grade_piece g2_6_ok ?_
  refine grade_piece g2_8_ok ?_
  refine grade_piece g2_10_ok ?_
  refine grade_piece g2_12_ok ?_
  refine grade_piece g2_14_ok ?_
  refine grade_piece g2_16_ok ?_
  refine grade_piece g2_18_ok ?_
  rfl
def x2 : Nat := expandRows gs (snapshot% (compressRows gs (closeStep net y2)))
theorem union2 : closeStep net y2 = x2 := by decide +kernel
theorem clean2 : clean gs x2 := by decide +kernel
theorem v2 : Verified gs net init 2 x2 :=
  close_verified good perm v1 grades2 union2 clean2
def g3_0 : Nat := expandGrade 0 1 (snapshot% ((oneGrade 0 1 1 x2) &&& Probe.low (shortWidth 0 1)))
theorem g3_0_ok : oneGrade 0 1 1 x2 = g3_0 := by decide +kernel
def g3_2 : Nat := expandGrade 2 256 (snapshot% ((oneGrade 2 256 153 (x2 >>> 32)) &&& Probe.low (shortWidth 2 256)))
theorem g3_2_ok : oneGrade 2 256 153 (x2 >>> 32) = g3_2 := by decide +kernel
def g3_4 : Nat := expandGrade 4 3072 (snapshot% ((oneGrade 4 3072 3060 ((x2 >>> 32) >>> 512)) &&& Probe.low (shortWidth 4 3072)))
theorem g3_4_ok : oneGrade 4 3072 3060 ((x2 >>> 32) >>> 512) = g3_4 := by decide +kernel
def g3_6 : Nat := expandGrade 6 18592 (snapshot% ((oneGrade 6 18592 18564 (((x2 >>> 32) >>> 512) >>> 24576)) &&& Probe.low (shortWidth 6 18592)))
theorem g3_6_ok : oneGrade 6 18592 18564 (((x2 >>> 32) >>> 512) >>> 24576) = g3_6 := by decide +kernel
def g3_8 : Nat := expandGrade 8 43776 (snapshot% ((oneGrade 8 43776 43758 ((((x2 >>> 32) >>> 512) >>> 24576) >>> 594944)) &&& Probe.low (shortWidth 8 43776)))
theorem g3_8_ok : oneGrade 8 43776 43758 ((((x2 >>> 32) >>> 512) >>> 24576) >>> 594944) = g3_8 := by decide +kernel
def g3_10 : Nat := expandGrade 10 43776 (snapshot% ((oneGrade 10 43776 43758 (((((x2 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328)) &&& Probe.low (shortWidth 10 43776)))
theorem g3_10_ok : oneGrade 10 43776 43758 (((((x2 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) = g3_10 := by decide +kernel
def g3_12 : Nat := expandGrade 12 18592 (snapshot% ((oneGrade 12 18592 18564 ((((((x2 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312)) &&& Probe.low (shortWidth 12 18592)))
theorem g3_12_ok : oneGrade 12 18592 18564 ((((((x2 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) = g3_12 := by decide +kernel
def g3_14 : Nat := expandGrade 14 3072 (snapshot% ((oneGrade 14 3072 3060 (((((((x2 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416)) &&& Probe.low (shortWidth 14 3072)))
theorem g3_14_ok : oneGrade 14 3072 3060 (((((((x2 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) = g3_14 := by decide +kernel
def g3_16 : Nat := expandGrade 16 256 (snapshot% ((oneGrade 16 256 153 ((((((((x2 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824)) &&& Probe.low (shortWidth 16 256)))
theorem g3_16_ok : oneGrade 16 256 153 ((((((((x2 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) = g3_16 := by decide +kernel
def g3_18 : Nat := expandGrade 18 1 (snapshot% ((oneGrade 18 1 1 (((((((((x2 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) >>> 8388608)) &&& Probe.low (shortWidth 18 1)))
theorem g3_18_ok : oneGrade 18 1 1 (((((((((x2 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) >>> 8388608) = g3_18 := by decide +kernel
def y3 := (g3_0 ||| ((g3_2 ||| ((g3_4 ||| ((g3_6 ||| ((g3_8 ||| ((g3_10 ||| ((g3_12 ||| ((g3_14 ||| ((g3_16 ||| ((g3_18 ||| (0 <<< 131072)) <<< 8388608)) <<< 25165824)) <<< 38076416)) <<< 22413312)) <<< 5603328)) <<< 594944)) <<< 24576)) <<< 512)) <<< 32))
theorem grades3 : Probe.Feasible.grades gs x2 = y3 := by
  refine grade_piece g3_0_ok ?_
  refine grade_piece g3_2_ok ?_
  refine grade_piece g3_4_ok ?_
  refine grade_piece g3_6_ok ?_
  refine grade_piece g3_8_ok ?_
  refine grade_piece g3_10_ok ?_
  refine grade_piece g3_12_ok ?_
  refine grade_piece g3_14_ok ?_
  refine grade_piece g3_16_ok ?_
  refine grade_piece g3_18_ok ?_
  rfl
def x3 : Nat := expandRows gs (snapshot% (compressRows gs (closeStep net y3)))
theorem union3 : closeStep net y3 = x3 := by decide +kernel
theorem clean3 : clean gs x3 := by decide +kernel
theorem v3 : Verified gs net init 3 x3 :=
  close_verified good perm v2 grades3 union3 clean3
def g4_0 : Nat := expandGrade 0 1 (snapshot% ((oneGrade 0 1 1 x3) &&& Probe.low (shortWidth 0 1)))
theorem g4_0_ok : oneGrade 0 1 1 x3 = g4_0 := by decide +kernel
def g4_2 : Nat := expandGrade 2 256 (snapshot% ((oneGrade 2 256 153 (x3 >>> 32)) &&& Probe.low (shortWidth 2 256)))
theorem g4_2_ok : oneGrade 2 256 153 (x3 >>> 32) = g4_2 := by decide +kernel
def g4_4 : Nat := expandGrade 4 3072 (snapshot% ((oneGrade 4 3072 3060 ((x3 >>> 32) >>> 512)) &&& Probe.low (shortWidth 4 3072)))
theorem g4_4_ok : oneGrade 4 3072 3060 ((x3 >>> 32) >>> 512) = g4_4 := by decide +kernel
def g4_6 : Nat := expandGrade 6 18592 (snapshot% ((oneGrade 6 18592 18564 (((x3 >>> 32) >>> 512) >>> 24576)) &&& Probe.low (shortWidth 6 18592)))
theorem g4_6_ok : oneGrade 6 18592 18564 (((x3 >>> 32) >>> 512) >>> 24576) = g4_6 := by decide +kernel
def g4_8 : Nat := expandGrade 8 43776 (snapshot% ((oneGrade 8 43776 43758 ((((x3 >>> 32) >>> 512) >>> 24576) >>> 594944)) &&& Probe.low (shortWidth 8 43776)))
theorem g4_8_ok : oneGrade 8 43776 43758 ((((x3 >>> 32) >>> 512) >>> 24576) >>> 594944) = g4_8 := by decide +kernel
def g4_10 : Nat := expandGrade 10 43776 (snapshot% ((oneGrade 10 43776 43758 (((((x3 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328)) &&& Probe.low (shortWidth 10 43776)))
theorem g4_10_ok : oneGrade 10 43776 43758 (((((x3 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) = g4_10 := by decide +kernel
def g4_12 : Nat := expandGrade 12 18592 (snapshot% ((oneGrade 12 18592 18564 ((((((x3 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312)) &&& Probe.low (shortWidth 12 18592)))
theorem g4_12_ok : oneGrade 12 18592 18564 ((((((x3 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) = g4_12 := by decide +kernel
def g4_14 : Nat := expandGrade 14 3072 (snapshot% ((oneGrade 14 3072 3060 (((((((x3 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416)) &&& Probe.low (shortWidth 14 3072)))
theorem g4_14_ok : oneGrade 14 3072 3060 (((((((x3 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) = g4_14 := by decide +kernel
def g4_16 : Nat := expandGrade 16 256 (snapshot% ((oneGrade 16 256 153 ((((((((x3 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824)) &&& Probe.low (shortWidth 16 256)))
theorem g4_16_ok : oneGrade 16 256 153 ((((((((x3 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) = g4_16 := by decide +kernel
def g4_18 : Nat := expandGrade 18 1 (snapshot% ((oneGrade 18 1 1 (((((((((x3 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) >>> 8388608)) &&& Probe.low (shortWidth 18 1)))
theorem g4_18_ok : oneGrade 18 1 1 (((((((((x3 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) >>> 8388608) = g4_18 := by decide +kernel
def y4 := (g4_0 ||| ((g4_2 ||| ((g4_4 ||| ((g4_6 ||| ((g4_8 ||| ((g4_10 ||| ((g4_12 ||| ((g4_14 ||| ((g4_16 ||| ((g4_18 ||| (0 <<< 131072)) <<< 8388608)) <<< 25165824)) <<< 38076416)) <<< 22413312)) <<< 5603328)) <<< 594944)) <<< 24576)) <<< 512)) <<< 32))
theorem grades4 : Probe.Feasible.grades gs x3 = y4 := by
  refine grade_piece g4_0_ok ?_
  refine grade_piece g4_2_ok ?_
  refine grade_piece g4_4_ok ?_
  refine grade_piece g4_6_ok ?_
  refine grade_piece g4_8_ok ?_
  refine grade_piece g4_10_ok ?_
  refine grade_piece g4_12_ok ?_
  refine grade_piece g4_14_ok ?_
  refine grade_piece g4_16_ok ?_
  refine grade_piece g4_18_ok ?_
  rfl
def x4 : Nat := expandRows gs (snapshot% (compressRows gs (closeStep net y4)))
theorem union4 : closeStep net y4 = x4 := by decide +kernel
theorem clean4 : clean gs x4 := by decide +kernel
theorem v4 : Verified gs net init 4 x4 :=
  close_verified good perm v3 grades4 union4 clean4
def g5_0 : Nat := expandGrade 0 1 (snapshot% ((oneGrade 0 1 1 x4) &&& Probe.low (shortWidth 0 1)))
theorem g5_0_ok : oneGrade 0 1 1 x4 = g5_0 := by decide +kernel
def g5_2 : Nat := expandGrade 2 256 (snapshot% ((oneGrade 2 256 153 (x4 >>> 32)) &&& Probe.low (shortWidth 2 256)))
theorem g5_2_ok : oneGrade 2 256 153 (x4 >>> 32) = g5_2 := by decide +kernel
def g5_4 : Nat := expandGrade 4 3072 (snapshot% ((oneGrade 4 3072 3060 ((x4 >>> 32) >>> 512)) &&& Probe.low (shortWidth 4 3072)))
theorem g5_4_ok : oneGrade 4 3072 3060 ((x4 >>> 32) >>> 512) = g5_4 := by decide +kernel
def g5_6 : Nat := expandGrade 6 18592 (snapshot% ((oneGrade 6 18592 18564 (((x4 >>> 32) >>> 512) >>> 24576)) &&& Probe.low (shortWidth 6 18592)))
theorem g5_6_ok : oneGrade 6 18592 18564 (((x4 >>> 32) >>> 512) >>> 24576) = g5_6 := by decide +kernel
def g5_8 : Nat := expandGrade 8 43776 (snapshot% ((oneGrade 8 43776 43758 ((((x4 >>> 32) >>> 512) >>> 24576) >>> 594944)) &&& Probe.low (shortWidth 8 43776)))
theorem g5_8_ok : oneGrade 8 43776 43758 ((((x4 >>> 32) >>> 512) >>> 24576) >>> 594944) = g5_8 := by decide +kernel
def g5_10 : Nat := expandGrade 10 43776 (snapshot% ((oneGrade 10 43776 43758 (((((x4 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328)) &&& Probe.low (shortWidth 10 43776)))
theorem g5_10_ok : oneGrade 10 43776 43758 (((((x4 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) = g5_10 := by decide +kernel
def g5_12 : Nat := expandGrade 12 18592 (snapshot% ((oneGrade 12 18592 18564 ((((((x4 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312)) &&& Probe.low (shortWidth 12 18592)))
theorem g5_12_ok : oneGrade 12 18592 18564 ((((((x4 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) = g5_12 := by decide +kernel
def g5_14 : Nat := expandGrade 14 3072 (snapshot% ((oneGrade 14 3072 3060 (((((((x4 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416)) &&& Probe.low (shortWidth 14 3072)))
theorem g5_14_ok : oneGrade 14 3072 3060 (((((((x4 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) = g5_14 := by decide +kernel
def g5_16 : Nat := expandGrade 16 256 (snapshot% ((oneGrade 16 256 153 ((((((((x4 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824)) &&& Probe.low (shortWidth 16 256)))
theorem g5_16_ok : oneGrade 16 256 153 ((((((((x4 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) = g5_16 := by decide +kernel
def g5_18 : Nat := expandGrade 18 1 (snapshot% ((oneGrade 18 1 1 (((((((((x4 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) >>> 8388608)) &&& Probe.low (shortWidth 18 1)))
theorem g5_18_ok : oneGrade 18 1 1 (((((((((x4 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) >>> 8388608) = g5_18 := by decide +kernel
def y5 := (g5_0 ||| ((g5_2 ||| ((g5_4 ||| ((g5_6 ||| ((g5_8 ||| ((g5_10 ||| ((g5_12 ||| ((g5_14 ||| ((g5_16 ||| ((g5_18 ||| (0 <<< 131072)) <<< 8388608)) <<< 25165824)) <<< 38076416)) <<< 22413312)) <<< 5603328)) <<< 594944)) <<< 24576)) <<< 512)) <<< 32))
theorem grades5 : Probe.Feasible.grades gs x4 = y5 := by
  refine grade_piece g5_0_ok ?_
  refine grade_piece g5_2_ok ?_
  refine grade_piece g5_4_ok ?_
  refine grade_piece g5_6_ok ?_
  refine grade_piece g5_8_ok ?_
  refine grade_piece g5_10_ok ?_
  refine grade_piece g5_12_ok ?_
  refine grade_piece g5_14_ok ?_
  refine grade_piece g5_16_ok ?_
  refine grade_piece g5_18_ok ?_
  rfl
def x5 : Nat := expandRows gs (snapshot% (compressRows gs (closeStep net y5)))
theorem union5 : closeStep net y5 = x5 := by decide +kernel
theorem clean5 : clean gs x5 := by decide +kernel
theorem v5 : Verified gs net init 5 x5 :=
  close_verified good perm v4 grades5 union5 clean5
def g6_0 : Nat := expandGrade 0 1 (snapshot% ((oneGrade 0 1 1 x5) &&& Probe.low (shortWidth 0 1)))
theorem g6_0_ok : oneGrade 0 1 1 x5 = g6_0 := by decide +kernel
def g6_2 : Nat := expandGrade 2 256 (snapshot% ((oneGrade 2 256 153 (x5 >>> 32)) &&& Probe.low (shortWidth 2 256)))
theorem g6_2_ok : oneGrade 2 256 153 (x5 >>> 32) = g6_2 := by decide +kernel
def g6_4 : Nat := expandGrade 4 3072 (snapshot% ((oneGrade 4 3072 3060 ((x5 >>> 32) >>> 512)) &&& Probe.low (shortWidth 4 3072)))
theorem g6_4_ok : oneGrade 4 3072 3060 ((x5 >>> 32) >>> 512) = g6_4 := by decide +kernel
def g6_6 : Nat := expandGrade 6 18592 (snapshot% ((oneGrade 6 18592 18564 (((x5 >>> 32) >>> 512) >>> 24576)) &&& Probe.low (shortWidth 6 18592)))
theorem g6_6_ok : oneGrade 6 18592 18564 (((x5 >>> 32) >>> 512) >>> 24576) = g6_6 := by decide +kernel
def g6_8 : Nat := expandGrade 8 43776 (snapshot% ((oneGrade 8 43776 43758 ((((x5 >>> 32) >>> 512) >>> 24576) >>> 594944)) &&& Probe.low (shortWidth 8 43776)))
theorem g6_8_ok : oneGrade 8 43776 43758 ((((x5 >>> 32) >>> 512) >>> 24576) >>> 594944) = g6_8 := by decide +kernel
def g6_10 : Nat := expandGrade 10 43776 (snapshot% ((oneGrade 10 43776 43758 (((((x5 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328)) &&& Probe.low (shortWidth 10 43776)))
theorem g6_10_ok : oneGrade 10 43776 43758 (((((x5 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) = g6_10 := by decide +kernel
def g6_12 : Nat := expandGrade 12 18592 (snapshot% ((oneGrade 12 18592 18564 ((((((x5 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312)) &&& Probe.low (shortWidth 12 18592)))
theorem g6_12_ok : oneGrade 12 18592 18564 ((((((x5 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) = g6_12 := by decide +kernel
def g6_14 : Nat := expandGrade 14 3072 (snapshot% ((oneGrade 14 3072 3060 (((((((x5 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416)) &&& Probe.low (shortWidth 14 3072)))
theorem g6_14_ok : oneGrade 14 3072 3060 (((((((x5 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) = g6_14 := by decide +kernel
def g6_16 : Nat := expandGrade 16 256 (snapshot% ((oneGrade 16 256 153 ((((((((x5 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824)) &&& Probe.low (shortWidth 16 256)))
theorem g6_16_ok : oneGrade 16 256 153 ((((((((x5 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) = g6_16 := by decide +kernel
def g6_18 : Nat := expandGrade 18 1 (snapshot% ((oneGrade 18 1 1 (((((((((x5 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) >>> 8388608)) &&& Probe.low (shortWidth 18 1)))
theorem g6_18_ok : oneGrade 18 1 1 (((((((((x5 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) >>> 8388608) = g6_18 := by decide +kernel
def y6 := (g6_0 ||| ((g6_2 ||| ((g6_4 ||| ((g6_6 ||| ((g6_8 ||| ((g6_10 ||| ((g6_12 ||| ((g6_14 ||| ((g6_16 ||| ((g6_18 ||| (0 <<< 131072)) <<< 8388608)) <<< 25165824)) <<< 38076416)) <<< 22413312)) <<< 5603328)) <<< 594944)) <<< 24576)) <<< 512)) <<< 32))
theorem grades6 : Probe.Feasible.grades gs x5 = y6 := by
  refine grade_piece g6_0_ok ?_
  refine grade_piece g6_2_ok ?_
  refine grade_piece g6_4_ok ?_
  refine grade_piece g6_6_ok ?_
  refine grade_piece g6_8_ok ?_
  refine grade_piece g6_10_ok ?_
  refine grade_piece g6_12_ok ?_
  refine grade_piece g6_14_ok ?_
  refine grade_piece g6_16_ok ?_
  refine grade_piece g6_18_ok ?_
  rfl
def x6 : Nat := expandRows gs (snapshot% (compressRows gs (closeStep net y6)))
theorem union6 : closeStep net y6 = x6 := by decide +kernel
theorem clean6 : clean gs x6 := by decide +kernel
theorem v6 : Verified gs net init 6 x6 :=
  close_verified good perm v5 grades6 union6 clean6
def g7_0 : Nat := expandGrade 0 1 (snapshot% ((oneGrade 0 1 1 x6) &&& Probe.low (shortWidth 0 1)))
theorem g7_0_ok : oneGrade 0 1 1 x6 = g7_0 := by decide +kernel
def g7_2 : Nat := expandGrade 2 256 (snapshot% ((oneGrade 2 256 153 (x6 >>> 32)) &&& Probe.low (shortWidth 2 256)))
theorem g7_2_ok : oneGrade 2 256 153 (x6 >>> 32) = g7_2 := by decide +kernel
def g7_4 : Nat := expandGrade 4 3072 (snapshot% ((oneGrade 4 3072 3060 ((x6 >>> 32) >>> 512)) &&& Probe.low (shortWidth 4 3072)))
theorem g7_4_ok : oneGrade 4 3072 3060 ((x6 >>> 32) >>> 512) = g7_4 := by decide +kernel
def g7_6 : Nat := expandGrade 6 18592 (snapshot% ((oneGrade 6 18592 18564 (((x6 >>> 32) >>> 512) >>> 24576)) &&& Probe.low (shortWidth 6 18592)))
theorem g7_6_ok : oneGrade 6 18592 18564 (((x6 >>> 32) >>> 512) >>> 24576) = g7_6 := by decide +kernel
def g7_8 : Nat := expandGrade 8 43776 (snapshot% ((oneGrade 8 43776 43758 ((((x6 >>> 32) >>> 512) >>> 24576) >>> 594944)) &&& Probe.low (shortWidth 8 43776)))
theorem g7_8_ok : oneGrade 8 43776 43758 ((((x6 >>> 32) >>> 512) >>> 24576) >>> 594944) = g7_8 := by decide +kernel
def g7_10 : Nat := expandGrade 10 43776 (snapshot% ((oneGrade 10 43776 43758 (((((x6 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328)) &&& Probe.low (shortWidth 10 43776)))
theorem g7_10_ok : oneGrade 10 43776 43758 (((((x6 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) = g7_10 := by decide +kernel
def g7_12 : Nat := expandGrade 12 18592 (snapshot% ((oneGrade 12 18592 18564 ((((((x6 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312)) &&& Probe.low (shortWidth 12 18592)))
theorem g7_12_ok : oneGrade 12 18592 18564 ((((((x6 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) = g7_12 := by decide +kernel
def g7_14 : Nat := expandGrade 14 3072 (snapshot% ((oneGrade 14 3072 3060 (((((((x6 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416)) &&& Probe.low (shortWidth 14 3072)))
theorem g7_14_ok : oneGrade 14 3072 3060 (((((((x6 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) = g7_14 := by decide +kernel
def g7_16 : Nat := expandGrade 16 256 (snapshot% ((oneGrade 16 256 153 ((((((((x6 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824)) &&& Probe.low (shortWidth 16 256)))
theorem g7_16_ok : oneGrade 16 256 153 ((((((((x6 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) = g7_16 := by decide +kernel
def g7_18 : Nat := expandGrade 18 1 (snapshot% ((oneGrade 18 1 1 (((((((((x6 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) >>> 8388608)) &&& Probe.low (shortWidth 18 1)))
theorem g7_18_ok : oneGrade 18 1 1 (((((((((x6 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) >>> 8388608) = g7_18 := by decide +kernel
def y7 := (g7_0 ||| ((g7_2 ||| ((g7_4 ||| ((g7_6 ||| ((g7_8 ||| ((g7_10 ||| ((g7_12 ||| ((g7_14 ||| ((g7_16 ||| ((g7_18 ||| (0 <<< 131072)) <<< 8388608)) <<< 25165824)) <<< 38076416)) <<< 22413312)) <<< 5603328)) <<< 594944)) <<< 24576)) <<< 512)) <<< 32))
theorem grades7 : Probe.Feasible.grades gs x6 = y7 := by
  refine grade_piece g7_0_ok ?_
  refine grade_piece g7_2_ok ?_
  refine grade_piece g7_4_ok ?_
  refine grade_piece g7_6_ok ?_
  refine grade_piece g7_8_ok ?_
  refine grade_piece g7_10_ok ?_
  refine grade_piece g7_12_ok ?_
  refine grade_piece g7_14_ok ?_
  refine grade_piece g7_16_ok ?_
  refine grade_piece g7_18_ok ?_
  rfl
theorem union7 : closeStep net y7 = (validMask gs) := by decide +kernel
theorem clean7 : clean gs (validMask gs) := by decide +kernel
theorem v7 : Verified gs net init 7 (validMask gs) :=
  close_verified good perm v6 grades7 union7 clean7
theorem result : Certified patch 7 := DFlat.Cache.certify LocalDB.valid program_ok routing v7
#print axioms result
end Bench.D7022
end
