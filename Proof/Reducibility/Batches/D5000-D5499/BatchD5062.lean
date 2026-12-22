import Routes18
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires18 Routes18
namespace Bench.D5062
namespace D5062
noncomputable def patch : Patch := ⟨18, 15, [(0, 1), (0, 17), (0, 31), (0, 32), (1, 2), (1, 32), (2, 3), (2, 22), (2, 32), (3, 4), (3, 22), (3, 23), (4, 5), (4, 21), (4, 23), (5, 6), (5, 21), (6, 7), (6, 21), (6, 27), (7, 8), (7, 27), (8, 9), (8, 27), (8, 28), (8, 29), (9, 10), (9, 29), (10, 11), (10, 29), (10, 30), (11, 12), (11, 30), (12, 13), (12, 19), (12, 30), (13, 14), (13, 19), (13, 20), (14, 15), (14, 20), (14, 26), (15, 16), (15, 26), (16, 17), (16, 25), (16, 26), (16, 31), (17, 31), (18, 19), (18, 20), (18, 21), (18, 22), (18, 23), (18, 24), (18, 28), (19, 20), (19, 28), (19, 29), (19, 30), (20, 24), (20, 25), (20, 26), (21, 23), (21, 27), (21, 28), (22, 23), (22, 24), (22, 31), (22, 32), (24, 25), (24, 31), (25, 26), (25, 31), (27, 28), (28, 29), (29, 30), (31, 32)]⟩
def events : List Event := [
  ⟨[], 0, [52, 54, 67], [[52, 54, 67]]⟩,
  ⟨[], 1, [68, 71], [[67, 68, 71]]⟩,
  ⟨[], 1, [70, 73], [[70, 71, 73]]⟩,
  ⟨[(1, 4)], 2, [50, 61], [[50, 54, 60], [60, 61, 70]]⟩,
  ⟨[(3, 4)], 1, [49, 56], [[49, 50, 56]]⟩,
  ⟨[(4, 5)], 1, [55, 57], [[49, 55, 57]]⟩,
  ⟨[], 1, [58, 75], [[57, 58, 75]]⟩,
  ⟨[(6, 7)], 1, [59, 76], [[58, 59, 76]]⟩,
  ⟨[(7, 8)], 1, [34, 35], [[34, 35, 59]]⟩,
  ⟨[(4, 9)], 2, [33, 38], [[33, 34, 37], [37, 38, 56]]⟩,
  ⟨[(0, 9)], 1, [53, 66], [[52, 53, 66]]⟩,
  ⟨[(5, 10)], 2, [63, 65], [[51, 55, 65], [51, 53, 63]]⟩,
  ⟨[], 1, [64, 74], [[64, 65, 74]]⟩,
  ⟨[(6, 10)], 2, [23, 25], [[23, 24, 74], [24, 25, 75]]⟩,
  ⟨[(0, 11)], 1, [36, 40], [[36, 38, 40]]⟩,
  ⟨[(3, 11)], 2, [41, 72], [[61, 62, 72], [40, 41, 62]]⟩,
  ⟨[], 1, [45, 46], [[45, 46, 72]]⟩,
  ⟨[(11, 12)], 2, [39, 42], [[42, 43, 46], [39, 41, 43]]⟩,
  ⟨[(9, 13)], 1, [13, 14], [[13, 14, 63]]⟩,
  ⟨[(13, 14)], 1, [12, 16], [[12, 13, 16]]⟩,
  ⟨[(6, 14)], 2, [15, 19], [[15, 16, 18], [18, 19, 64]]⟩,
  ⟨[(1, 14), (11, 15)], 2, [47], [[45, 47, 73]]⟩,
  ⟨[(5, 14)], 2, [9, 10], [[9, 11, 14], [10, 11, 66]]⟩,
  ⟨[(10, 13), (11, 14)], 2, [17, 20], [[20, 21, 23], [17, 19, 21]]⟩,
  ⟨[(11, 14)], 1, [6, 7], [[6, 7, 10]]⟩,
  ⟨[(2, 14)], 2, [8, 77], [[7, 8, 69], [68, 69, 77]]⟩,
  ⟨[(5, 15)], 1, [44, 48], [[44, 47, 48]]⟩,
  ⟨[], 1, [2], [[1, 2, 48]]⟩,
  ⟨[(5, 15)], 2, [3], [[2, 3, 77]]⟩,
  ⟨[], 2, [0, 4], [[0, 3, 5], [4, 5, 8]]⟩,
  ⟨[(7, 15)], 1, [29, 30], [[29, 30, 76]]⟩,
  ⟨[(4, 15)], 2, [28, 31], [[28, 30, 32], [31, 32, 35]]⟩,
  ⟨[(0, 15), (4, 16)], 2, [22, 26], [[26, 27, 29], [22, 25, 27]]⟩,
  ⟨[(0, 14), (1, 7), (3, 10), (4, 6), (5, 7), (6, 13), (7, 11), (8, 15), (9, 16), (10, 14), (11, 13), (12, 15), (13, 14), (14, 15), (15, 16)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[562969621729873, 19668308561, 285956280913, 8785, 145, 2129, 18577368131211857, 40211972264529, 2278821106257, 561745, 17994321, 34771537, 1146262097, 4, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45], [], [], [], [5], [], [], [5, 6], [], [12], [], [], [], [15], [], [20], [], [18, 20], [], [], [14], [], [13, 14], [], [], [], [1], [], [0, 1], [], [], [2], [], [], [2, 3], [], [34], [], [], [27], [], [], [23], [], [], [22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45], [], [34, 35, 40], [0, 1, 2, 3, 4, 13, 14, 18, 19, 20, 28, 29, 30, 31, 36, 37, 38, 39], [0, 1, 2, 3, 4, 12, 13, 14, 15, 16, 18, 19, 20, 21, 28, 29, 30, 31, 32, 33, 36, 37, 38, 39], [0, 1, 2, 3, 4, 13, 14, 15, 18, 19, 20, 21, 28, 29, 30, 31, 32, 36, 37, 38, 39], [], [0, 1, 2, 3, 4, 29, 36, 37, 38, 39], [34, 35], [0, 1, 2, 3, 4, 29, 36, 37, 38], [0, 1, 2, 3, 4, 36, 37], [2, 3, 36], [34, 35, 40, 41], [22, 23, 24, 25, 26, 27], [26, 27], [15, 21], [18, 19, 20], [13, 14, 18, 19, 20, 28, 30], [12, 16], [0, 1, 2, 3, 4, 12, 13, 14, 15, 16, 18, 19, 20, 21, 28, 29, 30, 31, 32, 33, 36, 37, 38, 39, 45], [5, 6, 7, 10, 11], [5, 6, 10], [22, 23, 24, 25, 26, 27, 34, 35, 40, 41, 42], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 28, 29, 30, 31, 32, 33, 36, 37, 38, 39, 44, 45], [22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45], [13, 14, 28], [29], [0, 1, 4], [7]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5062


open D5062
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
def acts := DFlat.Cache.actions LocalDB.db empty events
def p0 : Nat := snapshot% ((acts.take 20).foldl Probe.triangleStep 1)
theorem p0_ok : (acts.take 20).foldl Probe.triangleStep 1 = p0 := by decide +kernel
def p1 : Nat := snapshot% (((acts.drop 20).take 2).foldl Probe.triangleStep p0)
theorem p1_ok : ((acts.drop 20).take 2).foldl Probe.triangleStep p0 = p1 := by decide +kernel
def p2 : Nat := snapshot% (((acts.drop 22).take 2).foldl Probe.triangleStep p1)
theorem p2_ok : ((acts.drop 22).take 2).foldl Probe.triangleStep p1 = p2 := by decide +kernel
def p3 : Nat := snapshot% (((acts.drop 24).take 2).foldl Probe.triangleStep p2)
theorem p3_ok : ((acts.drop 24).take 2).foldl Probe.triangleStep p2 = p3 := by decide +kernel
def p4 : Nat := snapshot% (((acts.drop 26).take 2).foldl Probe.triangleStep p3)
theorem p4_ok : ((acts.drop 26).take 2).foldl Probe.triangleStep p3 = p4 := by decide +kernel
def p5 : Nat := snapshot% (((acts.drop 28).take 2).foldl Probe.triangleStep p4)
theorem p5_ok : ((acts.drop 28).take 2).foldl Probe.triangleStep p4 = p5 := by decide +kernel
def p6 : Nat := snapshot% (((acts.drop 30).take 2).foldl Probe.triangleStep p5)
theorem p6_ok : ((acts.drop 30).take 2).foldl Probe.triangleStep p5 = p6 := by decide +kernel
def p7 : Nat := snapshot% (((acts.drop 32).take 1).foldl Probe.triangleStep p6)
theorem p7_ok : ((acts.drop 32).take 1).foldl Probe.triangleStep p6 = p7 := by decide +kernel
def p8 : Nat := snapshot% ((acts.drop 33).foldl Probe.triangleStep p7)
theorem p8_ok : (acts.drop 33).foldl Probe.triangleStep p7 = p8 := by decide +kernel
def x0 : Nat := snapshot% (cnv.foldl Probe.exchange p8)
theorem x0_ok : cnv.foldl Probe.exchange p8 = x0 := by decide +kernel
theorem start_eq : init = x0 := by
  unfold init DFlat.Cache.init Probe.initial
  refine Eq.trans (congrArg (fun z => cnv.foldl Probe.exchange z) ?_) x0_ok
  refine run_piece 20 p0_ok ?_
  refine run_piece 2 p1_ok ?_
  refine run_piece 2 p2_ok ?_
  refine run_piece 2 p3_ok ?_
  refine run_piece 2 p4_ok ?_
  refine run_piece 2 p5_ok ?_
  refine run_piece 2 p6_ok ?_
  refine run_piece 1 p7_ok ?_
  exact p8_ok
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
def x7 : Nat := expandRows gs (snapshot% (compressRows gs (closeStep net y7)))
theorem union7 : closeStep net y7 = x7 := by decide +kernel
theorem clean7 : clean gs x7 := by decide +kernel
theorem v7 : Verified gs net init 7 x7 :=
  close_verified good perm v6 grades7 union7 clean7
def g8_0 : Nat := expandGrade 0 1 (snapshot% ((oneGrade 0 1 1 x7) &&& Probe.low (shortWidth 0 1)))
theorem g8_0_ok : oneGrade 0 1 1 x7 = g8_0 := by decide +kernel
def g8_2 : Nat := expandGrade 2 256 (snapshot% ((oneGrade 2 256 153 (x7 >>> 32)) &&& Probe.low (shortWidth 2 256)))
theorem g8_2_ok : oneGrade 2 256 153 (x7 >>> 32) = g8_2 := by decide +kernel
def g8_4 : Nat := expandGrade 4 3072 (snapshot% ((oneGrade 4 3072 3060 ((x7 >>> 32) >>> 512)) &&& Probe.low (shortWidth 4 3072)))
theorem g8_4_ok : oneGrade 4 3072 3060 ((x7 >>> 32) >>> 512) = g8_4 := by decide +kernel
def g8_6 : Nat := expandGrade 6 18592 (snapshot% ((oneGrade 6 18592 18564 (((x7 >>> 32) >>> 512) >>> 24576)) &&& Probe.low (shortWidth 6 18592)))
theorem g8_6_ok : oneGrade 6 18592 18564 (((x7 >>> 32) >>> 512) >>> 24576) = g8_6 := by decide +kernel
def g8_8 : Nat := expandGrade 8 43776 (snapshot% ((oneGrade 8 43776 43758 ((((x7 >>> 32) >>> 512) >>> 24576) >>> 594944)) &&& Probe.low (shortWidth 8 43776)))
theorem g8_8_ok : oneGrade 8 43776 43758 ((((x7 >>> 32) >>> 512) >>> 24576) >>> 594944) = g8_8 := by decide +kernel
def g8_10 : Nat := expandGrade 10 43776 (snapshot% ((oneGrade 10 43776 43758 (((((x7 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328)) &&& Probe.low (shortWidth 10 43776)))
theorem g8_10_ok : oneGrade 10 43776 43758 (((((x7 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) = g8_10 := by decide +kernel
def g8_12 : Nat := expandGrade 12 18592 (snapshot% ((oneGrade 12 18592 18564 ((((((x7 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312)) &&& Probe.low (shortWidth 12 18592)))
theorem g8_12_ok : oneGrade 12 18592 18564 ((((((x7 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) = g8_12 := by decide +kernel
def g8_14 : Nat := expandGrade 14 3072 (snapshot% ((oneGrade 14 3072 3060 (((((((x7 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416)) &&& Probe.low (shortWidth 14 3072)))
theorem g8_14_ok : oneGrade 14 3072 3060 (((((((x7 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) = g8_14 := by decide +kernel
def g8_16 : Nat := expandGrade 16 256 (snapshot% ((oneGrade 16 256 153 ((((((((x7 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824)) &&& Probe.low (shortWidth 16 256)))
theorem g8_16_ok : oneGrade 16 256 153 ((((((((x7 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) = g8_16 := by decide +kernel
def g8_18 : Nat := expandGrade 18 1 (snapshot% ((oneGrade 18 1 1 (((((((((x7 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) >>> 8388608)) &&& Probe.low (shortWidth 18 1)))
theorem g8_18_ok : oneGrade 18 1 1 (((((((((x7 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) >>> 8388608) = g8_18 := by decide +kernel
def y8 := (g8_0 ||| ((g8_2 ||| ((g8_4 ||| ((g8_6 ||| ((g8_8 ||| ((g8_10 ||| ((g8_12 ||| ((g8_14 ||| ((g8_16 ||| ((g8_18 ||| (0 <<< 131072)) <<< 8388608)) <<< 25165824)) <<< 38076416)) <<< 22413312)) <<< 5603328)) <<< 594944)) <<< 24576)) <<< 512)) <<< 32))
theorem grades8 : Probe.Feasible.grades gs x7 = y8 := by
  refine grade_piece g8_0_ok ?_
  refine grade_piece g8_2_ok ?_
  refine grade_piece g8_4_ok ?_
  refine grade_piece g8_6_ok ?_
  refine grade_piece g8_8_ok ?_
  refine grade_piece g8_10_ok ?_
  refine grade_piece g8_12_ok ?_
  refine grade_piece g8_14_ok ?_
  refine grade_piece g8_16_ok ?_
  refine grade_piece g8_18_ok ?_
  rfl
def x8 : Nat := expandRows gs (snapshot% (compressRows gs (closeStep net y8)))
theorem union8 : closeStep net y8 = x8 := by decide +kernel
theorem clean8 : clean gs x8 := by decide +kernel
theorem v8 : Verified gs net init 8 x8 :=
  close_verified good perm v7 grades8 union8 clean8
def g9_0 : Nat := expandGrade 0 1 (snapshot% ((oneGrade 0 1 1 x8) &&& Probe.low (shortWidth 0 1)))
theorem g9_0_ok : oneGrade 0 1 1 x8 = g9_0 := by decide +kernel
def g9_2 : Nat := expandGrade 2 256 (snapshot% ((oneGrade 2 256 153 (x8 >>> 32)) &&& Probe.low (shortWidth 2 256)))
theorem g9_2_ok : oneGrade 2 256 153 (x8 >>> 32) = g9_2 := by decide +kernel
def g9_4 : Nat := expandGrade 4 3072 (snapshot% ((oneGrade 4 3072 3060 ((x8 >>> 32) >>> 512)) &&& Probe.low (shortWidth 4 3072)))
theorem g9_4_ok : oneGrade 4 3072 3060 ((x8 >>> 32) >>> 512) = g9_4 := by decide +kernel
def g9_6 : Nat := expandGrade 6 18592 (snapshot% ((oneGrade 6 18592 18564 (((x8 >>> 32) >>> 512) >>> 24576)) &&& Probe.low (shortWidth 6 18592)))
theorem g9_6_ok : oneGrade 6 18592 18564 (((x8 >>> 32) >>> 512) >>> 24576) = g9_6 := by decide +kernel
def g9_8 : Nat := expandGrade 8 43776 (snapshot% ((oneGrade 8 43776 43758 ((((x8 >>> 32) >>> 512) >>> 24576) >>> 594944)) &&& Probe.low (shortWidth 8 43776)))
theorem g9_8_ok : oneGrade 8 43776 43758 ((((x8 >>> 32) >>> 512) >>> 24576) >>> 594944) = g9_8 := by decide +kernel
def g9_10 : Nat := expandGrade 10 43776 (snapshot% ((oneGrade 10 43776 43758 (((((x8 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328)) &&& Probe.low (shortWidth 10 43776)))
theorem g9_10_ok : oneGrade 10 43776 43758 (((((x8 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) = g9_10 := by decide +kernel
def g9_12 : Nat := expandGrade 12 18592 (snapshot% ((oneGrade 12 18592 18564 ((((((x8 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312)) &&& Probe.low (shortWidth 12 18592)))
theorem g9_12_ok : oneGrade 12 18592 18564 ((((((x8 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) = g9_12 := by decide +kernel
def g9_14 : Nat := expandGrade 14 3072 (snapshot% ((oneGrade 14 3072 3060 (((((((x8 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416)) &&& Probe.low (shortWidth 14 3072)))
theorem g9_14_ok : oneGrade 14 3072 3060 (((((((x8 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) = g9_14 := by decide +kernel
def g9_16 : Nat := expandGrade 16 256 (snapshot% ((oneGrade 16 256 153 ((((((((x8 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824)) &&& Probe.low (shortWidth 16 256)))
theorem g9_16_ok : oneGrade 16 256 153 ((((((((x8 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) = g9_16 := by decide +kernel
def g9_18 : Nat := expandGrade 18 1 (snapshot% ((oneGrade 18 1 1 (((((((((x8 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) >>> 8388608)) &&& Probe.low (shortWidth 18 1)))
theorem g9_18_ok : oneGrade 18 1 1 (((((((((x8 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) >>> 8388608) = g9_18 := by decide +kernel
def y9 := (g9_0 ||| ((g9_2 ||| ((g9_4 ||| ((g9_6 ||| ((g9_8 ||| ((g9_10 ||| ((g9_12 ||| ((g9_14 ||| ((g9_16 ||| ((g9_18 ||| (0 <<< 131072)) <<< 8388608)) <<< 25165824)) <<< 38076416)) <<< 22413312)) <<< 5603328)) <<< 594944)) <<< 24576)) <<< 512)) <<< 32))
theorem grades9 : Probe.Feasible.grades gs x8 = y9 := by
  refine grade_piece g9_0_ok ?_
  refine grade_piece g9_2_ok ?_
  refine grade_piece g9_4_ok ?_
  refine grade_piece g9_6_ok ?_
  refine grade_piece g9_8_ok ?_
  refine grade_piece g9_10_ok ?_
  refine grade_piece g9_12_ok ?_
  refine grade_piece g9_14_ok ?_
  refine grade_piece g9_16_ok ?_
  refine grade_piece g9_18_ok ?_
  rfl
def x9 : Nat := expandRows gs (snapshot% (compressRows gs (closeStep net y9)))
theorem union9 : closeStep net y9 = x9 := by decide +kernel
theorem clean9 : clean gs x9 := by decide +kernel
theorem v9 : Verified gs net init 9 x9 :=
  close_verified good perm v8 grades9 union9 clean9
def g10_0 : Nat := expandGrade 0 1 (snapshot% ((oneGrade 0 1 1 x9) &&& Probe.low (shortWidth 0 1)))
theorem g10_0_ok : oneGrade 0 1 1 x9 = g10_0 := by decide +kernel
def g10_2 : Nat := expandGrade 2 256 (snapshot% ((oneGrade 2 256 153 (x9 >>> 32)) &&& Probe.low (shortWidth 2 256)))
theorem g10_2_ok : oneGrade 2 256 153 (x9 >>> 32) = g10_2 := by decide +kernel
def g10_4 : Nat := expandGrade 4 3072 (snapshot% ((oneGrade 4 3072 3060 ((x9 >>> 32) >>> 512)) &&& Probe.low (shortWidth 4 3072)))
theorem g10_4_ok : oneGrade 4 3072 3060 ((x9 >>> 32) >>> 512) = g10_4 := by decide +kernel
def g10_6 : Nat := expandGrade 6 18592 (snapshot% ((oneGrade 6 18592 18564 (((x9 >>> 32) >>> 512) >>> 24576)) &&& Probe.low (shortWidth 6 18592)))
theorem g10_6_ok : oneGrade 6 18592 18564 (((x9 >>> 32) >>> 512) >>> 24576) = g10_6 := by decide +kernel
def g10_8 : Nat := expandGrade 8 43776 (snapshot% ((oneGrade 8 43776 43758 ((((x9 >>> 32) >>> 512) >>> 24576) >>> 594944)) &&& Probe.low (shortWidth 8 43776)))
theorem g10_8_ok : oneGrade 8 43776 43758 ((((x9 >>> 32) >>> 512) >>> 24576) >>> 594944) = g10_8 := by decide +kernel
def g10_10 : Nat := expandGrade 10 43776 (snapshot% ((oneGrade 10 43776 43758 (((((x9 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328)) &&& Probe.low (shortWidth 10 43776)))
theorem g10_10_ok : oneGrade 10 43776 43758 (((((x9 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) = g10_10 := by decide +kernel
def g10_12 : Nat := expandGrade 12 18592 (snapshot% ((oneGrade 12 18592 18564 ((((((x9 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312)) &&& Probe.low (shortWidth 12 18592)))
theorem g10_12_ok : oneGrade 12 18592 18564 ((((((x9 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) = g10_12 := by decide +kernel
def g10_14 : Nat := expandGrade 14 3072 (snapshot% ((oneGrade 14 3072 3060 (((((((x9 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416)) &&& Probe.low (shortWidth 14 3072)))
theorem g10_14_ok : oneGrade 14 3072 3060 (((((((x9 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) = g10_14 := by decide +kernel
def g10_16 : Nat := expandGrade 16 256 (snapshot% ((oneGrade 16 256 153 ((((((((x9 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824)) &&& Probe.low (shortWidth 16 256)))
theorem g10_16_ok : oneGrade 16 256 153 ((((((((x9 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) = g10_16 := by decide +kernel
def g10_18 : Nat := expandGrade 18 1 (snapshot% ((oneGrade 18 1 1 (((((((((x9 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) >>> 8388608)) &&& Probe.low (shortWidth 18 1)))
theorem g10_18_ok : oneGrade 18 1 1 (((((((((x9 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) >>> 8388608) = g10_18 := by decide +kernel
def y10 := (g10_0 ||| ((g10_2 ||| ((g10_4 ||| ((g10_6 ||| ((g10_8 ||| ((g10_10 ||| ((g10_12 ||| ((g10_14 ||| ((g10_16 ||| ((g10_18 ||| (0 <<< 131072)) <<< 8388608)) <<< 25165824)) <<< 38076416)) <<< 22413312)) <<< 5603328)) <<< 594944)) <<< 24576)) <<< 512)) <<< 32))
theorem grades10 : Probe.Feasible.grades gs x9 = y10 := by
  refine grade_piece g10_0_ok ?_
  refine grade_piece g10_2_ok ?_
  refine grade_piece g10_4_ok ?_
  refine grade_piece g10_6_ok ?_
  refine grade_piece g10_8_ok ?_
  refine grade_piece g10_10_ok ?_
  refine grade_piece g10_12_ok ?_
  refine grade_piece g10_14_ok ?_
  refine grade_piece g10_16_ok ?_
  refine grade_piece g10_18_ok ?_
  rfl
theorem union10 : closeStep net y10 = (validMask gs) := by decide +kernel
theorem clean10 : clean gs (validMask gs) := by decide +kernel
theorem v10 : Verified gs net init 10 (validMask gs) :=
  close_verified good perm v9 grades10 union10 clean10
theorem result : Certified patch 10 := DFlat.Cache.certify LocalDB.valid program_ok routing v10
#print axioms result
end Bench.D5062
end
