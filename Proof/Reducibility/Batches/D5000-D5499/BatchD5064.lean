import Routes18
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires18 Routes18
namespace Bench.D5064
namespace D5064
noncomputable def patch : Patch := ⟨18, 16, [(0, 1), (0, 17), (0, 19), (0, 29), (1, 2), (1, 19), (1, 20), (2, 3), (2, 20), (3, 4), (3, 20), (3, 31), (4, 5), (4, 31), (5, 6), (5, 31), (5, 32), (6, 7), (6, 32), (7, 8), (7, 32), (7, 33), (8, 9), (8, 33), (9, 10), (9, 22), (9, 26), (9, 33), (10, 11), (10, 25), (10, 26), (11, 12), (11, 21), (11, 25), (12, 13), (12, 21), (12, 30), (13, 14), (13, 30), (14, 15), (14, 27), (14, 28), (14, 30), (15, 16), (15, 28), (16, 17), (16, 28), (16, 29), (17, 29), (18, 19), (18, 20), (18, 21), (18, 22), (18, 23), (18, 24), (18, 27), (19, 20), (19, 27), (19, 28), (19, 29), (20, 23), (20, 31), (21, 24), (21, 25), (21, 27), (21, 30), (22, 23), (22, 24), (22, 26), (22, 32), (22, 33), (23, 31), (23, 32), (24, 25), (24, 26), (25, 26), (27, 28), (27, 30), (28, 29), (31, 32), (32, 33)]⟩
def events : List Event := [
  ⟨[], 0, [29, 30, 75], [[29, 30, 75]]⟩,
  ⟨[], 1, [73, 74], [[73, 74, 75]]⟩,
  ⟨[(1, 3)], 1, [24, 26], [[24, 26, 30]]⟩,
  ⟨[(1, 3)], 2, [25, 67], [[67, 68, 74], [25, 26, 68]]⟩,
  ⟨[], 1, [52, 54], [[52, 54, 67]]⟩,
  ⟨[(4, 5)], 1, [53, 66], [[52, 53, 66]]⟩,
  ⟨[(5, 6)], 1, [50, 60], [[50, 53, 60]]⟩,
  ⟨[], 1, [61, 71], [[60, 61, 71]]⟩,
  ⟨[(5, 7)], 2, [69, 79], [[66, 69, 72], [71, 72, 79]]⟩,
  ⟨[(6, 8)], 1, [49, 56], [[49, 50, 56]]⟩,
  ⟨[(4, 9)], 1, [51, 62], [[51, 54, 62]]⟩,
  ⟨[(8, 10)], 2, [57, 64], [[51, 55, 64], [49, 55, 57]]⟩,
  ⟨[(4, 10)], 1, [5, 6], [[5, 6, 56]]⟩,
  ⟨[(10, 11)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[(9, 12)], 1, [58, 76], [[57, 58, 76]]⟩,
  ⟨[(9, 13)], 2, [3, 78], [[2, 3, 59], [58, 59, 78]]⟩,
  ⟨[(2, 12), (8, 13)], 2, [63], [[62, 63, 73]]⟩,
  ⟨[(0, 11)], 2, [28, 32], [[28, 29, 33], [32, 33, 63]]⟩,
  ⟨[(2, 12)], 1, [48], [[1, 3, 48]]⟩,
  ⟨[(8, 11)], 2, [45, 46], [[45, 47, 48], [46, 47, 78]]⟩,
  ⟨[], 1, [43, 44], [[43, 44, 46]]⟩,
  ⟨[(9, 12)], 2, [39, 40], [[40, 41, 76], [39, 41, 44]]⟩,
  ⟨[(3, 12), (7, 13)], 2, [27, 80], [[25, 27, 70], [69, 70, 80]]⟩,
  ⟨[(4, 12), (7, 13)], 2, [42, 65], [[40, 42, 77], [64, 65, 77]]⟩,
  ⟨[(4, 13)], 1, [22, 23], [[22, 23, 27]]⟩,
  ⟨[(7, 13)], 2, [19, 20], [[20, 21, 80], [19, 21, 23]]⟩,
  ⟨[(6, 14)], 1, [15, 16], [[15, 16, 79]]⟩,
  ⟨[(6, 14)], 2, [14, 17], [[14, 16, 18], [17, 18, 20]]⟩,
  ⟨[(2, 14), (4, 15)], 2, [31, 36], [[31, 32, 35], [35, 36, 65]]⟩,
  ⟨[(5, 15)], 1, [10, 11], [[10, 11, 61]]⟩,
  ⟨[(10, 16)], 2, [4, 7], [[7, 8, 10], [4, 6, 8]]⟩,
  ⟨[(6, 15), (10, 16)], 2, [9, 12], [[9, 11, 13], [12, 13, 15]]⟩,
  ⟨[(5, 15), (12, 16)], 2, [34, 37], [[34, 36, 38], [37, 38, 42]]⟩,
  ⟨[(1, 6), (2, 10), (3, 5), (4, 12), (5, 10), (6, 12), (7, 13), (8, 13), (9, 12), (10, 13), (11, 14), (12, 15), (13, 16), (14, 16)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[562949953421316, 4, 65, 4585050769, 38425233, 9570149208162308, 18577348462903300, 558518929, 71979665, 1256568017553, 2356079645329, 8, 71157043857, 2193, 70289, 2249361],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47], [], [], [], [31], [], [], [5], [], [4, 5], [], [], [2], [], [2, 3], [], [], [9], [], [9, 10], [], [], [13], [], [], [], [13, 14], [], [], [45], [], [], [25], [], [7], [], [], [0], [], [], [], [0, 1], [], [20], [], [20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47], [], [31, 32, 36], [2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 17, 18, 25, 26, 27, 31, 32, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47], [2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 17, 18, 31, 32, 36, 37, 38, 39, 40, 41], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 25, 26, 27, 31, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47], [31, 32], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 25, 26, 27, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 25, 26, 27, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47], [28], [31, 32, 36, 40], [4, 5, 6], [2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 17, 18, 25, 26, 27, 31, 32, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47], [25, 26], [0, 1, 7, 8, 15, 16], [7, 8], [2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 17, 18, 31, 32, 36, 37, 38, 39, 40], [2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 17, 18, 31, 32, 36, 37, 38, 39, 40, 41, 42], [44], [9, 10, 12, 13, 14, 17, 18], [13, 14, 17], [4, 5, 6, 31, 32, 36, 39, 40], [2, 3, 4, 5, 6, 11, 31, 32, 36, 38, 39, 40], [2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 17, 18, 31, 32, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47], [2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 17, 18, 31, 32, 36, 37, 38, 39, 40, 41, 42, 43, 44], [45, 47], [19], [0, 1, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47], [2, 3, 11], [9, 10, 12]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5064


open D5064
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
def acts := DFlat.Cache.actions LocalDB.db empty events
def p0 : Nat := snapshot% ((acts.take 27).foldl Probe.triangleStep 1)
theorem p0_ok : (acts.take 27).foldl Probe.triangleStep 1 = p0 := by decide +kernel
def p1 : Nat := snapshot% (((acts.drop 27).take 2).foldl Probe.triangleStep p0)
theorem p1_ok : ((acts.drop 27).take 2).foldl Probe.triangleStep p0 = p1 := by decide +kernel
def p2 : Nat := snapshot% (((acts.drop 29).take 2).foldl Probe.triangleStep p1)
theorem p2_ok : ((acts.drop 29).take 2).foldl Probe.triangleStep p1 = p2 := by decide +kernel
def p3 : Nat := snapshot% (((acts.drop 31).take 2).foldl Probe.triangleStep p2)
theorem p3_ok : ((acts.drop 31).take 2).foldl Probe.triangleStep p2 = p3 := by decide +kernel
def p4 : Nat := snapshot% ((acts.drop 33).foldl Probe.triangleStep p3)
theorem p4_ok : (acts.drop 33).foldl Probe.triangleStep p3 = p4 := by decide +kernel
def x0 : Nat := snapshot% (cnv.foldl Probe.exchange p4)
theorem x0_ok : cnv.foldl Probe.exchange p4 = x0 := by decide +kernel
theorem start_eq : init = x0 := by
  unfold init DFlat.Cache.init Probe.initial
  refine Eq.trans (congrArg (fun z => cnv.foldl Probe.exchange z) ?_) x0_ok
  refine run_piece 27 p0_ok ?_
  refine run_piece 2 p1_ok ?_
  refine run_piece 2 p2_ok ?_
  refine run_piece 2 p3_ok ?_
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
end Bench.D5064
end
