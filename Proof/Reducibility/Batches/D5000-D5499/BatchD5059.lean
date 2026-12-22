import Routes18
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires18 Routes18
namespace Bench.D5059
namespace D5059
noncomputable def patch : Patch := ⟨18, 14, [(0, 1), (0, 17), (0, 18), (0, 22), (1, 2), (1, 22), (2, 3), (2, 22), (2, 25), (3, 4), (3, 25), (4, 5), (4, 24), (4, 25), (5, 6), (5, 20), (5, 24), (5, 29), (6, 7), (6, 29), (6, 30), (7, 8), (7, 30), (8, 9), (8, 23), (8, 30), (8, 31), (9, 10), (9, 31), (10, 11), (10, 28), (10, 31), (11, 12), (11, 19), (11, 26), (11, 28), (12, 13), (12, 26), (12, 27), (13, 14), (13, 27), (14, 15), (14, 21), (14, 27), (15, 16), (15, 21), (16, 17), (16, 18), (16, 21), (17, 18), (18, 19), (18, 20), (18, 21), (18, 22), (19, 20), (19, 21), (19, 23), (19, 26), (19, 28), (20, 22), (20, 23), (20, 24), (20, 29), (21, 26), (21, 27), (22, 24), (22, 25), (23, 28), (23, 29), (23, 30), (23, 31), (24, 25), (26, 27), (28, 31), (29, 30)]⟩
def events : List Event := [
  ⟨[], 0, [33, 35, 58], [[33, 35, 58]]⟩,
  ⟨[], 1, [56, 67], [[56, 58, 67]]⟩,
  ⟨[(1, 3)], 1, [29, 30], [[29, 30, 35]]⟩,
  ⟨[(1, 3)], 2, [31, 70], [[67, 70, 73], [30, 31, 73]]⟩,
  ⟨[(0, 4)], 1, [34, 57], [[33, 34, 57]]⟩,
  ⟨[], 1, [55, 63], [[55, 57, 63]]⟩,
  ⟨[(4, 6)], 1, [32, 37], [[32, 34, 37]]⟩,
  ⟨[(4, 6)], 2, [38, 64], [[37, 38, 72], [63, 64, 72]]⟩,
  ⟨[(0, 7)], 1, [24, 26], [[24, 26, 70]]⟩,
  ⟨[(3, 7)], 2, [23, 27], [[23, 26, 28], [27, 28, 31]]⟩,
  ⟨[(2, 8)], 1, [54, 60], [[54, 56, 60]]⟩,
  ⟨[], 1, [62, 68], [[60, 62, 68]]⟩,
  ⟨[(3, 9)], 2, [25, 74], [[68, 69, 74], [24, 25, 69]]⟩,
  ⟨[(5, 9), (8, 10)], 2, [51, 52], [[50, 52, 55], [50, 51, 54]]⟩,
  ⟨[(8, 10)], 1, [19, 20], [[19, 20, 74]]⟩,
  ⟨[(3, 11)], 2, [14, 15], [[15, 17, 62], [14, 17, 19]]⟩,
  ⟨[(9, 11)], 1, [53, 59], [[51, 53, 59]]⟩,
  ⟨[(11, 12)], 1, [2, 3], [[2, 3, 53]]⟩,
  ⟨[(12, 13)], 1, [49], [[1, 2, 49]]⟩,
  ⟨[(8, 12)], 2, [46, 48], [[47, 48, 52], [46, 47, 49]]⟩,
  ⟨[(9, 12), (11, 13)], 2, [16, 65], [[59, 61, 65], [15, 16, 61]]⟩,
  ⟨[(3, 12), (5, 13)], 2, [18, 21], [[21, 22, 25], [18, 20, 22]]⟩,
  ⟨[(11, 13)], 1, [44, 45], [[44, 45, 48]]⟩,
  ⟨[(0, 13)], 2, [41, 43], [[41, 42, 45], [42, 43, 64]]⟩,
  ⟨[(3, 14)], 1, [11, 12], [[11, 12, 16]]⟩,
  ⟨[(5, 14)], 2, [13, 66], [[65, 66, 71], [12, 13, 71]]⟩,
  ⟨[(3, 14), (6, 15)], 2, [36, 39], [[36, 38, 40], [39, 40, 43]]⟩,
  ⟨[(6, 15)], 1, [7, 8], [[7, 8, 66]]⟩,
  ⟨[(3, 15)], 2, [6, 9], [[6, 8, 10], [9, 10, 13]]⟩,
  ⟨[(3, 15), (8, 16)], 2, [0, 4], [[0, 3, 5], [4, 5, 7]]⟩,
  ⟨[(0, 15), (1, 16), (2, 3), (3, 8), (4, 5), (5, 10), (6, 12), (7, 11), (8, 11), (9, 11), (10, 16), (11, 16), (12, 14), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 9271790161, 35409, 5021498624593, 8, 19155537, 4689, 273, 17861724753, 279854729809, 1218726481, 133713, 1067601, 69487185],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43], [], [], [], [0], [], [0, 1], [], [], [2], [], [], [2, 3], [], [], [9], [], [], [23], [], [], [14], [], [], [13, 14], [], [], [31], [], [], [31, 32], [], [], [], [41], [], [36], [], [], [5], [], [], [5, 6], [], [10], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43], [10, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43], [0, 1, 2, 3, 4, 7, 8, 9, 13, 14, 15, 16, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 39, 40, 41, 42, 43], [0, 1, 2, 3, 4, 7, 8, 9, 15, 16, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43], [20], [13, 14, 22, 23, 24, 27, 28, 29, 30, 31, 32, 33, 39, 40, 41, 42, 43], [5, 6, 11, 34, 35, 36, 37, 38], [31, 32, 33, 39, 40, 41, 42, 43], [38], [41, 43], [0, 1, 2, 3, 4, 7, 8, 9, 15, 16], [13, 14, 22, 23, 24, 27, 28, 29], [9, 16], [22], [5, 6, 11, 34, 35, 36], [5, 6, 11], [0, 1, 2, 3, 4, 7, 8], [0, 1, 4], [31, 32, 33, 39, 40], [13, 14, 23, 24, 27, 28], [13, 14, 28], [33], [2, 3, 8], [34, 36], [31, 32, 40], [23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5059


open D5059
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
def acts := DFlat.Cache.actions LocalDB.db empty events
def p0 : Nat := snapshot% ((acts.take 25).foldl Probe.triangleStep 1)
theorem p0_ok : (acts.take 25).foldl Probe.triangleStep 1 = p0 := by decide +kernel
def p1 : Nat := snapshot% (((acts.drop 25).take 2).foldl Probe.triangleStep p0)
theorem p1_ok : ((acts.drop 25).take 2).foldl Probe.triangleStep p0 = p1 := by decide +kernel
def p2 : Nat := snapshot% (((acts.drop 27).take 2).foldl Probe.triangleStep p1)
theorem p2_ok : ((acts.drop 27).take 2).foldl Probe.triangleStep p1 = p2 := by decide +kernel
def p3 : Nat := snapshot% (((acts.drop 29).take 1).foldl Probe.triangleStep p2)
theorem p3_ok : ((acts.drop 29).take 1).foldl Probe.triangleStep p2 = p3 := by decide +kernel
def p4 : Nat := snapshot% ((acts.drop 30).foldl Probe.triangleStep p3)
theorem p4_ok : (acts.drop 30).foldl Probe.triangleStep p3 = p4 := by decide +kernel
def x0 : Nat := snapshot% (cnv.foldl Probe.exchange p4)
theorem x0_ok : cnv.foldl Probe.exchange p4 = x0 := by decide +kernel
theorem start_eq : init = x0 := by
  unfold init DFlat.Cache.init Probe.initial
  refine Eq.trans (congrArg (fun z => cnv.foldl Probe.exchange z) ?_) x0_ok
  refine run_piece 25 p0_ok ?_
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
def x10 : Nat := expandRows gs (snapshot% (compressRows gs (closeStep net y10)))
theorem union10 : closeStep net y10 = x10 := by decide +kernel
theorem clean10 : clean gs x10 := by decide +kernel
theorem v10 : Verified gs net init 10 x10 :=
  close_verified good perm v9 grades10 union10 clean10
def g11_0 : Nat := expandGrade 0 1 (snapshot% ((oneGrade 0 1 1 x10) &&& Probe.low (shortWidth 0 1)))
theorem g11_0_ok : oneGrade 0 1 1 x10 = g11_0 := by decide +kernel
def g11_2 : Nat := expandGrade 2 256 (snapshot% ((oneGrade 2 256 153 (x10 >>> 32)) &&& Probe.low (shortWidth 2 256)))
theorem g11_2_ok : oneGrade 2 256 153 (x10 >>> 32) = g11_2 := by decide +kernel
def g11_4 : Nat := expandGrade 4 3072 (snapshot% ((oneGrade 4 3072 3060 ((x10 >>> 32) >>> 512)) &&& Probe.low (shortWidth 4 3072)))
theorem g11_4_ok : oneGrade 4 3072 3060 ((x10 >>> 32) >>> 512) = g11_4 := by decide +kernel
def g11_6 : Nat := expandGrade 6 18592 (snapshot% ((oneGrade 6 18592 18564 (((x10 >>> 32) >>> 512) >>> 24576)) &&& Probe.low (shortWidth 6 18592)))
theorem g11_6_ok : oneGrade 6 18592 18564 (((x10 >>> 32) >>> 512) >>> 24576) = g11_6 := by decide +kernel
def g11_8 : Nat := expandGrade 8 43776 (snapshot% ((oneGrade 8 43776 43758 ((((x10 >>> 32) >>> 512) >>> 24576) >>> 594944)) &&& Probe.low (shortWidth 8 43776)))
theorem g11_8_ok : oneGrade 8 43776 43758 ((((x10 >>> 32) >>> 512) >>> 24576) >>> 594944) = g11_8 := by decide +kernel
def g11_10 : Nat := expandGrade 10 43776 (snapshot% ((oneGrade 10 43776 43758 (((((x10 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328)) &&& Probe.low (shortWidth 10 43776)))
theorem g11_10_ok : oneGrade 10 43776 43758 (((((x10 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) = g11_10 := by decide +kernel
def g11_12 : Nat := expandGrade 12 18592 (snapshot% ((oneGrade 12 18592 18564 ((((((x10 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312)) &&& Probe.low (shortWidth 12 18592)))
theorem g11_12_ok : oneGrade 12 18592 18564 ((((((x10 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) = g11_12 := by decide +kernel
def g11_14 : Nat := expandGrade 14 3072 (snapshot% ((oneGrade 14 3072 3060 (((((((x10 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416)) &&& Probe.low (shortWidth 14 3072)))
theorem g11_14_ok : oneGrade 14 3072 3060 (((((((x10 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) = g11_14 := by decide +kernel
def g11_16 : Nat := expandGrade 16 256 (snapshot% ((oneGrade 16 256 153 ((((((((x10 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824)) &&& Probe.low (shortWidth 16 256)))
theorem g11_16_ok : oneGrade 16 256 153 ((((((((x10 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) = g11_16 := by decide +kernel
def g11_18 : Nat := expandGrade 18 1 (snapshot% ((oneGrade 18 1 1 (((((((((x10 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) >>> 8388608)) &&& Probe.low (shortWidth 18 1)))
theorem g11_18_ok : oneGrade 18 1 1 (((((((((x10 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) >>> 8388608) = g11_18 := by decide +kernel
def y11 := (g11_0 ||| ((g11_2 ||| ((g11_4 ||| ((g11_6 ||| ((g11_8 ||| ((g11_10 ||| ((g11_12 ||| ((g11_14 ||| ((g11_16 ||| ((g11_18 ||| (0 <<< 131072)) <<< 8388608)) <<< 25165824)) <<< 38076416)) <<< 22413312)) <<< 5603328)) <<< 594944)) <<< 24576)) <<< 512)) <<< 32))
theorem grades11 : Probe.Feasible.grades gs x10 = y11 := by
  refine grade_piece g11_0_ok ?_
  refine grade_piece g11_2_ok ?_
  refine grade_piece g11_4_ok ?_
  refine grade_piece g11_6_ok ?_
  refine grade_piece g11_8_ok ?_
  refine grade_piece g11_10_ok ?_
  refine grade_piece g11_12_ok ?_
  refine grade_piece g11_14_ok ?_
  refine grade_piece g11_16_ok ?_
  refine grade_piece g11_18_ok ?_
  rfl
def x11 : Nat := expandRows gs (snapshot% (compressRows gs (closeStep net y11)))
theorem union11 : closeStep net y11 = x11 := by decide +kernel
theorem clean11 : clean gs x11 := by decide +kernel
theorem v11 : Verified gs net init 11 x11 :=
  close_verified good perm v10 grades11 union11 clean11
def g12_0 : Nat := expandGrade 0 1 (snapshot% ((oneGrade 0 1 1 x11) &&& Probe.low (shortWidth 0 1)))
theorem g12_0_ok : oneGrade 0 1 1 x11 = g12_0 := by decide +kernel
def g12_2 : Nat := expandGrade 2 256 (snapshot% ((oneGrade 2 256 153 (x11 >>> 32)) &&& Probe.low (shortWidth 2 256)))
theorem g12_2_ok : oneGrade 2 256 153 (x11 >>> 32) = g12_2 := by decide +kernel
def g12_4 : Nat := expandGrade 4 3072 (snapshot% ((oneGrade 4 3072 3060 ((x11 >>> 32) >>> 512)) &&& Probe.low (shortWidth 4 3072)))
theorem g12_4_ok : oneGrade 4 3072 3060 ((x11 >>> 32) >>> 512) = g12_4 := by decide +kernel
def g12_6 : Nat := expandGrade 6 18592 (snapshot% ((oneGrade 6 18592 18564 (((x11 >>> 32) >>> 512) >>> 24576)) &&& Probe.low (shortWidth 6 18592)))
theorem g12_6_ok : oneGrade 6 18592 18564 (((x11 >>> 32) >>> 512) >>> 24576) = g12_6 := by decide +kernel
def g12_8 : Nat := expandGrade 8 43776 (snapshot% ((oneGrade 8 43776 43758 ((((x11 >>> 32) >>> 512) >>> 24576) >>> 594944)) &&& Probe.low (shortWidth 8 43776)))
theorem g12_8_ok : oneGrade 8 43776 43758 ((((x11 >>> 32) >>> 512) >>> 24576) >>> 594944) = g12_8 := by decide +kernel
def g12_10 : Nat := expandGrade 10 43776 (snapshot% ((oneGrade 10 43776 43758 (((((x11 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328)) &&& Probe.low (shortWidth 10 43776)))
theorem g12_10_ok : oneGrade 10 43776 43758 (((((x11 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) = g12_10 := by decide +kernel
def g12_12 : Nat := expandGrade 12 18592 (snapshot% ((oneGrade 12 18592 18564 ((((((x11 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312)) &&& Probe.low (shortWidth 12 18592)))
theorem g12_12_ok : oneGrade 12 18592 18564 ((((((x11 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) = g12_12 := by decide +kernel
def g12_14 : Nat := expandGrade 14 3072 (snapshot% ((oneGrade 14 3072 3060 (((((((x11 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416)) &&& Probe.low (shortWidth 14 3072)))
theorem g12_14_ok : oneGrade 14 3072 3060 (((((((x11 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) = g12_14 := by decide +kernel
def g12_16 : Nat := expandGrade 16 256 (snapshot% ((oneGrade 16 256 153 ((((((((x11 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824)) &&& Probe.low (shortWidth 16 256)))
theorem g12_16_ok : oneGrade 16 256 153 ((((((((x11 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) = g12_16 := by decide +kernel
def g12_18 : Nat := expandGrade 18 1 (snapshot% ((oneGrade 18 1 1 (((((((((x11 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) >>> 8388608)) &&& Probe.low (shortWidth 18 1)))
theorem g12_18_ok : oneGrade 18 1 1 (((((((((x11 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) >>> 8388608) = g12_18 := by decide +kernel
def y12 := (g12_0 ||| ((g12_2 ||| ((g12_4 ||| ((g12_6 ||| ((g12_8 ||| ((g12_10 ||| ((g12_12 ||| ((g12_14 ||| ((g12_16 ||| ((g12_18 ||| (0 <<< 131072)) <<< 8388608)) <<< 25165824)) <<< 38076416)) <<< 22413312)) <<< 5603328)) <<< 594944)) <<< 24576)) <<< 512)) <<< 32))
theorem grades12 : Probe.Feasible.grades gs x11 = y12 := by
  refine grade_piece g12_0_ok ?_
  refine grade_piece g12_2_ok ?_
  refine grade_piece g12_4_ok ?_
  refine grade_piece g12_6_ok ?_
  refine grade_piece g12_8_ok ?_
  refine grade_piece g12_10_ok ?_
  refine grade_piece g12_12_ok ?_
  refine grade_piece g12_14_ok ?_
  refine grade_piece g12_16_ok ?_
  refine grade_piece g12_18_ok ?_
  rfl
def x12 : Nat := expandRows gs (snapshot% (compressRows gs (closeStep net y12)))
theorem union12 : closeStep net y12 = x12 := by decide +kernel
theorem clean12 : clean gs x12 := by decide +kernel
theorem v12 : Verified gs net init 12 x12 :=
  close_verified good perm v11 grades12 union12 clean12
def g13_0 : Nat := expandGrade 0 1 (snapshot% ((oneGrade 0 1 1 x12) &&& Probe.low (shortWidth 0 1)))
theorem g13_0_ok : oneGrade 0 1 1 x12 = g13_0 := by decide +kernel
def g13_2 : Nat := expandGrade 2 256 (snapshot% ((oneGrade 2 256 153 (x12 >>> 32)) &&& Probe.low (shortWidth 2 256)))
theorem g13_2_ok : oneGrade 2 256 153 (x12 >>> 32) = g13_2 := by decide +kernel
def g13_4 : Nat := expandGrade 4 3072 (snapshot% ((oneGrade 4 3072 3060 ((x12 >>> 32) >>> 512)) &&& Probe.low (shortWidth 4 3072)))
theorem g13_4_ok : oneGrade 4 3072 3060 ((x12 >>> 32) >>> 512) = g13_4 := by decide +kernel
def g13_6 : Nat := expandGrade 6 18592 (snapshot% ((oneGrade 6 18592 18564 (((x12 >>> 32) >>> 512) >>> 24576)) &&& Probe.low (shortWidth 6 18592)))
theorem g13_6_ok : oneGrade 6 18592 18564 (((x12 >>> 32) >>> 512) >>> 24576) = g13_6 := by decide +kernel
def g13_8 : Nat := expandGrade 8 43776 (snapshot% ((oneGrade 8 43776 43758 ((((x12 >>> 32) >>> 512) >>> 24576) >>> 594944)) &&& Probe.low (shortWidth 8 43776)))
theorem g13_8_ok : oneGrade 8 43776 43758 ((((x12 >>> 32) >>> 512) >>> 24576) >>> 594944) = g13_8 := by decide +kernel
def g13_10 : Nat := expandGrade 10 43776 (snapshot% ((oneGrade 10 43776 43758 (((((x12 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328)) &&& Probe.low (shortWidth 10 43776)))
theorem g13_10_ok : oneGrade 10 43776 43758 (((((x12 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) = g13_10 := by decide +kernel
def g13_12 : Nat := expandGrade 12 18592 (snapshot% ((oneGrade 12 18592 18564 ((((((x12 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312)) &&& Probe.low (shortWidth 12 18592)))
theorem g13_12_ok : oneGrade 12 18592 18564 ((((((x12 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) = g13_12 := by decide +kernel
def g13_14 : Nat := expandGrade 14 3072 (snapshot% ((oneGrade 14 3072 3060 (((((((x12 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416)) &&& Probe.low (shortWidth 14 3072)))
theorem g13_14_ok : oneGrade 14 3072 3060 (((((((x12 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) = g13_14 := by decide +kernel
def g13_16 : Nat := expandGrade 16 256 (snapshot% ((oneGrade 16 256 153 ((((((((x12 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824)) &&& Probe.low (shortWidth 16 256)))
theorem g13_16_ok : oneGrade 16 256 153 ((((((((x12 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) = g13_16 := by decide +kernel
def g13_18 : Nat := expandGrade 18 1 (snapshot% ((oneGrade 18 1 1 (((((((((x12 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) >>> 8388608)) &&& Probe.low (shortWidth 18 1)))
theorem g13_18_ok : oneGrade 18 1 1 (((((((((x12 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) >>> 8388608) = g13_18 := by decide +kernel
def y13 := (g13_0 ||| ((g13_2 ||| ((g13_4 ||| ((g13_6 ||| ((g13_8 ||| ((g13_10 ||| ((g13_12 ||| ((g13_14 ||| ((g13_16 ||| ((g13_18 ||| (0 <<< 131072)) <<< 8388608)) <<< 25165824)) <<< 38076416)) <<< 22413312)) <<< 5603328)) <<< 594944)) <<< 24576)) <<< 512)) <<< 32))
theorem grades13 : Probe.Feasible.grades gs x12 = y13 := by
  refine grade_piece g13_0_ok ?_
  refine grade_piece g13_2_ok ?_
  refine grade_piece g13_4_ok ?_
  refine grade_piece g13_6_ok ?_
  refine grade_piece g13_8_ok ?_
  refine grade_piece g13_10_ok ?_
  refine grade_piece g13_12_ok ?_
  refine grade_piece g13_14_ok ?_
  refine grade_piece g13_16_ok ?_
  refine grade_piece g13_18_ok ?_
  rfl
def x13 : Nat := expandRows gs (snapshot% (compressRows gs (closeStep net y13)))
theorem union13 : closeStep net y13 = x13 := by decide +kernel
theorem clean13 : clean gs x13 := by decide +kernel
theorem v13 : Verified gs net init 13 x13 :=
  close_verified good perm v12 grades13 union13 clean13
def g14_0 : Nat := expandGrade 0 1 (snapshot% ((oneGrade 0 1 1 x13) &&& Probe.low (shortWidth 0 1)))
theorem g14_0_ok : oneGrade 0 1 1 x13 = g14_0 := by decide +kernel
def g14_2 : Nat := expandGrade 2 256 (snapshot% ((oneGrade 2 256 153 (x13 >>> 32)) &&& Probe.low (shortWidth 2 256)))
theorem g14_2_ok : oneGrade 2 256 153 (x13 >>> 32) = g14_2 := by decide +kernel
def g14_4 : Nat := expandGrade 4 3072 (snapshot% ((oneGrade 4 3072 3060 ((x13 >>> 32) >>> 512)) &&& Probe.low (shortWidth 4 3072)))
theorem g14_4_ok : oneGrade 4 3072 3060 ((x13 >>> 32) >>> 512) = g14_4 := by decide +kernel
def g14_6 : Nat := expandGrade 6 18592 (snapshot% ((oneGrade 6 18592 18564 (((x13 >>> 32) >>> 512) >>> 24576)) &&& Probe.low (shortWidth 6 18592)))
theorem g14_6_ok : oneGrade 6 18592 18564 (((x13 >>> 32) >>> 512) >>> 24576) = g14_6 := by decide +kernel
def g14_8 : Nat := expandGrade 8 43776 (snapshot% ((oneGrade 8 43776 43758 ((((x13 >>> 32) >>> 512) >>> 24576) >>> 594944)) &&& Probe.low (shortWidth 8 43776)))
theorem g14_8_ok : oneGrade 8 43776 43758 ((((x13 >>> 32) >>> 512) >>> 24576) >>> 594944) = g14_8 := by decide +kernel
def g14_10 : Nat := expandGrade 10 43776 (snapshot% ((oneGrade 10 43776 43758 (((((x13 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328)) &&& Probe.low (shortWidth 10 43776)))
theorem g14_10_ok : oneGrade 10 43776 43758 (((((x13 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) = g14_10 := by decide +kernel
def g14_12 : Nat := expandGrade 12 18592 (snapshot% ((oneGrade 12 18592 18564 ((((((x13 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312)) &&& Probe.low (shortWidth 12 18592)))
theorem g14_12_ok : oneGrade 12 18592 18564 ((((((x13 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) = g14_12 := by decide +kernel
def g14_14 : Nat := expandGrade 14 3072 (snapshot% ((oneGrade 14 3072 3060 (((((((x13 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416)) &&& Probe.low (shortWidth 14 3072)))
theorem g14_14_ok : oneGrade 14 3072 3060 (((((((x13 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) = g14_14 := by decide +kernel
def g14_16 : Nat := expandGrade 16 256 (snapshot% ((oneGrade 16 256 153 ((((((((x13 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824)) &&& Probe.low (shortWidth 16 256)))
theorem g14_16_ok : oneGrade 16 256 153 ((((((((x13 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) = g14_16 := by decide +kernel
def g14_18 : Nat := expandGrade 18 1 (snapshot% ((oneGrade 18 1 1 (((((((((x13 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) >>> 8388608)) &&& Probe.low (shortWidth 18 1)))
theorem g14_18_ok : oneGrade 18 1 1 (((((((((x13 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) >>> 8388608) = g14_18 := by decide +kernel
def y14 := (g14_0 ||| ((g14_2 ||| ((g14_4 ||| ((g14_6 ||| ((g14_8 ||| ((g14_10 ||| ((g14_12 ||| ((g14_14 ||| ((g14_16 ||| ((g14_18 ||| (0 <<< 131072)) <<< 8388608)) <<< 25165824)) <<< 38076416)) <<< 22413312)) <<< 5603328)) <<< 594944)) <<< 24576)) <<< 512)) <<< 32))
theorem grades14 : Probe.Feasible.grades gs x13 = y14 := by
  refine grade_piece g14_0_ok ?_
  refine grade_piece g14_2_ok ?_
  refine grade_piece g14_4_ok ?_
  refine grade_piece g14_6_ok ?_
  refine grade_piece g14_8_ok ?_
  refine grade_piece g14_10_ok ?_
  refine grade_piece g14_12_ok ?_
  refine grade_piece g14_14_ok ?_
  refine grade_piece g14_16_ok ?_
  refine grade_piece g14_18_ok ?_
  rfl
def x14 : Nat := expandRows gs (snapshot% (compressRows gs (closeStep net y14)))
theorem union14 : closeStep net y14 = x14 := by decide +kernel
theorem clean14 : clean gs x14 := by decide +kernel
theorem v14 : Verified gs net init 14 x14 :=
  close_verified good perm v13 grades14 union14 clean14
def g15_0 : Nat := expandGrade 0 1 (snapshot% ((oneGrade 0 1 1 x14) &&& Probe.low (shortWidth 0 1)))
theorem g15_0_ok : oneGrade 0 1 1 x14 = g15_0 := by decide +kernel
def g15_2 : Nat := expandGrade 2 256 (snapshot% ((oneGrade 2 256 153 (x14 >>> 32)) &&& Probe.low (shortWidth 2 256)))
theorem g15_2_ok : oneGrade 2 256 153 (x14 >>> 32) = g15_2 := by decide +kernel
def g15_4 : Nat := expandGrade 4 3072 (snapshot% ((oneGrade 4 3072 3060 ((x14 >>> 32) >>> 512)) &&& Probe.low (shortWidth 4 3072)))
theorem g15_4_ok : oneGrade 4 3072 3060 ((x14 >>> 32) >>> 512) = g15_4 := by decide +kernel
def g15_6 : Nat := expandGrade 6 18592 (snapshot% ((oneGrade 6 18592 18564 (((x14 >>> 32) >>> 512) >>> 24576)) &&& Probe.low (shortWidth 6 18592)))
theorem g15_6_ok : oneGrade 6 18592 18564 (((x14 >>> 32) >>> 512) >>> 24576) = g15_6 := by decide +kernel
def g15_8 : Nat := expandGrade 8 43776 (snapshot% ((oneGrade 8 43776 43758 ((((x14 >>> 32) >>> 512) >>> 24576) >>> 594944)) &&& Probe.low (shortWidth 8 43776)))
theorem g15_8_ok : oneGrade 8 43776 43758 ((((x14 >>> 32) >>> 512) >>> 24576) >>> 594944) = g15_8 := by decide +kernel
def g15_10 : Nat := expandGrade 10 43776 (snapshot% ((oneGrade 10 43776 43758 (((((x14 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328)) &&& Probe.low (shortWidth 10 43776)))
theorem g15_10_ok : oneGrade 10 43776 43758 (((((x14 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) = g15_10 := by decide +kernel
def g15_12 : Nat := expandGrade 12 18592 (snapshot% ((oneGrade 12 18592 18564 ((((((x14 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312)) &&& Probe.low (shortWidth 12 18592)))
theorem g15_12_ok : oneGrade 12 18592 18564 ((((((x14 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) = g15_12 := by decide +kernel
def g15_14 : Nat := expandGrade 14 3072 (snapshot% ((oneGrade 14 3072 3060 (((((((x14 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416)) &&& Probe.low (shortWidth 14 3072)))
theorem g15_14_ok : oneGrade 14 3072 3060 (((((((x14 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) = g15_14 := by decide +kernel
def g15_16 : Nat := expandGrade 16 256 (snapshot% ((oneGrade 16 256 153 ((((((((x14 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824)) &&& Probe.low (shortWidth 16 256)))
theorem g15_16_ok : oneGrade 16 256 153 ((((((((x14 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) = g15_16 := by decide +kernel
def g15_18 : Nat := expandGrade 18 1 (snapshot% ((oneGrade 18 1 1 (((((((((x14 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) >>> 8388608)) &&& Probe.low (shortWidth 18 1)))
theorem g15_18_ok : oneGrade 18 1 1 (((((((((x14 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) >>> 8388608) = g15_18 := by decide +kernel
def y15 := (g15_0 ||| ((g15_2 ||| ((g15_4 ||| ((g15_6 ||| ((g15_8 ||| ((g15_10 ||| ((g15_12 ||| ((g15_14 ||| ((g15_16 ||| ((g15_18 ||| (0 <<< 131072)) <<< 8388608)) <<< 25165824)) <<< 38076416)) <<< 22413312)) <<< 5603328)) <<< 594944)) <<< 24576)) <<< 512)) <<< 32))
theorem grades15 : Probe.Feasible.grades gs x14 = y15 := by
  refine grade_piece g15_0_ok ?_
  refine grade_piece g15_2_ok ?_
  refine grade_piece g15_4_ok ?_
  refine grade_piece g15_6_ok ?_
  refine grade_piece g15_8_ok ?_
  refine grade_piece g15_10_ok ?_
  refine grade_piece g15_12_ok ?_
  refine grade_piece g15_14_ok ?_
  refine grade_piece g15_16_ok ?_
  refine grade_piece g15_18_ok ?_
  rfl
def x15 : Nat := expandRows gs (snapshot% (compressRows gs (closeStep net y15)))
theorem union15 : closeStep net y15 = x15 := by decide +kernel
theorem clean15 : clean gs x15 := by decide +kernel
theorem v15 : Verified gs net init 15 x15 :=
  close_verified good perm v14 grades15 union15 clean15
def g16_0 : Nat := expandGrade 0 1 (snapshot% ((oneGrade 0 1 1 x15) &&& Probe.low (shortWidth 0 1)))
theorem g16_0_ok : oneGrade 0 1 1 x15 = g16_0 := by decide +kernel
def g16_2 : Nat := expandGrade 2 256 (snapshot% ((oneGrade 2 256 153 (x15 >>> 32)) &&& Probe.low (shortWidth 2 256)))
theorem g16_2_ok : oneGrade 2 256 153 (x15 >>> 32) = g16_2 := by decide +kernel
def g16_4 : Nat := expandGrade 4 3072 (snapshot% ((oneGrade 4 3072 3060 ((x15 >>> 32) >>> 512)) &&& Probe.low (shortWidth 4 3072)))
theorem g16_4_ok : oneGrade 4 3072 3060 ((x15 >>> 32) >>> 512) = g16_4 := by decide +kernel
def g16_6 : Nat := expandGrade 6 18592 (snapshot% ((oneGrade 6 18592 18564 (((x15 >>> 32) >>> 512) >>> 24576)) &&& Probe.low (shortWidth 6 18592)))
theorem g16_6_ok : oneGrade 6 18592 18564 (((x15 >>> 32) >>> 512) >>> 24576) = g16_6 := by decide +kernel
def g16_8 : Nat := expandGrade 8 43776 (snapshot% ((oneGrade 8 43776 43758 ((((x15 >>> 32) >>> 512) >>> 24576) >>> 594944)) &&& Probe.low (shortWidth 8 43776)))
theorem g16_8_ok : oneGrade 8 43776 43758 ((((x15 >>> 32) >>> 512) >>> 24576) >>> 594944) = g16_8 := by decide +kernel
def g16_10 : Nat := expandGrade 10 43776 (snapshot% ((oneGrade 10 43776 43758 (((((x15 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328)) &&& Probe.low (shortWidth 10 43776)))
theorem g16_10_ok : oneGrade 10 43776 43758 (((((x15 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) = g16_10 := by decide +kernel
def g16_12 : Nat := expandGrade 12 18592 (snapshot% ((oneGrade 12 18592 18564 ((((((x15 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312)) &&& Probe.low (shortWidth 12 18592)))
theorem g16_12_ok : oneGrade 12 18592 18564 ((((((x15 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) = g16_12 := by decide +kernel
def g16_14 : Nat := expandGrade 14 3072 (snapshot% ((oneGrade 14 3072 3060 (((((((x15 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416)) &&& Probe.low (shortWidth 14 3072)))
theorem g16_14_ok : oneGrade 14 3072 3060 (((((((x15 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) = g16_14 := by decide +kernel
def g16_16 : Nat := expandGrade 16 256 (snapshot% ((oneGrade 16 256 153 ((((((((x15 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824)) &&& Probe.low (shortWidth 16 256)))
theorem g16_16_ok : oneGrade 16 256 153 ((((((((x15 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) = g16_16 := by decide +kernel
def g16_18 : Nat := expandGrade 18 1 (snapshot% ((oneGrade 18 1 1 (((((((((x15 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) >>> 8388608)) &&& Probe.low (shortWidth 18 1)))
theorem g16_18_ok : oneGrade 18 1 1 (((((((((x15 >>> 32) >>> 512) >>> 24576) >>> 594944) >>> 5603328) >>> 22413312) >>> 38076416) >>> 25165824) >>> 8388608) = g16_18 := by decide +kernel
def y16 := (g16_0 ||| ((g16_2 ||| ((g16_4 ||| ((g16_6 ||| ((g16_8 ||| ((g16_10 ||| ((g16_12 ||| ((g16_14 ||| ((g16_16 ||| ((g16_18 ||| (0 <<< 131072)) <<< 8388608)) <<< 25165824)) <<< 38076416)) <<< 22413312)) <<< 5603328)) <<< 594944)) <<< 24576)) <<< 512)) <<< 32))
theorem grades16 : Probe.Feasible.grades gs x15 = y16 := by
  refine grade_piece g16_0_ok ?_
  refine grade_piece g16_2_ok ?_
  refine grade_piece g16_4_ok ?_
  refine grade_piece g16_6_ok ?_
  refine grade_piece g16_8_ok ?_
  refine grade_piece g16_10_ok ?_
  refine grade_piece g16_12_ok ?_
  refine grade_piece g16_14_ok ?_
  refine grade_piece g16_16_ok ?_
  refine grade_piece g16_18_ok ?_
  rfl
theorem union16 : closeStep net y16 = (validMask gs) := by decide +kernel
theorem clean16 : clean gs (validMask gs) := by decide +kernel
theorem v16 : Verified gs net init 16 (validMask gs) :=
  close_verified good perm v15 grades16 union16 clean16
theorem result : Certified patch 16 := DFlat.Cache.certify LocalDB.valid program_ok routing v16
#print axioms result
end Bench.D5059
end
