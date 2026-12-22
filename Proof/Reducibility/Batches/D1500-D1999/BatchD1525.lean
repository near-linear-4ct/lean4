import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D1525
namespace D1525
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 23), (1, 2), (1, 22), (1, 23), (2, 3), (2, 19), (2, 22), (3, 4), (3, 19), (4, 5), (4, 19), (4, 20), (5, 6), (5, 20), (6, 7), (6, 20), (6, 24), (7, 8), (7, 16), (7, 24), (8, 9), (8, 16), (9, 10), (9, 16), (9, 17), (10, 11), (10, 17), (10, 18), (11, 12), (11, 18), (12, 13), (12, 18), (12, 26), (13, 14), (13, 21), (13, 26), (14, 15), (14, 21), (15, 21), (15, 23), (16, 17), (16, 24), (17, 18), (17, 24), (18, 24), (18, 25), (18, 26), (19, 20), (19, 22), (19, 25), (20, 24), (20, 25), (21, 22), (21, 23), (21, 25), (21, 26), (22, 23), (22, 25), (24, 25), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 41], [[1, 2, 41]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 58], [[4, 5, 58]]⟩,
  ⟨[(0, 2)], 2, [40, 54], [[54, 55, 58], [40, 41, 55]]⟩,
  ⟨[(2, 3)], 1, [38, 39], [[38, 39, 40]]⟩,
  ⟨[], 1, [35, 36], [[35, 36, 39]]⟩,
  ⟨[(2, 5)], 1, [56, 59], [[54, 56, 59]]⟩,
  ⟨[(2, 6)], 2, [37, 61], [[36, 37, 57], [56, 57, 61]]⟩,
  ⟨[(5, 6)], 1, [32, 34], [[32, 34, 37]]⟩,
  ⟨[(5, 6)], 2, [33, 47], [[47, 48, 61], [33, 34, 48]]⟩,
  ⟨[], 1, [46, 60], [[46, 47, 60]]⟩,
  ⟨[], 1, [52, 53], [[52, 53, 60]]⟩,
  ⟨[(2, 8)], 2, [49, 50], [[49, 51, 53], [50, 51, 59]]⟩,
  ⟨[(8, 9)], 1, [12, 13], [[12, 13, 49]]⟩,
  ⟨[], 1, [11, 15], [[11, 13, 15]]⟩,
  ⟨[(2, 10)], 2, [14, 18], [[14, 15, 17], [17, 18, 52]]⟩,
  ⟨[(0, 10), (8, 11)], 2, [3, 7], [[3, 4, 8], [7, 8, 50]]⟩,
  ⟨[(9, 10)], 2, [6, 9], [[6, 7, 10], [9, 10, 12]]⟩,
  ⟨[(6, 11)], 1, [30, 31], [[30, 31, 33]]⟩,
  ⟨[], 1, [27, 29], [[27, 29, 31]]⟩,
  ⟨[(7, 12)], 2, [28, 45], [[44, 45, 46], [28, 29, 44]]⟩,
  ⟨[(8, 13)], 1, [16, 21], [[16, 18, 21]]⟩,
  ⟨[(8, 13)], 2, [20, 42], [[42, 43, 45], [20, 21, 43]]⟩,
  ⟨[(12, 13)], 2, [24, 25], [[25, 26, 42], [24, 26, 28]]⟩,
  ⟨[(12, 13)], 2, [19, 22], [[19, 20, 23], [22, 23, 25]]⟩,
  ⟨[(0, 1), (1, 9), (2, 10), (3, 6), (4, 10), (5, 9), (6, 8), (7, 13), (8, 14), (9, 12), (10, 13)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1133129, 71912009, 558451273, 137, 8777, 74243983945, 17, 4, 281161, 140738046806601, 18409409097],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [34], [], [], [13], [], [11], [], [11, 12], [], [], [17], [], [15, 17], [], [], [], [6], [], [0], [], [0, 1], [], [], [3], [], [], [9], [], [9, 10], [], [], [], [25], [], [29], [29, 30], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [0, 1, 2], [5, 6], [3, 8], [0, 1, 2, 4, 5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8], [], [9, 10, 24], [11, 12, 18], [13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 15, 16, 17, 18, 19, 21, 22], [15, 16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 15, 16, 17, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 33, 34], [9, 10, 23, 24, 25, 26, 27], [25, 26], [33, 34], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 22], [9, 10, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1525


open D1525
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1525
namespace Bench.D1528
namespace D1528
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 26), (1, 2), (1, 22), (1, 26), (2, 3), (2, 22), (2, 23), (3, 4), (3, 23), (4, 5), (4, 16), (4, 23), (5, 6), (5, 16), (5, 20), (6, 7), (6, 20), (6, 24), (7, 8), (7, 24), (8, 9), (8, 21), (8, 24), (9, 10), (9, 18), (9, 21), (10, 11), (10, 18), (11, 12), (11, 18), (11, 19), (12, 13), (12, 19), (13, 14), (13, 17), (13, 19), (14, 15), (14, 17), (15, 17), (15, 26), (16, 20), (16, 22), (16, 23), (16, 25), (17, 19), (17, 22), (17, 25), (17, 26), (18, 19), (18, 21), (19, 21), (19, 25), (20, 24), (20, 25), (21, 24), (21, 25), (22, 23), (22, 25), (22, 26), (24, 25)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [6, 8, 10], [[6, 8, 10]]⟩,
  ⟨[(1, 2)], 1, [7, 58], [[7, 8, 58]]⟩,
  ⟨[], 1, [43, 44], [[43, 44, 58]]⟩,
  ⟨[(1, 3)], 2, [9, 12], [[9, 10, 13], [12, 13, 44]]⟩,
  ⟨[(2, 4)], 1, [3, 4], [[3, 4, 7]]⟩,
  ⟨[], 1, [5, 60], [[4, 5, 60]]⟩,
  ⟨[], 1, [47, 49], [[47, 49, 60]]⟩,
  ⟨[(1, 7)], 2, [45, 48], [[47, 48, 59], [43, 45, 59]]⟩,
  ⟨[(2, 7)], 1, [11, 15], [[11, 12, 15]]⟩,
  ⟨[(6, 7)], 2, [16, 55], [[15, 16, 42], [42, 45, 55]]⟩,
  ⟨[], 1, [54, 61], [[54, 55, 61]]⟩,
  ⟨[(7, 9)], 2, [14, 19], [[14, 16, 18], [18, 19, 54]]⟩,
  ⟨[(5, 9)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [41], [[1, 2, 41]]⟩,
  ⟨[(1, 9)], 2, [40], [[40, 41, 49]]⟩,
  ⟨[(2, 9)], 1, [46, 53], [[46, 48, 53]]⟩,
  ⟨[(7, 9)], 2, [52, 56], [[56, 57, 61], [52, 53, 57]]⟩,
  ⟨[], 1, [23, 24], [[23, 24, 56]]⟩,
  ⟨[(10, 11)], 1, [22, 27], [[22, 23, 27]]⟩,
  ⟨[(9, 11)], 2, [26, 50], [[26, 27, 51], [50, 51, 52]]⟩,
  ⟨[(5, 11), (10, 12)], 2, [17, 20], [[20, 21, 24], [17, 19, 21]]⟩,
  ⟨[(5, 12)], 1, [25, 29], [[25, 26, 29]]⟩,
  ⟨[(10, 12)], 2, [28, 32], [[31, 32, 50], [28, 29, 31]]⟩,
  ⟨[(2, 13)], 1, [38, 39], [[38, 39, 40]]⟩,
  ⟨[(7, 13)], 2, [35, 37], [[36, 37, 46], [35, 36, 39]]⟩,
  ⟨[(2, 13)], 2, [30, 33], [[30, 32, 34], [33, 34, 37]]⟩,
  ⟨[(0, 1), (1, 4), (2, 4), (4, 6), (5, 8), (6, 11), (7, 8), (8, 9), (9, 10), (10, 12), (11, 13), (12, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4681, 78690536009, 72501833, 4602350153, 68169, 9587273, 17, 265, 543305, 35184372093513, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [19], [], [30], [], [], [35], [], [], [31, 35], [], [25], [], [], [20], [], [], [9], [], [], [8, 9], [], [], [12], [], [7], [], [6, 7], [], [], [0], [], [], [0, 1], [], [3], [3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [23, 25], [30, 31, 32, 33, 34, 35], [31, 32, 35], [], [0, 1, 2], [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 32, 33, 34, 35], [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25], [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [5, 6, 7], [10, 12], [5, 6, 7, 10, 11, 12], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 20, 21, 22, 23, 24, 25], [20, 21], [23, 24, 25], [8, 9, 13], [8, 9, 13, 14, 20, 21, 22, 23, 24, 25], [30, 34], [27, 30, 31, 32, 33, 34, 35], [19, 29], [20, 21, 22, 23, 24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1528


open D1528
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1528
noncomputable def D1525seed1_0 := weave 24 Bench.D1525.init Bench.D1528.init
theorem D1525v0 : Verified Wide16x1.dims Wide16x1.wires D1525seed1_0 0 D1525seed1_0 := start _ _ _
def D1525x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [2, 41], [[1, 2, 41]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 58], [[4, 5, 58]]⟩,
  ⟨[(0, 2)], 2, [40, 54], [[54, 55, 58], [40, 41, 55]]⟩,
  ⟨[(2, 3)], 1, [38, 39], [[38, 39, 40]]⟩,
  ⟨[], 1, [35, 36], [[35, 36, 39]]⟩,
  ⟨[(2, 5)], 1, [56, 59], [[54, 56, 59]]⟩,
  ⟨[(2, 6)], 2, [37, 61], [[36, 37, 57], [56, 57, 61]]⟩,
  ⟨[(5, 6)], 1, [32, 34], [[32, 34, 37]]⟩,
  ⟨[(5, 6)], 2, [33, 47], [[47, 48, 61], [33, 34, 48]]⟩,
  ⟨[], 1, [46, 60], [[46, 47, 60]]⟩,
  ⟨[], 1, [52, 53], [[52, 53, 60]]⟩,
  ⟨[(2, 8)], 2, [49, 50], [[49, 51, 53], [50, 51, 59]]⟩,
  ⟨[(8, 9)], 1, [12, 13], [[12, 13, 49]]⟩,
  ⟨[], 1, [11, 15], [[11, 13, 15]]⟩,
  ⟨[(2, 10)], 2, [14, 18], [[14, 15, 17], [17, 18, 52]]⟩,
  ⟨[(0, 10), (8, 11)], 2, [3, 7], [[3, 4, 8], [7, 8, 50]]⟩,
  ⟨[(9, 10)], 2, [6, 9], [[6, 7, 10], [9, 10, 12]]⟩,
  ⟨[(6, 11)], 1, [30, 31], [[30, 31, 33]]⟩,
  ⟨[], 1, [27, 29], [[27, 29, 31]]⟩,
  ⟨[(7, 12)], 2, [28, 45], [[44, 45, 46], [28, 29, 44]]⟩,
  ⟨[(8, 13)], 1, [16, 21], [[16, 18, 21]]⟩,
  ⟨[(8, 13)], 2, [20, 42], [[42, 43, 45], [20, 21, 43]]⟩,
  ⟨[(12, 13)], 2, [24, 25], [[25, 26, 42], [24, 26, 28]]⟩,
  ⟨[(12, 13)], 2, [19, 22], [[19, 20, 23], [22, 23, 25]]⟩,
  ⟨[(0, 1), (1, 9), (2, 10), (3, 6), (4, 10), (5, 9), (6, 8), (7, 13), (8, 14), (9, 12), (10, 13)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [6, 8, 10], [[6, 8, 10]]⟩,
  ⟨[(1, 2)], 1, [7, 58], [[7, 8, 58]]⟩,
  ⟨[], 1, [43, 44], [[43, 44, 58]]⟩,
  ⟨[(1, 3)], 2, [9, 12], [[9, 10, 13], [12, 13, 44]]⟩,
  ⟨[(2, 4)], 1, [3, 4], [[3, 4, 7]]⟩,
  ⟨[], 1, [5, 60], [[4, 5, 60]]⟩,
  ⟨[], 1, [47, 49], [[47, 49, 60]]⟩,
  ⟨[(1, 7)], 2, [45, 48], [[47, 48, 59], [43, 45, 59]]⟩,
  ⟨[(2, 7)], 1, [11, 15], [[11, 12, 15]]⟩,
  ⟨[(6, 7)], 2, [16, 55], [[15, 16, 42], [42, 45, 55]]⟩,
  ⟨[], 1, [54, 61], [[54, 55, 61]]⟩,
  ⟨[(7, 9)], 2, [14, 19], [[14, 16, 18], [18, 19, 54]]⟩,
  ⟨[(5, 9)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [41], [[1, 2, 41]]⟩,
  ⟨[(1, 9)], 2, [40], [[40, 41, 49]]⟩,
  ⟨[(2, 9)], 1, [46, 53], [[46, 48, 53]]⟩,
  ⟨[(7, 9)], 2, [52, 56], [[56, 57, 61], [52, 53, 57]]⟩,
  ⟨[], 1, [23, 24], [[23, 24, 56]]⟩,
  ⟨[(10, 11)], 1, [22, 27], [[22, 23, 27]]⟩,
  ⟨[(9, 11)], 2, [26, 50], [[26, 27, 51], [50, 51, 52]]⟩,
  ⟨[(5, 11), (10, 12)], 2, [17, 20], [[20, 21, 24], [17, 19, 21]]⟩,
  ⟨[(5, 12)], 1, [25, 29], [[25, 26, 29]]⟩,
  ⟨[(10, 12)], 2, [28, 32], [[31, 32, 50], [28, 29, 31]]⟩,
  ⟨[(2, 13)], 1, [38, 39], [[38, 39, 40]]⟩,
  ⟨[(7, 13)], 2, [35, 37], [[36, 37, 46], [35, 36, 39]]⟩,
  ⟨[(2, 13)], 2, [30, 33], [[30, 32, 34], [33, 34, 37]]⟩,
  ⟨[(0, 1), (1, 4), (2, 4), (4, 6), (5, 8), (6, 11), (7, 8), (8, 9), (9, 10), (10, 12), (11, 13), (12, 14)], 0, [], []⟩] cnv)))))))
theorem D1525ck3 : checkChunk Wide16x1.dims Wide16x1.wires D1525x3 3 D1525seed1_0 = true := by decide +kernel
theorem D1525v3 : Verified Wide16x1.dims Wide16x1.wires D1525seed1_0 3 D1525x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1525v0 D1525ck3
def D1525x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1525x3)))))
theorem D1525ck6 : checkChunk Wide16x1.dims Wide16x1.wires D1525x6 3 D1525x3 = true := by decide +kernel
theorem D1525v6 : Verified Wide16x1.dims Wide16x1.wires D1525seed1_0 6 D1525x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1525v3 D1525ck6
def D1525x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1525x6)))))
theorem D1525ck9 : checkChunk Wide16x1.dims Wide16x1.wires D1525x9 3 D1525x6 = true := by decide +kernel
theorem D1525v9 : Verified Wide16x1.dims Wide16x1.wires D1525seed1_0 9 D1525x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1525v6 D1525ck9
def D1525x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1525x9)))))
theorem D1525ck12 : checkChunk Wide16x1.dims Wide16x1.wires D1525x12 3 D1525x9 = true := by decide +kernel
theorem D1525v12 : Verified Wide16x1.dims Wide16x1.wires D1525seed1_0 12 D1525x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1525v9 D1525ck12
theorem D1525ck15 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 3 D1525x12 = true := by decide +kernel
theorem D1525v15 : Verified Wide16x1.dims Wide16x1.wires D1525seed1_0 15 (validMask Wide16x1.dims) := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1525v12 D1525ck15
theorem D1525split1_0 : Full gs net Bench.D1525.init 15 ∧ Full gs net Bench.D1528.init 15 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D1525v15
theorem Bench.D1525.result : Certified Bench.D1525.D1525.patch 15 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1525.program_ok routing D1525split1_0.1
#print axioms Bench.D1525.result
theorem Bench.D1528.result : Certified Bench.D1528.D1528.patch 15 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1528.program_ok routing D1525split1_0.2
#print axioms Bench.D1528.result
