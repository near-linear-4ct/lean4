import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D1355
namespace D1355
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 26), (1, 2), (1, 24), (1, 26), (2, 3), (2, 23), (2, 24), (3, 4), (3, 23), (4, 5), (4, 23), (4, 25), (5, 6), (5, 20), (5, 25), (6, 7), (6, 20), (7, 8), (7, 20), (7, 22), (8, 9), (8, 19), (8, 22), (9, 10), (9, 19), (10, 11), (10, 18), (10, 19), (11, 12), (11, 18), (12, 13), (12, 16), (12, 18), (13, 14), (13, 16), (14, 15), (14, 16), (14, 17), (14, 21), (15, 21), (15, 26), (16, 17), (16, 18), (17, 18), (17, 19), (17, 20), (17, 21), (17, 22), (18, 19), (19, 22), (20, 21), (20, 22), (20, 25), (21, 24), (21, 25), (21, 26), (23, 24), (23, 25), (24, 25), (24, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [12, 13, 59], [[12, 13, 59]]⟩,
  ⟨[], 1, [58, 60], [[58, 59, 60]]⟩,
  ⟨[(1, 3)], 1, [11, 16], [[11, 13, 16]]⟩,
  ⟨[(1, 4)], 1, [55, 56], [[55, 56, 60]]⟩,
  ⟨[(1, 4)], 2, [15, 52], [[15, 16, 54], [52, 54, 56]]⟩,
  ⟨[], 1, [47, 48], [[47, 48, 52]]⟩,
  ⟨[(5, 6)], 1, [49, 53], [[47, 49, 53]]⟩,
  ⟨[], 1, [20, 21], [[20, 21, 53]]⟩,
  ⟨[(4, 8)], 2, [14, 17], [[14, 15, 18], [17, 18, 20]]⟩,
  ⟨[(4, 8)], 1, [19, 24], [[19, 21, 24]]⟩,
  ⟨[(6, 8)], 2, [23, 46], [[23, 24, 51], [46, 49, 51]]⟩,
  ⟨[(5, 9)], 1, [39, 40], [[39, 40, 48]]⟩,
  ⟨[(9, 10)], 1, [38, 43], [[38, 39, 43]]⟩,
  ⟨[(5, 10)], 2, [44, 50], [[45, 46, 50], [43, 44, 45]]⟩,
  ⟨[(9, 11)], 1, [37, 41], [[37, 40, 41]]⟩,
  ⟨[(1, 11)], 2, [42, 61], [[55, 57, 61], [41, 42, 57]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 61]]⟩,
  ⟨[(2, 13)], 2, [3, 7], [[3, 4, 8], [7, 8, 58]]⟩,
  ⟨[(0, 12)], 2, [6, 9], [[6, 7, 10], [9, 10, 12]]⟩,
  ⟨[(11, 13)], 1, [2], [[1, 2, 42]]⟩,
  ⟨[(2, 12)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(10, 12)], 1, [33, 34], [[33, 34, 44]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 34]]⟩,
  ⟨[(9, 13)], 2, [27, 29], [[27, 28, 31], [28, 29, 50]]⟩,
  ⟨[(5, 13), (12, 14)], 2, [32, 35], [[32, 33, 36], [35, 36, 38]]⟩,
  ⟨[(8, 13), (12, 14)], 2, [22, 25], [[22, 23, 26], [25, 26, 29]]⟩,
  ⟨[(0, 10), (1, 10), (3, 11), (4, 11), (5, 7), (6, 11), (7, 11), (8, 13), (9, 14), (10, 11), (11, 14), (12, 13)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9836317257, 589656902217, 306858569, 9062985, 35401, 1139412716105, 2247241, 137, 17, 8777, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [8], [], [], [12], [], [10], [], [10, 11], [], [], [], [33], [], [25], [], [25, 26], [], [], [], [24], [], [0], [], [], [0, 1], [], [4], [], [], [4, 6], [], [2], [], [2, 3], [], [], [17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [2, 3, 20], [4, 6, 7], [2, 3, 4, 6, 7, 19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 18, 19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28], [21], [0, 1, 2, 3, 4, 5, 6, 7, 18, 19, 20, 22, 23, 24], [0, 1, 5], [22, 24], [0, 1, 2, 3, 4, 5, 6, 7, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [25, 26, 27], [30, 33], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [0, 1, 2, 3, 4, 5, 6, 7, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [12, 13], [10, 11, 35], [10, 11, 12, 13, 34, 35], [8, 14]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1355


open D1355
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1355
namespace Bench.D1356
namespace D1356
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 22), (1, 2), (1, 22), (1, 23), (1, 26), (2, 3), (2, 26), (3, 4), (3, 19), (3, 26), (4, 5), (4, 17), (4, 19), (5, 6), (5, 17), (6, 7), (6, 16), (6, 17), (6, 25), (7, 8), (7, 16), (8, 9), (8, 16), (8, 24), (9, 10), (9, 24), (10, 11), (10, 18), (10, 24), (11, 12), (11, 18), (11, 20), (12, 13), (12, 20), (13, 14), (13, 20), (13, 21), (14, 15), (14, 21), (15, 21), (15, 22), (16, 24), (16, 25), (17, 19), (17, 25), (18, 20), (18, 21), (18, 22), (18, 23), (18, 24), (19, 23), (19, 25), (19, 26), (20, 21), (21, 22), (22, 23), (23, 24), (23, 25), (23, 26), (24, 25)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [39, 40, 41], [[39, 40, 41]]⟩,
  ⟨[(1, 2)], 1, [36, 38], [[36, 38, 40]]⟩,
  ⟨[], 1, [37, 55], [[37, 38, 55]]⟩,
  ⟨[], 1, [47, 48], [[47, 48, 55]]⟩,
  ⟨[(1, 4)], 2, [42, 49], [[48, 49, 56], [41, 42, 56]]⟩,
  ⟨[(1, 5)], 1, [32, 33], [[32, 33, 47]]⟩,
  ⟨[(5, 6)], 1, [28, 29], [[28, 29, 32]]⟩,
  ⟨[], 1, [30, 51], [[29, 30, 51]]⟩,
  ⟨[(1, 7)], 2, [57, 58], [[50, 51, 58], [49, 50, 57]]⟩,
  ⟨[(4, 8)], 1, [2], [[1, 2, 42]]⟩,
  ⟨[], 2, [0, 5], [[0, 2, 4], [4, 5, 57]]⟩,
  ⟨[(4, 8)], 1, [59, 61], [[58, 59, 61]]⟩,
  ⟨[(8, 9)], 1, [52, 53], [[52, 53, 59]]⟩,
  ⟨[(4, 10)], 2, [6, 54], [[5, 6, 60], [52, 54, 60]]⟩,
  ⟨[], 1, [10, 11], [[10, 11, 54]]⟩,
  ⟨[(9, 10)], 2, [3, 7], [[3, 6, 8], [7, 8, 11]]⟩,
  ⟨[(3, 10), (5, 11)], 2, [31, 34], [[34, 35, 37], [31, 33, 35]]⟩,
  ⟨[(1, 11)], 1, [26, 27], [[26, 27, 30]]⟩,
  ⟨[], 1, [23, 25], [[23, 25, 27]]⟩,
  ⟨[(8, 12)], 2, [24, 44], [[24, 25, 43], [43, 44, 61]]⟩,
  ⟨[(4, 13)], 1, [45, 46], [[45, 46, 53]]⟩,
  ⟨[(4, 13)], 2, [18, 19], [[19, 20, 46], [18, 20, 44]]⟩,
  ⟨[(4, 13), (9, 14)], 2, [9, 13], [[13, 14, 45], [9, 10, 14]]⟩,
  ⟨[(4, 13), (12, 14)], 2, [17, 21], [[17, 18, 22], [21, 22, 24]]⟩,
  ⟨[(9, 13), (12, 14)], 2, [12, 15], [[15, 16, 19], [12, 13, 16]]⟩,
  ⟨[(0, 7), (1, 3), (2, 5), (3, 4), (4, 13), (5, 14), (6, 9), (7, 12), (9, 11), (10, 11), (12, 13), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[299657, 8841, 614634121, 1161, 8936133257, 294551458441, 4, 33, 35820169, 1086089, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [22], [], [], [], [15], [], [], [15, 16], [], [], [5], [], [1], [], [], [0, 1], [], [], [2], [], [2, 3], [], [], [11], [], [], [11, 12], [], [28], [], [], [14], [], [13, 14], [], [], [34], [34, 35], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [2, 3, 9], [7], [4, 5], [0, 1, 6], [28, 29], [13, 14, 28, 29, 32, 33], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 25, 27], [11, 12, 27], [15, 16, 17, 18, 19], [0, 1, 4, 5, 6, 8], [15, 16, 17], [13, 14, 33], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 32, 33], [22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17, 18, 19, 20, 21], [0, 1, 4, 5, 6, 8, 15, 16, 17, 18, 19, 20], [18], [2, 3, 7, 9, 10]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1356


open D1356
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1356
noncomputable def D1355seed1_0 := weave 24 Bench.D1355.init Bench.D1356.init
theorem D1355v0 : Verified Wide16x1.dims Wide16x1.wires D1355seed1_0 0 D1355seed1_0 := start _ _ _
def D1355x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [12, 13, 59], [[12, 13, 59]]⟩,
  ⟨[], 1, [58, 60], [[58, 59, 60]]⟩,
  ⟨[(1, 3)], 1, [11, 16], [[11, 13, 16]]⟩,
  ⟨[(1, 4)], 1, [55, 56], [[55, 56, 60]]⟩,
  ⟨[(1, 4)], 2, [15, 52], [[15, 16, 54], [52, 54, 56]]⟩,
  ⟨[], 1, [47, 48], [[47, 48, 52]]⟩,
  ⟨[(5, 6)], 1, [49, 53], [[47, 49, 53]]⟩,
  ⟨[], 1, [20, 21], [[20, 21, 53]]⟩,
  ⟨[(4, 8)], 2, [14, 17], [[14, 15, 18], [17, 18, 20]]⟩,
  ⟨[(4, 8)], 1, [19, 24], [[19, 21, 24]]⟩,
  ⟨[(6, 8)], 2, [23, 46], [[23, 24, 51], [46, 49, 51]]⟩,
  ⟨[(5, 9)], 1, [39, 40], [[39, 40, 48]]⟩,
  ⟨[(9, 10)], 1, [38, 43], [[38, 39, 43]]⟩,
  ⟨[(5, 10)], 2, [44, 50], [[45, 46, 50], [43, 44, 45]]⟩,
  ⟨[(9, 11)], 1, [37, 41], [[37, 40, 41]]⟩,
  ⟨[(1, 11)], 2, [42, 61], [[55, 57, 61], [41, 42, 57]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 61]]⟩,
  ⟨[(2, 13)], 2, [3, 7], [[3, 4, 8], [7, 8, 58]]⟩,
  ⟨[(0, 12)], 2, [6, 9], [[6, 7, 10], [9, 10, 12]]⟩,
  ⟨[(11, 13)], 1, [2], [[1, 2, 42]]⟩,
  ⟨[(2, 12)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(10, 12)], 1, [33, 34], [[33, 34, 44]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 34]]⟩,
  ⟨[(9, 13)], 2, [27, 29], [[27, 28, 31], [28, 29, 50]]⟩,
  ⟨[(5, 13), (12, 14)], 2, [32, 35], [[32, 33, 36], [35, 36, 38]]⟩,
  ⟨[(8, 13), (12, 14)], 2, [22, 25], [[22, 23, 26], [25, 26, 29]]⟩,
  ⟨[(0, 10), (1, 10), (3, 11), (4, 11), (5, 7), (6, 11), (7, 11), (8, 13), (9, 14), (10, 11), (11, 14), (12, 13)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [39, 40, 41], [[39, 40, 41]]⟩,
  ⟨[(1, 2)], 1, [36, 38], [[36, 38, 40]]⟩,
  ⟨[], 1, [37, 55], [[37, 38, 55]]⟩,
  ⟨[], 1, [47, 48], [[47, 48, 55]]⟩,
  ⟨[(1, 4)], 2, [42, 49], [[48, 49, 56], [41, 42, 56]]⟩,
  ⟨[(1, 5)], 1, [32, 33], [[32, 33, 47]]⟩,
  ⟨[(5, 6)], 1, [28, 29], [[28, 29, 32]]⟩,
  ⟨[], 1, [30, 51], [[29, 30, 51]]⟩,
  ⟨[(1, 7)], 2, [57, 58], [[50, 51, 58], [49, 50, 57]]⟩,
  ⟨[(4, 8)], 1, [2], [[1, 2, 42]]⟩,
  ⟨[], 2, [0, 5], [[0, 2, 4], [4, 5, 57]]⟩,
  ⟨[(4, 8)], 1, [59, 61], [[58, 59, 61]]⟩,
  ⟨[(8, 9)], 1, [52, 53], [[52, 53, 59]]⟩,
  ⟨[(4, 10)], 2, [6, 54], [[5, 6, 60], [52, 54, 60]]⟩,
  ⟨[], 1, [10, 11], [[10, 11, 54]]⟩,
  ⟨[(9, 10)], 2, [3, 7], [[3, 6, 8], [7, 8, 11]]⟩,
  ⟨[(3, 10), (5, 11)], 2, [31, 34], [[34, 35, 37], [31, 33, 35]]⟩,
  ⟨[(1, 11)], 1, [26, 27], [[26, 27, 30]]⟩,
  ⟨[], 1, [23, 25], [[23, 25, 27]]⟩,
  ⟨[(8, 12)], 2, [24, 44], [[24, 25, 43], [43, 44, 61]]⟩,
  ⟨[(4, 13)], 1, [45, 46], [[45, 46, 53]]⟩,
  ⟨[(4, 13)], 2, [18, 19], [[19, 20, 46], [18, 20, 44]]⟩,
  ⟨[(4, 13), (9, 14)], 2, [9, 13], [[13, 14, 45], [9, 10, 14]]⟩,
  ⟨[(4, 13), (12, 14)], 2, [17, 21], [[17, 18, 22], [21, 22, 24]]⟩,
  ⟨[(9, 13), (12, 14)], 2, [12, 15], [[15, 16, 19], [12, 13, 16]]⟩,
  ⟨[(0, 7), (1, 3), (2, 5), (3, 4), (4, 13), (5, 14), (6, 9), (7, 12), (9, 11), (10, 11), (12, 13), (13, 14)], 0, [], []⟩] cnv)))))))
theorem D1355ck3 : checkChunk Wide16x1.dims Wide16x1.wires D1355x3 3 D1355seed1_0 = true := by decide +kernel
theorem D1355v3 : Verified Wide16x1.dims Wide16x1.wires D1355seed1_0 3 D1355x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1355v0 D1355ck3
def D1355x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1355x3)))))
theorem D1355ck6 : checkChunk Wide16x1.dims Wide16x1.wires D1355x6 3 D1355x3 = true := by decide +kernel
theorem D1355v6 : Verified Wide16x1.dims Wide16x1.wires D1355seed1_0 6 D1355x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1355v3 D1355ck6
def D1355x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1355x6)))))
theorem D1355ck9 : checkChunk Wide16x1.dims Wide16x1.wires D1355x9 3 D1355x6 = true := by decide +kernel
theorem D1355v9 : Verified Wide16x1.dims Wide16x1.wires D1355seed1_0 9 D1355x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1355v6 D1355ck9
def D1355x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1355x9)))))
theorem D1355ck12 : checkChunk Wide16x1.dims Wide16x1.wires D1355x12 3 D1355x9 = true := by decide +kernel
theorem D1355v12 : Verified Wide16x1.dims Wide16x1.wires D1355seed1_0 12 D1355x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1355v9 D1355ck12
theorem D1355ck15 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 3 D1355x12 = true := by decide +kernel
theorem D1355v15 : Verified Wide16x1.dims Wide16x1.wires D1355seed1_0 15 (validMask Wide16x1.dims) := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1355v12 D1355ck15
theorem D1355split1_0 : Full gs net Bench.D1355.init 15 ∧ Full gs net Bench.D1356.init 15 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D1355v15
theorem Bench.D1355.result : Certified Bench.D1355.D1355.patch 15 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1355.program_ok routing D1355split1_0.1
#print axioms Bench.D1355.result
theorem Bench.D1356.result : Certified Bench.D1356.D1356.patch 15 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1356.program_ok routing D1355split1_0.2
#print axioms Bench.D1356.result
