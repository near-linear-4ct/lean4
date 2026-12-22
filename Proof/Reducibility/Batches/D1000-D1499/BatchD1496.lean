import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D1496
namespace D1496
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 26), (1, 2), (1, 24), (1, 26), (2, 3), (2, 24), (3, 4), (3, 23), (3, 24), (4, 5), (4, 23), (5, 6), (5, 21), (5, 23), (6, 7), (6, 21), (7, 8), (7, 21), (7, 22), (8, 9), (8, 22), (9, 10), (9, 16), (9, 18), (9, 22), (10, 11), (10, 18), (11, 12), (11, 18), (11, 20), (12, 13), (12, 17), (12, 19), (12, 20), (13, 14), (13, 19), (14, 15), (14, 19), (14, 25), (15, 25), (15, 26), (16, 17), (16, 18), (16, 20), (16, 21), (16, 22), (16, 23), (17, 19), (17, 20), (17, 23), (17, 24), (17, 25), (18, 20), (19, 25), (21, 22), (21, 23), (23, 24), (24, 25), (24, 26), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [51, 52, 58], [[51, 52, 58]]⟩,
  ⟨[(1, 2)], 1, [53, 59], [[52, 53, 59]]⟩,
  ⟨[(2, 3)], 1, [49, 55], [[49, 53, 55]]⟩,
  ⟨[(3, 4)], 1, [33, 34], [[33, 34, 49]]⟩,
  ⟨[(4, 5)], 1, [35, 50], [[33, 35, 50]]⟩,
  ⟨[(0, 5)], 2, [45, 48], [[43, 45, 50], [43, 48, 51]]⟩,
  ⟨[(3, 6)], 1, [39, 40], [[39, 40, 55]]⟩,
  ⟨[(2, 7)], 1, [60, 61], [[59, 60, 61]]⟩,
  ⟨[(2, 7)], 2, [38, 42], [[41, 42, 61], [38, 40, 41]]⟩,
  ⟨[(4, 7), (6, 8)], 2, [32, 36], [[32, 34, 37], [36, 37, 39]]⟩,
  ⟨[(3, 8)], 1, [46, 57], [[46, 48, 57]]⟩,
  ⟨[(8, 9)], 1, [47, 56], [[46, 47, 56]]⟩,
  ⟨[(9, 10)], 1, [24, 26], [[24, 26, 47]]⟩,
  ⟨[(5, 11)], 2, [25, 54], [[24, 25, 44], [44, 45, 54]]⟩,
  ⟨[(6, 11)], 1, [2], [[1, 2, 42]]⟩,
  ⟨[(2, 10)], 2, [0, 4], [[0, 2, 5], [4, 5, 60]]⟩,
  ⟨[(0, 10), (6, 11)], 2, [29, 30], [[29, 31, 35], [30, 31, 54]]⟩,
  ⟨[(2, 10)], 2, [23, 27], [[27, 28, 30], [23, 25, 28]]⟩,
  ⟨[(9, 11)], 1, [19, 20], [[19, 20, 56]]⟩,
  ⟨[(5, 11)], 2, [18, 21], [[18, 20, 22], [21, 22, 26]]⟩,
  ⟨[(6, 12)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(1, 12)], 2, [6, 9], [[6, 7, 10], [9, 10, 58]]⟩,
  ⟨[(8, 13)], 1, [14, 15], [[14, 15, 57]]⟩,
  ⟨[(8, 13)], 2, [8, 11], [[11, 12, 15], [8, 9, 12]]⟩,
  ⟨[(5, 13), (8, 14)], 2, [13, 16], [[13, 14, 17], [16, 17, 19]]⟩,
  ⟨[(2, 12), (3, 5), (4, 8), (5, 13), (6, 14), (7, 11), (8, 14), (9, 10), (11, 12)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[19212617, 9271847241, 35989833, 17861781833, 2292525385, 18761, 1124681, 585, 17, 1173207984457, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [15], [], [7], [], [], [5, 7], [], [3], [], [], [2, 3], [], [0], [], [0, 1], [], [], [8], [], [], [], [8, 9], [], [12], [], [11, 12], [], [], [], [], [13], [], [23], [], [23, 24], [], [26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [11, 12, 13, 14, 18, 19, 29, 31], [18], [11, 12, 14, 18, 19], [0, 1, 8, 9, 10, 20, 21], [8, 9, 20], [0, 1, 2, 3, 4, 8, 9, 10, 20, 21, 22], [32], [13, 31], [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20, 21, 22, 29, 30, 31], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20, 21, 22, 29, 30, 31, 35], [23, 24, 28, 32, 33], [11, 12, 14], [23, 24, 28], [0, 1, 10], [2, 3, 4], [5, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20, 21, 22, 23, 24, 28, 29, 30, 31, 32, 33, 34, 35], [15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 30, 31, 32, 33, 34, 35]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1496


open D1496
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1496
namespace Bench.D1497
namespace D1497
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 22), (1, 2), (1, 17), (1, 22), (1, 26), (2, 3), (2, 26), (3, 4), (3, 25), (3, 26), (4, 5), (4, 25), (5, 6), (5, 23), (5, 25), (6, 7), (6, 23), (7, 8), (7, 23), (7, 24), (8, 9), (8, 24), (9, 10), (9, 16), (9, 18), (9, 24), (10, 11), (10, 18), (11, 12), (11, 18), (11, 19), (11, 20), (12, 13), (12, 19), (13, 14), (13, 19), (13, 21), (14, 15), (14, 21), (15, 21), (15, 22), (16, 17), (16, 18), (16, 20), (16, 23), (16, 24), (16, 25), (17, 20), (17, 21), (17, 22), (17, 25), (17, 26), (18, 20), (19, 20), (19, 21), (20, 21), (21, 22), (23, 24), (23, 25), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [49, 50, 57], [[49, 50, 57]]⟩,
  ⟨[], 1, [55, 56], [[55, 56, 57]]⟩,
  ⟨[(2, 3)], 1, [32, 33], [[32, 33, 55]]⟩,
  ⟨[(0, 4)], 1, [43, 45], [[43, 45, 49]]⟩,
  ⟨[(0, 4)], 2, [31, 44], [[44, 45, 54], [31, 33, 54]]⟩,
  ⟨[(0, 5)], 1, [48, 52], [[43, 48, 52]]⟩,
  ⟨[(5, 6)], 1, [46, 60], [[46, 48, 60]]⟩,
  ⟨[(6, 7)], 1, [47, 59], [[46, 47, 59]]⟩,
  ⟨[(0, 8)], 2, [26, 27], [[25, 27, 47], [25, 26, 44]]⟩,
  ⟨[(4, 8)], 2, [24, 28], [[28, 29, 31], [24, 26, 29]]⟩,
  ⟨[(0, 8)], 1, [20, 21], [[20, 21, 59]]⟩,
  ⟨[(4, 8)], 2, [19, 22], [[22, 23, 27], [19, 21, 23]]⟩,
  ⟨[(1, 9)], 1, [51, 58], [[50, 51, 58]]⟩,
  ⟨[(9, 10)], 1, [4, 5], [[4, 5, 51]]⟩,
  ⟨[(5, 11)], 2, [6, 61], [[52, 53, 61], [4, 6, 53]]⟩,
  ⟨[(10, 11)], 1, [3, 8], [[3, 6, 8]]⟩,
  ⟨[(10, 11)], 2, [7, 10], [[7, 8, 11], [10, 11, 61]]⟩,
  ⟨[(5, 12)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [42], [[1, 2, 42]]⟩,
  ⟨[(9, 12)], 2, [41], [[41, 42, 58]]⟩,
  ⟨[(2, 12)], 1, [37, 38], [[37, 38, 56]]⟩,
  ⟨[(2, 12)], 2, [36, 39], [[36, 38, 40], [39, 40, 41]]⟩,
  ⟨[(2, 12), (3, 13)], 2, [30, 34], [[30, 32, 35], [34, 35, 37]]⟩,
  ⟨[(4, 13)], 1, [17, 18], [[17, 18, 20]]⟩,
  ⟨[(6, 13)], 2, [14, 16], [[14, 15, 18], [15, 16, 60]]⟩,
  ⟨[(5, 13)], 2, [9, 12], [[9, 10, 13], [12, 13, 16]]⟩,
  ⟨[(0, 9), (1, 10), (2, 11), (3, 13), (4, 14), (7, 8), (8, 10), (9, 10), (11, 12), (12, 14), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[38425225, 17, 71979657, 4585050761, 8880018057, 293421601417, 4, 37513, 2249353, 1161, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [12], [], [], [15], [], [], [13, 15], [], [0], [], [], [0, 1], [], [2], [], [2, 4], [], [], [21], [], [], [], [20, 21], [], [24], [], [23, 24], [], [], [], [5], [], [5, 6], [], [], [7], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [0, 1, 2, 3, 4, 13, 14, 15, 16, 17, 20, 21, 22, 25, 27, 28, 29], [26], [23, 24, 26, 30, 31], [2, 4, 20, 21, 22, 25, 27], [20, 21, 25], [0, 1, 2, 3, 4, 20, 21, 22, 25, 27, 28], [0, 1, 2, 3, 4, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32], [0, 1, 2, 3, 4, 5, 6, 9, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [12, 18], [13, 14, 15, 16, 17], [17], [23, 24, 31], [33], [5, 6, 9], [5, 6, 9, 33, 34], [0, 1, 2, 3, 4, 5, 6, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [2, 4, 22], [0, 1, 3], [13, 14, 15]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1497


open D1497
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1497
noncomputable def D1496seed1_0 := weave 24 Bench.D1496.init Bench.D1497.init
theorem D1496v0 : Verified Wide16x1.dims Wide16x1.wires D1496seed1_0 0 D1496seed1_0 := start _ _ _
def D1496x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [51, 52, 58], [[51, 52, 58]]⟩,
  ⟨[(1, 2)], 1, [53, 59], [[52, 53, 59]]⟩,
  ⟨[(2, 3)], 1, [49, 55], [[49, 53, 55]]⟩,
  ⟨[(3, 4)], 1, [33, 34], [[33, 34, 49]]⟩,
  ⟨[(4, 5)], 1, [35, 50], [[33, 35, 50]]⟩,
  ⟨[(0, 5)], 2, [45, 48], [[43, 45, 50], [43, 48, 51]]⟩,
  ⟨[(3, 6)], 1, [39, 40], [[39, 40, 55]]⟩,
  ⟨[(2, 7)], 1, [60, 61], [[59, 60, 61]]⟩,
  ⟨[(2, 7)], 2, [38, 42], [[41, 42, 61], [38, 40, 41]]⟩,
  ⟨[(4, 7), (6, 8)], 2, [32, 36], [[32, 34, 37], [36, 37, 39]]⟩,
  ⟨[(3, 8)], 1, [46, 57], [[46, 48, 57]]⟩,
  ⟨[(8, 9)], 1, [47, 56], [[46, 47, 56]]⟩,
  ⟨[(9, 10)], 1, [24, 26], [[24, 26, 47]]⟩,
  ⟨[(5, 11)], 2, [25, 54], [[24, 25, 44], [44, 45, 54]]⟩,
  ⟨[(6, 11)], 1, [2], [[1, 2, 42]]⟩,
  ⟨[(2, 10)], 2, [0, 4], [[0, 2, 5], [4, 5, 60]]⟩,
  ⟨[(0, 10), (6, 11)], 2, [29, 30], [[29, 31, 35], [30, 31, 54]]⟩,
  ⟨[(2, 10)], 2, [23, 27], [[27, 28, 30], [23, 25, 28]]⟩,
  ⟨[(9, 11)], 1, [19, 20], [[19, 20, 56]]⟩,
  ⟨[(5, 11)], 2, [18, 21], [[18, 20, 22], [21, 22, 26]]⟩,
  ⟨[(6, 12)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(1, 12)], 2, [6, 9], [[6, 7, 10], [9, 10, 58]]⟩,
  ⟨[(8, 13)], 1, [14, 15], [[14, 15, 57]]⟩,
  ⟨[(8, 13)], 2, [8, 11], [[11, 12, 15], [8, 9, 12]]⟩,
  ⟨[(5, 13), (8, 14)], 2, [13, 16], [[13, 14, 17], [16, 17, 19]]⟩,
  ⟨[(2, 12), (3, 5), (4, 8), (5, 13), (6, 14), (7, 11), (8, 14), (9, 10), (11, 12)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [49, 50, 57], [[49, 50, 57]]⟩,
  ⟨[], 1, [55, 56], [[55, 56, 57]]⟩,
  ⟨[(2, 3)], 1, [32, 33], [[32, 33, 55]]⟩,
  ⟨[(0, 4)], 1, [43, 45], [[43, 45, 49]]⟩,
  ⟨[(0, 4)], 2, [31, 44], [[44, 45, 54], [31, 33, 54]]⟩,
  ⟨[(0, 5)], 1, [48, 52], [[43, 48, 52]]⟩,
  ⟨[(5, 6)], 1, [46, 60], [[46, 48, 60]]⟩,
  ⟨[(6, 7)], 1, [47, 59], [[46, 47, 59]]⟩,
  ⟨[(0, 8)], 2, [26, 27], [[25, 27, 47], [25, 26, 44]]⟩,
  ⟨[(4, 8)], 2, [24, 28], [[28, 29, 31], [24, 26, 29]]⟩,
  ⟨[(0, 8)], 1, [20, 21], [[20, 21, 59]]⟩,
  ⟨[(4, 8)], 2, [19, 22], [[22, 23, 27], [19, 21, 23]]⟩,
  ⟨[(1, 9)], 1, [51, 58], [[50, 51, 58]]⟩,
  ⟨[(9, 10)], 1, [4, 5], [[4, 5, 51]]⟩,
  ⟨[(5, 11)], 2, [6, 61], [[52, 53, 61], [4, 6, 53]]⟩,
  ⟨[(10, 11)], 1, [3, 8], [[3, 6, 8]]⟩,
  ⟨[(10, 11)], 2, [7, 10], [[7, 8, 11], [10, 11, 61]]⟩,
  ⟨[(5, 12)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [42], [[1, 2, 42]]⟩,
  ⟨[(9, 12)], 2, [41], [[41, 42, 58]]⟩,
  ⟨[(2, 12)], 1, [37, 38], [[37, 38, 56]]⟩,
  ⟨[(2, 12)], 2, [36, 39], [[36, 38, 40], [39, 40, 41]]⟩,
  ⟨[(2, 12), (3, 13)], 2, [30, 34], [[30, 32, 35], [34, 35, 37]]⟩,
  ⟨[(4, 13)], 1, [17, 18], [[17, 18, 20]]⟩,
  ⟨[(6, 13)], 2, [14, 16], [[14, 15, 18], [15, 16, 60]]⟩,
  ⟨[(5, 13)], 2, [9, 12], [[9, 10, 13], [12, 13, 16]]⟩,
  ⟨[(0, 9), (1, 10), (2, 11), (3, 13), (4, 14), (7, 8), (8, 10), (9, 10), (11, 12), (12, 14), (13, 14)], 0, [], []⟩] cnv)))))))
theorem D1496ck3 : checkChunk Wide16x1.dims Wide16x1.wires D1496x3 3 D1496seed1_0 = true := by decide +kernel
theorem D1496v3 : Verified Wide16x1.dims Wide16x1.wires D1496seed1_0 3 D1496x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1496v0 D1496ck3
def D1496x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1496x3)))))
theorem D1496ck6 : checkChunk Wide16x1.dims Wide16x1.wires D1496x6 3 D1496x3 = true := by decide +kernel
theorem D1496v6 : Verified Wide16x1.dims Wide16x1.wires D1496seed1_0 6 D1496x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1496v3 D1496ck6
def D1496x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1496x6)))))
theorem D1496ck9 : checkChunk Wide16x1.dims Wide16x1.wires D1496x9 3 D1496x6 = true := by decide +kernel
theorem D1496v9 : Verified Wide16x1.dims Wide16x1.wires D1496seed1_0 9 D1496x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1496v6 D1496ck9
def D1496x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1496x9)))))
theorem D1496ck12 : checkChunk Wide16x1.dims Wide16x1.wires D1496x12 3 D1496x9 = true := by decide +kernel
theorem D1496v12 : Verified Wide16x1.dims Wide16x1.wires D1496seed1_0 12 D1496x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1496v9 D1496ck12
def D1496x15 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1496x12)))))
theorem D1496ck15 : checkChunk Wide16x1.dims Wide16x1.wires D1496x15 3 D1496x12 = true := by decide +kernel
theorem D1496v15 : Verified Wide16x1.dims Wide16x1.wires D1496seed1_0 15 D1496x15 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1496v12 D1496ck15
def D1496x18 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1496x15)))))
theorem D1496ck18 : checkChunk Wide16x1.dims Wide16x1.wires D1496x18 3 D1496x15 = true := by decide +kernel
theorem D1496v18 : Verified Wide16x1.dims Wide16x1.wires D1496seed1_0 18 D1496x18 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1496v15 D1496ck18
theorem D1496ck19 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 1 D1496x18 = true := by decide +kernel
theorem D1496v19 : Verified Wide16x1.dims Wide16x1.wires D1496seed1_0 19 (validMask Wide16x1.dims) := chunk_verified (n:=1) Wide16x1.good Wide16x1.perm D1496v18 D1496ck19
theorem D1496split1_0 : Full gs net Bench.D1496.init 19 ∧ Full gs net Bench.D1497.init 19 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D1496v19
theorem Bench.D1496.result : Certified Bench.D1496.D1496.patch 19 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1496.program_ok routing D1496split1_0.1
#print axioms Bench.D1496.result
theorem Bench.D1497.result : Certified Bench.D1497.D1497.patch 19 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1497.program_ok routing D1496split1_0.2
#print axioms Bench.D1497.result
