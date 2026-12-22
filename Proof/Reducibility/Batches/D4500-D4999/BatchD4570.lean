import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D4570
namespace D4570
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 16), (0, 19), (0, 26), (1, 2), (1, 19), (1, 20), (2, 3), (2, 20), (3, 4), (3, 18), (3, 20), (4, 5), (4, 18), (4, 22), (5, 6), (5, 22), (6, 7), (6, 21), (6, 22), (7, 8), (7, 17), (7, 21), (8, 9), (8, 17), (8, 23), (9, 10), (9, 23), (10, 11), (10, 23), (10, 24), (11, 12), (11, 24), (12, 13), (12, 24), (12, 25), (13, 14), (13, 25), (14, 15), (14, 25), (14, 26), (15, 26), (16, 17), (16, 19), (16, 23), (16, 24), (16, 25), (16, 26), (17, 18), (17, 19), (17, 21), (17, 23), (18, 19), (18, 20), (18, 21), (18, 22), (19, 20), (21, 22), (23, 24), (24, 25), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [46, 47, 60], [[46, 47, 60]]⟩,
  ⟨[(1, 2)], 1, [48, 61], [[47, 48, 61]]⟩,
  ⟨[(2, 3)], 1, [2, 4], [[2, 4, 48]]⟩,
  ⟨[(0, 4)], 1, [45, 59], [[45, 46, 59]]⟩,
  ⟨[(4, 5)], 1, [43, 52], [[43, 45, 52]]⟩,
  ⟨[(3, 6)], 2, [3, 50], [[43, 44, 50], [2, 3, 44]]⟩,
  ⟨[(0, 6)], 1, [42], [[1, 4, 42]]⟩,
  ⟨[(2, 5)], 2, [39, 40], [[39, 41, 42], [40, 41, 61]]⟩,
  ⟨[(2, 6)], 1, [0, 6], [[0, 3, 6]]⟩,
  ⟨[], 1, [7, 57], [[6, 7, 57]]⟩,
  ⟨[(0, 7)], 2, [49, 54], [[53, 54, 57], [49, 50, 53]]⟩,
  ⟨[], 1, [11, 12], [[11, 12, 54]]⟩,
  ⟨[(0, 8)], 2, [5, 8], [[5, 7, 9], [8, 9, 12]]⟩,
  ⟨[(1, 9)], 1, [35, 36], [[35, 36, 60]]⟩,
  ⟨[(2, 9)], 2, [34, 37], [[34, 36, 38], [37, 38, 40]]⟩,
  ⟨[(7, 10)], 1, [51, 55], [[49, 51, 55]]⟩,
  ⟨[], 1, [56, 58], [[55, 56, 58]]⟩,
  ⟨[(0, 12)], 2, [10, 15], [[14, 15, 56], [10, 11, 14]]⟩,
  ⟨[(0, 12)], 1, [19, 20], [[19, 20, 58]]⟩,
  ⟨[(10, 13)], 2, [18, 22], [[22, 23, 51], [18, 19, 23]]⟩,
  ⟨[(0, 12), (10, 13)], 2, [13, 16], [[16, 17, 20], [13, 15, 17]]⟩,
  ⟨[(3, 12), (10, 13)], 2, [21, 26], [[25, 26, 52], [21, 22, 25]]⟩,
  ⟨[], 1, [24, 28], [[24, 26, 28]]⟩,
  ⟨[(4, 13)], 2, [27, 31], [[27, 28, 30], [30, 31, 59]]⟩,
  ⟨[(2, 13)], 2, [29, 32], [[29, 31, 33], [32, 33, 35]]⟩,
  ⟨[(0, 6), (1, 8), (2, 8), (3, 11), (4, 11), (5, 10), (7, 12), (8, 11), (9, 11), (10, 13), (11, 14), (12, 14), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 4531489, 2337, 8, 129, 599329, 34081, 69543201, 2300912929, 73704744225, 16],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [], [25], [], [], [19], [], [], [19, 20], [], [13], [], [], [8], [], [], [7, 8], [], [], [10], [], [6], [], [], [4], [], [2, 4], [], [], [0], [], [0, 1], [], [], [16], [], [16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 30, 31, 32, 33, 34, 35], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35], [7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24, 25, 29, 30], [30], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24, 25, 29, 30, 31], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24, 25, 29, 30, 31, 32], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 29, 30, 31, 32, 35], [33], [7, 8, 9, 10, 11, 12, 13, 14, 15], [7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24, 25], [9, 10], [5, 6], [19, 20, 21, 22, 24, 25], [19, 20, 21], [7, 8, 11, 12, 13, 14], [12, 13], [24, 25], [7, 8, 11], [2, 3, 4], [0, 1, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 29, 30, 31, 32, 33, 34, 35]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4570


open D4570
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D4570
namespace Bench.D4573
namespace D4573
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 25), (1, 2), (1, 18), (1, 19), (1, 24), (1, 25), (2, 3), (2, 24), (3, 4), (3, 23), (3, 24), (4, 5), (4, 23), (5, 6), (5, 21), (5, 23), (6, 7), (6, 21), (7, 8), (7, 17), (7, 21), (8, 9), (8, 16), (8, 17), (9, 10), (9, 16), (10, 11), (10, 16), (10, 20), (11, 12), (11, 20), (11, 22), (12, 13), (12, 22), (13, 14), (13, 22), (13, 26), (14, 15), (14, 26), (15, 25), (15, 26), (16, 17), (16, 18), (16, 19), (16, 20), (17, 18), (17, 21), (18, 19), (18, 21), (18, 23), (18, 24), (19, 20), (19, 22), (19, 25), (19, 26), (20, 22), (21, 23), (22, 26), (23, 24), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [31, 33, 35], [[31, 33, 35]]⟩,
  ⟨[], 1, [34, 37], [[34, 35, 37]]⟩,
  ⟨[], 1, [38, 59], [[37, 38, 59]]⟩,
  ⟨[(1, 4)], 1, [32, 57], [[32, 33, 57]]⟩,
  ⟨[(1, 4)], 2, [53, 56], [[54, 56, 59], [53, 54, 57]]⟩,
  ⟨[], 1, [55, 61], [[55, 56, 61]]⟩,
  ⟨[], 1, [41, 42], [[41, 42, 61]]⟩,
  ⟨[(6, 7)], 1, [2], [[1, 2, 41]]⟩,
  ⟨[(5, 6)], 2, [0, 5], [[5, 7, 55], [0, 2, 7]]⟩,
  ⟨[], 1, [4, 49], [[4, 5, 49]]⟩,
  ⟨[(4, 7)], 2, [44, 46], [[45, 46, 53], [44, 45, 49]]⟩,
  ⟨[(3, 7), (5, 8)], 2, [36, 39], [[39, 40, 42], [36, 38, 40]]⟩,
  ⟨[(1, 7), (5, 8)], 2, [28, 29], [[29, 30, 46], [28, 30, 32]]⟩,
  ⟨[(3, 8)], 1, [43, 47], [[43, 44, 47]]⟩,
  ⟨[(4, 9)], 1, [6, 52], [[4, 6, 52]]⟩,
  ⟨[], 1, [51, 60], [[51, 52, 60]]⟩,
  ⟨[(4, 11)], 2, [48, 58], [[47, 48, 50], [50, 51, 58]]⟩,
  ⟨[(9, 11)], 1, [3, 9], [[3, 6, 9]]⟩,
  ⟨[(4, 11)], 2, [8, 11], [[8, 9, 12], [11, 12, 60]]⟩,
  ⟨[(3, 12)], 1, [26, 27], [[26, 27, 29]]⟩,
  ⟨[(8, 12)], 2, [23, 25], [[23, 24, 27], [24, 25, 43]]⟩,
  ⟨[(10, 12)], 2, [20, 22], [[20, 21, 25], [21, 22, 48]]⟩,
  ⟨[(3, 13)], 1, [10, 14], [[10, 11, 14]]⟩,
  ⟨[(9, 13)], 2, [13, 16], [[13, 14, 17], [16, 17, 58]]⟩,
  ⟨[(3, 13)], 2, [15, 18], [[15, 16, 19], [18, 19, 22]]⟩,
  ⟨[(0, 6), (1, 4), (2, 11), (3, 9), (4, 9), (5, 13), (6, 14), (7, 12), (8, 10), (9, 10), (10, 12), (11, 14), (12, 14), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18130185, 2401545, 17, 33, 1150592265, 75017, 8935220489, 2313, 65, 4, 294550545673],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [], [], [26], [], [12], [], [], [10, 12], [], [4], [], [], [2, 4], [], [0], [], [], [0, 1], [], [], [5], [], [7], [], [7, 9], [], [], [19], [], [], [35], [], [34, 35], [], [], [21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35], [20, 21], [5, 8], [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17], [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 23, 24], [7, 9, 18], [0, 1, 2, 3, 4, 6, 10, 11, 12, 13, 14, 15, 16], [0, 1, 6], [24], [2, 3, 4, 10, 11, 12, 14, 15, 16], [10, 11, 12, 15, 16], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 31, 32], [25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 30, 31, 32, 33, 34, 35], [19, 32], [2, 3, 4], [33, 34, 35], [10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 29, 30, 31, 32, 33, 34, 35]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4573


open D4573
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D4573
noncomputable def D4570seed1_0 := weave 24 Bench.D4570.init Bench.D4573.init
theorem D4570v0 : Verified Wide16x1.dims Wide16x1.wires D4570seed1_0 0 D4570seed1_0 := start _ _ _
def D4570x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [46, 47, 60], [[46, 47, 60]]⟩,
  ⟨[(1, 2)], 1, [48, 61], [[47, 48, 61]]⟩,
  ⟨[(2, 3)], 1, [2, 4], [[2, 4, 48]]⟩,
  ⟨[(0, 4)], 1, [45, 59], [[45, 46, 59]]⟩,
  ⟨[(4, 5)], 1, [43, 52], [[43, 45, 52]]⟩,
  ⟨[(3, 6)], 2, [3, 50], [[43, 44, 50], [2, 3, 44]]⟩,
  ⟨[(0, 6)], 1, [42], [[1, 4, 42]]⟩,
  ⟨[(2, 5)], 2, [39, 40], [[39, 41, 42], [40, 41, 61]]⟩,
  ⟨[(2, 6)], 1, [0, 6], [[0, 3, 6]]⟩,
  ⟨[], 1, [7, 57], [[6, 7, 57]]⟩,
  ⟨[(0, 7)], 2, [49, 54], [[53, 54, 57], [49, 50, 53]]⟩,
  ⟨[], 1, [11, 12], [[11, 12, 54]]⟩,
  ⟨[(0, 8)], 2, [5, 8], [[5, 7, 9], [8, 9, 12]]⟩,
  ⟨[(1, 9)], 1, [35, 36], [[35, 36, 60]]⟩,
  ⟨[(2, 9)], 2, [34, 37], [[34, 36, 38], [37, 38, 40]]⟩,
  ⟨[(7, 10)], 1, [51, 55], [[49, 51, 55]]⟩,
  ⟨[], 1, [56, 58], [[55, 56, 58]]⟩,
  ⟨[(0, 12)], 2, [10, 15], [[14, 15, 56], [10, 11, 14]]⟩,
  ⟨[(0, 12)], 1, [19, 20], [[19, 20, 58]]⟩,
  ⟨[(10, 13)], 2, [18, 22], [[22, 23, 51], [18, 19, 23]]⟩,
  ⟨[(0, 12), (10, 13)], 2, [13, 16], [[16, 17, 20], [13, 15, 17]]⟩,
  ⟨[(3, 12), (10, 13)], 2, [21, 26], [[25, 26, 52], [21, 22, 25]]⟩,
  ⟨[], 1, [24, 28], [[24, 26, 28]]⟩,
  ⟨[(4, 13)], 2, [27, 31], [[27, 28, 30], [30, 31, 59]]⟩,
  ⟨[(2, 13)], 2, [29, 32], [[29, 31, 33], [32, 33, 35]]⟩,
  ⟨[(0, 6), (1, 8), (2, 8), (3, 11), (4, 11), (5, 10), (7, 12), (8, 11), (9, 11), (10, 13), (11, 14), (12, 14), (13, 14)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [31, 33, 35], [[31, 33, 35]]⟩,
  ⟨[], 1, [34, 37], [[34, 35, 37]]⟩,
  ⟨[], 1, [38, 59], [[37, 38, 59]]⟩,
  ⟨[(1, 4)], 1, [32, 57], [[32, 33, 57]]⟩,
  ⟨[(1, 4)], 2, [53, 56], [[54, 56, 59], [53, 54, 57]]⟩,
  ⟨[], 1, [55, 61], [[55, 56, 61]]⟩,
  ⟨[], 1, [41, 42], [[41, 42, 61]]⟩,
  ⟨[(6, 7)], 1, [2], [[1, 2, 41]]⟩,
  ⟨[(5, 6)], 2, [0, 5], [[5, 7, 55], [0, 2, 7]]⟩,
  ⟨[], 1, [4, 49], [[4, 5, 49]]⟩,
  ⟨[(4, 7)], 2, [44, 46], [[45, 46, 53], [44, 45, 49]]⟩,
  ⟨[(3, 7), (5, 8)], 2, [36, 39], [[39, 40, 42], [36, 38, 40]]⟩,
  ⟨[(1, 7), (5, 8)], 2, [28, 29], [[29, 30, 46], [28, 30, 32]]⟩,
  ⟨[(3, 8)], 1, [43, 47], [[43, 44, 47]]⟩,
  ⟨[(4, 9)], 1, [6, 52], [[4, 6, 52]]⟩,
  ⟨[], 1, [51, 60], [[51, 52, 60]]⟩,
  ⟨[(4, 11)], 2, [48, 58], [[47, 48, 50], [50, 51, 58]]⟩,
  ⟨[(9, 11)], 1, [3, 9], [[3, 6, 9]]⟩,
  ⟨[(4, 11)], 2, [8, 11], [[8, 9, 12], [11, 12, 60]]⟩,
  ⟨[(3, 12)], 1, [26, 27], [[26, 27, 29]]⟩,
  ⟨[(8, 12)], 2, [23, 25], [[23, 24, 27], [24, 25, 43]]⟩,
  ⟨[(10, 12)], 2, [20, 22], [[20, 21, 25], [21, 22, 48]]⟩,
  ⟨[(3, 13)], 1, [10, 14], [[10, 11, 14]]⟩,
  ⟨[(9, 13)], 2, [13, 16], [[13, 14, 17], [16, 17, 58]]⟩,
  ⟨[(3, 13)], 2, [15, 18], [[15, 16, 19], [18, 19, 22]]⟩,
  ⟨[(0, 6), (1, 4), (2, 11), (3, 9), (4, 9), (5, 13), (6, 14), (7, 12), (8, 10), (9, 10), (10, 12), (11, 14), (12, 14), (13, 14)], 0, [], []⟩] cnv)))))))
theorem D4570ck3 : checkChunk Wide16x1.dims Wide16x1.wires D4570x3 3 D4570seed1_0 = true := by decide +kernel
theorem D4570v3 : Verified Wide16x1.dims Wide16x1.wires D4570seed1_0 3 D4570x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4570v0 D4570ck3
def D4570x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D4570x3)))))
theorem D4570ck6 : checkChunk Wide16x1.dims Wide16x1.wires D4570x6 3 D4570x3 = true := by decide +kernel
theorem D4570v6 : Verified Wide16x1.dims Wide16x1.wires D4570seed1_0 6 D4570x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4570v3 D4570ck6
def D4570x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D4570x6)))))
theorem D4570ck9 : checkChunk Wide16x1.dims Wide16x1.wires D4570x9 3 D4570x6 = true := by decide +kernel
theorem D4570v9 : Verified Wide16x1.dims Wide16x1.wires D4570seed1_0 9 D4570x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4570v6 D4570ck9
def D4570x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D4570x9)))))
theorem D4570ck12 : checkChunk Wide16x1.dims Wide16x1.wires D4570x12 3 D4570x9 = true := by decide +kernel
theorem D4570v12 : Verified Wide16x1.dims Wide16x1.wires D4570seed1_0 12 D4570x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4570v9 D4570ck12
def D4570x15 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D4570x12)))))
theorem D4570ck15 : checkChunk Wide16x1.dims Wide16x1.wires D4570x15 3 D4570x12 = true := by decide +kernel
theorem D4570v15 : Verified Wide16x1.dims Wide16x1.wires D4570seed1_0 15 D4570x15 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4570v12 D4570ck15
theorem D4570ck17 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 2 D4570x15 = true := by decide +kernel
theorem D4570v17 : Verified Wide16x1.dims Wide16x1.wires D4570seed1_0 17 (validMask Wide16x1.dims) := chunk_verified (n:=2) Wide16x1.good Wide16x1.perm D4570v15 D4570ck17
theorem D4570split1_0 : Full gs net Bench.D4570.init 17 ∧ Full gs net Bench.D4573.init 17 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D4570v17
theorem Bench.D4570.result : Certified Bench.D4570.D4570.patch 17 :=
  DFlat.Cache.certify LocalDB.valid Bench.D4570.program_ok routing D4570split1_0.1
#print axioms Bench.D4570.result
theorem Bench.D4573.result : Certified Bench.D4573.D4573.patch 17 :=
  DFlat.Cache.certify LocalDB.valid Bench.D4573.program_ok routing D4570split1_0.2
#print axioms Bench.D4573.result
