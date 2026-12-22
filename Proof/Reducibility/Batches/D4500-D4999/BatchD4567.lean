import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D4567
namespace D4567
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 23), (1, 2), (1, 19), (1, 23), (2, 3), (2, 18), (2, 19), (2, 25), (3, 4), (3, 25), (4, 5), (4, 24), (4, 25), (5, 6), (5, 24), (6, 7), (6, 22), (6, 24), (7, 8), (7, 22), (8, 9), (8, 17), (8, 22), (9, 10), (9, 16), (9, 17), (10, 11), (10, 16), (10, 21), (11, 12), (11, 21), (12, 13), (12, 20), (12, 21), (13, 14), (13, 20), (13, 26), (14, 15), (14, 26), (15, 23), (15, 26), (16, 17), (16, 18), (16, 19), (16, 20), (16, 21), (17, 18), (17, 22), (18, 19), (18, 22), (18, 24), (18, 25), (19, 20), (19, 23), (20, 21), (20, 23), (20, 26), (22, 24), (23, 26), (24, 25)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 41], [[1, 2, 41]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 55], [[4, 5, 55]]⟩,
  ⟨[(0, 3)], 1, [42, 60], [[41, 42, 60]]⟩,
  ⟨[(0, 3)], 2, [54, 58], [[57, 58, 60], [54, 55, 57]]⟩,
  ⟨[], 1, [37, 38], [[37, 38, 58]]⟩,
  ⟨[(4, 5)], 1, [33, 34], [[33, 34, 37]]⟩,
  ⟨[], 1, [35, 56], [[34, 35, 56]]⟩,
  ⟨[(3, 6)], 2, [45, 47], [[45, 46, 54], [46, 47, 56]]⟩,
  ⟨[(0, 6), (4, 7)], 2, [36, 39], [[39, 40, 42], [36, 38, 40]]⟩,
  ⟨[(0, 7)], 1, [44, 50], [[44, 45, 50]]⟩,
  ⟨[(2, 7)], 2, [3, 7], [[7, 8, 50], [3, 4, 8]]⟩,
  ⟨[(2, 8)], 1, [43, 48], [[43, 44, 48]]⟩,
  ⟨[(8, 9)], 1, [26, 27], [[26, 27, 43]]⟩,
  ⟨[], 1, [22, 23], [[22, 23, 27]]⟩,
  ⟨[(8, 10)], 2, [24, 51], [[23, 24, 49], [48, 49, 51]]⟩,
  ⟨[(10, 11)], 1, [20, 21], [[20, 21, 24]]⟩,
  ⟨[], 1, [17, 18], [[17, 18, 21]]⟩,
  ⟨[(10, 12)], 2, [19, 52], [[51, 52, 59], [18, 19, 59]]⟩,
  ⟨[(2, 12)], 2, [9, 61], [[52, 53, 61], [7, 9, 53]]⟩,
  ⟨[(4, 12), (9, 13)], 2, [25, 30], [[25, 26, 29], [29, 30, 47]]⟩,
  ⟨[(2, 13)], 1, [15, 16], [[15, 16, 19]]⟩,
  ⟨[(9, 13)], 2, [12, 14], [[12, 13, 16], [13, 14, 61]]⟩,
  ⟨[(2, 13), (3, 14)], 2, [28, 31], [[31, 32, 35], [28, 30, 32]]⟩,
  ⟨[(3, 13), (4, 14)], 2, [6, 10], [[10, 11, 14], [6, 9, 11]]⟩,
  ⟨[(0, 1), (1, 7), (2, 13), (3, 14), (4, 13), (5, 9), (6, 10), (7, 11), (9, 12), (10, 14), (11, 13), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[72520777, 9606217, 137, 17, 19634754633, 1112708169, 300105, 4, 9289, 521, 285922726985],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [34], [], [], [21], [], [], [1], [], [], [0, 1], [], [4], [], [], [4, 6], [], [13], [], [], [13, 14], [], [], [17], [], [7], [], [], [3], [], [], [2, 3], [], [28], [], [], [24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [23, 24], [17, 18], [0, 1, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [0, 1, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [2, 3, 7, 8, 26, 27], [7, 8], [0, 1, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16], [13, 14, 15], [20, 21], [0, 1, 4, 5, 6, 9, 10, 11, 12], [0, 1, 5, 9, 10], [10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27], [33, 34], [2, 3, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 31, 33, 34], [28, 29], [4, 6, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 28, 29, 30, 31, 33, 34], [0, 1, 5]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4567


open D4567
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D4567
namespace Bench.D4568
namespace D4568
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 25), (1, 2), (1, 19), (1, 20), (1, 25), (2, 3), (2, 19), (3, 4), (3, 18), (3, 19), (4, 5), (4, 18), (5, 6), (5, 18), (5, 22), (6, 7), (6, 22), (7, 8), (7, 22), (7, 24), (8, 9), (8, 24), (9, 10), (9, 16), (9, 17), (9, 24), (10, 11), (10, 16), (10, 21), (11, 12), (11, 21), (11, 23), (12, 13), (12, 23), (13, 14), (13, 23), (13, 26), (14, 15), (14, 26), (15, 25), (15, 26), (16, 17), (16, 18), (16, 19), (16, 20), (16, 21), (17, 18), (17, 22), (17, 24), (18, 19), (18, 22), (19, 20), (20, 21), (20, 23), (20, 25), (20, 26), (21, 23), (22, 24), (23, 26), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [36, 38, 40], [[36, 38, 40]]⟩,
  ⟨[], 1, [39, 42], [[39, 40, 42]]⟩,
  ⟨[(1, 3)], 1, [37, 60], [[37, 38, 60]]⟩,
  ⟨[(1, 4)], 1, [41, 61], [[41, 42, 61]]⟩,
  ⟨[(1, 4)], 2, [55, 56], [[56, 57, 61], [55, 57, 60]]⟩,
  ⟨[(1, 5)], 1, [2], [[1, 2, 41]]⟩,
  ⟨[(1, 4)], 2, [0, 5], [[5, 6, 56], [0, 2, 6]]⟩,
  ⟨[(1, 5)], 1, [54, 58], [[54, 55, 58]]⟩,
  ⟨[(3, 6)], 1, [34, 35], [[34, 35, 37]]⟩,
  ⟨[(3, 6)], 2, [31, 32], [[31, 33, 35], [32, 33, 58]]⟩,
  ⟨[(5, 7)], 1, [46, 47], [[46, 47, 54]]⟩,
  ⟨[(1, 8)], 2, [4, 45], [[45, 46, 53], [4, 5, 53]]⟩,
  ⟨[(1, 7), (5, 8)], 2, [28, 29], [[29, 30, 47], [28, 30, 32]]⟩,
  ⟨[], 1, [24, 25], [[24, 25, 29]]⟩,
  ⟨[], 1, [26, 43], [[25, 26, 43]]⟩,
  ⟨[(5, 9)], 2, [48, 51], [[43, 44, 48], [44, 45, 51]]⟩,
  ⟨[(9, 10)], 1, [49, 52], [[48, 49, 52]]⟩,
  ⟨[(5, 11)], 2, [27, 59], [[26, 27, 50], [49, 50, 59]]⟩,
  ⟨[(9, 11)], 1, [10, 11], [[10, 11, 51]]⟩,
  ⟨[(1, 11)], 2, [3, 7], [[7, 8, 11], [3, 4, 8]]⟩,
  ⟨[(1, 12)], 1, [9, 13], [[9, 10, 13]]⟩,
  ⟨[(5, 12)], 2, [12, 16], [[12, 13, 15], [15, 16, 52]]⟩,
  ⟨[], 1, [14, 18], [[14, 16, 18]]⟩,
  ⟨[(9, 13)], 2, [17, 21], [[17, 18, 20], [20, 21, 59]]⟩,
  ⟨[(10, 13)], 2, [19, 22], [[22, 23, 27], [19, 21, 23]]⟩,
  ⟨[(0, 4), (1, 11), (2, 11), (3, 5), (4, 12), (5, 9), (6, 10), (7, 13), (8, 14), (9, 14), (10, 13), (11, 13), (12, 14), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[38425225, 71979657, 1161, 17, 33, 1095389833, 70281, 8880018057, 2249353, 4, 294495343241],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [], [28], [], [9], [], [], [8, 9], [], [7], [], [5, 7], [], [], [4], [], [2, 4], [], [], [1], [], [], [], [0, 1], [], [17], [], [], [19], [], [], [23], [], [23, 25], [], [], [35], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35], [34, 35], [16], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21], [17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13], [0, 1, 2, 3, 4, 11, 12], [0, 1, 11], [8, 9, 10], [5, 6, 7], [21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26], [27, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 31, 33], [19, 24], [2, 3, 4], [23, 25, 33], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 33]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4568


open D4568
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D4568
noncomputable def D4567seed1_0 := weave 24 Bench.D4567.init Bench.D4568.init
theorem D4567v0 : Verified Wide16x1.dims Wide16x1.wires D4567seed1_0 0 D4567seed1_0 := start _ _ _
def D4567x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [2, 41], [[1, 2, 41]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 55], [[4, 5, 55]]⟩,
  ⟨[(0, 3)], 1, [42, 60], [[41, 42, 60]]⟩,
  ⟨[(0, 3)], 2, [54, 58], [[57, 58, 60], [54, 55, 57]]⟩,
  ⟨[], 1, [37, 38], [[37, 38, 58]]⟩,
  ⟨[(4, 5)], 1, [33, 34], [[33, 34, 37]]⟩,
  ⟨[], 1, [35, 56], [[34, 35, 56]]⟩,
  ⟨[(3, 6)], 2, [45, 47], [[45, 46, 54], [46, 47, 56]]⟩,
  ⟨[(0, 6), (4, 7)], 2, [36, 39], [[39, 40, 42], [36, 38, 40]]⟩,
  ⟨[(0, 7)], 1, [44, 50], [[44, 45, 50]]⟩,
  ⟨[(2, 7)], 2, [3, 7], [[7, 8, 50], [3, 4, 8]]⟩,
  ⟨[(2, 8)], 1, [43, 48], [[43, 44, 48]]⟩,
  ⟨[(8, 9)], 1, [26, 27], [[26, 27, 43]]⟩,
  ⟨[], 1, [22, 23], [[22, 23, 27]]⟩,
  ⟨[(8, 10)], 2, [24, 51], [[23, 24, 49], [48, 49, 51]]⟩,
  ⟨[(10, 11)], 1, [20, 21], [[20, 21, 24]]⟩,
  ⟨[], 1, [17, 18], [[17, 18, 21]]⟩,
  ⟨[(10, 12)], 2, [19, 52], [[51, 52, 59], [18, 19, 59]]⟩,
  ⟨[(2, 12)], 2, [9, 61], [[52, 53, 61], [7, 9, 53]]⟩,
  ⟨[(4, 12), (9, 13)], 2, [25, 30], [[25, 26, 29], [29, 30, 47]]⟩,
  ⟨[(2, 13)], 1, [15, 16], [[15, 16, 19]]⟩,
  ⟨[(9, 13)], 2, [12, 14], [[12, 13, 16], [13, 14, 61]]⟩,
  ⟨[(2, 13), (3, 14)], 2, [28, 31], [[31, 32, 35], [28, 30, 32]]⟩,
  ⟨[(3, 13), (4, 14)], 2, [6, 10], [[10, 11, 14], [6, 9, 11]]⟩,
  ⟨[(0, 1), (1, 7), (2, 13), (3, 14), (4, 13), (5, 9), (6, 10), (7, 11), (9, 12), (10, 14), (11, 13), (13, 14)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [36, 38, 40], [[36, 38, 40]]⟩,
  ⟨[], 1, [39, 42], [[39, 40, 42]]⟩,
  ⟨[(1, 3)], 1, [37, 60], [[37, 38, 60]]⟩,
  ⟨[(1, 4)], 1, [41, 61], [[41, 42, 61]]⟩,
  ⟨[(1, 4)], 2, [55, 56], [[56, 57, 61], [55, 57, 60]]⟩,
  ⟨[(1, 5)], 1, [2], [[1, 2, 41]]⟩,
  ⟨[(1, 4)], 2, [0, 5], [[5, 6, 56], [0, 2, 6]]⟩,
  ⟨[(1, 5)], 1, [54, 58], [[54, 55, 58]]⟩,
  ⟨[(3, 6)], 1, [34, 35], [[34, 35, 37]]⟩,
  ⟨[(3, 6)], 2, [31, 32], [[31, 33, 35], [32, 33, 58]]⟩,
  ⟨[(5, 7)], 1, [46, 47], [[46, 47, 54]]⟩,
  ⟨[(1, 8)], 2, [4, 45], [[45, 46, 53], [4, 5, 53]]⟩,
  ⟨[(1, 7), (5, 8)], 2, [28, 29], [[29, 30, 47], [28, 30, 32]]⟩,
  ⟨[], 1, [24, 25], [[24, 25, 29]]⟩,
  ⟨[], 1, [26, 43], [[25, 26, 43]]⟩,
  ⟨[(5, 9)], 2, [48, 51], [[43, 44, 48], [44, 45, 51]]⟩,
  ⟨[(9, 10)], 1, [49, 52], [[48, 49, 52]]⟩,
  ⟨[(5, 11)], 2, [27, 59], [[26, 27, 50], [49, 50, 59]]⟩,
  ⟨[(9, 11)], 1, [10, 11], [[10, 11, 51]]⟩,
  ⟨[(1, 11)], 2, [3, 7], [[7, 8, 11], [3, 4, 8]]⟩,
  ⟨[(1, 12)], 1, [9, 13], [[9, 10, 13]]⟩,
  ⟨[(5, 12)], 2, [12, 16], [[12, 13, 15], [15, 16, 52]]⟩,
  ⟨[], 1, [14, 18], [[14, 16, 18]]⟩,
  ⟨[(9, 13)], 2, [17, 21], [[17, 18, 20], [20, 21, 59]]⟩,
  ⟨[(10, 13)], 2, [19, 22], [[22, 23, 27], [19, 21, 23]]⟩,
  ⟨[(0, 4), (1, 11), (2, 11), (3, 5), (4, 12), (5, 9), (6, 10), (7, 13), (8, 14), (9, 14), (10, 13), (11, 13), (12, 14), (13, 14)], 0, [], []⟩] cnv)))))))
theorem D4567ck3 : checkChunk Wide16x1.dims Wide16x1.wires D4567x3 3 D4567seed1_0 = true := by decide +kernel
theorem D4567v3 : Verified Wide16x1.dims Wide16x1.wires D4567seed1_0 3 D4567x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4567v0 D4567ck3
def D4567x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D4567x3)))))
theorem D4567ck6 : checkChunk Wide16x1.dims Wide16x1.wires D4567x6 3 D4567x3 = true := by decide +kernel
theorem D4567v6 : Verified Wide16x1.dims Wide16x1.wires D4567seed1_0 6 D4567x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4567v3 D4567ck6
def D4567x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D4567x6)))))
theorem D4567ck9 : checkChunk Wide16x1.dims Wide16x1.wires D4567x9 3 D4567x6 = true := by decide +kernel
theorem D4567v9 : Verified Wide16x1.dims Wide16x1.wires D4567seed1_0 9 D4567x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4567v6 D4567ck9
def D4567x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D4567x9)))))
theorem D4567ck12 : checkChunk Wide16x1.dims Wide16x1.wires D4567x12 3 D4567x9 = true := by decide +kernel
theorem D4567v12 : Verified Wide16x1.dims Wide16x1.wires D4567seed1_0 12 D4567x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4567v9 D4567ck12
def D4567x15 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D4567x12)))))
theorem D4567ck15 : checkChunk Wide16x1.dims Wide16x1.wires D4567x15 3 D4567x12 = true := by decide +kernel
theorem D4567v15 : Verified Wide16x1.dims Wide16x1.wires D4567seed1_0 15 D4567x15 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4567v12 D4567ck15
theorem D4567ck17 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 2 D4567x15 = true := by decide +kernel
theorem D4567v17 : Verified Wide16x1.dims Wide16x1.wires D4567seed1_0 17 (validMask Wide16x1.dims) := chunk_verified (n:=2) Wide16x1.good Wide16x1.perm D4567v15 D4567ck17
theorem D4567split1_0 : Full gs net Bench.D4567.init 17 ∧ Full gs net Bench.D4568.init 17 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D4567v17
theorem Bench.D4567.result : Certified Bench.D4567.D4567.patch 17 :=
  DFlat.Cache.certify LocalDB.valid Bench.D4567.program_ok routing D4567split1_0.1
#print axioms Bench.D4567.result
theorem Bench.D4568.result : Certified Bench.D4568.D4568.patch 17 :=
  DFlat.Cache.certify LocalDB.valid Bench.D4568.program_ok routing D4567split1_0.2
#print axioms Bench.D4568.result
