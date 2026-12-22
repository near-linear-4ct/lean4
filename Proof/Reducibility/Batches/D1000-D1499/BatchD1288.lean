import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D1288
namespace D1288
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 26), (1, 2), (1, 16), (1, 26), (2, 3), (2, 16), (2, 20), (3, 4), (3, 20), (3, 21), (3, 23), (4, 5), (4, 23), (5, 6), (5, 18), (5, 22), (5, 23), (6, 7), (6, 18), (7, 8), (7, 18), (7, 19), (8, 9), (8, 19), (9, 10), (9, 19), (9, 24), (10, 11), (10, 24), (11, 12), (11, 17), (11, 24), (12, 13), (12, 17), (13, 14), (13, 17), (13, 21), (13, 25), (14, 15), (14, 25), (15, 25), (15, 26), (16, 20), (16, 25), (16, 26), (17, 21), (17, 22), (17, 24), (18, 19), (18, 22), (19, 22), (19, 24), (20, 21), (20, 25), (21, 22), (21, 23), (21, 25), (22, 23), (22, 24), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [54, 55, 58], [[54, 55, 58]]⟩,
  ⟨[(0, 2)], 1, [10, 11], [[10, 11, 54]]⟩,
  ⟨[(1, 3)], 1, [44, 45], [[44, 45, 55]]⟩,
  ⟨[(2, 4)], 2, [6, 7], [[7, 8, 44], [6, 8, 10]]⟩,
  ⟨[], 1, [3, 4], [[3, 4, 7]]⟩,
  ⟨[(2, 4)], 2, [5, 61], [[4, 5, 46], [45, 46, 61]]⟩,
  ⟨[(0, 5)], 1, [38, 39], [[38, 39, 58]]⟩,
  ⟨[(5, 6)], 1, [37, 47], [[37, 38, 47]]⟩,
  ⟨[], 1, [48, 56], [[47, 48, 56]]⟩,
  ⟨[(1, 7)], 2, [12, 59], [[56, 57, 59], [11, 12, 57]]⟩,
  ⟨[], 1, [17, 18], [[17, 18, 59]]⟩,
  ⟨[(1, 9)], 1, [49, 60], [[48, 49, 60]]⟩,
  ⟨[], 1, [52, 53], [[52, 53, 60]]⟩,
  ⟨[(8, 11)], 2, [16, 50], [[50, 51, 52], [16, 17, 51]]⟩,
  ⟨[(1, 10), (7, 11)], 2, [9, 13], [[9, 12, 14], [13, 14, 18]]⟩,
  ⟨[(0, 11)], 1, [42, 43], [[42, 43, 61]]⟩,
  ⟨[], 1, [2], [[1, 2, 43]]⟩,
  ⟨[(4, 11)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(9, 11)], 1, [32, 33], [[32, 33, 49]]⟩,
  ⟨[(8, 12)], 1, [27, 28], [[27, 28, 53]]⟩,
  ⟨[(8, 12)], 2, [26, 29], [[29, 30, 33], [26, 28, 30]]⟩,
  ⟨[(4, 12), (5, 13)], 2, [36, 40], [[40, 41, 42], [36, 39, 41]]⟩,
  ⟨[(7, 13)], 1, [22, 23], [[22, 23, 50]]⟩,
  ⟨[(8, 13)], 2, [21, 24], [[24, 25, 27], [21, 23, 25]]⟩,
  ⟨[(6, 13), (11, 14)], 2, [31, 34], [[34, 35, 37], [31, 32, 35]]⟩,
  ⟨[(1, 13), (8, 14)], 2, [15, 19], [[15, 16, 20], [19, 20, 22]]⟩,
  ⟨[(0, 9), (1, 2), (2, 3), (3, 10), (4, 9), (5, 13), (6, 14), (7, 14), (8, 11), (10, 13), (11, 13), (12, 13)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 4918387273, 74313, 8954441, 265, 2121, 139849, 4169, 287875657, 569706586697, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [13], [], [30], [], [], [32], [], [], [], [16], [], [], [], [16, 17], [], [0], [], [0, 1], [], [], [5], [], [4, 5], [], [], [10], [], [], [9, 10], [], [3], [], [2, 3], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [8], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [30, 31], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 32, 33, 34, 35], [13, 28], [0, 1, 4, 5, 6, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 4, 5, 6, 9, 10, 11, 12, 18, 19, 20, 21], [9, 10, 12], [0, 1, 6], [19], [0, 1, 6, 18, 19], [4, 5, 11], [32, 34], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 32, 34, 35], [16, 17, 22, 23, 24], [24], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [16, 17, 22], [0, 1, 4, 5, 6, 11, 18, 19, 20], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1288


open D1288
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1288
namespace Bench.D1290
namespace D1290
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 26), (1, 2), (1, 25), (1, 26), (2, 3), (2, 24), (2, 25), (3, 4), (3, 19), (3, 22), (3, 24), (4, 5), (4, 22), (5, 6), (5, 21), (5, 22), (6, 7), (6, 21), (7, 8), (7, 21), (7, 23), (8, 9), (8, 23), (9, 10), (9, 16), (9, 20), (9, 23), (10, 11), (10, 16), (11, 12), (11, 16), (11, 17), (12, 13), (12, 17), (13, 14), (13, 17), (13, 18), (13, 19), (14, 15), (14, 18), (15, 18), (15, 26), (16, 17), (16, 20), (17, 19), (17, 20), (18, 19), (18, 24), (18, 25), (18, 26), (19, 20), (19, 22), (19, 24), (20, 21), (20, 22), (20, 23), (21, 22), (21, 23), (24, 25), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 43], [[1, 2, 43]]⟩,
  ⟨[], 1, [42, 51], [[42, 43, 51]]⟩,
  ⟨[(0, 2)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 2)], 2, [4, 50], [[50, 51, 61], [4, 5, 61]]⟩,
  ⟨[(2, 3)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(2, 3)], 2, [7, 49], [[7, 8, 60], [49, 50, 60]]⟩,
  ⟨[], 0, [44, 45, 47], [[44, 45, 47]]⟩,
  ⟨[], 1, [46, 52], [[46, 47, 52]]⟩,
  ⟨[(6, 8)], 1, [26, 27], [[26, 27, 45]]⟩,
  ⟨[], 1, [28, 57], [[27, 28, 57]]⟩,
  ⟨[], 1, [55, 59], [[55, 57, 59]]⟩,
  ⟨[(6, 11)], 2, [53, 58], [[52, 53, 56], [55, 56, 58]]⟩,
  ⟨[(10, 11)], 1, [10, 11], [[10, 11, 53]]⟩,
  ⟨[(3, 12)], 2, [6, 54], [[6, 7, 12], [10, 12, 54]]⟩,
  ⟨[(4, 11)], 2, [48], [[48, 49, 54]]⟩,
  ⟨[(7, 10)], 2, [37, 38], [[37, 39, 46], [38, 39, 48]]⟩,
  ⟨[(5, 11)], 1, [32, 33], [[32, 33, 44]]⟩,
  ⟨[(10, 11)], 2, [31, 34], [[31, 33, 35], [34, 35, 37]]⟩,
  ⟨[(6, 12)], 1, [21, 22], [[21, 22, 59]]⟩,
  ⟨[(9, 12)], 2, [20, 23], [[20, 22, 24], [23, 24, 28]]⟩,
  ⟨[(8, 12), (10, 13)], 2, [25, 29], [[29, 30, 32], [25, 26, 30]]⟩,
  ⟨[(7, 13)], 1, [16, 17], [[16, 17, 58]]⟩,
  ⟨[(9, 14)], 2, [15, 18], [[15, 16, 19], [18, 19, 21]]⟩,
  ⟨[(3, 13), (9, 14)], 2, [9, 13], [[9, 11, 14], [13, 14, 17]]⟩,
  ⟨[(1, 13), (5, 14)], 2, [36, 40], [[40, 41, 42], [36, 38, 41]]⟩,
  ⟨[(1, 2), (2, 4), (3, 4), (4, 5), (6, 9), (7, 8), (8, 10), (9, 12)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[76849737, 9170100809, 294785425993, 1097, 143958601, 74313, 2121, 4497993, 137, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [33], [], [], [30], [], [], [], [18], [], [2], [], [], [2, 3], [], [4], [], [4, 5], [], [], [9], [], [], [], [9, 10], [], [8], [], [7, 8], [], [], [12], [], [12, 13], [], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 20, 21, 22, 23, 24, 25, 26, 27], [], [1], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [7, 8, 14], [25], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 20, 21, 22, 23, 24, 25, 26, 27], [7, 8, 14, 25, 27], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33], [2, 3, 4, 5, 6, 9, 10, 11, 20, 21, 22, 23, 24], [20], [18, 19], [4, 5, 9, 10, 11, 23, 24], [2, 3, 4, 5, 6, 9, 10, 11, 22, 23, 24], [9, 10, 24], [2, 3, 6], [4, 5, 11], [28, 30], [32, 33]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1290


open D1290
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1290
noncomputable def D1288seed1_0 := weave 24 Bench.D1288.init Bench.D1290.init
theorem D1288v0 : Verified Wide16x1.dims Wide16x1.wires D1288seed1_0 0 D1288seed1_0 := start _ _ _
def D1288x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [54, 55, 58], [[54, 55, 58]]⟩,
  ⟨[(0, 2)], 1, [10, 11], [[10, 11, 54]]⟩,
  ⟨[(1, 3)], 1, [44, 45], [[44, 45, 55]]⟩,
  ⟨[(2, 4)], 2, [6, 7], [[7, 8, 44], [6, 8, 10]]⟩,
  ⟨[], 1, [3, 4], [[3, 4, 7]]⟩,
  ⟨[(2, 4)], 2, [5, 61], [[4, 5, 46], [45, 46, 61]]⟩,
  ⟨[(0, 5)], 1, [38, 39], [[38, 39, 58]]⟩,
  ⟨[(5, 6)], 1, [37, 47], [[37, 38, 47]]⟩,
  ⟨[], 1, [48, 56], [[47, 48, 56]]⟩,
  ⟨[(1, 7)], 2, [12, 59], [[56, 57, 59], [11, 12, 57]]⟩,
  ⟨[], 1, [17, 18], [[17, 18, 59]]⟩,
  ⟨[(1, 9)], 1, [49, 60], [[48, 49, 60]]⟩,
  ⟨[], 1, [52, 53], [[52, 53, 60]]⟩,
  ⟨[(8, 11)], 2, [16, 50], [[50, 51, 52], [16, 17, 51]]⟩,
  ⟨[(1, 10), (7, 11)], 2, [9, 13], [[9, 12, 14], [13, 14, 18]]⟩,
  ⟨[(0, 11)], 1, [42, 43], [[42, 43, 61]]⟩,
  ⟨[], 1, [2], [[1, 2, 43]]⟩,
  ⟨[(4, 11)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(9, 11)], 1, [32, 33], [[32, 33, 49]]⟩,
  ⟨[(8, 12)], 1, [27, 28], [[27, 28, 53]]⟩,
  ⟨[(8, 12)], 2, [26, 29], [[29, 30, 33], [26, 28, 30]]⟩,
  ⟨[(4, 12), (5, 13)], 2, [36, 40], [[40, 41, 42], [36, 39, 41]]⟩,
  ⟨[(7, 13)], 1, [22, 23], [[22, 23, 50]]⟩,
  ⟨[(8, 13)], 2, [21, 24], [[24, 25, 27], [21, 23, 25]]⟩,
  ⟨[(6, 13), (11, 14)], 2, [31, 34], [[34, 35, 37], [31, 32, 35]]⟩,
  ⟨[(1, 13), (8, 14)], 2, [15, 19], [[15, 16, 20], [19, 20, 22]]⟩,
  ⟨[(0, 9), (1, 2), (2, 3), (3, 10), (4, 9), (5, 13), (6, 14), (7, 14), (8, 11), (10, 13), (11, 13), (12, 13)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [2, 43], [[1, 2, 43]]⟩,
  ⟨[], 1, [42, 51], [[42, 43, 51]]⟩,
  ⟨[(0, 2)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 2)], 2, [4, 50], [[50, 51, 61], [4, 5, 61]]⟩,
  ⟨[(2, 3)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(2, 3)], 2, [7, 49], [[7, 8, 60], [49, 50, 60]]⟩,
  ⟨[], 0, [44, 45, 47], [[44, 45, 47]]⟩,
  ⟨[], 1, [46, 52], [[46, 47, 52]]⟩,
  ⟨[(6, 8)], 1, [26, 27], [[26, 27, 45]]⟩,
  ⟨[], 1, [28, 57], [[27, 28, 57]]⟩,
  ⟨[], 1, [55, 59], [[55, 57, 59]]⟩,
  ⟨[(6, 11)], 2, [53, 58], [[52, 53, 56], [55, 56, 58]]⟩,
  ⟨[(10, 11)], 1, [10, 11], [[10, 11, 53]]⟩,
  ⟨[(3, 12)], 2, [6, 54], [[6, 7, 12], [10, 12, 54]]⟩,
  ⟨[(4, 11)], 2, [48], [[48, 49, 54]]⟩,
  ⟨[(7, 10)], 2, [37, 38], [[37, 39, 46], [38, 39, 48]]⟩,
  ⟨[(5, 11)], 1, [32, 33], [[32, 33, 44]]⟩,
  ⟨[(10, 11)], 2, [31, 34], [[31, 33, 35], [34, 35, 37]]⟩,
  ⟨[(6, 12)], 1, [21, 22], [[21, 22, 59]]⟩,
  ⟨[(9, 12)], 2, [20, 23], [[20, 22, 24], [23, 24, 28]]⟩,
  ⟨[(8, 12), (10, 13)], 2, [25, 29], [[29, 30, 32], [25, 26, 30]]⟩,
  ⟨[(7, 13)], 1, [16, 17], [[16, 17, 58]]⟩,
  ⟨[(9, 14)], 2, [15, 18], [[15, 16, 19], [18, 19, 21]]⟩,
  ⟨[(3, 13), (9, 14)], 2, [9, 13], [[9, 11, 14], [13, 14, 17]]⟩,
  ⟨[(1, 13), (5, 14)], 2, [36, 40], [[40, 41, 42], [36, 38, 41]]⟩,
  ⟨[(1, 2), (2, 4), (3, 4), (4, 5), (6, 9), (7, 8), (8, 10), (9, 12)], 0, [], []⟩] cnv)))))))
theorem D1288ck3 : checkChunk Wide16x1.dims Wide16x1.wires D1288x3 3 D1288seed1_0 = true := by decide +kernel
theorem D1288v3 : Verified Wide16x1.dims Wide16x1.wires D1288seed1_0 3 D1288x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1288v0 D1288ck3
def D1288x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1288x3)))))
theorem D1288ck6 : checkChunk Wide16x1.dims Wide16x1.wires D1288x6 3 D1288x3 = true := by decide +kernel
theorem D1288v6 : Verified Wide16x1.dims Wide16x1.wires D1288seed1_0 6 D1288x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1288v3 D1288ck6
def D1288x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1288x6)))))
theorem D1288ck9 : checkChunk Wide16x1.dims Wide16x1.wires D1288x9 3 D1288x6 = true := by decide +kernel
theorem D1288v9 : Verified Wide16x1.dims Wide16x1.wires D1288seed1_0 9 D1288x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1288v6 D1288ck9
def D1288x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1288x9)))))
theorem D1288ck12 : checkChunk Wide16x1.dims Wide16x1.wires D1288x12 3 D1288x9 = true := by decide +kernel
theorem D1288v12 : Verified Wide16x1.dims Wide16x1.wires D1288seed1_0 12 D1288x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1288v9 D1288ck12
def D1288x15 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1288x12)))))
theorem D1288ck15 : checkChunk Wide16x1.dims Wide16x1.wires D1288x15 3 D1288x12 = true := by decide +kernel
theorem D1288v15 : Verified Wide16x1.dims Wide16x1.wires D1288seed1_0 15 D1288x15 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1288v12 D1288ck15
def D1288x18 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1288x15)))))
theorem D1288ck18 : checkChunk Wide16x1.dims Wide16x1.wires D1288x18 3 D1288x15 = true := by decide +kernel
theorem D1288v18 : Verified Wide16x1.dims Wide16x1.wires D1288seed1_0 18 D1288x18 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1288v15 D1288ck18
theorem D1288ck21 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 3 D1288x18 = true := by decide +kernel
theorem D1288v21 : Verified Wide16x1.dims Wide16x1.wires D1288seed1_0 21 (validMask Wide16x1.dims) := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1288v18 D1288ck21
theorem D1288split1_0 : Full gs net Bench.D1288.init 21 ∧ Full gs net Bench.D1290.init 21 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D1288v21
theorem Bench.D1288.result : Certified Bench.D1288.D1288.patch 21 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1288.program_ok routing D1288split1_0.1
#print axioms Bench.D1288.result
theorem Bench.D1290.result : Certified Bench.D1290.D1290.patch 21 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1290.program_ok routing D1288split1_0.2
#print axioms Bench.D1290.result
