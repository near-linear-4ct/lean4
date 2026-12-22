import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D4569
namespace D4569
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 25), (1, 2), (1, 23), (1, 25), (2, 3), (2, 23), (3, 4), (3, 20), (3, 23), (4, 5), (4, 19), (4, 20), (5, 6), (5, 19), (5, 24), (6, 7), (6, 24), (7, 8), (7, 22), (7, 24), (8, 9), (8, 22), (9, 10), (9, 18), (9, 22), (10, 11), (10, 16), (10, 18), (11, 12), (11, 16), (11, 17), (12, 13), (12, 17), (13, 14), (13, 17), (13, 21), (13, 26), (14, 15), (14, 26), (15, 25), (15, 26), (16, 17), (16, 18), (16, 19), (16, 20), (16, 21), (17, 21), (18, 19), (18, 22), (19, 20), (19, 22), (19, 24), (20, 21), (20, 23), (21, 23), (21, 25), (21, 26), (22, 24), (23, 25), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [49, 50, 52], [[49, 50, 52]]⟩,
  ⟨[], 1, [53, 59], [[52, 53, 59]]⟩,
  ⟨[(0, 3)], 1, [44, 45], [[44, 45, 49]]⟩,
  ⟨[(2, 4)], 1, [15, 16], [[15, 16, 53]]⟩,
  ⟨[(2, 5)], 1, [46, 51], [[45, 46, 51]]⟩,
  ⟨[(4, 5)], 2, [11, 13], [[12, 13, 51], [11, 12, 15]]⟩,
  ⟨[(0, 6)], 1, [20, 21], [[20, 21, 59]]⟩,
  ⟨[(2, 6)], 2, [14, 17], [[17, 18, 21], [14, 16, 18]]⟩,
  ⟨[(1, 7)], 1, [25, 26], [[25, 26, 50]]⟩,
  ⟨[(2, 7)], 2, [19, 22], [[22, 23, 26], [19, 20, 23]]⟩,
  ⟨[(0, 8)], 1, [8, 9], [[8, 9, 13]]⟩,
  ⟨[(4, 9)], 1, [47, 54], [[46, 47, 54]]⟩,
  ⟨[(4, 9)], 2, [10, 56], [[54, 55, 56], [9, 10, 55]]⟩,
  ⟨[(2, 9), (3, 10)], 2, [24, 28], [[24, 25, 29], [28, 29, 44]]⟩,
  ⟨[(4, 10)], 1, [43, 48], [[43, 47, 48]]⟩,
  ⟨[], 1, [36, 37], [[36, 37, 48]]⟩,
  ⟨[(10, 12)], 1, [31, 32], [[31, 32, 43]]⟩,
  ⟨[(11, 12)], 2, [30, 33], [[33, 34, 36], [30, 32, 34]]⟩,
  ⟨[(4, 12), (11, 13)], 2, [27], [[27, 28, 31]]⟩,
  ⟨[(10, 12)], 1, [38, 58], [[37, 38, 58]]⟩,
  ⟨[(3, 12)], 2, [60, 61], [[57, 58, 61], [56, 57, 60]]⟩,
  ⟨[], 1, [41, 42], [[41, 42, 61]]⟩,
  ⟨[(13, 14)], 1, [2], [[1, 2, 41]]⟩,
  ⟨[(12, 13)], 2, [0, 4], [[4, 5, 60], [0, 2, 5]]⟩,
  ⟨[(3, 13), (12, 14)], 2, [35, 39], [[35, 38, 40], [39, 40, 42]]⟩,
  ⟨[(2, 13), (12, 14)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(0, 3), (1, 13), (2, 14), (3, 8), (4, 5), (5, 6), (6, 13), (11, 13), (12, 13), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[290081097, 4450830665, 38422857, 4425, 585, 147258493257, 1198409, 17, 67913, 4, 284697446729],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [5], [], [0], [], [], [0, 1], [], [], [22], [], [30], [], [], [27], [], [], [26, 27], [], [24], [], [], [23, 24], [], [], [17], [], [11], [], [], [13], [], [12, 13], [], [], [], [2], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [2, 3], [11, 14], [17, 18], [17, 18, 23, 24, 25, 26, 27, 28, 30, 32, 33, 34, 35], [17, 18, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [11, 12, 13, 14, 15, 16], [12, 13, 15], [23, 24, 25, 26, 27, 28, 30, 32, 34, 35], [23, 24, 25], [22, 29], [26, 27, 28, 30, 32, 34], [30, 32], [11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [0, 1, 20], [0, 1, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [0, 1, 4, 5, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [10], [26, 27, 28], [4, 5], [0, 1, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4569


open D4569
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D4569
namespace Bench.D4835
namespace D4835
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 25), (1, 2), (1, 18), (1, 25), (2, 3), (2, 16), (2, 18), (3, 4), (3, 16), (3, 17), (4, 5), (4, 17), (4, 24), (5, 6), (5, 24), (6, 7), (6, 21), (6, 24), (7, 8), (7, 21), (8, 9), (8, 20), (8, 21), (9, 10), (9, 20), (10, 11), (10, 20), (10, 23), (11, 12), (11, 23), (12, 13), (12, 19), (12, 22), (12, 23), (13, 14), (13, 22), (14, 15), (14, 22), (14, 26), (15, 25), (15, 26), (16, 17), (16, 18), (16, 19), (16, 20), (16, 21), (17, 21), (17, 24), (18, 19), (18, 22), (18, 25), (18, 26), (19, 20), (19, 22), (19, 23), (20, 21), (20, 23), (21, 24), (22, 26), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 41], [[1, 2, 41]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 52], [[4, 5, 52]]⟩,
  ⟨[(0, 2)], 2, [42, 53], [[52, 53, 61], [41, 42, 61]]⟩,
  ⟨[], 0, [10, 11, 43], [[10, 11, 43]]⟩,
  ⟨[(4, 6)], 1, [6, 7], [[6, 7, 10]]⟩,
  ⟨[(4, 7)], 1, [47, 48], [[43, 47, 48]]⟩,
  ⟨[(7, 8)], 1, [46, 57], [[46, 47, 57]]⟩,
  ⟨[(4, 9)], 1, [8, 44], [[7, 8, 44]]⟩,
  ⟨[(8, 9)], 2, [50, 54], [[45, 46, 54], [44, 45, 50]]⟩,
  ⟨[(0, 9), (8, 10)], 2, [3], [[3, 4, 8]]⟩,
  ⟨[(5, 9)], 1, [9, 13], [[9, 11, 13]]⟩,
  ⟨[(7, 9)], 2, [14, 59], [[13, 14, 49], [48, 49, 59]]⟩,
  ⟨[], 1, [18, 19], [[18, 19, 59]]⟩,
  ⟨[(9, 10)], 2, [12, 15], [[15, 16, 19], [12, 14, 16]]⟩,
  ⟨[(0, 11)], 1, [51, 55], [[50, 51, 55]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 55]]⟩,
  ⟨[(8, 13)], 2, [35, 58], [[33, 35, 56], [54, 56, 58]]⟩,
  ⟨[(3, 12), (11, 13)], 2, [60], [[51, 53, 60]]⟩,
  ⟨[(2, 11)], 2, [38, 39], [[39, 40, 60], [38, 40, 42]]⟩,
  ⟨[(8, 11)], 2, [32, 36], [[32, 34, 37], [36, 37, 39]]⟩,
  ⟨[(3, 12)], 1, [30, 31], [[30, 31, 35]]⟩,
  ⟨[(2, 12)], 2, [27, 28], [[27, 29, 31], [28, 29, 58]]⟩,
  ⟨[(4, 13)], 1, [23, 24], [[23, 24, 57]]⟩,
  ⟨[(9, 13)], 2, [17, 20], [[20, 21, 24], [17, 18, 21]]⟩,
  ⟨[(4, 13), (9, 14)], 2, [22, 25], [[22, 23, 26], [25, 26, 28]]⟩,
  ⟨[(0, 1), (1, 5), (2, 6), (3, 7), (4, 10), (6, 10), (7, 9), (8, 13), (9, 14), (10, 12), (11, 12), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 2121, 17, 9836859977, 9605705, 299593, 18426794569, 575836745, 16969, 4, 1173772997193],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [34], [], [], [23], [], [29], [], [], [22], [], [], [18], [], [], [17, 18], [], [3], [], [], [2, 3], [], [0], [], [0, 1], [], [], [5], [], [], [], [5, 7], [], [8], [], [8, 9], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [11], [29, 30], [23, 26], [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 17, 18, 19, 20, 21, 22, 24, 27, 28, 29, 30], [2, 3, 4, 17, 18, 19, 20, 21, 22, 27, 28, 29, 30], [17, 18, 19, 20, 21, 22, 28, 29, 30], [17, 18, 19, 20, 21, 22], [20, 22], [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30], [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30], [33, 34], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30], [0, 1, 5, 6, 7, 13, 14], [15], [5, 7, 13], [2, 3, 4], [0, 1, 6], [17, 18, 19], [8, 9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4835


open D4835
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D4835
noncomputable def D4569seed1_0 := weave 24 Bench.D4569.init Bench.D4835.init
theorem D4569v0 : Verified Wide16x1.dims Wide16x1.wires D4569seed1_0 0 D4569seed1_0 := start _ _ _
def D4569x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [49, 50, 52], [[49, 50, 52]]⟩,
  ⟨[], 1, [53, 59], [[52, 53, 59]]⟩,
  ⟨[(0, 3)], 1, [44, 45], [[44, 45, 49]]⟩,
  ⟨[(2, 4)], 1, [15, 16], [[15, 16, 53]]⟩,
  ⟨[(2, 5)], 1, [46, 51], [[45, 46, 51]]⟩,
  ⟨[(4, 5)], 2, [11, 13], [[12, 13, 51], [11, 12, 15]]⟩,
  ⟨[(0, 6)], 1, [20, 21], [[20, 21, 59]]⟩,
  ⟨[(2, 6)], 2, [14, 17], [[17, 18, 21], [14, 16, 18]]⟩,
  ⟨[(1, 7)], 1, [25, 26], [[25, 26, 50]]⟩,
  ⟨[(2, 7)], 2, [19, 22], [[22, 23, 26], [19, 20, 23]]⟩,
  ⟨[(0, 8)], 1, [8, 9], [[8, 9, 13]]⟩,
  ⟨[(4, 9)], 1, [47, 54], [[46, 47, 54]]⟩,
  ⟨[(4, 9)], 2, [10, 56], [[54, 55, 56], [9, 10, 55]]⟩,
  ⟨[(2, 9), (3, 10)], 2, [24, 28], [[24, 25, 29], [28, 29, 44]]⟩,
  ⟨[(4, 10)], 1, [43, 48], [[43, 47, 48]]⟩,
  ⟨[], 1, [36, 37], [[36, 37, 48]]⟩,
  ⟨[(10, 12)], 1, [31, 32], [[31, 32, 43]]⟩,
  ⟨[(11, 12)], 2, [30, 33], [[33, 34, 36], [30, 32, 34]]⟩,
  ⟨[(4, 12), (11, 13)], 2, [27], [[27, 28, 31]]⟩,
  ⟨[(10, 12)], 1, [38, 58], [[37, 38, 58]]⟩,
  ⟨[(3, 12)], 2, [60, 61], [[57, 58, 61], [56, 57, 60]]⟩,
  ⟨[], 1, [41, 42], [[41, 42, 61]]⟩,
  ⟨[(13, 14)], 1, [2], [[1, 2, 41]]⟩,
  ⟨[(12, 13)], 2, [0, 4], [[4, 5, 60], [0, 2, 5]]⟩,
  ⟨[(3, 13), (12, 14)], 2, [35, 39], [[35, 38, 40], [39, 40, 42]]⟩,
  ⟨[(2, 13), (12, 14)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(0, 3), (1, 13), (2, 14), (3, 8), (4, 5), (5, 6), (6, 13), (11, 13), (12, 13), (13, 14)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [2, 41], [[1, 2, 41]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 52], [[4, 5, 52]]⟩,
  ⟨[(0, 2)], 2, [42, 53], [[52, 53, 61], [41, 42, 61]]⟩,
  ⟨[], 0, [10, 11, 43], [[10, 11, 43]]⟩,
  ⟨[(4, 6)], 1, [6, 7], [[6, 7, 10]]⟩,
  ⟨[(4, 7)], 1, [47, 48], [[43, 47, 48]]⟩,
  ⟨[(7, 8)], 1, [46, 57], [[46, 47, 57]]⟩,
  ⟨[(4, 9)], 1, [8, 44], [[7, 8, 44]]⟩,
  ⟨[(8, 9)], 2, [50, 54], [[45, 46, 54], [44, 45, 50]]⟩,
  ⟨[(0, 9), (8, 10)], 2, [3], [[3, 4, 8]]⟩,
  ⟨[(5, 9)], 1, [9, 13], [[9, 11, 13]]⟩,
  ⟨[(7, 9)], 2, [14, 59], [[13, 14, 49], [48, 49, 59]]⟩,
  ⟨[], 1, [18, 19], [[18, 19, 59]]⟩,
  ⟨[(9, 10)], 2, [12, 15], [[15, 16, 19], [12, 14, 16]]⟩,
  ⟨[(0, 11)], 1, [51, 55], [[50, 51, 55]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 55]]⟩,
  ⟨[(8, 13)], 2, [35, 58], [[33, 35, 56], [54, 56, 58]]⟩,
  ⟨[(3, 12), (11, 13)], 2, [60], [[51, 53, 60]]⟩,
  ⟨[(2, 11)], 2, [38, 39], [[39, 40, 60], [38, 40, 42]]⟩,
  ⟨[(8, 11)], 2, [32, 36], [[32, 34, 37], [36, 37, 39]]⟩,
  ⟨[(3, 12)], 1, [30, 31], [[30, 31, 35]]⟩,
  ⟨[(2, 12)], 2, [27, 28], [[27, 29, 31], [28, 29, 58]]⟩,
  ⟨[(4, 13)], 1, [23, 24], [[23, 24, 57]]⟩,
  ⟨[(9, 13)], 2, [17, 20], [[20, 21, 24], [17, 18, 21]]⟩,
  ⟨[(4, 13), (9, 14)], 2, [22, 25], [[22, 23, 26], [25, 26, 28]]⟩,
  ⟨[(0, 1), (1, 5), (2, 6), (3, 7), (4, 10), (6, 10), (7, 9), (8, 13), (9, 14), (10, 12), (11, 12), (13, 14)], 0, [], []⟩] cnv)))))))
theorem D4569ck3 : checkChunk Wide16x1.dims Wide16x1.wires D4569x3 3 D4569seed1_0 = true := by decide +kernel
theorem D4569v3 : Verified Wide16x1.dims Wide16x1.wires D4569seed1_0 3 D4569x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4569v0 D4569ck3
def D4569x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D4569x3)))))
theorem D4569ck6 : checkChunk Wide16x1.dims Wide16x1.wires D4569x6 3 D4569x3 = true := by decide +kernel
theorem D4569v6 : Verified Wide16x1.dims Wide16x1.wires D4569seed1_0 6 D4569x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4569v3 D4569ck6
def D4569x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D4569x6)))))
theorem D4569ck9 : checkChunk Wide16x1.dims Wide16x1.wires D4569x9 3 D4569x6 = true := by decide +kernel
theorem D4569v9 : Verified Wide16x1.dims Wide16x1.wires D4569seed1_0 9 D4569x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4569v6 D4569ck9
def D4569x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D4569x9)))))
theorem D4569ck12 : checkChunk Wide16x1.dims Wide16x1.wires D4569x12 3 D4569x9 = true := by decide +kernel
theorem D4569v12 : Verified Wide16x1.dims Wide16x1.wires D4569seed1_0 12 D4569x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4569v9 D4569ck12
def D4569x15 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D4569x12)))))
theorem D4569ck15 : checkChunk Wide16x1.dims Wide16x1.wires D4569x15 3 D4569x12 = true := by decide +kernel
theorem D4569v15 : Verified Wide16x1.dims Wide16x1.wires D4569seed1_0 15 D4569x15 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4569v12 D4569ck15
theorem D4569ck18 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 3 D4569x15 = true := by decide +kernel
theorem D4569v18 : Verified Wide16x1.dims Wide16x1.wires D4569seed1_0 18 (validMask Wide16x1.dims) := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4569v15 D4569ck18
theorem D4569split1_0 : Full gs net Bench.D4569.init 18 ∧ Full gs net Bench.D4835.init 18 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D4569v18
theorem Bench.D4569.result : Certified Bench.D4569.D4569.patch 18 :=
  DFlat.Cache.certify LocalDB.valid Bench.D4569.program_ok routing D4569split1_0.1
#print axioms Bench.D4569.result
theorem Bench.D4835.result : Certified Bench.D4835.D4835.patch 18 :=
  DFlat.Cache.certify LocalDB.valid Bench.D4835.program_ok routing D4569split1_0.2
#print axioms Bench.D4835.result
