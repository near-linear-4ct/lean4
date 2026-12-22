import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D3806
namespace D3806
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 25), (0, 26), (1, 2), (1, 26), (2, 3), (2, 16), (2, 19), (2, 21), (2, 26), (3, 4), (3, 19), (4, 5), (4, 19), (4, 20), (5, 6), (5, 20), (6, 7), (6, 18), (6, 20), (7, 8), (7, 17), (7, 18), (8, 9), (8, 17), (9, 10), (9, 16), (9, 17), (9, 22), (10, 11), (10, 22), (11, 12), (11, 22), (11, 23), (12, 13), (12, 23), (13, 14), (13, 23), (13, 24), (14, 15), (14, 24), (15, 24), (15, 25), (16, 17), (16, 18), (16, 19), (16, 21), (16, 22), (17, 18), (18, 19), (18, 20), (19, 20), (21, 22), (21, 23), (21, 24), (21, 25), (21, 26), (22, 23), (23, 24), (24, 25), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 43], [[1, 2, 43]]⟩,
  ⟨[], 1, [42, 60], [[42, 43, 60]]⟩,
  ⟨[], 1, [55, 56], [[55, 56, 60]]⟩,
  ⟨[(0, 2)], 2, [3, 57], [[56, 57, 61], [2, 3, 61]]⟩,
  ⟨[], 1, [9, 10], [[9, 10, 57]]⟩,
  ⟨[(2, 3)], 2, [0, 4], [[4, 5, 10], [0, 3, 5]]⟩,
  ⟨[(2, 4)], 1, [7, 47], [[7, 9, 47]]⟩,
  ⟨[], 1, [48, 53], [[47, 48, 53]]⟩,
  ⟨[(0, 5)], 2, [58, 59], [[54, 55, 59], [53, 54, 58]]⟩,
  ⟨[(4, 6)], 1, [8, 46], [[7, 8, 46]]⟩,
  ⟨[], 1, [45, 50], [[45, 46, 50]]⟩,
  ⟨[(7, 8)], 1, [44, 49], [[44, 45, 49]]⟩,
  ⟨[(0, 9)], 2, [28, 29], [[27, 28, 44], [27, 29, 48]]⟩,
  ⟨[(7, 9)], 1, [51, 52], [[50, 51, 52]]⟩,
  ⟨[(0, 10)], 1, [22, 23], [[22, 23, 49]]⟩,
  ⟨[(9, 10)], 2, [18, 20], [[18, 19, 23], [19, 20, 51]]⟩,
  ⟨[(8, 10), (9, 11)], 2, [21, 24], [[21, 22, 25], [24, 25, 28]]⟩,
  ⟨[(1, 11)], 1, [40, 41], [[40, 41, 42]]⟩,
  ⟨[(4, 11)], 2, [37, 38], [[37, 39, 41], [38, 39, 59]]⟩,
  ⟨[(0, 12)], 1, [14, 15], [[14, 15, 52]]⟩,
  ⟨[(9, 12)], 2, [13, 16], [[13, 15, 17], [16, 17, 20]]⟩,
  ⟨[(7, 13)], 1, [26, 31], [[26, 29, 31]]⟩,
  ⟨[(5, 13)], 2, [30, 34], [[30, 31, 33], [33, 34, 58]]⟩,
  ⟨[(0, 13)], 2, [32, 35], [[35, 36, 38], [32, 34, 36]]⟩,
  ⟨[(6, 13), (9, 14)], 2, [6, 11], [[11, 12, 14], [6, 8, 12]]⟩,
  ⟨[(0, 3), (1, 2), (2, 13), (3, 14), (4, 12), (5, 7), (6, 8), (7, 10), (8, 13), (9, 10), (10, 14), (11, 13), (12, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[145, 4532305, 600145, 273, 34897, 529, 556083281, 18339932241, 589570582609, 4, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [29], [], [], [], [], [28, 29], [], [1], [], [0, 1], [], [], [7], [], [], [7, 8], [], [], [15], [], [13], [], [0, 1, 7, 8, 9, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23], [13, 14], [], [], [6], [], [4, 6], [], [], [3], [], [2, 3], [], [], [10], [10, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [0, 1, 7, 8, 9, 15, 16, 17, 18, 21, 22, 23], [0, 1, 7, 8, 9, 16, 18, 22, 23], [23], [27], [0, 1, 7, 8, 9, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [15, 17], [0, 1, 7, 8, 9, 16, 18], [7, 8, 16], [0, 1, 9], [0, 1, 7, 8, 9, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27], [0, 1, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [28, 29, 30, 31, 32], [28, 29, 30], [4, 5, 6], [2, 3, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33], [32]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3806


open D3806
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3806
namespace Bench.D3807
namespace D3807
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 16), (0, 17), (0, 22), (0, 25), (1, 2), (1, 25), (2, 3), (2, 25), (2, 26), (3, 4), (3, 26), (4, 5), (4, 24), (4, 26), (5, 6), (5, 23), (5, 24), (6, 7), (6, 23), (7, 8), (7, 16), (7, 18), (7, 23), (8, 9), (8, 18), (9, 10), (9, 18), (9, 19), (10, 11), (10, 19), (11, 12), (11, 19), (11, 20), (12, 13), (12, 20), (12, 21), (13, 14), (13, 21), (14, 15), (14, 21), (14, 22), (15, 22), (16, 17), (16, 18), (16, 23), (16, 24), (16, 25), (17, 18), (17, 19), (17, 20), (17, 21), (17, 22), (18, 19), (19, 20), (20, 21), (21, 22), (23, 24), (24, 25), (24, 26), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [36, 37, 56], [[36, 37, 56]]⟩,
  ⟨[], 1, [51, 52], [[51, 52, 56]]⟩,
  ⟨[(1, 3)], 1, [35, 39], [[35, 37, 39]]⟩,
  ⟨[(1, 4)], 1, [53, 57], [[52, 53, 57]]⟩,
  ⟨[(1, 4)], 2, [38, 42], [[41, 42, 57], [38, 39, 41]]⟩,
  ⟨[(2, 5)], 1, [50, 55], [[50, 51, 55]]⟩,
  ⟨[(5, 6)], 1, [49, 54], [[49, 50, 54]]⟩,
  ⟨[(6, 7)], 1, [44, 45], [[44, 45, 49]]⟩,
  ⟨[], 1, [22, 23], [[22, 23, 45]]⟩,
  ⟨[], 1, [21, 26], [[21, 23, 26]]⟩,
  ⟨[(6, 9)], 2, [25, 29], [[28, 29, 54], [25, 26, 28]]⟩,
  ⟨[(1, 9), (7, 10)], 2, [2, 4], [[3, 4, 53], [2, 3, 44]]⟩,
  ⟨[(0, 9), (5, 10)], 2, [32, 33], [[32, 34, 36], [33, 34, 55]]⟩,
  ⟨[(5, 10)], 1, [43], [[1, 4, 43]]⟩,
  ⟨[(2, 9)], 2, [40], [[40, 42, 43]]⟩,
  ⟨[(8, 9)], 1, [24, 46], [[22, 24, 46]]⟩,
  ⟨[], 1, [47, 58], [[46, 47, 58]]⟩,
  ⟨[], 1, [17, 18], [[17, 18, 58]]⟩,
  ⟨[(9, 12)], 2, [16, 19], [[16, 17, 20], [19, 20, 24]]⟩,
  ⟨[(5, 11), (7, 12)], 2, [27, 30], [[27, 29, 31], [30, 31, 33]]⟩,
  ⟨[(0, 11), (10, 12)], 2, [5, 59], [[2, 5, 48], [47, 48, 59]]⟩,
  ⟨[], 1, [60, 61], [[59, 60, 61]]⟩,
  ⟨[], 1, [9, 10], [[9, 10, 61]]⟩,
  ⟨[(11, 14)], 2, [0, 6], [[6, 7, 9], [0, 5, 7]]⟩,
  ⟨[(9, 13), (12, 14)], 2, [13, 15], [[13, 14, 18], [14, 15, 60]]⟩,
  ⟨[(11, 13)], 2, [8, 11], [[8, 10, 12], [11, 12, 15]]⟩,
  ⟨[(0, 9), (1, 12), (2, 13), (3, 14), (4, 11), (6, 7), (8, 12), (11, 13), (12, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 8, 8988993, 573122881, 18424080705, 142978132289, 16, 141633, 18753, 32, 1089],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [], [], [5], [], [4, 5], [], [], [0], [], [], [0, 1], [], [], [2], [], [12], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16], [], [12, 13], [], [25], [], [24, 25], [], [], [10], [], [10, 11], [], [], [19], [], [], [33], [], [31, 33], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 15], [0, 1, 3, 4, 5, 6, 7, 8, 9], [8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 22, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 22, 23, 24, 25, 26, 27, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 34, 35], [21], [23, 24, 25], [10, 11, 20], [19, 35], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 34, 35], [2, 14], [0, 1, 3, 4, 5, 6, 7], [0, 1, 3], [4, 5, 6]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3807


open D3807
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3807
noncomputable def D3806seed1_0 := weave 24 Bench.D3806.init Bench.D3807.init
theorem D3806v0 : Verified Wide16x1.dims Wide16x1.wires D3806seed1_0 0 D3806seed1_0 := start _ _ _
def D3806x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [2, 43], [[1, 2, 43]]⟩,
  ⟨[], 1, [42, 60], [[42, 43, 60]]⟩,
  ⟨[], 1, [55, 56], [[55, 56, 60]]⟩,
  ⟨[(0, 2)], 2, [3, 57], [[56, 57, 61], [2, 3, 61]]⟩,
  ⟨[], 1, [9, 10], [[9, 10, 57]]⟩,
  ⟨[(2, 3)], 2, [0, 4], [[4, 5, 10], [0, 3, 5]]⟩,
  ⟨[(2, 4)], 1, [7, 47], [[7, 9, 47]]⟩,
  ⟨[], 1, [48, 53], [[47, 48, 53]]⟩,
  ⟨[(0, 5)], 2, [58, 59], [[54, 55, 59], [53, 54, 58]]⟩,
  ⟨[(4, 6)], 1, [8, 46], [[7, 8, 46]]⟩,
  ⟨[], 1, [45, 50], [[45, 46, 50]]⟩,
  ⟨[(7, 8)], 1, [44, 49], [[44, 45, 49]]⟩,
  ⟨[(0, 9)], 2, [28, 29], [[27, 28, 44], [27, 29, 48]]⟩,
  ⟨[(7, 9)], 1, [51, 52], [[50, 51, 52]]⟩,
  ⟨[(0, 10)], 1, [22, 23], [[22, 23, 49]]⟩,
  ⟨[(9, 10)], 2, [18, 20], [[18, 19, 23], [19, 20, 51]]⟩,
  ⟨[(8, 10), (9, 11)], 2, [21, 24], [[21, 22, 25], [24, 25, 28]]⟩,
  ⟨[(1, 11)], 1, [40, 41], [[40, 41, 42]]⟩,
  ⟨[(4, 11)], 2, [37, 38], [[37, 39, 41], [38, 39, 59]]⟩,
  ⟨[(0, 12)], 1, [14, 15], [[14, 15, 52]]⟩,
  ⟨[(9, 12)], 2, [13, 16], [[13, 15, 17], [16, 17, 20]]⟩,
  ⟨[(7, 13)], 1, [26, 31], [[26, 29, 31]]⟩,
  ⟨[(5, 13)], 2, [30, 34], [[30, 31, 33], [33, 34, 58]]⟩,
  ⟨[(0, 13)], 2, [32, 35], [[35, 36, 38], [32, 34, 36]]⟩,
  ⟨[(6, 13), (9, 14)], 2, [6, 11], [[11, 12, 14], [6, 8, 12]]⟩,
  ⟨[(0, 3), (1, 2), (2, 13), (3, 14), (4, 12), (5, 7), (6, 8), (7, 10), (8, 13), (9, 10), (10, 14), (11, 13), (12, 14)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [36, 37, 56], [[36, 37, 56]]⟩,
  ⟨[], 1, [51, 52], [[51, 52, 56]]⟩,
  ⟨[(1, 3)], 1, [35, 39], [[35, 37, 39]]⟩,
  ⟨[(1, 4)], 1, [53, 57], [[52, 53, 57]]⟩,
  ⟨[(1, 4)], 2, [38, 42], [[41, 42, 57], [38, 39, 41]]⟩,
  ⟨[(2, 5)], 1, [50, 55], [[50, 51, 55]]⟩,
  ⟨[(5, 6)], 1, [49, 54], [[49, 50, 54]]⟩,
  ⟨[(6, 7)], 1, [44, 45], [[44, 45, 49]]⟩,
  ⟨[], 1, [22, 23], [[22, 23, 45]]⟩,
  ⟨[], 1, [21, 26], [[21, 23, 26]]⟩,
  ⟨[(6, 9)], 2, [25, 29], [[28, 29, 54], [25, 26, 28]]⟩,
  ⟨[(1, 9), (7, 10)], 2, [2, 4], [[3, 4, 53], [2, 3, 44]]⟩,
  ⟨[(0, 9), (5, 10)], 2, [32, 33], [[32, 34, 36], [33, 34, 55]]⟩,
  ⟨[(5, 10)], 1, [43], [[1, 4, 43]]⟩,
  ⟨[(2, 9)], 2, [40], [[40, 42, 43]]⟩,
  ⟨[(8, 9)], 1, [24, 46], [[22, 24, 46]]⟩,
  ⟨[], 1, [47, 58], [[46, 47, 58]]⟩,
  ⟨[], 1, [17, 18], [[17, 18, 58]]⟩,
  ⟨[(9, 12)], 2, [16, 19], [[16, 17, 20], [19, 20, 24]]⟩,
  ⟨[(5, 11), (7, 12)], 2, [27, 30], [[27, 29, 31], [30, 31, 33]]⟩,
  ⟨[(0, 11), (10, 12)], 2, [5, 59], [[2, 5, 48], [47, 48, 59]]⟩,
  ⟨[], 1, [60, 61], [[59, 60, 61]]⟩,
  ⟨[], 1, [9, 10], [[9, 10, 61]]⟩,
  ⟨[(11, 14)], 2, [0, 6], [[6, 7, 9], [0, 5, 7]]⟩,
  ⟨[(9, 13), (12, 14)], 2, [13, 15], [[13, 14, 18], [14, 15, 60]]⟩,
  ⟨[(11, 13)], 2, [8, 11], [[8, 10, 12], [11, 12, 15]]⟩,
  ⟨[(0, 9), (1, 12), (2, 13), (3, 14), (4, 11), (6, 7), (8, 12), (11, 13), (12, 14)], 0, [], []⟩] cnv)))))))
theorem D3806ck3 : checkChunk Wide16x1.dims Wide16x1.wires D3806x3 3 D3806seed1_0 = true := by decide +kernel
theorem D3806v3 : Verified Wide16x1.dims Wide16x1.wires D3806seed1_0 3 D3806x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D3806v0 D3806ck3
def D3806x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D3806x3)))))
theorem D3806ck6 : checkChunk Wide16x1.dims Wide16x1.wires D3806x6 3 D3806x3 = true := by decide +kernel
theorem D3806v6 : Verified Wide16x1.dims Wide16x1.wires D3806seed1_0 6 D3806x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D3806v3 D3806ck6
def D3806x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D3806x6)))))
theorem D3806ck9 : checkChunk Wide16x1.dims Wide16x1.wires D3806x9 3 D3806x6 = true := by decide +kernel
theorem D3806v9 : Verified Wide16x1.dims Wide16x1.wires D3806seed1_0 9 D3806x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D3806v6 D3806ck9
def D3806x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D3806x9)))))
theorem D3806ck12 : checkChunk Wide16x1.dims Wide16x1.wires D3806x12 3 D3806x9 = true := by decide +kernel
theorem D3806v12 : Verified Wide16x1.dims Wide16x1.wires D3806seed1_0 12 D3806x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D3806v9 D3806ck12
def D3806x15 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D3806x12)))))
theorem D3806ck15 : checkChunk Wide16x1.dims Wide16x1.wires D3806x15 3 D3806x12 = true := by decide +kernel
theorem D3806v15 : Verified Wide16x1.dims Wide16x1.wires D3806seed1_0 15 D3806x15 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D3806v12 D3806ck15
theorem D3806ck18 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 3 D3806x15 = true := by decide +kernel
theorem D3806v18 : Verified Wide16x1.dims Wide16x1.wires D3806seed1_0 18 (validMask Wide16x1.dims) := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D3806v15 D3806ck18
theorem D3806split1_0 : Full gs net Bench.D3806.init 18 ∧ Full gs net Bench.D3807.init 18 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D3806v18
theorem Bench.D3806.result : Certified Bench.D3806.D3806.patch 18 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3806.program_ok routing D3806split1_0.1
#print axioms Bench.D3806.result
theorem Bench.D3807.result : Certified Bench.D3807.D3807.patch 18 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3807.program_ok routing D3806split1_0.2
#print axioms Bench.D3807.result
