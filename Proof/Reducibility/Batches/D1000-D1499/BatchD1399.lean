import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D1399
namespace D1399
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 26), (1, 2), (1, 24), (1, 26), (2, 3), (2, 23), (2, 24), (3, 4), (3, 18), (3, 23), (4, 5), (4, 18), (4, 20), (5, 6), (5, 20), (6, 7), (6, 19), (6, 20), (7, 8), (7, 19), (8, 9), (8, 16), (8, 19), (9, 10), (9, 16), (10, 11), (10, 16), (10, 25), (11, 12), (11, 25), (12, 13), (12, 22), (12, 25), (13, 14), (13, 22), (14, 15), (14, 21), (14, 22), (15, 21), (15, 26), (16, 17), (16, 19), (16, 25), (17, 18), (17, 19), (17, 21), (17, 22), (17, 23), (17, 25), (18, 19), (18, 20), (18, 23), (19, 20), (21, 22), (21, 23), (21, 24), (21, 26), (22, 25), (23, 24), (24, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [48, 50, 59], [[48, 50, 59]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 59]]⟩,
  ⟨[(0, 3)], 1, [47, 55], [[47, 48, 55]]⟩,
  ⟨[(2, 4)], 1, [32, 36], [[32, 33, 36]]⟩,
  ⟨[(2, 4)], 2, [35, 38], [[35, 36, 39], [38, 39, 55]]⟩,
  ⟨[(0, 5)], 1, [30, 31], [[30, 31, 34]]⟩,
  ⟨[], 1, [27, 29], [[27, 29, 31]]⟩,
  ⟨[(1, 6)], 2, [28, 42], [[42, 44, 50], [28, 29, 44]]⟩,
  ⟨[(3, 7)], 1, [49, 56], [[47, 49, 56]]⟩,
  ⟨[], 1, [57, 60], [[56, 57, 60]]⟩,
  ⟨[], 1, [7, 8], [[7, 8, 60]]⟩,
  ⟨[(8, 10)], 1, [58, 61], [[57, 58, 61]]⟩,
  ⟨[(8, 10)], 2, [3, 5], [[4, 5, 61], [3, 4, 8]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [41], [[1, 2, 41]]⟩,
  ⟨[(8, 11)], 2, [40], [[40, 41, 58]]⟩,
  ⟨[(0, 10)], 2, [37], [[37, 38, 40]]⟩,
  ⟨[(3, 10)], 1, [43, 46], [[42, 43, 46]]⟩,
  ⟨[(7, 10)], 2, [51, 53], [[45, 46, 51], [45, 49, 53]]⟩,
  ⟨[(7, 11)], 1, [23, 24], [[23, 24, 43]]⟩,
  ⟨[(6, 12)], 2, [22, 25], [[22, 23, 26], [25, 26, 28]]⟩,
  ⟨[(7, 11), (9, 12)], 2, [6, 10], [[10, 11, 53], [6, 7, 11]]⟩,
  ⟨[], 1, [9, 13], [[9, 10, 13]]⟩,
  ⟨[(10, 12)], 2, [14, 54], [[51, 52, 54], [13, 14, 52]]⟩,
  ⟨[(6, 13)], 1, [20, 21], [[20, 21, 24]]⟩,
  ⟨[(6, 13)], 2, [17, 19], [[18, 19, 54], [17, 18, 21]]⟩,
  ⟨[(12, 13)], 2, [12, 15], [[15, 16, 19], [12, 14, 16]]⟩,
  ⟨[(0, 8), (1, 8), (2, 11), (3, 10), (4, 13), (5, 14), (6, 12), (7, 12), (8, 12), (10, 12), (11, 14), (12, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9605705, 4398056116809, 1097, 299593, 16969, 314779537993, 9836859977, 137, 17, 575836745, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [19], [], [], [21], [], [], [9], [], [7], [], [], [1], [], [], [0, 1], [], [3], [], [], [3, 4], [], [10], [], [10, 11], [], [], [28], [], [], [28, 29], [], [32], [], [], [30, 32], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [3, 4, 12], [10, 11, 27], [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 15], [3, 4, 12, 15], [10, 11, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [10, 11, 26, 27, 28, 29, 34, 35], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15], [10, 11, 26, 27], [0, 1, 2, 5, 6, 7], [6, 7], [8, 9], [0, 1, 2], [30, 31, 32], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [28, 29, 34], [21, 23], [19, 20]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1399


open D1399
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1399
namespace Bench.D1523
namespace D1523
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 26), (1, 2), (1, 18), (1, 20), (1, 26), (2, 3), (2, 18), (3, 4), (3, 18), (3, 21), (4, 5), (4, 21), (5, 6), (5, 21), (5, 23), (5, 25), (6, 7), (6, 25), (7, 8), (7, 17), (7, 25), (8, 9), (8, 17), (9, 10), (9, 16), (9, 17), (10, 11), (10, 16), (11, 12), (11, 16), (11, 22), (12, 13), (12, 22), (13, 14), (13, 19), (13, 22), (14, 15), (14, 19), (15, 19), (15, 26), (16, 17), (16, 22), (16, 24), (17, 23), (17, 24), (17, 25), (18, 20), (18, 21), (18, 23), (18, 24), (19, 20), (19, 22), (19, 24), (19, 26), (20, 24), (20, 26), (21, 23), (22, 24), (23, 24), (23, 25)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 41], [[1, 2, 41]]⟩,
  ⟨[], 1, [40, 55], [[40, 41, 55]]⟩,
  ⟨[(0, 2)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[(0, 2)], 2, [5, 52], [[5, 6, 57], [52, 55, 57]]⟩,
  ⟨[(2, 3)], 1, [4, 48], [[4, 5, 48]]⟩,
  ⟨[(2, 3)], 2, [51, 54], [[48, 51, 56], [52, 54, 56]]⟩,
  ⟨[], 0, [12, 13, 15], [[12, 13, 15]]⟩,
  ⟨[(6, 7)], 1, [9, 11], [[9, 11, 13]]⟩,
  ⟨[], 1, [10, 49], [[10, 11, 49]]⟩,
  ⟨[(6, 8)], 2, [16, 50], [[49, 50, 58], [15, 16, 58]]⟩,
  ⟨[(3, 8)], 2, [60], [[50, 51, 60]]⟩,
  ⟨[(4, 8)], 1, [53, 59], [[53, 54, 59]]⟩,
  ⟨[], 1, [43, 44], [[43, 44, 59]]⟩,
  ⟨[(4, 9)], 2, [42, 45], [[42, 44, 46], [45, 46, 60]]⟩,
  ⟨[(2, 9), (6, 10)], 2, [3, 7], [[3, 4, 8], [7, 8, 10]]⟩,
  ⟨[(3, 9), (6, 10)], 2, [17, 47], [[16, 17, 61], [45, 47, 61]]⟩,
  ⟨[(1, 10)], 1, [38, 39], [[38, 39, 40]]⟩,
  ⟨[(8, 10)], 2, [35, 37], [[35, 36, 39], [36, 37, 53]]⟩,
  ⟨[(9, 11)], 1, [14, 19], [[14, 17, 19]]⟩,
  ⟨[(1, 11)], 2, [18, 21], [[18, 19, 22], [21, 22, 47]]⟩,
  ⟨[(9, 12)], 1, [33, 34], [[33, 34, 37]]⟩,
  ⟨[(4, 12)], 2, [30, 31], [[31, 32, 43], [30, 32, 34]]⟩,
  ⟨[(9, 13)], 1, [20, 24], [[20, 21, 24]]⟩,
  ⟨[(2, 13)], 2, [23, 26], [[26, 27, 42], [23, 24, 27]]⟩,
  ⟨[(9, 13)], 2, [25, 28], [[28, 29, 31], [25, 26, 29]]⟩,
  ⟨[(1, 3), (2, 6), (3, 7), (4, 5), (5, 7), (6, 11), (7, 11), (8, 9), (9, 13), (10, 14), (11, 12), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[76829321, 2380425, 17, 78694863497, 33, 2185, 4606677641, 70281, 17592262873737, 135817, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [], [33], [], [16], [], [16, 17], [], [], [26], [], [26, 27], [], [], [], [10], [], [], [8, 10], [], [4], [], [], [3, 4], [], [1], [], [0, 1], [], [], [6], [], [], [6, 7], [], [11], [11, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [2, 3, 4], [0, 1, 5], [], [8, 9, 10, 14, 15], [2, 3, 4, 18], [8, 9, 10], [30], [16, 17, 25], [16, 17, 23, 24, 25, 26, 27], [2, 3, 4, 8, 9, 10, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30], [6, 7, 12], [0, 1, 5, 6, 7, 12, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33], [2, 3, 4, 8, 9, 10, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28, 30], [31, 33], [24, 26, 27], [0, 1, 5, 20], [2, 3, 4, 8, 9, 10, 14, 15, 18, 19], [14]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1523


open D1523
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1523
noncomputable def D1399seed1_0 := weave 24 Bench.D1399.init Bench.D1523.init
theorem D1399v0 : Verified Wide16x1.dims Wide16x1.wires D1399seed1_0 0 D1399seed1_0 := start _ _ _
def D1399x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [48, 50, 59], [[48, 50, 59]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 59]]⟩,
  ⟨[(0, 3)], 1, [47, 55], [[47, 48, 55]]⟩,
  ⟨[(2, 4)], 1, [32, 36], [[32, 33, 36]]⟩,
  ⟨[(2, 4)], 2, [35, 38], [[35, 36, 39], [38, 39, 55]]⟩,
  ⟨[(0, 5)], 1, [30, 31], [[30, 31, 34]]⟩,
  ⟨[], 1, [27, 29], [[27, 29, 31]]⟩,
  ⟨[(1, 6)], 2, [28, 42], [[42, 44, 50], [28, 29, 44]]⟩,
  ⟨[(3, 7)], 1, [49, 56], [[47, 49, 56]]⟩,
  ⟨[], 1, [57, 60], [[56, 57, 60]]⟩,
  ⟨[], 1, [7, 8], [[7, 8, 60]]⟩,
  ⟨[(8, 10)], 1, [58, 61], [[57, 58, 61]]⟩,
  ⟨[(8, 10)], 2, [3, 5], [[4, 5, 61], [3, 4, 8]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [41], [[1, 2, 41]]⟩,
  ⟨[(8, 11)], 2, [40], [[40, 41, 58]]⟩,
  ⟨[(0, 10)], 2, [37], [[37, 38, 40]]⟩,
  ⟨[(3, 10)], 1, [43, 46], [[42, 43, 46]]⟩,
  ⟨[(7, 10)], 2, [51, 53], [[45, 46, 51], [45, 49, 53]]⟩,
  ⟨[(7, 11)], 1, [23, 24], [[23, 24, 43]]⟩,
  ⟨[(6, 12)], 2, [22, 25], [[22, 23, 26], [25, 26, 28]]⟩,
  ⟨[(7, 11), (9, 12)], 2, [6, 10], [[10, 11, 53], [6, 7, 11]]⟩,
  ⟨[], 1, [9, 13], [[9, 10, 13]]⟩,
  ⟨[(10, 12)], 2, [14, 54], [[51, 52, 54], [13, 14, 52]]⟩,
  ⟨[(6, 13)], 1, [20, 21], [[20, 21, 24]]⟩,
  ⟨[(6, 13)], 2, [17, 19], [[18, 19, 54], [17, 18, 21]]⟩,
  ⟨[(12, 13)], 2, [12, 15], [[15, 16, 19], [12, 14, 16]]⟩,
  ⟨[(0, 8), (1, 8), (2, 11), (3, 10), (4, 13), (5, 14), (6, 12), (7, 12), (8, 12), (10, 12), (11, 14), (12, 14)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [2, 41], [[1, 2, 41]]⟩,
  ⟨[], 1, [40, 55], [[40, 41, 55]]⟩,
  ⟨[(0, 2)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[(0, 2)], 2, [5, 52], [[5, 6, 57], [52, 55, 57]]⟩,
  ⟨[(2, 3)], 1, [4, 48], [[4, 5, 48]]⟩,
  ⟨[(2, 3)], 2, [51, 54], [[48, 51, 56], [52, 54, 56]]⟩,
  ⟨[], 0, [12, 13, 15], [[12, 13, 15]]⟩,
  ⟨[(6, 7)], 1, [9, 11], [[9, 11, 13]]⟩,
  ⟨[], 1, [10, 49], [[10, 11, 49]]⟩,
  ⟨[(6, 8)], 2, [16, 50], [[49, 50, 58], [15, 16, 58]]⟩,
  ⟨[(3, 8)], 2, [60], [[50, 51, 60]]⟩,
  ⟨[(4, 8)], 1, [53, 59], [[53, 54, 59]]⟩,
  ⟨[], 1, [43, 44], [[43, 44, 59]]⟩,
  ⟨[(4, 9)], 2, [42, 45], [[42, 44, 46], [45, 46, 60]]⟩,
  ⟨[(2, 9), (6, 10)], 2, [3, 7], [[3, 4, 8], [7, 8, 10]]⟩,
  ⟨[(3, 9), (6, 10)], 2, [17, 47], [[16, 17, 61], [45, 47, 61]]⟩,
  ⟨[(1, 10)], 1, [38, 39], [[38, 39, 40]]⟩,
  ⟨[(8, 10)], 2, [35, 37], [[35, 36, 39], [36, 37, 53]]⟩,
  ⟨[(9, 11)], 1, [14, 19], [[14, 17, 19]]⟩,
  ⟨[(1, 11)], 2, [18, 21], [[18, 19, 22], [21, 22, 47]]⟩,
  ⟨[(9, 12)], 1, [33, 34], [[33, 34, 37]]⟩,
  ⟨[(4, 12)], 2, [30, 31], [[31, 32, 43], [30, 32, 34]]⟩,
  ⟨[(9, 13)], 1, [20, 24], [[20, 21, 24]]⟩,
  ⟨[(2, 13)], 2, [23, 26], [[26, 27, 42], [23, 24, 27]]⟩,
  ⟨[(9, 13)], 2, [25, 28], [[28, 29, 31], [25, 26, 29]]⟩,
  ⟨[(1, 3), (2, 6), (3, 7), (4, 5), (5, 7), (6, 11), (7, 11), (8, 9), (9, 13), (10, 14), (11, 12), (13, 14)], 0, [], []⟩] cnv)))))))
theorem D1399ck3 : checkChunk Wide16x1.dims Wide16x1.wires D1399x3 3 D1399seed1_0 = true := by decide +kernel
theorem D1399v3 : Verified Wide16x1.dims Wide16x1.wires D1399seed1_0 3 D1399x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1399v0 D1399ck3
def D1399x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1399x3)))))
theorem D1399ck6 : checkChunk Wide16x1.dims Wide16x1.wires D1399x6 3 D1399x3 = true := by decide +kernel
theorem D1399v6 : Verified Wide16x1.dims Wide16x1.wires D1399seed1_0 6 D1399x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1399v3 D1399ck6
def D1399x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1399x6)))))
theorem D1399ck9 : checkChunk Wide16x1.dims Wide16x1.wires D1399x9 3 D1399x6 = true := by decide +kernel
theorem D1399v9 : Verified Wide16x1.dims Wide16x1.wires D1399seed1_0 9 D1399x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1399v6 D1399ck9
def D1399x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1399x9)))))
theorem D1399ck12 : checkChunk Wide16x1.dims Wide16x1.wires D1399x12 3 D1399x9 = true := by decide +kernel
theorem D1399v12 : Verified Wide16x1.dims Wide16x1.wires D1399seed1_0 12 D1399x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1399v9 D1399ck12
theorem D1399ck14 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 2 D1399x12 = true := by decide +kernel
theorem D1399v14 : Verified Wide16x1.dims Wide16x1.wires D1399seed1_0 14 (validMask Wide16x1.dims) := chunk_verified (n:=2) Wide16x1.good Wide16x1.perm D1399v12 D1399ck14
theorem D1399split1_0 : Full gs net Bench.D1399.init 14 ∧ Full gs net Bench.D1523.init 14 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D1399v14
theorem Bench.D1399.result : Certified Bench.D1399.D1399.patch 14 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1399.program_ok routing D1399split1_0.1
#print axioms Bench.D1399.result
theorem Bench.D1523.result : Certified Bench.D1523.D1523.patch 14 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1523.program_ok routing D1399split1_0.2
#print axioms Bench.D1523.result
