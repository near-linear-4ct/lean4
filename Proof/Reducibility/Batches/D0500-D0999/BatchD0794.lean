import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D0794
namespace D0794
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 26), (1, 2), (1, 24), (1, 26), (2, 3), (2, 23), (2, 24), (3, 4), (3, 23), (4, 5), (4, 19), (4, 23), (5, 6), (5, 18), (5, 19), (6, 7), (6, 18), (7, 8), (7, 18), (7, 20), (8, 9), (8, 20), (9, 10), (9, 17), (9, 20), (9, 22), (10, 11), (10, 22), (11, 12), (11, 21), (11, 22), (12, 13), (12, 21), (13, 14), (13, 16), (13, 21), (13, 25), (14, 15), (14, 25), (15, 25), (15, 26), (16, 17), (16, 19), (16, 21), (16, 23), (16, 24), (16, 25), (17, 18), (17, 19), (17, 20), (17, 21), (17, 22), (18, 19), (18, 20), (19, 23), (21, 22), (23, 24), (24, 25), (24, 26), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 42], [[1, 2, 42]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 60], [[4, 5, 60]]⟩,
  ⟨[(0, 2)], 2, [41, 59], [[59, 60, 61], [41, 42, 61]]⟩,
  ⟨[], 1, [47, 48], [[47, 48, 59]]⟩,
  ⟨[], 1, [36, 38], [[36, 38, 48]]⟩,
  ⟨[(4, 5)], 1, [37, 45], [[36, 37, 45]]⟩,
  ⟨[], 1, [43, 52], [[43, 45, 52]]⟩,
  ⟨[(6, 7)], 1, [44, 50], [[43, 44, 50]]⟩,
  ⟨[], 1, [49, 54], [[49, 50, 54]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 54]]⟩,
  ⟨[], 1, [11, 12], [[11, 12, 16]]⟩,
  ⟨[(7, 10)], 2, [13, 46], [[44, 46, 56], [12, 13, 56]]⟩,
  ⟨[(3, 10)], 2, [58], [[46, 47, 58]]⟩,
  ⟨[(0, 9)], 2, [3, 7], [[7, 8, 58], [3, 4, 8]]⟩,
  ⟨[(6, 10)], 1, [53, 57], [[52, 53, 57]]⟩,
  ⟨[(10, 11)], 1, [25, 27], [[25, 27, 53]]⟩,
  ⟨[(8, 12)], 2, [26, 55], [[25, 26, 51], [49, 51, 55]]⟩,
  ⟨[(2, 11), (4, 12)], 2, [35, 39], [[35, 38, 40], [39, 40, 41]]⟩,
  ⟨[(10, 12)], 1, [31, 32], [[31, 32, 57]]⟩,
  ⟨[(8, 12)], 2, [24, 28], [[24, 27, 29], [28, 29, 32]]⟩,
  ⟨[(5, 12), (8, 13)], 2, [30, 33], [[33, 34, 37], [30, 31, 34]]⟩,
  ⟨[(4, 13)], 1, [20, 21], [[20, 21, 55]]⟩,
  ⟨[(0, 14)], 2, [14, 17], [[17, 18, 20], [14, 15, 18]]⟩,
  ⟨[(0, 13), (2, 14)], 2, [19, 22], [[19, 21, 23], [22, 23, 26]]⟩,
  ⟨[(3, 13), (6, 14)], 2, [6, 9], [[6, 7, 10], [9, 10, 13]]⟩,
  ⟨[(0, 1), (1, 9), (2, 13), (3, 14), (4, 7), (5, 9), (6, 13), (7, 14), (8, 13), (10, 13), (11, 12), (12, 14), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[78673234505, 38423113, 35401, 4681, 2247241, 2437565001, 139086409, 137, 17, 284831664713, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [34], [], [], [19], [], [0], [], [], [0, 1], [], [], [23], [], [5], [], [4, 5], [], [], [2], [], [], [2, 3], [], [], [9], [], [], [9, 10], [], [8], [], [], [7, 8], [], [], [12], [12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [7, 8, 9, 10, 11, 16, 17, 27, 28], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 23, 24, 25, 26, 27, 28], [7, 8, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [29], [2, 3, 4, 5, 6, 14, 15], [2, 3, 4, 5, 6, 14, 15, 23, 24, 25], [2, 3, 14], [9, 10, 11, 16, 17], [16], [23, 24], [4, 5, 6], [0, 1, 22], [9, 10, 11], [18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30], [33, 34], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0794


open D0794
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0794
namespace Bench.D0795
namespace D0795
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 26), (1, 2), (1, 23), (1, 26), (2, 3), (2, 23), (3, 4), (3, 16), (3, 19), (3, 23), (4, 5), (4, 16), (5, 6), (5, 16), (5, 17), (6, 7), (6, 17), (7, 8), (7, 17), (7, 24), (7, 25), (8, 9), (8, 25), (9, 10), (9, 21), (9, 25), (10, 11), (10, 18), (10, 21), (11, 12), (11, 18), (12, 13), (12, 18), (12, 20), (13, 14), (13, 20), (13, 22), (14, 15), (14, 22), (15, 22), (15, 26), (16, 17), (16, 19), (16, 24), (17, 24), (18, 19), (18, 20), (18, 21), (19, 20), (19, 21), (19, 23), (19, 24), (20, 22), (20, 23), (20, 26), (21, 24), (21, 25), (22, 26), (23, 26), (24, 25)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [26, 27, 58], [[26, 27, 58]]⟩,
  ⟨[(0, 2)], 1, [25, 30], [[25, 26, 30]]⟩,
  ⟨[], 1, [29, 49], [[29, 30, 49]]⟩,
  ⟨[(0, 4)], 1, [57, 61], [[57, 58, 61]]⟩,
  ⟨[(0, 5)], 2, [47, 53], [[51, 53, 57], [47, 49, 51]]⟩,
  ⟨[], 1, [44, 45], [[44, 45, 53]]⟩,
  ⟨[(5, 6)], 1, [9, 10], [[9, 10, 44]]⟩,
  ⟨[], 1, [11, 52], [[10, 11, 52]]⟩,
  ⟨[(4, 7)], 2, [48, 55], [[50, 52, 55], [47, 48, 50]]⟩,
  ⟨[], 1, [56, 60], [[55, 56, 60]]⟩,
  ⟨[(8, 9)], 1, [54, 59], [[54, 56, 59]]⟩,
  ⟨[(9, 10)], 1, [37, 38], [[37, 38, 54]]⟩,
  ⟨[(7, 11)], 2, [33, 34], [[33, 35, 37], [34, 35, 48]]⟩,
  ⟨[(3, 10)], 2, [28, 31], [[28, 29, 32], [31, 32, 34]]⟩,
  ⟨[(4, 11)], 1, [6, 7], [[6, 7, 11]]⟩,
  ⟨[(8, 11)], 2, [3, 5], [[4, 5, 60], [3, 4, 7]]⟩,
  ⟨[(0, 12)], 1, [21, 22], [[21, 22, 61]]⟩,
  ⟨[(5, 13)], 2, [20, 43], [[43, 45, 46], [20, 21, 46]]⟩,
  ⟨[(1, 12), (5, 13)], 2, [19, 23], [[23, 24, 27], [19, 22, 24]]⟩,
  ⟨[(9, 13)], 1, [41, 42], [[41, 42, 59]]⟩,
  ⟨[(7, 14)], 2, [36, 39], [[39, 40, 41], [36, 38, 40]]⟩,
  ⟨[(7, 14)], 1, [2], [[1, 2, 42]]⟩,
  ⟨[(0, 13)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(6, 13)], 1, [8, 13], [[8, 9, 13]]⟩,
  ⟨[(5, 13)], 2, [12, 16], [[12, 13, 15], [15, 16, 43]]⟩,
  ⟨[(1, 13)], 2, [14, 17], [[17, 18, 20], [14, 16, 18]]⟩,
  ⟨[(0, 6), (1, 11), (2, 8), (3, 5), (4, 11), (5, 13), (6, 14), (7, 12), (8, 9), (12, 13), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 69961, 579490121, 1097, 36818276681, 76173641, 285926379849, 17, 2249033, 4346185, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [5], [], [16], [], [], [], [16, 17], [], [4], [], [2, 4], [], [], [1], [], [0, 1], [], [], [], [11], [], [], [10, 11], [], [], [34], [], [18], [], [18, 19], [], [], [20], [], [], [8], [7, 8], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [2, 3, 4], [28], [0, 1, 2, 3, 4, 12, 13], [0, 1, 13], [0, 1, 2, 3, 4, 10, 11, 12, 13, 14, 28, 29, 30, 31, 32, 33, 34, 35], [18, 19, 21], [33, 34], [0, 1, 2, 3, 4, 10, 11, 12, 13, 14, 18, 19, 21, 26, 28, 29, 30, 31, 32, 33, 34, 35], [0, 1, 2, 3, 4, 10, 11, 12, 13, 14, 28, 29, 30, 32, 35], [16, 17, 27], [0, 1, 2, 3, 4, 12, 13, 28, 29], [20, 22], [0, 1, 2, 3, 4, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [10, 11, 14, 32, 35], [10, 11, 35], [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [5, 15], [14]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0795


open D0795
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0795
noncomputable def D0794seed1_0 := weave 24 Bench.D0794.init Bench.D0795.init
theorem D0794v0 : Verified Wide16x1.dims Wide16x1.wires D0794seed1_0 0 D0794seed1_0 := start _ _ _
def D0794x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [2, 42], [[1, 2, 42]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 60], [[4, 5, 60]]⟩,
  ⟨[(0, 2)], 2, [41, 59], [[59, 60, 61], [41, 42, 61]]⟩,
  ⟨[], 1, [47, 48], [[47, 48, 59]]⟩,
  ⟨[], 1, [36, 38], [[36, 38, 48]]⟩,
  ⟨[(4, 5)], 1, [37, 45], [[36, 37, 45]]⟩,
  ⟨[], 1, [43, 52], [[43, 45, 52]]⟩,
  ⟨[(6, 7)], 1, [44, 50], [[43, 44, 50]]⟩,
  ⟨[], 1, [49, 54], [[49, 50, 54]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 54]]⟩,
  ⟨[], 1, [11, 12], [[11, 12, 16]]⟩,
  ⟨[(7, 10)], 2, [13, 46], [[44, 46, 56], [12, 13, 56]]⟩,
  ⟨[(3, 10)], 2, [58], [[46, 47, 58]]⟩,
  ⟨[(0, 9)], 2, [3, 7], [[7, 8, 58], [3, 4, 8]]⟩,
  ⟨[(6, 10)], 1, [53, 57], [[52, 53, 57]]⟩,
  ⟨[(10, 11)], 1, [25, 27], [[25, 27, 53]]⟩,
  ⟨[(8, 12)], 2, [26, 55], [[25, 26, 51], [49, 51, 55]]⟩,
  ⟨[(2, 11), (4, 12)], 2, [35, 39], [[35, 38, 40], [39, 40, 41]]⟩,
  ⟨[(10, 12)], 1, [31, 32], [[31, 32, 57]]⟩,
  ⟨[(8, 12)], 2, [24, 28], [[24, 27, 29], [28, 29, 32]]⟩,
  ⟨[(5, 12), (8, 13)], 2, [30, 33], [[33, 34, 37], [30, 31, 34]]⟩,
  ⟨[(4, 13)], 1, [20, 21], [[20, 21, 55]]⟩,
  ⟨[(0, 14)], 2, [14, 17], [[17, 18, 20], [14, 15, 18]]⟩,
  ⟨[(0, 13), (2, 14)], 2, [19, 22], [[19, 21, 23], [22, 23, 26]]⟩,
  ⟨[(3, 13), (6, 14)], 2, [6, 9], [[6, 7, 10], [9, 10, 13]]⟩,
  ⟨[(0, 1), (1, 9), (2, 13), (3, 14), (4, 7), (5, 9), (6, 13), (7, 14), (8, 13), (10, 13), (11, 12), (12, 14), (13, 14)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [26, 27, 58], [[26, 27, 58]]⟩,
  ⟨[(0, 2)], 1, [25, 30], [[25, 26, 30]]⟩,
  ⟨[], 1, [29, 49], [[29, 30, 49]]⟩,
  ⟨[(0, 4)], 1, [57, 61], [[57, 58, 61]]⟩,
  ⟨[(0, 5)], 2, [47, 53], [[51, 53, 57], [47, 49, 51]]⟩,
  ⟨[], 1, [44, 45], [[44, 45, 53]]⟩,
  ⟨[(5, 6)], 1, [9, 10], [[9, 10, 44]]⟩,
  ⟨[], 1, [11, 52], [[10, 11, 52]]⟩,
  ⟨[(4, 7)], 2, [48, 55], [[50, 52, 55], [47, 48, 50]]⟩,
  ⟨[], 1, [56, 60], [[55, 56, 60]]⟩,
  ⟨[(8, 9)], 1, [54, 59], [[54, 56, 59]]⟩,
  ⟨[(9, 10)], 1, [37, 38], [[37, 38, 54]]⟩,
  ⟨[(7, 11)], 2, [33, 34], [[33, 35, 37], [34, 35, 48]]⟩,
  ⟨[(3, 10)], 2, [28, 31], [[28, 29, 32], [31, 32, 34]]⟩,
  ⟨[(4, 11)], 1, [6, 7], [[6, 7, 11]]⟩,
  ⟨[(8, 11)], 2, [3, 5], [[4, 5, 60], [3, 4, 7]]⟩,
  ⟨[(0, 12)], 1, [21, 22], [[21, 22, 61]]⟩,
  ⟨[(5, 13)], 2, [20, 43], [[43, 45, 46], [20, 21, 46]]⟩,
  ⟨[(1, 12), (5, 13)], 2, [19, 23], [[23, 24, 27], [19, 22, 24]]⟩,
  ⟨[(9, 13)], 1, [41, 42], [[41, 42, 59]]⟩,
  ⟨[(7, 14)], 2, [36, 39], [[39, 40, 41], [36, 38, 40]]⟩,
  ⟨[(7, 14)], 1, [2], [[1, 2, 42]]⟩,
  ⟨[(0, 13)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(6, 13)], 1, [8, 13], [[8, 9, 13]]⟩,
  ⟨[(5, 13)], 2, [12, 16], [[12, 13, 15], [15, 16, 43]]⟩,
  ⟨[(1, 13)], 2, [14, 17], [[17, 18, 20], [14, 16, 18]]⟩,
  ⟨[(0, 6), (1, 11), (2, 8), (3, 5), (4, 11), (5, 13), (6, 14), (7, 12), (8, 9), (12, 13), (13, 14)], 0, [], []⟩] cnv)))))))
theorem D0794ck3 : checkChunk Wide16x1.dims Wide16x1.wires D0794x3 3 D0794seed1_0 = true := by decide +kernel
theorem D0794v3 : Verified Wide16x1.dims Wide16x1.wires D0794seed1_0 3 D0794x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D0794v0 D0794ck3
def D0794x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D0794x3)))))
theorem D0794ck6 : checkChunk Wide16x1.dims Wide16x1.wires D0794x6 3 D0794x3 = true := by decide +kernel
theorem D0794v6 : Verified Wide16x1.dims Wide16x1.wires D0794seed1_0 6 D0794x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D0794v3 D0794ck6
def D0794x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D0794x6)))))
theorem D0794ck9 : checkChunk Wide16x1.dims Wide16x1.wires D0794x9 3 D0794x6 = true := by decide +kernel
theorem D0794v9 : Verified Wide16x1.dims Wide16x1.wires D0794seed1_0 9 D0794x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D0794v6 D0794ck9
def D0794x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D0794x9)))))
theorem D0794ck12 : checkChunk Wide16x1.dims Wide16x1.wires D0794x12 3 D0794x9 = true := by decide +kernel
theorem D0794v12 : Verified Wide16x1.dims Wide16x1.wires D0794seed1_0 12 D0794x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D0794v9 D0794ck12
def D0794x15 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D0794x12)))))
theorem D0794ck15 : checkChunk Wide16x1.dims Wide16x1.wires D0794x15 3 D0794x12 = true := by decide +kernel
theorem D0794v15 : Verified Wide16x1.dims Wide16x1.wires D0794seed1_0 15 D0794x15 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D0794v12 D0794ck15
theorem D0794ck16 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 1 D0794x15 = true := by decide +kernel
theorem D0794v16 : Verified Wide16x1.dims Wide16x1.wires D0794seed1_0 16 (validMask Wide16x1.dims) := chunk_verified (n:=1) Wide16x1.good Wide16x1.perm D0794v15 D0794ck16
theorem D0794split1_0 : Full gs net Bench.D0794.init 16 ∧ Full gs net Bench.D0795.init 16 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D0794v16
theorem Bench.D0794.result : Certified Bench.D0794.D0794.patch 16 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0794.program_ok routing D0794split1_0.1
#print axioms Bench.D0794.result
theorem Bench.D0795.result : Certified Bench.D0795.D0795.patch 16 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0795.program_ok routing D0794split1_0.2
#print axioms Bench.D0795.result
