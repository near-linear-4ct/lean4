import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D4563
namespace D4563
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 25), (1, 2), (1, 23), (1, 25), (2, 3), (2, 23), (3, 4), (3, 19), (3, 20), (3, 23), (4, 5), (4, 19), (5, 6), (5, 19), (5, 22), (6, 7), (6, 22), (7, 8), (7, 22), (7, 24), (8, 9), (8, 24), (9, 10), (9, 17), (9, 18), (9, 24), (10, 11), (10, 17), (11, 12), (11, 16), (11, 17), (12, 13), (12, 16), (12, 21), (13, 14), (13, 21), (13, 26), (14, 15), (14, 26), (15, 25), (15, 26), (16, 17), (16, 18), (16, 19), (16, 20), (16, 21), (17, 18), (18, 19), (18, 22), (18, 24), (19, 20), (19, 22), (20, 21), (20, 23), (21, 23), (21, 25), (21, 26), (22, 24), (23, 25), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 4, 7], [[3, 4, 7]]⟩,
  ⟨[], 1, [6, 11], [[6, 7, 11]]⟩,
  ⟨[(1, 3)], 1, [5, 60], [[4, 5, 60]]⟩,
  ⟨[], 1, [56, 57], [[56, 57, 60]]⟩,
  ⟨[(1, 5)], 2, [10, 54], [[54, 55, 56], [10, 11, 55]]⟩,
  ⟨[(3, 5)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [41], [[1, 2, 41]]⟩,
  ⟨[(1, 5)], 2, [42, 58], [[57, 58, 61], [41, 42, 61]]⟩,
  ⟨[(3, 6)], 1, [46, 47], [[46, 47, 54]]⟩,
  ⟨[], 1, [34, 35], [[34, 35, 47]]⟩,
  ⟨[(6, 8)], 1, [45, 52], [[45, 46, 52]]⟩,
  ⟨[(8, 9)], 1, [44, 49], [[44, 45, 49]]⟩,
  ⟨[(9, 10)], 1, [43, 48], [[43, 44, 48]]⟩,
  ⟨[(7, 11)], 2, [30, 32], [[30, 31, 34], [31, 32, 43]]⟩,
  ⟨[], 1, [28, 29], [[28, 29, 32]]⟩,
  ⟨[(7, 11)], 2, [24, 26], [[24, 25, 29], [25, 26, 48]]⟩,
  ⟨[], 1, [27, 51], [[26, 27, 51]]⟩,
  ⟨[(9, 12)], 2, [53, 59], [[50, 51, 59], [49, 50, 53]]⟩,
  ⟨[(3, 12), (6, 13)], 2, [33, 38], [[33, 35, 37], [37, 38, 58]]⟩,
  ⟨[(4, 12), (8, 13)], 2, [9], [[9, 10, 52]]⟩,
  ⟨[(3, 12)], 1, [15, 16], [[15, 16, 53]]⟩,
  ⟨[(3, 13)], 2, [8, 12], [[12, 13, 15], [8, 9, 13]]⟩,
  ⟨[(5, 12), (8, 13)], 2, [36, 39], [[36, 38, 40], [39, 40, 42]]⟩,
  ⟨[(6, 13)], 1, [20, 21], [[20, 21, 59]]⟩,
  ⟨[(3, 14)], 2, [14, 17], [[17, 18, 20], [14, 16, 18]]⟩,
  ⟨[(3, 13), (9, 14)], 2, [19, 22], [[22, 23, 27], [19, 21, 23]]⟩,
  ⟨[(0, 1), (3, 5), (4, 8), (6, 9), (7, 13), (8, 14), (9, 11), (10, 13), (11, 13), (12, 14), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2437566793, 38424905, 71979337, 585, 1097, 35723563337, 69961, 17, 2249033, 4, 284831666505],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [29], [], [35], [], [], [], [34, 35], [], [8], [], [7, 8], [], [], [3], [], [2, 3], [], [], [1], [], [], [], [0, 1], [], [16], [], [], [16, 18], [], [19], [], [], [11], [], [], [5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35], [5, 6], [16, 18, 20], [16, 17, 18, 20, 21], [0, 1, 2, 3, 4, 7, 8, 9, 13, 14, 15, 16, 17, 18, 20, 21, 22], [0, 1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23], [19, 24], [17], [0, 1, 2, 3, 4, 7, 8, 9, 13, 14, 15], [0, 1, 2, 3, 4, 13, 15], [0, 1, 15], [10], [7, 8, 9], [0, 1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [31, 34, 35], [0, 1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 30, 31, 34, 35], [0, 1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 29, 30, 31, 32, 33, 34, 35], [11, 12], [2, 3, 4], [29, 33], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30, 31, 32, 33, 34, 35]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4563


open D4563
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D4563
namespace Bench.D4566
namespace D4566
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 25), (0, 26), (1, 2), (1, 26), (2, 3), (2, 20), (2, 23), (2, 26), (3, 4), (3, 20), (4, 5), (4, 17), (4, 20), (5, 6), (5, 16), (5, 17), (6, 7), (6, 16), (7, 8), (7, 16), (7, 22), (8, 9), (8, 22), (9, 10), (9, 21), (9, 22), (10, 11), (10, 18), (10, 21), (11, 12), (11, 18), (11, 19), (12, 13), (12, 19), (12, 24), (13, 14), (13, 24), (14, 15), (14, 24), (14, 25), (15, 25), (16, 17), (16, 18), (16, 21), (16, 22), (17, 18), (17, 19), (17, 20), (17, 23), (18, 19), (18, 21), (19, 23), (19, 24), (20, 23), (21, 22), (23, 24), (23, 25), (23, 26), (24, 25), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [32, 33, 51], [[32, 33, 51]]⟩,
  ⟨[], 1, [47, 48], [[47, 48, 51]]⟩,
  ⟨[(2, 3)], 1, [43, 44], [[43, 44, 47]]⟩,
  ⟨[(0, 4)], 1, [28, 29], [[28, 29, 32]]⟩,
  ⟨[(0, 4)], 2, [30, 45], [[44, 45, 52], [29, 30, 52]]⟩,
  ⟨[(2, 5)], 1, [50, 53], [[48, 50, 53]]⟩,
  ⟨[(5, 6)], 1, [49, 55], [[49, 50, 55]]⟩,
  ⟨[(6, 7)], 1, [13, 14], [[13, 14, 49]]⟩,
  ⟨[(3, 8)], 2, [12, 16], [[12, 13, 17], [16, 17, 43]]⟩,
  ⟨[(1, 8)], 1, [31, 35], [[31, 33, 35]]⟩,
  ⟨[(5, 8)], 2, [36, 57], [[35, 36, 54], [53, 54, 57]]⟩,
  ⟨[(8, 9)], 1, [34, 38], [[34, 36, 38]]⟩,
  ⟨[], 1, [37, 40], [[37, 38, 40]]⟩,
  ⟨[(8, 10)], 2, [41, 58], [[57, 58, 60], [40, 41, 60]]⟩,
  ⟨[], 1, [59, 61], [[58, 59, 61]]⟩,
  ⟨[(6, 12)], 2, [7, 9], [[8, 9, 59], [7, 8, 55]]⟩,
  ⟨[(3, 12)], 2, [6, 10], [[10, 11, 14], [6, 7, 11]]⟩,
  ⟨[(10, 12)], 1, [39, 42], [[39, 41, 42]]⟩,
  ⟨[], 1, [2], [[1, 2, 42]]⟩,
  ⟨[(6, 12)], 2, [3], [[2, 3, 61]]⟩,
  ⟨[(2, 12)], 1, [46, 56], [[45, 46, 56]]⟩,
  ⟨[(4, 12)], 2, [25, 27], [[26, 27, 56], [25, 26, 30]]⟩,
  ⟨[(4, 13)], 1, [21, 22], [[21, 22, 46]]⟩,
  ⟨[(1, 14)], 2, [15, 18], [[18, 19, 21], [15, 16, 19]]⟩,
  ⟨[(2, 13), (3, 14)], 2, [0, 4], [[0, 3, 5], [4, 5, 9]]⟩,
  ⟨[(1, 13), (4, 14)], 2, [20, 23], [[23, 24, 27], [20, 22, 24]]⟩,
  ⟨[(0, 1), (1, 4), (2, 11), (3, 10), (4, 7), (5, 11), (6, 10), (7, 13), (8, 14), (9, 12), (10, 13), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[70737, 9297, 580162641, 8901661777, 145, 76846161, 4494417, 273, 71178687569, 4, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [2], [], [], [], [2, 3], [], [14], [], [], [13, 14], [], [], [25], [], [5], [], [4, 5], [], [], [1], [], [], [0, 1], [], [], [8], [], [32], [], [], [24], [], [], [21], [], [20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [25, 26], [0, 1, 4, 5, 6, 7, 8, 9, 30, 31], [0, 1, 4, 5, 6, 7, 9], [4, 5, 6], [0, 1, 4, 5, 6, 7, 8, 9, 25, 26, 30, 31, 33], [0, 1, 4, 5, 6, 7, 8, 9, 25, 26, 30, 31, 32, 33, 34, 35], [13, 14, 27], [13, 14, 16, 27, 28], [32, 35], [8, 31], [0, 1, 4, 5, 6, 7, 8, 9, 13, 14, 16, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [22, 24], [16], [0, 1, 7], [0, 1, 4, 5, 6, 7, 8, 9, 13, 14, 16, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [2, 3, 10, 15, 17], [2, 3, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [10]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4566


open D4566
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D4566
noncomputable def D4563seed1_0 := weave 24 Bench.D4563.init Bench.D4566.init
theorem D4563v0 : Verified Wide16x1.dims Wide16x1.wires D4563seed1_0 0 D4563seed1_0 := start _ _ _
def D4563x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [3, 4, 7], [[3, 4, 7]]⟩,
  ⟨[], 1, [6, 11], [[6, 7, 11]]⟩,
  ⟨[(1, 3)], 1, [5, 60], [[4, 5, 60]]⟩,
  ⟨[], 1, [56, 57], [[56, 57, 60]]⟩,
  ⟨[(1, 5)], 2, [10, 54], [[54, 55, 56], [10, 11, 55]]⟩,
  ⟨[(3, 5)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [41], [[1, 2, 41]]⟩,
  ⟨[(1, 5)], 2, [42, 58], [[57, 58, 61], [41, 42, 61]]⟩,
  ⟨[(3, 6)], 1, [46, 47], [[46, 47, 54]]⟩,
  ⟨[], 1, [34, 35], [[34, 35, 47]]⟩,
  ⟨[(6, 8)], 1, [45, 52], [[45, 46, 52]]⟩,
  ⟨[(8, 9)], 1, [44, 49], [[44, 45, 49]]⟩,
  ⟨[(9, 10)], 1, [43, 48], [[43, 44, 48]]⟩,
  ⟨[(7, 11)], 2, [30, 32], [[30, 31, 34], [31, 32, 43]]⟩,
  ⟨[], 1, [28, 29], [[28, 29, 32]]⟩,
  ⟨[(7, 11)], 2, [24, 26], [[24, 25, 29], [25, 26, 48]]⟩,
  ⟨[], 1, [27, 51], [[26, 27, 51]]⟩,
  ⟨[(9, 12)], 2, [53, 59], [[50, 51, 59], [49, 50, 53]]⟩,
  ⟨[(3, 12), (6, 13)], 2, [33, 38], [[33, 35, 37], [37, 38, 58]]⟩,
  ⟨[(4, 12), (8, 13)], 2, [9], [[9, 10, 52]]⟩,
  ⟨[(3, 12)], 1, [15, 16], [[15, 16, 53]]⟩,
  ⟨[(3, 13)], 2, [8, 12], [[12, 13, 15], [8, 9, 13]]⟩,
  ⟨[(5, 12), (8, 13)], 2, [36, 39], [[36, 38, 40], [39, 40, 42]]⟩,
  ⟨[(6, 13)], 1, [20, 21], [[20, 21, 59]]⟩,
  ⟨[(3, 14)], 2, [14, 17], [[17, 18, 20], [14, 16, 18]]⟩,
  ⟨[(3, 13), (9, 14)], 2, [19, 22], [[22, 23, 27], [19, 21, 23]]⟩,
  ⟨[(0, 1), (3, 5), (4, 8), (6, 9), (7, 13), (8, 14), (9, 11), (10, 13), (11, 13), (12, 14), (13, 14)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [32, 33, 51], [[32, 33, 51]]⟩,
  ⟨[], 1, [47, 48], [[47, 48, 51]]⟩,
  ⟨[(2, 3)], 1, [43, 44], [[43, 44, 47]]⟩,
  ⟨[(0, 4)], 1, [28, 29], [[28, 29, 32]]⟩,
  ⟨[(0, 4)], 2, [30, 45], [[44, 45, 52], [29, 30, 52]]⟩,
  ⟨[(2, 5)], 1, [50, 53], [[48, 50, 53]]⟩,
  ⟨[(5, 6)], 1, [49, 55], [[49, 50, 55]]⟩,
  ⟨[(6, 7)], 1, [13, 14], [[13, 14, 49]]⟩,
  ⟨[(3, 8)], 2, [12, 16], [[12, 13, 17], [16, 17, 43]]⟩,
  ⟨[(1, 8)], 1, [31, 35], [[31, 33, 35]]⟩,
  ⟨[(5, 8)], 2, [36, 57], [[35, 36, 54], [53, 54, 57]]⟩,
  ⟨[(8, 9)], 1, [34, 38], [[34, 36, 38]]⟩,
  ⟨[], 1, [37, 40], [[37, 38, 40]]⟩,
  ⟨[(8, 10)], 2, [41, 58], [[57, 58, 60], [40, 41, 60]]⟩,
  ⟨[], 1, [59, 61], [[58, 59, 61]]⟩,
  ⟨[(6, 12)], 2, [7, 9], [[8, 9, 59], [7, 8, 55]]⟩,
  ⟨[(3, 12)], 2, [6, 10], [[10, 11, 14], [6, 7, 11]]⟩,
  ⟨[(10, 12)], 1, [39, 42], [[39, 41, 42]]⟩,
  ⟨[], 1, [2], [[1, 2, 42]]⟩,
  ⟨[(6, 12)], 2, [3], [[2, 3, 61]]⟩,
  ⟨[(2, 12)], 1, [46, 56], [[45, 46, 56]]⟩,
  ⟨[(4, 12)], 2, [25, 27], [[26, 27, 56], [25, 26, 30]]⟩,
  ⟨[(4, 13)], 1, [21, 22], [[21, 22, 46]]⟩,
  ⟨[(1, 14)], 2, [15, 18], [[18, 19, 21], [15, 16, 19]]⟩,
  ⟨[(2, 13), (3, 14)], 2, [0, 4], [[0, 3, 5], [4, 5, 9]]⟩,
  ⟨[(1, 13), (4, 14)], 2, [20, 23], [[23, 24, 27], [20, 22, 24]]⟩,
  ⟨[(0, 1), (1, 4), (2, 11), (3, 10), (4, 7), (5, 11), (6, 10), (7, 13), (8, 14), (9, 12), (10, 13), (13, 14)], 0, [], []⟩] cnv)))))))
theorem D4563ck3 : checkChunk Wide16x1.dims Wide16x1.wires D4563x3 3 D4563seed1_0 = true := by decide +kernel
theorem D4563v3 : Verified Wide16x1.dims Wide16x1.wires D4563seed1_0 3 D4563x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4563v0 D4563ck3
def D4563x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D4563x3)))))
theorem D4563ck6 : checkChunk Wide16x1.dims Wide16x1.wires D4563x6 3 D4563x3 = true := by decide +kernel
theorem D4563v6 : Verified Wide16x1.dims Wide16x1.wires D4563seed1_0 6 D4563x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4563v3 D4563ck6
def D4563x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D4563x6)))))
theorem D4563ck9 : checkChunk Wide16x1.dims Wide16x1.wires D4563x9 3 D4563x6 = true := by decide +kernel
theorem D4563v9 : Verified Wide16x1.dims Wide16x1.wires D4563seed1_0 9 D4563x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4563v6 D4563ck9
def D4563x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D4563x9)))))
theorem D4563ck12 : checkChunk Wide16x1.dims Wide16x1.wires D4563x12 3 D4563x9 = true := by decide +kernel
theorem D4563v12 : Verified Wide16x1.dims Wide16x1.wires D4563seed1_0 12 D4563x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4563v9 D4563ck12
def D4563x15 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D4563x12)))))
theorem D4563ck15 : checkChunk Wide16x1.dims Wide16x1.wires D4563x15 3 D4563x12 = true := by decide +kernel
theorem D4563v15 : Verified Wide16x1.dims Wide16x1.wires D4563seed1_0 15 D4563x15 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4563v12 D4563ck15
theorem D4563ck16 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 1 D4563x15 = true := by decide +kernel
theorem D4563v16 : Verified Wide16x1.dims Wide16x1.wires D4563seed1_0 16 (validMask Wide16x1.dims) := chunk_verified (n:=1) Wide16x1.good Wide16x1.perm D4563v15 D4563ck16
theorem D4563split1_0 : Full gs net Bench.D4563.init 16 ∧ Full gs net Bench.D4566.init 16 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D4563v16
theorem Bench.D4563.result : Certified Bench.D4563.D4563.patch 16 :=
  DFlat.Cache.certify LocalDB.valid Bench.D4563.program_ok routing D4563split1_0.1
#print axioms Bench.D4563.result
theorem Bench.D4566.result : Certified Bench.D4566.D4566.patch 16 :=
  DFlat.Cache.certify LocalDB.valid Bench.D4566.program_ok routing D4563split1_0.2
#print axioms Bench.D4566.result
