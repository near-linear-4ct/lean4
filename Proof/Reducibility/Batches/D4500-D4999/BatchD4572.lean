import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D4572
namespace D4572
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 25), (1, 2), (1, 21), (1, 22), (1, 25), (2, 3), (2, 21), (3, 4), (3, 20), (3, 21), (4, 5), (4, 20), (5, 6), (5, 19), (5, 20), (6, 7), (6, 19), (7, 8), (7, 19), (7, 23), (8, 9), (8, 23), (9, 10), (9, 18), (9, 23), (10, 11), (10, 16), (10, 17), (10, 18), (11, 12), (11, 17), (11, 24), (12, 13), (12, 24), (13, 14), (13, 24), (13, 26), (14, 15), (14, 26), (15, 25), (15, 26), (16, 17), (16, 18), (16, 19), (16, 20), (16, 21), (16, 22), (17, 22), (17, 24), (18, 19), (18, 23), (19, 20), (19, 23), (20, 21), (21, 22), (22, 24), (22, 25), (22, 26), (24, 26), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [49, 50, 57], [[49, 50, 57]]⟩,
  ⟨[(0, 2)], 1, [43, 48], [[43, 48, 49]]⟩,
  ⟨[(2, 3)], 1, [28, 29], [[28, 29, 43]]⟩,
  ⟨[(1, 3)], 2, [27, 33], [[27, 29, 32], [32, 33, 50]]⟩,
  ⟨[(0, 4)], 1, [59, 60], [[57, 59, 60]]⟩,
  ⟨[], 1, [37, 38], [[37, 38, 60]]⟩,
  ⟨[(0, 6)], 2, [31, 34], [[34, 35, 37], [31, 33, 35]]⟩,
  ⟨[(0, 6)], 1, [36, 40], [[36, 38, 40]]⟩,
  ⟨[(4, 7)], 1, [58, 61], [[58, 59, 61]]⟩,
  ⟨[(4, 7)], 2, [39, 41], [[39, 40, 42], [41, 42, 61]]⟩,
  ⟨[(4, 8)], 1, [5, 6], [[5, 6, 58]]⟩,
  ⟨[(2, 9)], 2, [4, 47], [[47, 48, 56], [4, 5, 56]]⟩,
  ⟨[(4, 9)], 1, [2], [[1, 2, 41]]⟩,
  ⟨[(2, 8)], 2, [0], [[0, 2, 6]]⟩,
  ⟨[(4, 8)], 1, [46, 55], [[46, 47, 55]]⟩,
  ⟨[(8, 9)], 1, [45, 53], [[45, 46, 53]]⟩,
  ⟨[(1, 10)], 2, [30, 51], [[44, 45, 51], [28, 30, 44]]⟩,
  ⟨[(9, 10)], 1, [24, 25], [[24, 25, 30]]⟩,
  ⟨[(9, 10)], 2, [26, 54], [[25, 26, 52], [51, 52, 54]]⟩,
  ⟨[], 1, [20, 21], [[20, 21, 54]]⟩,
  ⟨[(11, 12)], 1, [17, 18], [[17, 18, 20]]⟩,
  ⟨[(1, 12)], 2, [14, 16], [[14, 15, 18], [15, 16, 53]]⟩,
  ⟨[(10, 12), (11, 13)], 2, [19, 22], [[22, 23, 26], [19, 21, 23]]⟩,
  ⟨[(2, 13)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(8, 13)], 2, [7, 10], [[10, 11, 55], [7, 8, 11]]⟩,
  ⟨[(11, 13)], 2, [9, 12], [[9, 10, 13], [12, 13, 16]]⟩,
  ⟨[(0, 4), (1, 8), (2, 11), (3, 13), (4, 14), (5, 10), (6, 8), (7, 12), (8, 11), (10, 13), (11, 13), (12, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[290083465, 558518921, 38425225, 37513, 1161, 17, 33, 2249353, 8745800329, 4, 294361125513],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [], [18], [], [4], [], [], [3, 4], [], [0], [], [], [0, 1], [], [7], [], [7, 9], [], [], [6], [], [], [5, 6], [], [], [], [13], [], [31], [], [], [28], [], [27, 28], [], [], [26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [23, 26], [33], [13, 15], [5, 6, 7, 9, 10, 11, 12, 13, 14, 15], [0, 1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 33, 34], [31, 32], [5, 6, 7, 9, 10, 11, 12], [5, 6, 11], [0, 1, 8], [7, 9, 10], [2, 3, 4], [21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 31, 32, 33, 34, 35], [18, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 27, 28, 29, 30, 31, 32, 33, 34, 35], [27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4572


open D4572
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D4572
namespace Bench.D4574
namespace D4574
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 25), (1, 2), (1, 20), (1, 21), (1, 25), (2, 3), (2, 20), (2, 24), (3, 4), (3, 24), (4, 5), (4, 22), (4, 24), (5, 6), (5, 22), (6, 7), (6, 19), (6, 22), (7, 8), (7, 19), (8, 9), (8, 16), (8, 19), (9, 10), (9, 16), (9, 18), (10, 11), (10, 18), (11, 12), (11, 17), (11, 18), (11, 23), (12, 13), (12, 23), (13, 14), (13, 23), (13, 26), (14, 15), (14, 26), (15, 25), (15, 26), (16, 17), (16, 18), (16, 19), (16, 20), (16, 21), (17, 18), (17, 21), (17, 23), (19, 20), (19, 22), (20, 21), (20, 22), (20, 24), (21, 23), (21, 25), (21, 26), (22, 24), (23, 26), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [43, 47, 49], [[43, 47, 49]]⟩,
  ⟨[(1, 2)], 1, [46, 53], [[46, 47, 53]]⟩,
  ⟨[(1, 3)], 1, [50, 56], [[49, 50, 56]]⟩,
  ⟨[], 1, [58, 60], [[56, 58, 60]]⟩,
  ⟨[(1, 5)], 1, [4, 5], [[4, 5, 53]]⟩,
  ⟨[(4, 5)], 2, [6, 61], [[57, 58, 61], [5, 6, 57]]⟩,
  ⟨[(0, 6)], 1, [44, 48], [[43, 44, 48]]⟩,
  ⟨[(3, 6)], 2, [32, 33], [[31, 32, 48], [31, 33, 50]]⟩,
  ⟨[(0, 7)], 1, [41, 42], [[41, 42, 61]]⟩,
  ⟨[(7, 8)], 1, [2], [[1, 2, 41]]⟩,
  ⟨[(5, 7)], 2, [0], [[0, 2, 6]]⟩,
  ⟨[(0, 7)], 1, [30, 35], [[30, 33, 35]]⟩,
  ⟨[(1, 7)], 2, [34, 38], [[37, 38, 60], [34, 35, 37]]⟩,
  ⟨[(4, 8)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[], 1, [9, 55], [[8, 9, 55]]⟩,
  ⟨[], 1, [54, 59], [[54, 55, 59]]⟩,
  ⟨[(2, 11)], 2, [45, 52], [[51, 52, 54], [45, 46, 51]]⟩,
  ⟨[(10, 11)], 1, [23, 24], [[23, 24, 45]]⟩,
  ⟨[(3, 12)], 2, [22, 27], [[22, 23, 26], [26, 27, 44]]⟩,
  ⟨[(3, 12)], 1, [20, 21], [[20, 21, 24]]⟩,
  ⟨[(10, 12)], 2, [17, 19], [[17, 18, 21], [18, 19, 52]]⟩,
  ⟨[(3, 12), (6, 13)], 2, [25, 28], [[28, 29, 32], [25, 27, 29]]⟩,
  ⟨[(4, 12), (5, 13)], 2, [36, 39], [[36, 38, 40], [39, 40, 42]]⟩,
  ⟨[(6, 13)], 1, [15, 16], [[15, 16, 19]]⟩,
  ⟨[(2, 13)], 2, [12, 14], [[12, 13, 16], [13, 14, 59]]⟩,
  ⟨[(9, 13)], 2, [7, 10], [[10, 11, 14], [7, 9, 11]]⟩,
  ⟨[(1, 8), (2, 13), (3, 14), (4, 9), (5, 13), (6, 14), (7, 10), (8, 11), (10, 13), (12, 13)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9606281, 2454885513, 139629705, 300169, 17, 33, 9353, 8897336457, 521, 4, 293438919817],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [], [23], [], [19], [], [], [1], [], [], [0, 1], [], [2], [], [], [2, 4], [], [9], [], [], [9, 11], [], [12], [], [], [8], [], [], [7, 8], [], [], [22], [], [21, 22], [], [], [5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [5, 6], [7, 8, 12, 13, 26, 28], [12, 13], [9, 11, 14], [0, 1, 2, 3, 4, 9, 10, 11, 14, 15, 16, 17, 18, 19], [0, 1, 2, 3, 4, 9, 10, 11, 14, 15, 16, 17, 18, 19, 31, 34], [7, 8, 26], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 26, 28, 31, 34, 35], [27], [0, 1, 2, 3, 4, 10, 15, 17, 18, 19], [2, 4, 10], [31], [0, 1, 3, 17, 18, 19], [18, 19], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 26, 27, 28, 31, 33, 34, 35], [23, 30], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 26, 27, 28, 31, 32, 33, 34, 35], [0, 1, 3], [20, 21, 22], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4574


open D4574
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D4574
noncomputable def D4572seed1_0 := weave 24 Bench.D4572.init Bench.D4574.init
theorem D4572v0 : Verified Wide16x1.dims Wide16x1.wires D4572seed1_0 0 D4572seed1_0 := start _ _ _
def D4572x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [49, 50, 57], [[49, 50, 57]]⟩,
  ⟨[(0, 2)], 1, [43, 48], [[43, 48, 49]]⟩,
  ⟨[(2, 3)], 1, [28, 29], [[28, 29, 43]]⟩,
  ⟨[(1, 3)], 2, [27, 33], [[27, 29, 32], [32, 33, 50]]⟩,
  ⟨[(0, 4)], 1, [59, 60], [[57, 59, 60]]⟩,
  ⟨[], 1, [37, 38], [[37, 38, 60]]⟩,
  ⟨[(0, 6)], 2, [31, 34], [[34, 35, 37], [31, 33, 35]]⟩,
  ⟨[(0, 6)], 1, [36, 40], [[36, 38, 40]]⟩,
  ⟨[(4, 7)], 1, [58, 61], [[58, 59, 61]]⟩,
  ⟨[(4, 7)], 2, [39, 41], [[39, 40, 42], [41, 42, 61]]⟩,
  ⟨[(4, 8)], 1, [5, 6], [[5, 6, 58]]⟩,
  ⟨[(2, 9)], 2, [4, 47], [[47, 48, 56], [4, 5, 56]]⟩,
  ⟨[(4, 9)], 1, [2], [[1, 2, 41]]⟩,
  ⟨[(2, 8)], 2, [0], [[0, 2, 6]]⟩,
  ⟨[(4, 8)], 1, [46, 55], [[46, 47, 55]]⟩,
  ⟨[(8, 9)], 1, [45, 53], [[45, 46, 53]]⟩,
  ⟨[(1, 10)], 2, [30, 51], [[44, 45, 51], [28, 30, 44]]⟩,
  ⟨[(9, 10)], 1, [24, 25], [[24, 25, 30]]⟩,
  ⟨[(9, 10)], 2, [26, 54], [[25, 26, 52], [51, 52, 54]]⟩,
  ⟨[], 1, [20, 21], [[20, 21, 54]]⟩,
  ⟨[(11, 12)], 1, [17, 18], [[17, 18, 20]]⟩,
  ⟨[(1, 12)], 2, [14, 16], [[14, 15, 18], [15, 16, 53]]⟩,
  ⟨[(10, 12), (11, 13)], 2, [19, 22], [[22, 23, 26], [19, 21, 23]]⟩,
  ⟨[(2, 13)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(8, 13)], 2, [7, 10], [[10, 11, 55], [7, 8, 11]]⟩,
  ⟨[(11, 13)], 2, [9, 12], [[9, 10, 13], [12, 13, 16]]⟩,
  ⟨[(0, 4), (1, 8), (2, 11), (3, 13), (4, 14), (5, 10), (6, 8), (7, 12), (8, 11), (10, 13), (11, 13), (12, 14)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [43, 47, 49], [[43, 47, 49]]⟩,
  ⟨[(1, 2)], 1, [46, 53], [[46, 47, 53]]⟩,
  ⟨[(1, 3)], 1, [50, 56], [[49, 50, 56]]⟩,
  ⟨[], 1, [58, 60], [[56, 58, 60]]⟩,
  ⟨[(1, 5)], 1, [4, 5], [[4, 5, 53]]⟩,
  ⟨[(4, 5)], 2, [6, 61], [[57, 58, 61], [5, 6, 57]]⟩,
  ⟨[(0, 6)], 1, [44, 48], [[43, 44, 48]]⟩,
  ⟨[(3, 6)], 2, [32, 33], [[31, 32, 48], [31, 33, 50]]⟩,
  ⟨[(0, 7)], 1, [41, 42], [[41, 42, 61]]⟩,
  ⟨[(7, 8)], 1, [2], [[1, 2, 41]]⟩,
  ⟨[(5, 7)], 2, [0], [[0, 2, 6]]⟩,
  ⟨[(0, 7)], 1, [30, 35], [[30, 33, 35]]⟩,
  ⟨[(1, 7)], 2, [34, 38], [[37, 38, 60], [34, 35, 37]]⟩,
  ⟨[(4, 8)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[], 1, [9, 55], [[8, 9, 55]]⟩,
  ⟨[], 1, [54, 59], [[54, 55, 59]]⟩,
  ⟨[(2, 11)], 2, [45, 52], [[51, 52, 54], [45, 46, 51]]⟩,
  ⟨[(10, 11)], 1, [23, 24], [[23, 24, 45]]⟩,
  ⟨[(3, 12)], 2, [22, 27], [[22, 23, 26], [26, 27, 44]]⟩,
  ⟨[(3, 12)], 1, [20, 21], [[20, 21, 24]]⟩,
  ⟨[(10, 12)], 2, [17, 19], [[17, 18, 21], [18, 19, 52]]⟩,
  ⟨[(3, 12), (6, 13)], 2, [25, 28], [[28, 29, 32], [25, 27, 29]]⟩,
  ⟨[(4, 12), (5, 13)], 2, [36, 39], [[36, 38, 40], [39, 40, 42]]⟩,
  ⟨[(6, 13)], 1, [15, 16], [[15, 16, 19]]⟩,
  ⟨[(2, 13)], 2, [12, 14], [[12, 13, 16], [13, 14, 59]]⟩,
  ⟨[(9, 13)], 2, [7, 10], [[10, 11, 14], [7, 9, 11]]⟩,
  ⟨[(1, 8), (2, 13), (3, 14), (4, 9), (5, 13), (6, 14), (7, 10), (8, 11), (10, 13), (12, 13)], 0, [], []⟩] cnv)))))))
theorem D4572ck3 : checkChunk Wide16x1.dims Wide16x1.wires D4572x3 3 D4572seed1_0 = true := by decide +kernel
theorem D4572v3 : Verified Wide16x1.dims Wide16x1.wires D4572seed1_0 3 D4572x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4572v0 D4572ck3
def D4572x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D4572x3)))))
theorem D4572ck6 : checkChunk Wide16x1.dims Wide16x1.wires D4572x6 3 D4572x3 = true := by decide +kernel
theorem D4572v6 : Verified Wide16x1.dims Wide16x1.wires D4572seed1_0 6 D4572x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4572v3 D4572ck6
def D4572x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D4572x6)))))
theorem D4572ck9 : checkChunk Wide16x1.dims Wide16x1.wires D4572x9 3 D4572x6 = true := by decide +kernel
theorem D4572v9 : Verified Wide16x1.dims Wide16x1.wires D4572seed1_0 9 D4572x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4572v6 D4572ck9
def D4572x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D4572x9)))))
theorem D4572ck12 : checkChunk Wide16x1.dims Wide16x1.wires D4572x12 3 D4572x9 = true := by decide +kernel
theorem D4572v12 : Verified Wide16x1.dims Wide16x1.wires D4572seed1_0 12 D4572x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4572v9 D4572ck12
def D4572x15 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D4572x12)))))
theorem D4572ck15 : checkChunk Wide16x1.dims Wide16x1.wires D4572x15 3 D4572x12 = true := by decide +kernel
theorem D4572v15 : Verified Wide16x1.dims Wide16x1.wires D4572seed1_0 15 D4572x15 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4572v12 D4572ck15
theorem D4572ck16 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 1 D4572x15 = true := by decide +kernel
theorem D4572v16 : Verified Wide16x1.dims Wide16x1.wires D4572seed1_0 16 (validMask Wide16x1.dims) := chunk_verified (n:=1) Wide16x1.good Wide16x1.perm D4572v15 D4572ck16
theorem D4572split1_0 : Full gs net Bench.D4572.init 16 ∧ Full gs net Bench.D4574.init 16 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D4572v16
theorem Bench.D4572.result : Certified Bench.D4572.D4572.patch 16 :=
  DFlat.Cache.certify LocalDB.valid Bench.D4572.program_ok routing D4572split1_0.1
#print axioms Bench.D4572.result
theorem Bench.D4574.result : Certified Bench.D4574.D4574.patch 16 :=
  DFlat.Cache.certify LocalDB.valid Bench.D4574.program_ok routing D4572split1_0.2
#print axioms Bench.D4574.result
