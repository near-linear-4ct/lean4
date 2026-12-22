import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D1357
namespace D1357
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 26), (1, 2), (1, 25), (1, 26), (2, 3), (2, 25), (3, 4), (3, 19), (3, 21), (3, 25), (4, 5), (4, 21), (5, 6), (5, 20), (5, 21), (6, 7), (6, 20), (6, 24), (7, 8), (7, 23), (7, 24), (8, 9), (8, 23), (9, 10), (9, 22), (9, 23), (10, 11), (10, 22), (11, 12), (11, 18), (11, 22), (12, 13), (12, 18), (13, 14), (13, 16), (13, 17), (13, 18), (14, 15), (14, 17), (15, 17), (15, 26), (16, 17), (16, 18), (16, 19), (16, 20), (16, 22), (16, 24), (17, 19), (17, 26), (18, 22), (19, 20), (19, 21), (19, 25), (19, 26), (20, 21), (20, 24), (22, 23), (22, 24), (23, 24), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [43, 45, 49], [[43, 45, 49]]⟩,
  ⟨[], 1, [50, 55], [[49, 50, 55]]⟩,
  ⟨[(0, 3)], 1, [36, 37], [[36, 37, 43]]⟩,
  ⟨[(2, 4)], 1, [41, 42], [[41, 42, 50]]⟩,
  ⟨[(2, 5)], 2, [35, 39], [[35, 37, 40], [39, 40, 41]]⟩,
  ⟨[(2, 5)], 1, [2], [[1, 2, 42]]⟩,
  ⟨[(0, 5)], 1, [54, 61], [[54, 55, 61]]⟩,
  ⟨[(0, 5)], 2, [0, 4], [[0, 2, 5], [4, 5, 61]]⟩,
  ⟨[(1, 6)], 1, [46, 52], [[45, 46, 52]]⟩,
  ⟨[], 1, [53, 56], [[52, 53, 56]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 56]]⟩,
  ⟨[(8, 9)], 1, [14, 18], [[14, 15, 18]]⟩,
  ⟨[(6, 9)], 2, [19, 48], [[46, 48, 57], [18, 19, 57]]⟩,
  ⟨[(0, 10)], 1, [9, 11], [[9, 11, 54]]⟩,
  ⟨[(1, 10)], 2, [3, 6], [[6, 7, 11], [3, 4, 7]]⟩,
  ⟨[(1, 10), (7, 11)], 2, [10], [[9, 10, 53]]⟩,
  ⟨[(0, 10)], 1, [47, 59], [[47, 48, 59]]⟩,
  ⟨[], 1, [58, 60], [[58, 59, 60]]⟩,
  ⟨[(9, 11)], 2, [17, 21], [[21, 22, 60], [17, 19, 22]]⟩,
  ⟨[(3, 11), (10, 12)], 2, [38, 51], [[36, 38, 44], [44, 47, 51]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 51]]⟩,
  ⟨[(11, 13)], 2, [30, 33], [[30, 31, 34], [33, 34, 38]]⟩,
  ⟨[(0, 12), (8, 13)], 2, [8, 12], [[12, 13, 16], [8, 10, 13]]⟩,
  ⟨[(9, 13)], 1, [26, 27], [[26, 27, 58]]⟩,
  ⟨[(10, 13)], 2, [20, 23], [[20, 21, 24], [23, 24, 27]]⟩,
  ⟨[(10, 13), (11, 14)], 2, [25, 28], [[28, 29, 32], [25, 26, 29]]⟩,
  ⟨[(0, 5), (2, 7), (3, 12), (4, 9), (5, 6), (6, 12), (7, 10), (8, 11), (9, 13), (10, 14), (11, 12)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[78694732105, 147414208841, 2459062601, 585, 37193, 1097, 76697929, 2249033, 545097, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [26], [], [18], [], [], [], [17, 18], [], [6], [], [], [5, 6], [], [22], [], [], [], [13], [], [2], [], [], [2, 3], [], [1], [], [], [0, 1], [], [7], [], [], [], [7, 8], [], [30], [30, 31], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35], [33], [7, 8, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 20, 21, 22], [0, 1, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25, 33, 35], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 33, 34, 35], [0, 1, 9], [5, 6, 16, 23, 24], [16], [17, 18, 19], [17, 18, 19, 26, 27, 28], [5, 6, 23], [21, 22], [2, 3, 4], [2, 3, 4, 12, 13, 14], [12, 13], [26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1357


open D1357
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1357
namespace Bench.D1358
namespace D1358
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 26), (1, 2), (1, 24), (1, 26), (2, 3), (2, 23), (2, 24), (3, 4), (3, 23), (4, 5), (4, 21), (4, 23), (5, 6), (5, 21), (6, 7), (6, 16), (6, 17), (6, 21), (7, 8), (7, 16), (7, 20), (8, 9), (8, 20), (9, 10), (9, 18), (9, 20), (10, 11), (10, 18), (11, 12), (11, 18), (11, 25), (12, 13), (12, 25), (13, 14), (13, 19), (13, 22), (13, 25), (14, 15), (14, 22), (15, 22), (15, 26), (16, 17), (16, 19), (16, 20), (17, 19), (17, 21), (17, 22), (17, 23), (17, 24), (18, 19), (18, 20), (18, 25), (19, 20), (19, 22), (19, 25), (21, 23), (22, 24), (22, 26), (23, 24), (24, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 42], [[1, 2, 42]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 61], [[4, 5, 61]]⟩,
  ⟨[(0, 2)], 2, [41, 58], [[58, 59, 61], [41, 42, 59]]⟩,
  ⟨[], 1, [48, 50], [[48, 50, 58]]⟩,
  ⟨[(3, 4)], 1, [46, 55], [[46, 48, 55]]⟩,
  ⟨[(2, 5)], 1, [39, 40], [[39, 40, 41]]⟩,
  ⟨[(2, 5)], 2, [35, 36], [[36, 37, 55], [35, 37, 40]]⟩,
  ⟨[], 1, [38, 56], [[36, 38, 56]]⟩,
  ⟨[], 1, [51, 53], [[51, 53, 56]]⟩,
  ⟨[(7, 8)], 1, [52, 54], [[51, 52, 54]]⟩,
  ⟨[(4, 8)], 2, [43, 45], [[44, 45, 54], [43, 44, 46]]⟩,
  ⟨[(0, 9)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(3, 9)], 2, [7, 49], [[49, 50, 60], [7, 8, 60]]⟩,
  ⟨[(0, 10)], 1, [21, 22], [[21, 22, 45]]⟩,
  ⟨[(8, 11)], 2, [16, 18], [[17, 18, 43], [16, 17, 21]]⟩,
  ⟨[(0, 10)], 2, [19, 57], [[18, 19, 47], [47, 49, 57]]⟩,
  ⟨[(8, 11)], 1, [20, 24], [[20, 22, 24]]⟩,
  ⟨[(4, 11)], 2, [23, 26], [[26, 27, 52], [23, 24, 27]]⟩,
  ⟨[(6, 12)], 1, [33, 34], [[33, 34, 38]]⟩,
  ⟨[(7, 12)], 2, [30, 31], [[30, 32, 34], [31, 32, 53]]⟩,
  ⟨[(9, 13)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(8, 13)], 2, [9, 12], [[9, 10, 13], [12, 13, 57]]⟩,
  ⟨[(6, 13), (9, 14)], 2, [25, 28], [[25, 26, 29], [28, 29, 31]]⟩,
  ⟨[(9, 13), (10, 14)], 2, [11, 14], [[14, 15, 19], [11, 12, 15]]⟩,
  ⟨[(0, 1), (1, 3), (2, 8), (3, 6), (4, 13), (5, 14), (7, 13), (8, 11), (11, 12), (12, 13), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[150089, 281161, 76630601, 78694664777, 4278857, 4681, 147414141513, 137, 17, 4606478921, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [34], [], [], [20], [], [6], [], [], [4, 6], [], [1], [], [], [], [0, 1], [], [16], [], [], [12], [], [], [11, 12], [], [2], [], [2, 3], [], [], [7], [], [], [], [7, 9], [], [27], [27, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [15], [2, 3, 7, 8, 9, 10, 11, 12, 16, 17, 21, 23, 24, 25], [16, 17], [2, 3, 7, 8, 9, 10, 11, 12, 15, 16, 17, 21, 22, 23, 24, 25], [0, 1, 13], [2, 3, 7, 8, 9, 10, 11, 12, 15, 16, 17, 21, 22, 23, 24, 25, 26, 29], [0, 1, 4, 5, 6, 13, 14], [0, 1, 4, 5, 6, 13, 14, 18, 19, 20], [2, 3, 7, 8, 9, 24, 25], [10, 11, 12], [2, 3, 8], [2, 3, 7, 8, 9, 10, 11, 12, 23, 24, 25], [26], [7, 9, 25], [4, 5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30, 31, 33, 34], [19, 20], [33, 34]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1358


open D1358
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1358
noncomputable def D1357seed1_0 := weave 24 Bench.D1357.init Bench.D1358.init
theorem D1357v0 : Verified Wide16x1.dims Wide16x1.wires D1357seed1_0 0 D1357seed1_0 := start _ _ _
def D1357x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [43, 45, 49], [[43, 45, 49]]⟩,
  ⟨[], 1, [50, 55], [[49, 50, 55]]⟩,
  ⟨[(0, 3)], 1, [36, 37], [[36, 37, 43]]⟩,
  ⟨[(2, 4)], 1, [41, 42], [[41, 42, 50]]⟩,
  ⟨[(2, 5)], 2, [35, 39], [[35, 37, 40], [39, 40, 41]]⟩,
  ⟨[(2, 5)], 1, [2], [[1, 2, 42]]⟩,
  ⟨[(0, 5)], 1, [54, 61], [[54, 55, 61]]⟩,
  ⟨[(0, 5)], 2, [0, 4], [[0, 2, 5], [4, 5, 61]]⟩,
  ⟨[(1, 6)], 1, [46, 52], [[45, 46, 52]]⟩,
  ⟨[], 1, [53, 56], [[52, 53, 56]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 56]]⟩,
  ⟨[(8, 9)], 1, [14, 18], [[14, 15, 18]]⟩,
  ⟨[(6, 9)], 2, [19, 48], [[46, 48, 57], [18, 19, 57]]⟩,
  ⟨[(0, 10)], 1, [9, 11], [[9, 11, 54]]⟩,
  ⟨[(1, 10)], 2, [3, 6], [[6, 7, 11], [3, 4, 7]]⟩,
  ⟨[(1, 10), (7, 11)], 2, [10], [[9, 10, 53]]⟩,
  ⟨[(0, 10)], 1, [47, 59], [[47, 48, 59]]⟩,
  ⟨[], 1, [58, 60], [[58, 59, 60]]⟩,
  ⟨[(9, 11)], 2, [17, 21], [[21, 22, 60], [17, 19, 22]]⟩,
  ⟨[(3, 11), (10, 12)], 2, [38, 51], [[36, 38, 44], [44, 47, 51]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 51]]⟩,
  ⟨[(11, 13)], 2, [30, 33], [[30, 31, 34], [33, 34, 38]]⟩,
  ⟨[(0, 12), (8, 13)], 2, [8, 12], [[12, 13, 16], [8, 10, 13]]⟩,
  ⟨[(9, 13)], 1, [26, 27], [[26, 27, 58]]⟩,
  ⟨[(10, 13)], 2, [20, 23], [[20, 21, 24], [23, 24, 27]]⟩,
  ⟨[(10, 13), (11, 14)], 2, [25, 28], [[28, 29, 32], [25, 26, 29]]⟩,
  ⟨[(0, 5), (2, 7), (3, 12), (4, 9), (5, 6), (6, 12), (7, 10), (8, 11), (9, 13), (10, 14), (11, 12)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [2, 42], [[1, 2, 42]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 61], [[4, 5, 61]]⟩,
  ⟨[(0, 2)], 2, [41, 58], [[58, 59, 61], [41, 42, 59]]⟩,
  ⟨[], 1, [48, 50], [[48, 50, 58]]⟩,
  ⟨[(3, 4)], 1, [46, 55], [[46, 48, 55]]⟩,
  ⟨[(2, 5)], 1, [39, 40], [[39, 40, 41]]⟩,
  ⟨[(2, 5)], 2, [35, 36], [[36, 37, 55], [35, 37, 40]]⟩,
  ⟨[], 1, [38, 56], [[36, 38, 56]]⟩,
  ⟨[], 1, [51, 53], [[51, 53, 56]]⟩,
  ⟨[(7, 8)], 1, [52, 54], [[51, 52, 54]]⟩,
  ⟨[(4, 8)], 2, [43, 45], [[44, 45, 54], [43, 44, 46]]⟩,
  ⟨[(0, 9)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(3, 9)], 2, [7, 49], [[49, 50, 60], [7, 8, 60]]⟩,
  ⟨[(0, 10)], 1, [21, 22], [[21, 22, 45]]⟩,
  ⟨[(8, 11)], 2, [16, 18], [[17, 18, 43], [16, 17, 21]]⟩,
  ⟨[(0, 10)], 2, [19, 57], [[18, 19, 47], [47, 49, 57]]⟩,
  ⟨[(8, 11)], 1, [20, 24], [[20, 22, 24]]⟩,
  ⟨[(4, 11)], 2, [23, 26], [[26, 27, 52], [23, 24, 27]]⟩,
  ⟨[(6, 12)], 1, [33, 34], [[33, 34, 38]]⟩,
  ⟨[(7, 12)], 2, [30, 31], [[30, 32, 34], [31, 32, 53]]⟩,
  ⟨[(9, 13)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(8, 13)], 2, [9, 12], [[9, 10, 13], [12, 13, 57]]⟩,
  ⟨[(6, 13), (9, 14)], 2, [25, 28], [[25, 26, 29], [28, 29, 31]]⟩,
  ⟨[(9, 13), (10, 14)], 2, [11, 14], [[14, 15, 19], [11, 12, 15]]⟩,
  ⟨[(0, 1), (1, 3), (2, 8), (3, 6), (4, 13), (5, 14), (7, 13), (8, 11), (11, 12), (12, 13), (13, 14)], 0, [], []⟩] cnv)))))))
theorem D1357ck3 : checkChunk Wide16x1.dims Wide16x1.wires D1357x3 3 D1357seed1_0 = true := by decide +kernel
theorem D1357v3 : Verified Wide16x1.dims Wide16x1.wires D1357seed1_0 3 D1357x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1357v0 D1357ck3
def D1357x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1357x3)))))
theorem D1357ck6 : checkChunk Wide16x1.dims Wide16x1.wires D1357x6 3 D1357x3 = true := by decide +kernel
theorem D1357v6 : Verified Wide16x1.dims Wide16x1.wires D1357seed1_0 6 D1357x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1357v3 D1357ck6
def D1357x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1357x6)))))
theorem D1357ck9 : checkChunk Wide16x1.dims Wide16x1.wires D1357x9 3 D1357x6 = true := by decide +kernel
theorem D1357v9 : Verified Wide16x1.dims Wide16x1.wires D1357seed1_0 9 D1357x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1357v6 D1357ck9
def D1357x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1357x9)))))
theorem D1357ck12 : checkChunk Wide16x1.dims Wide16x1.wires D1357x12 3 D1357x9 = true := by decide +kernel
theorem D1357v12 : Verified Wide16x1.dims Wide16x1.wires D1357seed1_0 12 D1357x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1357v9 D1357ck12
def D1357x15 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1357x12)))))
theorem D1357ck15 : checkChunk Wide16x1.dims Wide16x1.wires D1357x15 3 D1357x12 = true := by decide +kernel
theorem D1357v15 : Verified Wide16x1.dims Wide16x1.wires D1357seed1_0 15 D1357x15 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1357v12 D1357ck15
theorem D1357ck17 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 2 D1357x15 = true := by decide +kernel
theorem D1357v17 : Verified Wide16x1.dims Wide16x1.wires D1357seed1_0 17 (validMask Wide16x1.dims) := chunk_verified (n:=2) Wide16x1.good Wide16x1.perm D1357v15 D1357ck17
theorem D1357split1_0 : Full gs net Bench.D1357.init 17 ∧ Full gs net Bench.D1358.init 17 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D1357v17
theorem Bench.D1357.result : Certified Bench.D1357.D1357.patch 17 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1357.program_ok routing D1357split1_0.1
#print axioms Bench.D1357.result
theorem Bench.D1358.result : Certified Bench.D1358.D1358.patch 17 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1358.program_ok routing D1357split1_0.2
#print axioms Bench.D1358.result
