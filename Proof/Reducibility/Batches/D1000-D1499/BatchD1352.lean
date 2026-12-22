import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D1352
namespace D1352
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 26), (1, 2), (1, 21), (1, 26), (2, 3), (2, 17), (2, 21), (3, 4), (3, 17), (4, 5), (4, 17), (4, 23), (5, 6), (5, 23), (6, 7), (6, 22), (6, 23), (6, 25), (7, 8), (7, 22), (8, 9), (8, 22), (8, 24), (9, 10), (9, 24), (10, 11), (10, 16), (10, 20), (10, 24), (11, 12), (11, 20), (12, 13), (12, 19), (12, 20), (13, 14), (13, 18), (13, 19), (14, 15), (14, 18), (15, 18), (15, 26), (16, 18), (16, 19), (16, 20), (16, 21), (16, 24), (16, 26), (17, 21), (17, 23), (17, 25), (18, 19), (18, 26), (19, 20), (21, 24), (21, 25), (21, 26), (22, 24), (22, 25), (23, 25), (24, 25)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [27, 29, 32], [[27, 29, 32]]⟩,
  ⟨[(1, 2)], 1, [28, 45], [[28, 29, 45]]⟩,
  ⟨[], 1, [44, 54], [[44, 45, 54]]⟩,
  ⟨[(1, 3)], 2, [31, 34], [[34, 35, 54], [31, 32, 35]]⟩,
  ⟨[], 1, [33, 38], [[33, 34, 38]]⟩,
  ⟨[(1, 4)], 2, [37, 43], [[37, 38, 52], [43, 44, 52]]⟩,
  ⟨[(2, 5)], 1, [30, 47], [[28, 30, 47]]⟩,
  ⟨[], 1, [46, 55], [[46, 47, 55]]⟩,
  ⟨[], 1, [56, 61], [[55, 56, 61]]⟩,
  ⟨[(6, 8)], 1, [48, 57], [[46, 48, 57]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 57]]⟩,
  ⟨[(9, 10)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(7, 10)], 2, [7, 51], [[7, 8, 49], [49, 51, 56]]⟩,
  ⟨[(2, 10), (8, 11)], 2, [53], [[43, 48, 53]]⟩,
  ⟨[(8, 10)], 1, [50, 60], [[50, 51, 60]]⟩,
  ⟨[], 1, [18, 19], [[18, 19, 60]]⟩,
  ⟨[(6, 11)], 2, [17, 58], [[58, 59, 61], [17, 19, 59]]⟩,
  ⟨[(8, 12)], 1, [41, 42], [[41, 42, 53]]⟩,
  ⟨[], 1, [2], [[1, 2, 42]]⟩,
  ⟨[(9, 12)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(4, 11), (9, 12)], 2, [36, 39], [[36, 37, 40], [39, 40, 41]]⟩,
  ⟨[(4, 12)], 1, [16, 21], [[16, 17, 21]]⟩,
  ⟨[(8, 12)], 2, [20, 24], [[20, 21, 23], [23, 24, 58]]⟩,
  ⟨[(5, 12)], 2, [22, 25], [[22, 24, 26], [25, 26, 30]]⟩,
  ⟨[(10, 13)], 1, [12, 13], [[12, 13, 50]]⟩,
  ⟨[(2, 14)], 2, [6, 9], [[6, 7, 10], [9, 10, 12]]⟩,
  ⟨[(2, 13), (6, 14)], 2, [11, 14], [[14, 15, 18], [11, 13, 15]]⟩,
  ⟨[(0, 9), (1, 7), (3, 6), (4, 13), (5, 14), (6, 8), (7, 14), (8, 12), (9, 10), (11, 12), (12, 14), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[307317321, 137, 148349471305, 19500452425, 575752777, 17, 150089, 8777, 17910345, 543305, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [12], [], [], [22], [], [2], [], [2, 3], [], [], [1], [], [], [0, 1], [], [], [9], [], [7, 9], [], [], [5], [], [], [], [5, 6], [], [35], [], [], [32, 35], [], [], [30], [], [10], [10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [28, 29, 30, 31, 32, 33, 34, 35], [31, 32, 33, 34, 35], [34], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 18, 20, 21, 22, 25, 26, 27], [5, 6, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27], [20, 22], [2, 3, 4], [0, 1, 2, 3, 4, 17, 18], [28, 30], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [31, 32, 35], [0, 1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 18, 20, 21, 22, 25], [0, 1, 2, 3, 4, 17, 18, 20, 21, 22], [12, 23], [7, 8, 9], [16], [0, 1, 17], [7, 8, 9, 15, 16]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1352


open D1352
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1352
namespace Bench.D1353
namespace D1353
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 26), (1, 2), (1, 25), (1, 26), (2, 3), (2, 23), (2, 25), (3, 4), (3, 23), (4, 5), (4, 23), (4, 24), (5, 6), (5, 24), (6, 7), (6, 20), (6, 24), (7, 8), (7, 18), (7, 20), (8, 9), (8, 18), (9, 10), (9, 17), (9, 18), (10, 11), (10, 16), (10, 17), (11, 12), (11, 16), (12, 13), (12, 16), (12, 19), (13, 14), (13, 19), (13, 22), (14, 15), (14, 22), (15, 21), (15, 22), (15, 26), (16, 17), (16, 19), (17, 18), (17, 19), (18, 19), (18, 20), (19, 20), (19, 22), (20, 21), (20, 22), (20, 24), (21, 22), (21, 23), (21, 24), (21, 25), (21, 26), (23, 24), (23, 25), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 42], [[1, 2, 42]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 61], [[4, 5, 61]]⟩,
  ⟨[(0, 2)], 2, [40, 57], [[57, 58, 61], [40, 42, 58]]⟩,
  ⟨[(2, 3)], 1, [41, 54], [[40, 41, 54]]⟩,
  ⟨[], 1, [51, 52], [[51, 52, 54]]⟩,
  ⟨[], 1, [49, 50], [[49, 50, 52]]⟩,
  ⟨[(5, 6)], 1, [47, 48], [[47, 48, 49]]⟩,
  ⟨[], 1, [20, 21], [[20, 21, 48]]⟩,
  ⟨[], 1, [16, 17], [[16, 17, 21]]⟩,
  ⟨[(4, 8)], 2, [18, 56], [[17, 18, 53], [51, 53, 56]]⟩,
  ⟨[(3, 9)], 1, [38, 39], [[38, 39, 41]]⟩,
  ⟨[(5, 9)], 2, [35, 36], [[35, 37, 39], [36, 37, 50]]⟩,
  ⟨[(0, 10)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(2, 10)], 2, [7, 55], [[7, 8, 60], [55, 57, 60]]⟩,
  ⟨[(0, 11)], 1, [32, 34], [[32, 34, 36]]⟩,
  ⟨[], 1, [33, 44], [[33, 34, 44]]⟩,
  ⟨[(6, 12)], 2, [43, 45], [[43, 44, 46], [45, 46, 47]]⟩,
  ⟨[(0, 12), (3, 13)], 2, [59], [[55, 56, 59]]⟩,
  ⟨[(3, 12)], 1, [25, 26], [[25, 26, 45]]⟩,
  ⟨[(0, 13)], 2, [24, 28], [[28, 29, 43], [24, 25, 29]]⟩,
  ⟨[(0, 12), (7, 13)], 2, [19, 22], [[19, 20, 23], [22, 23, 26]]⟩,
  ⟨[(8, 13)], 1, [14, 15], [[14, 15, 18]]⟩,
  ⟨[(3, 13)], 2, [11, 12], [[12, 13, 59], [11, 13, 15]]⟩,
  ⟨[(6, 13), (7, 14)], 2, [27, 30], [[30, 31, 33], [27, 28, 31]]⟩,
  ⟨[(7, 13), (10, 14)], 2, [6, 9], [[9, 10, 12], [6, 7, 10]]⟩,
  ⟨[(0, 1), (1, 2), (2, 13), (3, 14), (4, 6), (5, 14), (7, 12), (9, 13), (10, 12), (11, 12)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[290015817, 38357577, 1133129, 18409409097, 150089, 1414273780297, 142963460681, 137, 8777, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [34], [], [], [19], [], [1], [], [0, 1], [], [], [5], [], [], [5, 6], [], [], [25], [], [7], [], [], [7, 8], [], [], [10], [], [3], [], [2, 3], [], [], [16], [], [], [20], [], [20, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [9, 10], [2, 3, 15], [7, 8, 11], [2, 3, 9, 10, 13, 15], [2, 3, 7, 8, 9, 10, 11, 13, 14, 15], [25, 26], [2, 3, 7, 8, 9, 10, 11, 13, 14, 15, 25, 26, 27], [16, 21], [2, 3, 7, 8, 9, 10, 11, 13, 14, 15, 16, 20, 21, 22, 25, 26, 27, 28, 29, 30], [2, 3, 7, 8, 9, 10, 11, 13, 14, 15, 16, 21, 25, 26, 27, 28], [5, 6, 23], [20, 22, 30], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30], [2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34], [0, 1, 4], [17, 19], [33, 34]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1353


open D1353
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1353
noncomputable def D1352seed1_0 := weave 24 Bench.D1352.init Bench.D1353.init
theorem D1352v0 : Verified Wide16x1.dims Wide16x1.wires D1352seed1_0 0 D1352seed1_0 := start _ _ _
def D1352x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [27, 29, 32], [[27, 29, 32]]⟩,
  ⟨[(1, 2)], 1, [28, 45], [[28, 29, 45]]⟩,
  ⟨[], 1, [44, 54], [[44, 45, 54]]⟩,
  ⟨[(1, 3)], 2, [31, 34], [[34, 35, 54], [31, 32, 35]]⟩,
  ⟨[], 1, [33, 38], [[33, 34, 38]]⟩,
  ⟨[(1, 4)], 2, [37, 43], [[37, 38, 52], [43, 44, 52]]⟩,
  ⟨[(2, 5)], 1, [30, 47], [[28, 30, 47]]⟩,
  ⟨[], 1, [46, 55], [[46, 47, 55]]⟩,
  ⟨[], 1, [56, 61], [[55, 56, 61]]⟩,
  ⟨[(6, 8)], 1, [48, 57], [[46, 48, 57]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 57]]⟩,
  ⟨[(9, 10)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(7, 10)], 2, [7, 51], [[7, 8, 49], [49, 51, 56]]⟩,
  ⟨[(2, 10), (8, 11)], 2, [53], [[43, 48, 53]]⟩,
  ⟨[(8, 10)], 1, [50, 60], [[50, 51, 60]]⟩,
  ⟨[], 1, [18, 19], [[18, 19, 60]]⟩,
  ⟨[(6, 11)], 2, [17, 58], [[58, 59, 61], [17, 19, 59]]⟩,
  ⟨[(8, 12)], 1, [41, 42], [[41, 42, 53]]⟩,
  ⟨[], 1, [2], [[1, 2, 42]]⟩,
  ⟨[(9, 12)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(4, 11), (9, 12)], 2, [36, 39], [[36, 37, 40], [39, 40, 41]]⟩,
  ⟨[(4, 12)], 1, [16, 21], [[16, 17, 21]]⟩,
  ⟨[(8, 12)], 2, [20, 24], [[20, 21, 23], [23, 24, 58]]⟩,
  ⟨[(5, 12)], 2, [22, 25], [[22, 24, 26], [25, 26, 30]]⟩,
  ⟨[(10, 13)], 1, [12, 13], [[12, 13, 50]]⟩,
  ⟨[(2, 14)], 2, [6, 9], [[6, 7, 10], [9, 10, 12]]⟩,
  ⟨[(2, 13), (6, 14)], 2, [11, 14], [[14, 15, 18], [11, 13, 15]]⟩,
  ⟨[(0, 9), (1, 7), (3, 6), (4, 13), (5, 14), (6, 8), (7, 14), (8, 12), (9, 10), (11, 12), (12, 14), (13, 14)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [2, 42], [[1, 2, 42]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 61], [[4, 5, 61]]⟩,
  ⟨[(0, 2)], 2, [40, 57], [[57, 58, 61], [40, 42, 58]]⟩,
  ⟨[(2, 3)], 1, [41, 54], [[40, 41, 54]]⟩,
  ⟨[], 1, [51, 52], [[51, 52, 54]]⟩,
  ⟨[], 1, [49, 50], [[49, 50, 52]]⟩,
  ⟨[(5, 6)], 1, [47, 48], [[47, 48, 49]]⟩,
  ⟨[], 1, [20, 21], [[20, 21, 48]]⟩,
  ⟨[], 1, [16, 17], [[16, 17, 21]]⟩,
  ⟨[(4, 8)], 2, [18, 56], [[17, 18, 53], [51, 53, 56]]⟩,
  ⟨[(3, 9)], 1, [38, 39], [[38, 39, 41]]⟩,
  ⟨[(5, 9)], 2, [35, 36], [[35, 37, 39], [36, 37, 50]]⟩,
  ⟨[(0, 10)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(2, 10)], 2, [7, 55], [[7, 8, 60], [55, 57, 60]]⟩,
  ⟨[(0, 11)], 1, [32, 34], [[32, 34, 36]]⟩,
  ⟨[], 1, [33, 44], [[33, 34, 44]]⟩,
  ⟨[(6, 12)], 2, [43, 45], [[43, 44, 46], [45, 46, 47]]⟩,
  ⟨[(0, 12), (3, 13)], 2, [59], [[55, 56, 59]]⟩,
  ⟨[(3, 12)], 1, [25, 26], [[25, 26, 45]]⟩,
  ⟨[(0, 13)], 2, [24, 28], [[28, 29, 43], [24, 25, 29]]⟩,
  ⟨[(0, 12), (7, 13)], 2, [19, 22], [[19, 20, 23], [22, 23, 26]]⟩,
  ⟨[(8, 13)], 1, [14, 15], [[14, 15, 18]]⟩,
  ⟨[(3, 13)], 2, [11, 12], [[12, 13, 59], [11, 13, 15]]⟩,
  ⟨[(6, 13), (7, 14)], 2, [27, 30], [[30, 31, 33], [27, 28, 31]]⟩,
  ⟨[(7, 13), (10, 14)], 2, [6, 9], [[9, 10, 12], [6, 7, 10]]⟩,
  ⟨[(0, 1), (1, 2), (2, 13), (3, 14), (4, 6), (5, 14), (7, 12), (9, 13), (10, 12), (11, 12)], 0, [], []⟩] cnv)))))))
theorem D1352ck3 : checkChunk Wide16x1.dims Wide16x1.wires D1352x3 3 D1352seed1_0 = true := by decide +kernel
theorem D1352v3 : Verified Wide16x1.dims Wide16x1.wires D1352seed1_0 3 D1352x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1352v0 D1352ck3
def D1352x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1352x3)))))
theorem D1352ck6 : checkChunk Wide16x1.dims Wide16x1.wires D1352x6 3 D1352x3 = true := by decide +kernel
theorem D1352v6 : Verified Wide16x1.dims Wide16x1.wires D1352seed1_0 6 D1352x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1352v3 D1352ck6
def D1352x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1352x6)))))
theorem D1352ck9 : checkChunk Wide16x1.dims Wide16x1.wires D1352x9 3 D1352x6 = true := by decide +kernel
theorem D1352v9 : Verified Wide16x1.dims Wide16x1.wires D1352seed1_0 9 D1352x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1352v6 D1352ck9
def D1352x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1352x9)))))
theorem D1352ck12 : checkChunk Wide16x1.dims Wide16x1.wires D1352x12 3 D1352x9 = true := by decide +kernel
theorem D1352v12 : Verified Wide16x1.dims Wide16x1.wires D1352seed1_0 12 D1352x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1352v9 D1352ck12
def D1352x15 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1352x12)))))
theorem D1352ck15 : checkChunk Wide16x1.dims Wide16x1.wires D1352x15 3 D1352x12 = true := by decide +kernel
theorem D1352v15 : Verified Wide16x1.dims Wide16x1.wires D1352seed1_0 15 D1352x15 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1352v12 D1352ck15
theorem D1352ck17 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 2 D1352x15 = true := by decide +kernel
theorem D1352v17 : Verified Wide16x1.dims Wide16x1.wires D1352seed1_0 17 (validMask Wide16x1.dims) := chunk_verified (n:=2) Wide16x1.good Wide16x1.perm D1352v15 D1352ck17
theorem D1352split1_0 : Full gs net Bench.D1352.init 17 ∧ Full gs net Bench.D1353.init 17 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D1352v17
theorem Bench.D1352.result : Certified Bench.D1352.D1352.patch 17 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1352.program_ok routing D1352split1_0.1
#print axioms Bench.D1352.result
theorem Bench.D1353.result : Certified Bench.D1353.D1353.patch 17 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1353.program_ok routing D1352split1_0.2
#print axioms Bench.D1353.result
