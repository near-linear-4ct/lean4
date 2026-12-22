import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D1344
namespace D1344
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 26), (1, 2), (1, 23), (1, 24), (1, 26), (2, 3), (2, 23), (3, 4), (3, 18), (3, 23), (3, 25), (4, 5), (4, 18), (4, 20), (5, 6), (5, 20), (6, 7), (6, 19), (6, 20), (7, 8), (7, 19), (8, 9), (8, 17), (8, 19), (9, 10), (9, 17), (10, 11), (10, 16), (10, 17), (11, 12), (11, 16), (11, 22), (12, 13), (12, 22), (13, 14), (13, 21), (13, 22), (14, 15), (14, 21), (15, 21), (15, 26), (16, 17), (16, 18), (16, 22), (16, 24), (16, 25), (17, 18), (17, 19), (18, 19), (18, 20), (18, 25), (19, 20), (21, 22), (21, 24), (21, 26), (22, 24), (23, 24), (23, 25), (24, 25), (24, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 42], [[1, 2, 42]]⟩,
  ⟨[], 1, [41, 56], [[41, 42, 56]]⟩,
  ⟨[], 1, [55, 61], [[55, 56, 61]]⟩,
  ⟨[(0, 2)], 2, [0, 5], [[5, 6, 61], [0, 2, 6]]⟩,
  ⟨[], 1, [4, 58], [[4, 5, 58]]⟩,
  ⟨[(0, 4)], 1, [54, 57], [[54, 55, 57]]⟩,
  ⟨[], 1, [45, 46], [[45, 46, 57]]⟩,
  ⟨[(0, 5)], 2, [47, 59], [[58, 59, 60], [46, 47, 60]]⟩,
  ⟨[(3, 6)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(3, 6)], 2, [7, 12], [[7, 8, 11], [11, 12, 59]]⟩,
  ⟨[(5, 6)], 2, [10, 44], [[10, 12, 52], [44, 47, 52]]⟩,
  ⟨[], 1, [43, 48], [[43, 44, 48]]⟩,
  ⟨[(0, 8)], 1, [32, 33], [[32, 33, 45]]⟩,
  ⟨[(7, 9)], 2, [28, 30], [[28, 29, 32], [29, 30, 43]]⟩,
  ⟨[(1, 9)], 1, [39, 40], [[39, 40, 41]]⟩,
  ⟨[(4, 9)], 2, [36, 38], [[36, 37, 40], [37, 38, 54]]⟩,
  ⟨[(7, 9)], 2, [31, 34], [[34, 35, 38], [31, 33, 35]]⟩,
  ⟨[(1, 10)], 1, [26, 27], [[26, 27, 30]]⟩,
  ⟨[], 1, [23, 24], [[23, 24, 27]]⟩,
  ⟨[(0, 11)], 2, [25, 50], [[24, 25, 49], [48, 49, 50]]⟩,
  ⟨[], 1, [51, 53], [[50, 51, 53]]⟩,
  ⟨[(6, 13)], 2, [9, 15], [[14, 15, 51], [9, 10, 14]]⟩,
  ⟨[], 1, [13, 17], [[13, 15, 17]]⟩,
  ⟨[(6, 13)], 2, [16, 19], [[16, 17, 20], [19, 20, 53]]⟩,
  ⟨[(11, 13)], 2, [18, 21], [[21, 22, 25], [18, 19, 22]]⟩,
  ⟨[(0, 2), (1, 3), (2, 5), (3, 12), (4, 6), (5, 11), (6, 13), (7, 14), (8, 11), (9, 10), (10, 11), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[614802057, 19210889, 1161, 598665, 33417, 157112672905, 8936301193, 17, 33, 4233, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [], [32], [], [25], [], [], [23, 25], [], [], [6], [], [], [4], [], [], [2, 4], [], [1], [], [], [0, 1], [], [10], [], [], [10, 11], [], [17], [], [], [13], [], [], [12, 13], [], [14], [14, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [10, 11, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 20], [17, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 20, 21, 22, 23, 24, 25, 26, 27, 30], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 8], [2, 3, 4, 5, 6, 7], [5, 6], [21], [2, 3, 4], [12, 13, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30], [30], [23, 24, 25], [23, 24, 25, 26, 30], [31, 32]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1344


open D1344
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1344
namespace Bench.D1346
namespace D1346
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 26), (1, 2), (1, 24), (1, 26), (2, 3), (2, 23), (2, 24), (3, 4), (3, 23), (4, 5), (4, 20), (4, 23), (5, 6), (5, 20), (6, 7), (6, 19), (6, 20), (7, 8), (7, 19), (8, 9), (8, 17), (8, 19), (8, 21), (9, 10), (9, 16), (9, 17), (10, 11), (10, 16), (11, 12), (11, 16), (11, 18), (12, 13), (12, 18), (12, 25), (13, 14), (13, 25), (14, 15), (14, 22), (14, 25), (15, 22), (15, 26), (16, 17), (16, 18), (17, 18), (17, 21), (17, 22), (17, 25), (18, 25), (19, 20), (19, 21), (20, 21), (20, 23), (20, 24), (21, 22), (21, 24), (21, 26), (22, 25), (22, 26), (23, 24), (24, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [43, 44, 45], [[43, 44, 45]]⟩,
  ⟨[], 1, [48, 49], [[45, 48, 49]]⟩,
  ⟨[], 1, [34, 35], [[34, 35, 49]]⟩,
  ⟨[(1, 4)], 2, [30, 31], [[31, 32, 44], [30, 32, 34]]⟩,
  ⟨[(2, 4)], 1, [47, 58], [[47, 48, 58]]⟩,
  ⟨[(4, 5)], 1, [46, 55], [[46, 47, 55]]⟩,
  ⟨[(4, 6)], 1, [39, 40], [[39, 40, 58]]⟩,
  ⟨[(4, 7)], 1, [57, 59], [[55, 57, 59]]⟩,
  ⟨[(6, 7)], 2, [38, 42], [[41, 42, 59], [38, 39, 41]]⟩,
  ⟨[(0, 8)], 1, [26, 27], [[26, 27, 43]]⟩,
  ⟨[(2, 9)], 2, [25, 28], [[25, 26, 29], [28, 29, 31]]⟩,
  ⟨[(2, 8), (5, 9)], 2, [21, 24], [[22, 24, 46], [21, 22, 27]]⟩,
  ⟨[(0, 9)], 1, [2], [[1, 2, 42]]⟩,
  ⟨[], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(6, 9)], 2, [4, 56], [[4, 5, 61], [56, 57, 61]]⟩,
  ⟨[(9, 10)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[], 1, [7, 60], [[7, 8, 60]]⟩,
  ⟨[(9, 11)], 2, [52, 53], [[53, 54, 60], [52, 54, 56]]⟩,
  ⟨[(0, 12)], 2, [23, 50], [[50, 51, 52], [23, 24, 51]]⟩,
  ⟨[(9, 12)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(0, 12)], 2, [9, 12], [[12, 13, 53], [9, 10, 13]]⟩,
  ⟨[(1, 12), (4, 13)], 2, [33, 36], [[33, 35, 37], [36, 37, 40]]⟩,
  ⟨[(9, 13)], 1, [17, 18], [[17, 18, 50]]⟩,
  ⟨[(4, 13)], 2, [11, 14], [[14, 15, 18], [11, 12, 15]]⟩,
  ⟨[(4, 13), (11, 14)], 2, [16, 19], [[19, 20, 23], [16, 17, 20]]⟩,
  ⟨[(0, 6), (1, 10), (2, 6), (3, 10), (5, 11), (6, 13), (7, 14), (9, 13), (10, 11)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[69814857, 4803145, 4599663177, 150089, 4681, 17386057, 628443662921, 137, 17, 35738176073, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [18], [], [], [15], [], [9], [], [], [8, 9], [], [3], [], [], [2, 3], [], [1], [], [], [0, 1], [], [], [], [21], [], [22], [], [22, 23], [], [], [32], [], [], [5], [], [], [5, 6], [26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [21, 24], [22, 23, 31], [21, 22, 23, 24, 31, 35], [20], [5, 6, 21, 22, 23, 24, 28, 30, 31, 32, 33, 34, 35], [21, 22, 23, 24, 31, 32, 33, 34, 35], [32, 33], [2, 3, 4], [0, 1, 11], [0, 1, 2, 3, 4, 10, 11], [7, 8, 9], [7, 8, 9, 12, 14, 15], [5, 6, 20, 21, 22, 23, 24, 28, 29, 30, 31, 32, 33, 34, 35], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [5, 6, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 27, 28, 29, 30, 31, 32, 33, 34, 35], [14, 15], [16, 18]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1346


open D1346
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1346
noncomputable def D1344seed1_0 := weave 24 Bench.D1344.init Bench.D1346.init
theorem D1344v0 : Verified Wide16x1.dims Wide16x1.wires D1344seed1_0 0 D1344seed1_0 := start _ _ _
def D1344x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [2, 42], [[1, 2, 42]]⟩,
  ⟨[], 1, [41, 56], [[41, 42, 56]]⟩,
  ⟨[], 1, [55, 61], [[55, 56, 61]]⟩,
  ⟨[(0, 2)], 2, [0, 5], [[5, 6, 61], [0, 2, 6]]⟩,
  ⟨[], 1, [4, 58], [[4, 5, 58]]⟩,
  ⟨[(0, 4)], 1, [54, 57], [[54, 55, 57]]⟩,
  ⟨[], 1, [45, 46], [[45, 46, 57]]⟩,
  ⟨[(0, 5)], 2, [47, 59], [[58, 59, 60], [46, 47, 60]]⟩,
  ⟨[(3, 6)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(3, 6)], 2, [7, 12], [[7, 8, 11], [11, 12, 59]]⟩,
  ⟨[(5, 6)], 2, [10, 44], [[10, 12, 52], [44, 47, 52]]⟩,
  ⟨[], 1, [43, 48], [[43, 44, 48]]⟩,
  ⟨[(0, 8)], 1, [32, 33], [[32, 33, 45]]⟩,
  ⟨[(7, 9)], 2, [28, 30], [[28, 29, 32], [29, 30, 43]]⟩,
  ⟨[(1, 9)], 1, [39, 40], [[39, 40, 41]]⟩,
  ⟨[(4, 9)], 2, [36, 38], [[36, 37, 40], [37, 38, 54]]⟩,
  ⟨[(7, 9)], 2, [31, 34], [[34, 35, 38], [31, 33, 35]]⟩,
  ⟨[(1, 10)], 1, [26, 27], [[26, 27, 30]]⟩,
  ⟨[], 1, [23, 24], [[23, 24, 27]]⟩,
  ⟨[(0, 11)], 2, [25, 50], [[24, 25, 49], [48, 49, 50]]⟩,
  ⟨[], 1, [51, 53], [[50, 51, 53]]⟩,
  ⟨[(6, 13)], 2, [9, 15], [[14, 15, 51], [9, 10, 14]]⟩,
  ⟨[], 1, [13, 17], [[13, 15, 17]]⟩,
  ⟨[(6, 13)], 2, [16, 19], [[16, 17, 20], [19, 20, 53]]⟩,
  ⟨[(11, 13)], 2, [18, 21], [[21, 22, 25], [18, 19, 22]]⟩,
  ⟨[(0, 2), (1, 3), (2, 5), (3, 12), (4, 6), (5, 11), (6, 13), (7, 14), (8, 11), (9, 10), (10, 11), (13, 14)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [43, 44, 45], [[43, 44, 45]]⟩,
  ⟨[], 1, [48, 49], [[45, 48, 49]]⟩,
  ⟨[], 1, [34, 35], [[34, 35, 49]]⟩,
  ⟨[(1, 4)], 2, [30, 31], [[31, 32, 44], [30, 32, 34]]⟩,
  ⟨[(2, 4)], 1, [47, 58], [[47, 48, 58]]⟩,
  ⟨[(4, 5)], 1, [46, 55], [[46, 47, 55]]⟩,
  ⟨[(4, 6)], 1, [39, 40], [[39, 40, 58]]⟩,
  ⟨[(4, 7)], 1, [57, 59], [[55, 57, 59]]⟩,
  ⟨[(6, 7)], 2, [38, 42], [[41, 42, 59], [38, 39, 41]]⟩,
  ⟨[(0, 8)], 1, [26, 27], [[26, 27, 43]]⟩,
  ⟨[(2, 9)], 2, [25, 28], [[25, 26, 29], [28, 29, 31]]⟩,
  ⟨[(2, 8), (5, 9)], 2, [21, 24], [[22, 24, 46], [21, 22, 27]]⟩,
  ⟨[(0, 9)], 1, [2], [[1, 2, 42]]⟩,
  ⟨[], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(6, 9)], 2, [4, 56], [[4, 5, 61], [56, 57, 61]]⟩,
  ⟨[(9, 10)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[], 1, [7, 60], [[7, 8, 60]]⟩,
  ⟨[(9, 11)], 2, [52, 53], [[53, 54, 60], [52, 54, 56]]⟩,
  ⟨[(0, 12)], 2, [23, 50], [[50, 51, 52], [23, 24, 51]]⟩,
  ⟨[(9, 12)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(0, 12)], 2, [9, 12], [[12, 13, 53], [9, 10, 13]]⟩,
  ⟨[(1, 12), (4, 13)], 2, [33, 36], [[33, 35, 37], [36, 37, 40]]⟩,
  ⟨[(9, 13)], 1, [17, 18], [[17, 18, 50]]⟩,
  ⟨[(4, 13)], 2, [11, 14], [[14, 15, 18], [11, 12, 15]]⟩,
  ⟨[(4, 13), (11, 14)], 2, [16, 19], [[19, 20, 23], [16, 17, 20]]⟩,
  ⟨[(0, 6), (1, 10), (2, 6), (3, 10), (5, 11), (6, 13), (7, 14), (9, 13), (10, 11)], 0, [], []⟩] cnv)))))))
theorem D1344ck3 : checkChunk Wide16x1.dims Wide16x1.wires D1344x3 3 D1344seed1_0 = true := by decide +kernel
theorem D1344v3 : Verified Wide16x1.dims Wide16x1.wires D1344seed1_0 3 D1344x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1344v0 D1344ck3
def D1344x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1344x3)))))
theorem D1344ck6 : checkChunk Wide16x1.dims Wide16x1.wires D1344x6 3 D1344x3 = true := by decide +kernel
theorem D1344v6 : Verified Wide16x1.dims Wide16x1.wires D1344seed1_0 6 D1344x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1344v3 D1344ck6
def D1344x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1344x6)))))
theorem D1344ck9 : checkChunk Wide16x1.dims Wide16x1.wires D1344x9 3 D1344x6 = true := by decide +kernel
theorem D1344v9 : Verified Wide16x1.dims Wide16x1.wires D1344seed1_0 9 D1344x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1344v6 D1344ck9
def D1344x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1344x9)))))
theorem D1344ck12 : checkChunk Wide16x1.dims Wide16x1.wires D1344x12 3 D1344x9 = true := by decide +kernel
theorem D1344v12 : Verified Wide16x1.dims Wide16x1.wires D1344seed1_0 12 D1344x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1344v9 D1344ck12
def D1344x15 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1344x12)))))
theorem D1344ck15 : checkChunk Wide16x1.dims Wide16x1.wires D1344x15 3 D1344x12 = true := by decide +kernel
theorem D1344v15 : Verified Wide16x1.dims Wide16x1.wires D1344seed1_0 15 D1344x15 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1344v12 D1344ck15
theorem D1344ck16 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 1 D1344x15 = true := by decide +kernel
theorem D1344v16 : Verified Wide16x1.dims Wide16x1.wires D1344seed1_0 16 (validMask Wide16x1.dims) := chunk_verified (n:=1) Wide16x1.good Wide16x1.perm D1344v15 D1344ck16
theorem D1344split1_0 : Full gs net Bench.D1344.init 16 ∧ Full gs net Bench.D1346.init 16 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D1344v16
theorem Bench.D1344.result : Certified Bench.D1344.D1344.patch 16 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1344.program_ok routing D1344split1_0.1
#print axioms Bench.D1344.result
theorem Bench.D1346.result : Certified Bench.D1346.D1346.patch 16 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1346.program_ok routing D1344split1_0.2
#print axioms Bench.D1346.result
