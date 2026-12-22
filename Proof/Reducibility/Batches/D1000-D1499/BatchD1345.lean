import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D1345
namespace D1345
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 26), (1, 2), (1, 24), (1, 26), (2, 3), (2, 24), (3, 4), (3, 19), (3, 24), (4, 5), (4, 19), (4, 20), (5, 6), (5, 20), (6, 7), (6, 18), (6, 20), (7, 8), (7, 18), (8, 9), (8, 16), (8, 18), (9, 10), (9, 16), (10, 11), (10, 16), (10, 17), (11, 12), (11, 17), (11, 22), (12, 13), (12, 22), (12, 25), (13, 14), (13, 25), (14, 15), (14, 23), (14, 25), (15, 21), (15, 23), (15, 26), (16, 17), (16, 18), (17, 18), (17, 19), (17, 20), (17, 22), (18, 20), (19, 20), (19, 21), (19, 22), (19, 24), (21, 22), (21, 23), (21, 24), (21, 26), (22, 23), (22, 25), (23, 25), (24, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 42], [[1, 2, 42]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 61], [[4, 5, 61]]⟩,
  ⟨[(0, 2)], 2, [40, 56], [[56, 57, 61], [40, 42, 57]]⟩,
  ⟨[(2, 3)], 1, [41, 55], [[40, 41, 55]]⟩,
  ⟨[], 1, [54, 58], [[54, 55, 58]]⟩,
  ⟨[(4, 5)], 1, [51, 52], [[51, 52, 54]]⟩,
  ⟨[(4, 6)], 1, [59, 60], [[58, 59, 60]]⟩,
  ⟨[(4, 7)], 1, [46, 48], [[46, 48, 52]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 48]]⟩,
  ⟨[(6, 8)], 2, [29, 34], [[33, 34, 59], [29, 31, 33]]⟩,
  ⟨[(2, 8), (5, 9)], 2, [53], [[51, 53, 56]]⟩,
  ⟨[(3, 7), (4, 8)], 2, [37, 39], [[37, 38, 41], [38, 39, 60]]⟩,
  ⟨[(0, 8)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(4, 8)], 2, [6, 9], [[6, 7, 10], [9, 10, 53]]⟩,
  ⟨[(6, 9)], 1, [26, 28], [[26, 28, 30]]⟩,
  ⟨[], 1, [27, 43], [[27, 28, 43]]⟩,
  ⟨[], 1, [44, 45], [[43, 44, 45]]⟩,
  ⟨[(3, 11)], 2, [49, 50], [[45, 47, 49], [46, 47, 50]]⟩,
  ⟨[(0, 11), (5, 12)], 2, [32, 35], [[32, 34, 36], [35, 36, 39]]⟩,
  ⟨[(5, 11), (6, 12)], 2, [8, 13], [[8, 9, 12], [12, 13, 50]]⟩,
  ⟨[], 1, [11, 15], [[11, 13, 15]]⟩,
  ⟨[(0, 12)], 2, [14, 17], [[14, 15, 18], [17, 18, 49]]⟩,
  ⟨[(3, 13)], 1, [22, 23], [[22, 23, 44]]⟩,
  ⟨[(3, 13)], 2, [16, 19], [[16, 17, 20], [19, 20, 23]]⟩,
  ⟨[(3, 13), (10, 14)], 2, [21, 24], [[24, 25, 27], [21, 22, 25]]⟩,
  ⟨[(0, 1), (1, 4), (2, 8), (3, 11), (5, 12), (6, 11), (7, 10), (8, 13), (9, 14), (10, 14), (11, 13)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4802889, 287918409, 149833, 585, 8521, 1276228749641, 2234075465, 314156075337, 17, 17803331913, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [34], [], [19], [], [], [17, 19], [], [8], [], [], [7], [], [], [5, 7], [], [2], [], [], [2, 3], [], [1], [], [0, 1], [], [], [16], [], [], [24], [], [], [10], [], [], [10, 11], [], [20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [0, 1, 15], [2, 3, 4], [0, 1, 2, 3, 4, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 12, 14, 15], [16, 25], [5, 6, 7], [8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 25, 26], [17, 18, 19], [10, 11, 20, 21, 23, 24, 27, 29, 30], [20, 30], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34], [10, 11, 21, 23, 24, 27], [23, 24], [10, 11, 21], [33, 34]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1345


open D1345
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1345
namespace Bench.D1347
namespace D1347
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 25), (1, 2), (1, 25), (1, 26), (2, 3), (2, 23), (2, 26), (3, 4), (3, 23), (4, 5), (4, 22), (4, 23), (5, 6), (5, 20), (5, 22), (6, 7), (6, 20), (7, 8), (7, 20), (7, 21), (8, 9), (8, 21), (9, 10), (9, 16), (9, 17), (9, 21), (10, 11), (10, 16), (11, 12), (11, 16), (11, 19), (12, 13), (12, 19), (13, 14), (13, 18), (13, 19), (14, 15), (14, 18), (14, 24), (15, 24), (15, 25), (16, 17), (16, 19), (17, 18), (17, 19), (17, 20), (17, 21), (18, 19), (18, 20), (18, 22), (18, 24), (20, 21), (20, 22), (22, 23), (22, 24), (23, 24), (23, 26), (24, 25), (24, 26), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [57, 58, 60], [[57, 58, 60]]⟩,
  ⟨[], 1, [59, 61], [[59, 60, 61]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 61]]⟩,
  ⟨[(1, 3)], 2, [3, 7], [[7, 8, 58], [3, 5, 8]]⟩,
  ⟨[(2, 4)], 1, [41, 42], [[41, 42, 59]]⟩,
  ⟨[(4, 5)], 1, [38, 40], [[38, 40, 41]]⟩,
  ⟨[], 1, [39, 52], [[39, 40, 52]]⟩,
  ⟨[(0, 6)], 2, [51, 55], [[55, 56, 57], [51, 52, 56]]⟩,
  ⟨[], 1, [12, 13], [[12, 13, 55]]⟩,
  ⟨[(2, 7)], 2, [6, 9], [[9, 10, 13], [6, 7, 10]]⟩,
  ⟨[(2, 8)], 1, [11, 16], [[11, 12, 16]]⟩,
  ⟨[(6, 8)], 2, [15, 50], [[15, 16, 54], [50, 51, 54]]⟩,
  ⟨[(4, 9)], 1, [2], [[1, 2, 42]]⟩,
  ⟨[(1, 8)], 2, [0], [[0, 2, 4]]⟩,
  ⟨[(4, 8)], 1, [45, 47], [[45, 47, 50]]⟩,
  ⟨[], 1, [48, 53], [[47, 48, 53]]⟩,
  ⟨[(9, 10)], 1, [26, 27], [[26, 27, 48]]⟩,
  ⟨[(10, 11)], 1, [25, 43], [[25, 26, 43]]⟩,
  ⟨[(8, 11)], 2, [44, 49], [[43, 44, 46], [45, 46, 49]]⟩,
  ⟨[(9, 12)], 1, [20, 21], [[20, 21, 53]]⟩,
  ⟨[(10, 12)], 2, [19, 22], [[22, 23, 27], [19, 21, 23]]⟩,
  ⟨[(1, 12), (10, 13)], 2, [14, 17], [[17, 18, 20], [14, 15, 18]]⟩,
  ⟨[(0, 12), (9, 13)], 2, [35, 37], [[36, 37, 49], [35, 36, 39]]⟩,
  ⟨[(8, 13)], 1, [24, 29], [[24, 25, 29]]⟩,
  ⟨[(11, 13)], 2, [28, 32], [[28, 29, 31], [31, 32, 44]]⟩,
  ⟨[(8, 13)], 2, [30, 33], [[33, 34, 37], [30, 32, 34]]⟩,
  ⟨[(0, 4), (1, 3), (2, 7), (3, 7), (4, 6), (5, 6), (6, 9), (8, 10), (9, 11), (11, 13), (12, 14), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[38423113, 71977545, 78673234505, 4585048649, 35401, 2247241, 4681, 137, 1143825123913, 4, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [18], [], [], [], [32], [], [24], [], [], [23, 24], [], [], [22], [], [8], [], [7, 8], [], [], [10], [], [], [], [9, 10], [], [4], [], [2, 4], [], [], [1], [], [], [0, 1], [], [6], [], [29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [14], [2, 3, 4], [0, 1, 2, 3, 4, 5, 12, 13, 14], [2, 3, 4, 12, 14], [7, 8, 9, 10, 11, 15, 16], [9, 10, 15], [0, 1, 5], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22], [6, 28], [7, 8, 11], [20, 22], [23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 27, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28], [31, 32], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 33, 34, 35], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 35], [18, 33]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1347


open D1347
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1347
noncomputable def D1345seed1_0 := weave 24 Bench.D1345.init Bench.D1347.init
theorem D1345v0 : Verified Wide16x1.dims Wide16x1.wires D1345seed1_0 0 D1345seed1_0 := start _ _ _
def D1345x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [2, 42], [[1, 2, 42]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 61], [[4, 5, 61]]⟩,
  ⟨[(0, 2)], 2, [40, 56], [[56, 57, 61], [40, 42, 57]]⟩,
  ⟨[(2, 3)], 1, [41, 55], [[40, 41, 55]]⟩,
  ⟨[], 1, [54, 58], [[54, 55, 58]]⟩,
  ⟨[(4, 5)], 1, [51, 52], [[51, 52, 54]]⟩,
  ⟨[(4, 6)], 1, [59, 60], [[58, 59, 60]]⟩,
  ⟨[(4, 7)], 1, [46, 48], [[46, 48, 52]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 48]]⟩,
  ⟨[(6, 8)], 2, [29, 34], [[33, 34, 59], [29, 31, 33]]⟩,
  ⟨[(2, 8), (5, 9)], 2, [53], [[51, 53, 56]]⟩,
  ⟨[(3, 7), (4, 8)], 2, [37, 39], [[37, 38, 41], [38, 39, 60]]⟩,
  ⟨[(0, 8)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(4, 8)], 2, [6, 9], [[6, 7, 10], [9, 10, 53]]⟩,
  ⟨[(6, 9)], 1, [26, 28], [[26, 28, 30]]⟩,
  ⟨[], 1, [27, 43], [[27, 28, 43]]⟩,
  ⟨[], 1, [44, 45], [[43, 44, 45]]⟩,
  ⟨[(3, 11)], 2, [49, 50], [[45, 47, 49], [46, 47, 50]]⟩,
  ⟨[(0, 11), (5, 12)], 2, [32, 35], [[32, 34, 36], [35, 36, 39]]⟩,
  ⟨[(5, 11), (6, 12)], 2, [8, 13], [[8, 9, 12], [12, 13, 50]]⟩,
  ⟨[], 1, [11, 15], [[11, 13, 15]]⟩,
  ⟨[(0, 12)], 2, [14, 17], [[14, 15, 18], [17, 18, 49]]⟩,
  ⟨[(3, 13)], 1, [22, 23], [[22, 23, 44]]⟩,
  ⟨[(3, 13)], 2, [16, 19], [[16, 17, 20], [19, 20, 23]]⟩,
  ⟨[(3, 13), (10, 14)], 2, [21, 24], [[24, 25, 27], [21, 22, 25]]⟩,
  ⟨[(0, 1), (1, 4), (2, 8), (3, 11), (5, 12), (6, 11), (7, 10), (8, 13), (9, 14), (10, 14), (11, 13)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [57, 58, 60], [[57, 58, 60]]⟩,
  ⟨[], 1, [59, 61], [[59, 60, 61]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 61]]⟩,
  ⟨[(1, 3)], 2, [3, 7], [[7, 8, 58], [3, 5, 8]]⟩,
  ⟨[(2, 4)], 1, [41, 42], [[41, 42, 59]]⟩,
  ⟨[(4, 5)], 1, [38, 40], [[38, 40, 41]]⟩,
  ⟨[], 1, [39, 52], [[39, 40, 52]]⟩,
  ⟨[(0, 6)], 2, [51, 55], [[55, 56, 57], [51, 52, 56]]⟩,
  ⟨[], 1, [12, 13], [[12, 13, 55]]⟩,
  ⟨[(2, 7)], 2, [6, 9], [[9, 10, 13], [6, 7, 10]]⟩,
  ⟨[(2, 8)], 1, [11, 16], [[11, 12, 16]]⟩,
  ⟨[(6, 8)], 2, [15, 50], [[15, 16, 54], [50, 51, 54]]⟩,
  ⟨[(4, 9)], 1, [2], [[1, 2, 42]]⟩,
  ⟨[(1, 8)], 2, [0], [[0, 2, 4]]⟩,
  ⟨[(4, 8)], 1, [45, 47], [[45, 47, 50]]⟩,
  ⟨[], 1, [48, 53], [[47, 48, 53]]⟩,
  ⟨[(9, 10)], 1, [26, 27], [[26, 27, 48]]⟩,
  ⟨[(10, 11)], 1, [25, 43], [[25, 26, 43]]⟩,
  ⟨[(8, 11)], 2, [44, 49], [[43, 44, 46], [45, 46, 49]]⟩,
  ⟨[(9, 12)], 1, [20, 21], [[20, 21, 53]]⟩,
  ⟨[(10, 12)], 2, [19, 22], [[22, 23, 27], [19, 21, 23]]⟩,
  ⟨[(1, 12), (10, 13)], 2, [14, 17], [[17, 18, 20], [14, 15, 18]]⟩,
  ⟨[(0, 12), (9, 13)], 2, [35, 37], [[36, 37, 49], [35, 36, 39]]⟩,
  ⟨[(8, 13)], 1, [24, 29], [[24, 25, 29]]⟩,
  ⟨[(11, 13)], 2, [28, 32], [[28, 29, 31], [31, 32, 44]]⟩,
  ⟨[(8, 13)], 2, [30, 33], [[33, 34, 37], [30, 32, 34]]⟩,
  ⟨[(0, 4), (1, 3), (2, 7), (3, 7), (4, 6), (5, 6), (6, 9), (8, 10), (9, 11), (11, 13), (12, 14), (13, 14)], 0, [], []⟩] cnv)))))))
theorem D1345ck3 : checkChunk Wide16x1.dims Wide16x1.wires D1345x3 3 D1345seed1_0 = true := by decide +kernel
theorem D1345v3 : Verified Wide16x1.dims Wide16x1.wires D1345seed1_0 3 D1345x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1345v0 D1345ck3
def D1345x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1345x3)))))
theorem D1345ck6 : checkChunk Wide16x1.dims Wide16x1.wires D1345x6 3 D1345x3 = true := by decide +kernel
theorem D1345v6 : Verified Wide16x1.dims Wide16x1.wires D1345seed1_0 6 D1345x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1345v3 D1345ck6
def D1345x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1345x6)))))
theorem D1345ck9 : checkChunk Wide16x1.dims Wide16x1.wires D1345x9 3 D1345x6 = true := by decide +kernel
theorem D1345v9 : Verified Wide16x1.dims Wide16x1.wires D1345seed1_0 9 D1345x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1345v6 D1345ck9
def D1345x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1345x9)))))
theorem D1345ck12 : checkChunk Wide16x1.dims Wide16x1.wires D1345x12 3 D1345x9 = true := by decide +kernel
theorem D1345v12 : Verified Wide16x1.dims Wide16x1.wires D1345seed1_0 12 D1345x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1345v9 D1345ck12
def D1345x15 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1345x12)))))
theorem D1345ck15 : checkChunk Wide16x1.dims Wide16x1.wires D1345x15 3 D1345x12 = true := by decide +kernel
theorem D1345v15 : Verified Wide16x1.dims Wide16x1.wires D1345seed1_0 15 D1345x15 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1345v12 D1345ck15
theorem D1345ck18 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 3 D1345x15 = true := by decide +kernel
theorem D1345v18 : Verified Wide16x1.dims Wide16x1.wires D1345seed1_0 18 (validMask Wide16x1.dims) := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1345v15 D1345ck18
theorem D1345split1_0 : Full gs net Bench.D1345.init 18 ∧ Full gs net Bench.D1347.init 18 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D1345v18
theorem Bench.D1345.result : Certified Bench.D1345.D1345.patch 18 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1345.program_ok routing D1345split1_0.1
#print axioms Bench.D1345.result
theorem Bench.D1347.result : Certified Bench.D1347.D1347.patch 18 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1347.program_ok routing D1345split1_0.2
#print axioms Bench.D1347.result
