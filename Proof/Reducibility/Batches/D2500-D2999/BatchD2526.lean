import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D2526
namespace D2526
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 26), (1, 2), (1, 16), (1, 26), (2, 3), (2, 16), (3, 4), (3, 16), (3, 24), (4, 5), (4, 24), (5, 6), (5, 20), (5, 21), (5, 24), (6, 7), (6, 21), (7, 8), (7, 18), (7, 21), (8, 9), (8, 18), (9, 10), (9, 17), (9, 18), (9, 23), (10, 11), (10, 23), (11, 12), (11, 22), (11, 23), (12, 13), (12, 22), (13, 14), (13, 19), (13, 22), (13, 25), (14, 15), (14, 25), (15, 25), (15, 26), (16, 17), (16, 19), (16, 20), (16, 24), (16, 26), (17, 18), (17, 19), (17, 20), (17, 21), (17, 23), (18, 21), (19, 22), (19, 23), (19, 25), (19, 26), (20, 21), (20, 24), (22, 23), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 42], [[1, 2, 42]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 47], [[4, 5, 47]]⟩,
  ⟨[], 1, [44, 57], [[44, 47, 57]]⟩,
  ⟨[(0, 3)], 2, [41, 56], [[56, 57, 61], [41, 42, 61]]⟩,
  ⟨[(0, 4)], 1, [43, 49], [[43, 44, 49]]⟩,
  ⟨[], 1, [52, 55], [[49, 52, 55]]⟩,
  ⟨[(0, 6)], 1, [36, 38], [[36, 38, 56]]⟩,
  ⟨[(0, 7)], 2, [37, 60], [[54, 55, 60], [36, 37, 54]]⟩,
  ⟨[(5, 7)], 1, [25, 27], [[25, 27, 52]]⟩,
  ⟨[(7, 8)], 1, [26, 48], [[25, 26, 48]]⟩,
  ⟨[], 1, [51, 53], [[48, 51, 53]]⟩,
  ⟨[(4, 10)], 2, [45, 58], [[50, 51, 58], [43, 45, 50]]⟩,
  ⟨[], 1, [14, 15], [[14, 15, 58]]⟩,
  ⟨[(9, 11)], 2, [16, 46], [[45, 46, 59], [14, 16, 59]]⟩,
  ⟨[(8, 11)], 1, [22, 23], [[22, 23, 26]]⟩,
  ⟨[(4, 11)], 2, [19, 21], [[20, 21, 53], [19, 20, 23]]⟩,
  ⟨[(6, 12)], 1, [33, 34], [[33, 34, 37]]⟩,
  ⟨[(5, 12)], 2, [30, 32], [[30, 31, 34], [31, 32, 60]]⟩,
  ⟨[(6, 12), (9, 13)], 2, [13, 17], [[13, 15, 18], [17, 18, 21]]⟩,
  ⟨[(7, 12), (9, 13)], 2, [24, 28], [[24, 27, 29], [28, 29, 32]]⟩,
  ⟨[(0, 12), (3, 13)], 2, [35, 39], [[39, 40, 41], [35, 38, 40]]⟩,
  ⟨[(8, 13)], 1, [9, 10], [[9, 10, 46]]⟩,
  ⟨[(10, 13)], 2, [8, 11], [[8, 10, 12], [11, 12, 16]]⟩,
  ⟨[(2, 13), (10, 14)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(0, 1), (1, 13), (2, 14), (3, 14), (4, 10), (5, 7), (6, 9), (7, 11), (8, 10), (9, 13), (10, 14), (11, 13), (12, 13)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 38414665, 1190217, 78673226057, 18761, 35145, 2437556553, 139077961, 1097, 284831656265, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [34], [], [0], [], [0, 1], [], [], [2], [], [], [], [2, 3], [], [9], [], [], [9, 10], [], [15], [], [], [15, 16], [], [], [7], [], [], [7, 8], [], [11], [], [], [11, 13], [], [], [6], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [0, 1, 2, 3, 4, 9, 10, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29], [0, 1, 2, 3, 4, 17, 18], [0, 1, 4], [33, 34], [15, 16, 23], [7, 8, 11, 12, 13, 24, 25, 26, 28], [9, 10, 14, 15, 16, 19, 20, 22, 23], [9, 10, 14, 15, 16, 22, 23], [24], [9, 10, 14], [11, 13, 26], [7, 8, 11, 12, 13, 25, 26], [27], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 32, 33, 34], [19], [2, 3, 18], [7, 8, 12], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2526


open D2526
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2526
namespace Bench.D3810
namespace D3810
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 25), (1, 2), (1, 23), (1, 25), (2, 3), (2, 23), (3, 4), (3, 19), (3, 23), (4, 5), (4, 19), (5, 6), (5, 16), (5, 18), (5, 19), (6, 7), (6, 18), (6, 24), (7, 8), (7, 24), (8, 9), (8, 22), (8, 24), (9, 10), (9, 22), (10, 11), (10, 17), (10, 22), (11, 12), (11, 16), (11, 17), (11, 21), (12, 13), (12, 21), (13, 14), (13, 20), (13, 21), (13, 26), (14, 15), (14, 26), (15, 25), (15, 26), (16, 17), (16, 18), (16, 19), (16, 20), (16, 21), (17, 18), (17, 22), (18, 22), (18, 24), (19, 20), (19, 23), (20, 21), (20, 23), (20, 25), (20, 26), (22, 24), (23, 25), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [37, 39, 58], [[37, 39, 58]]⟩,
  ⟨[(0, 2)], 1, [38, 55], [[37, 38, 55]]⟩,
  ⟨[(0, 3)], 1, [57, 61], [[57, 58, 61]]⟩,
  ⟨[(3, 4)], 1, [56, 60], [[56, 57, 60]]⟩,
  ⟨[(0, 5)], 1, [47, 48], [[47, 48, 55]]⟩,
  ⟨[(4, 6)], 2, [46, 54], [[46, 47, 53], [53, 54, 56]]⟩,
  ⟨[(1, 6)], 1, [36, 41], [[36, 39, 41]]⟩,
  ⟨[(3, 6)], 2, [40, 42], [[42, 43, 61], [40, 41, 43]]⟩,
  ⟨[(5, 7)], 1, [14, 16], [[14, 16, 46]]⟩,
  ⟨[(4, 8)], 1, [31, 33], [[31, 33, 48]]⟩,
  ⟨[(7, 9)], 1, [15, 45], [[14, 15, 45]]⟩,
  ⟨[(8, 9)], 2, [32, 49], [[31, 32, 44], [44, 45, 49]]⟩,
  ⟨[(2, 9), (7, 10)], 2, [30, 34], [[30, 33, 35], [34, 35, 38]]⟩,
  ⟨[(5, 10)], 1, [2], [[1, 2, 42]]⟩,
  ⟨[(0, 9)], 2, [0, 4], [[4, 5, 60], [0, 2, 5]]⟩,
  ⟨[], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(1, 10)], 2, [6, 9], [[9, 10, 54], [6, 7, 10]]⟩,
  ⟨[(4, 10)], 2, [8, 11], [[8, 9, 12], [11, 12, 16]]⟩,
  ⟨[(2, 11)], 1, [27, 28], [[27, 28, 32]]⟩,
  ⟨[(7, 11)], 2, [29, 51], [[49, 50, 51], [28, 29, 50]]⟩,
  ⟨[(8, 12)], 1, [13, 18], [[13, 15, 18]]⟩,
  ⟨[(8, 12)], 2, [19, 59], [[18, 19, 52], [51, 52, 59]]⟩,
  ⟨[], 1, [23, 24], [[23, 24, 59]]⟩,
  ⟨[(11, 14)], 2, [22, 25], [[22, 23, 26], [25, 26, 29]]⟩,
  ⟨[(11, 13), (12, 14)], 2, [17, 20], [[20, 21, 24], [17, 19, 21]]⟩,
  ⟨[(0, 9), (2, 4), (3, 10), (5, 8), (6, 13), (7, 14), (8, 11), (9, 12), (10, 14), (11, 12), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18761, 307374409, 35145, 585, 155865721161, 8763091273, 9578825, 17, 534857, 4, 568182581577],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [17], [], [15], [], [], [14, 15], [], [11], [], [], [], [11, 12], [], [7], [], [], [1], [], [], [0, 1], [], [2], [], [], [2, 3], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 21, 22, 23], [10], [], [], [19], [], [], [19, 20], [], [], [28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [27, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 22, 23], [23], [11, 12, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 19, 20, 21, 22, 23, 24, 31, 34], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [2, 3, 9], [0, 1, 4, 5, 6, 7], [5, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 19, 20, 21, 22, 23, 24, 25, 29, 31, 34], [13, 14, 15], [19, 20, 34], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24, 25, 29, 30, 31, 34], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 29, 30, 31, 32, 34], [35], [0, 1, 4], [16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 29, 30, 31, 32, 33, 34, 35]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3810


open D3810
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3810
noncomputable def D2526seed1_0 := weave 24 Bench.D2526.init Bench.D3810.init
theorem D2526v0 : Verified Wide16x1.dims Wide16x1.wires D2526seed1_0 0 D2526seed1_0 := start _ _ _
def D2526x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [2, 42], [[1, 2, 42]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 47], [[4, 5, 47]]⟩,
  ⟨[], 1, [44, 57], [[44, 47, 57]]⟩,
  ⟨[(0, 3)], 2, [41, 56], [[56, 57, 61], [41, 42, 61]]⟩,
  ⟨[(0, 4)], 1, [43, 49], [[43, 44, 49]]⟩,
  ⟨[], 1, [52, 55], [[49, 52, 55]]⟩,
  ⟨[(0, 6)], 1, [36, 38], [[36, 38, 56]]⟩,
  ⟨[(0, 7)], 2, [37, 60], [[54, 55, 60], [36, 37, 54]]⟩,
  ⟨[(5, 7)], 1, [25, 27], [[25, 27, 52]]⟩,
  ⟨[(7, 8)], 1, [26, 48], [[25, 26, 48]]⟩,
  ⟨[], 1, [51, 53], [[48, 51, 53]]⟩,
  ⟨[(4, 10)], 2, [45, 58], [[50, 51, 58], [43, 45, 50]]⟩,
  ⟨[], 1, [14, 15], [[14, 15, 58]]⟩,
  ⟨[(9, 11)], 2, [16, 46], [[45, 46, 59], [14, 16, 59]]⟩,
  ⟨[(8, 11)], 1, [22, 23], [[22, 23, 26]]⟩,
  ⟨[(4, 11)], 2, [19, 21], [[20, 21, 53], [19, 20, 23]]⟩,
  ⟨[(6, 12)], 1, [33, 34], [[33, 34, 37]]⟩,
  ⟨[(5, 12)], 2, [30, 32], [[30, 31, 34], [31, 32, 60]]⟩,
  ⟨[(6, 12), (9, 13)], 2, [13, 17], [[13, 15, 18], [17, 18, 21]]⟩,
  ⟨[(7, 12), (9, 13)], 2, [24, 28], [[24, 27, 29], [28, 29, 32]]⟩,
  ⟨[(0, 12), (3, 13)], 2, [35, 39], [[39, 40, 41], [35, 38, 40]]⟩,
  ⟨[(8, 13)], 1, [9, 10], [[9, 10, 46]]⟩,
  ⟨[(10, 13)], 2, [8, 11], [[8, 10, 12], [11, 12, 16]]⟩,
  ⟨[(2, 13), (10, 14)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(0, 1), (1, 13), (2, 14), (3, 14), (4, 10), (5, 7), (6, 9), (7, 11), (8, 10), (9, 13), (10, 14), (11, 13), (12, 13)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [37, 39, 58], [[37, 39, 58]]⟩,
  ⟨[(0, 2)], 1, [38, 55], [[37, 38, 55]]⟩,
  ⟨[(0, 3)], 1, [57, 61], [[57, 58, 61]]⟩,
  ⟨[(3, 4)], 1, [56, 60], [[56, 57, 60]]⟩,
  ⟨[(0, 5)], 1, [47, 48], [[47, 48, 55]]⟩,
  ⟨[(4, 6)], 2, [46, 54], [[46, 47, 53], [53, 54, 56]]⟩,
  ⟨[(1, 6)], 1, [36, 41], [[36, 39, 41]]⟩,
  ⟨[(3, 6)], 2, [40, 42], [[42, 43, 61], [40, 41, 43]]⟩,
  ⟨[(5, 7)], 1, [14, 16], [[14, 16, 46]]⟩,
  ⟨[(4, 8)], 1, [31, 33], [[31, 33, 48]]⟩,
  ⟨[(7, 9)], 1, [15, 45], [[14, 15, 45]]⟩,
  ⟨[(8, 9)], 2, [32, 49], [[31, 32, 44], [44, 45, 49]]⟩,
  ⟨[(2, 9), (7, 10)], 2, [30, 34], [[30, 33, 35], [34, 35, 38]]⟩,
  ⟨[(5, 10)], 1, [2], [[1, 2, 42]]⟩,
  ⟨[(0, 9)], 2, [0, 4], [[4, 5, 60], [0, 2, 5]]⟩,
  ⟨[], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(1, 10)], 2, [6, 9], [[9, 10, 54], [6, 7, 10]]⟩,
  ⟨[(4, 10)], 2, [8, 11], [[8, 9, 12], [11, 12, 16]]⟩,
  ⟨[(2, 11)], 1, [27, 28], [[27, 28, 32]]⟩,
  ⟨[(7, 11)], 2, [29, 51], [[49, 50, 51], [28, 29, 50]]⟩,
  ⟨[(8, 12)], 1, [13, 18], [[13, 15, 18]]⟩,
  ⟨[(8, 12)], 2, [19, 59], [[18, 19, 52], [51, 52, 59]]⟩,
  ⟨[], 1, [23, 24], [[23, 24, 59]]⟩,
  ⟨[(11, 14)], 2, [22, 25], [[22, 23, 26], [25, 26, 29]]⟩,
  ⟨[(11, 13), (12, 14)], 2, [17, 20], [[20, 21, 24], [17, 19, 21]]⟩,
  ⟨[(0, 9), (2, 4), (3, 10), (5, 8), (6, 13), (7, 14), (8, 11), (9, 12), (10, 14), (11, 12), (13, 14)], 0, [], []⟩] cnv)))))))
theorem D2526ck3 : checkChunk Wide16x1.dims Wide16x1.wires D2526x3 3 D2526seed1_0 = true := by decide +kernel
theorem D2526v3 : Verified Wide16x1.dims Wide16x1.wires D2526seed1_0 3 D2526x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D2526v0 D2526ck3
def D2526x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D2526x3)))))
theorem D2526ck6 : checkChunk Wide16x1.dims Wide16x1.wires D2526x6 3 D2526x3 = true := by decide +kernel
theorem D2526v6 : Verified Wide16x1.dims Wide16x1.wires D2526seed1_0 6 D2526x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D2526v3 D2526ck6
def D2526x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D2526x6)))))
theorem D2526ck9 : checkChunk Wide16x1.dims Wide16x1.wires D2526x9 3 D2526x6 = true := by decide +kernel
theorem D2526v9 : Verified Wide16x1.dims Wide16x1.wires D2526seed1_0 9 D2526x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D2526v6 D2526ck9
def D2526x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D2526x9)))))
theorem D2526ck12 : checkChunk Wide16x1.dims Wide16x1.wires D2526x12 3 D2526x9 = true := by decide +kernel
theorem D2526v12 : Verified Wide16x1.dims Wide16x1.wires D2526seed1_0 12 D2526x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D2526v9 D2526ck12
def D2526x15 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D2526x12)))))
theorem D2526ck15 : checkChunk Wide16x1.dims Wide16x1.wires D2526x15 3 D2526x12 = true := by decide +kernel
theorem D2526v15 : Verified Wide16x1.dims Wide16x1.wires D2526seed1_0 15 D2526x15 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D2526v12 D2526ck15
def D2526x18 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D2526x15)))))
theorem D2526ck18 : checkChunk Wide16x1.dims Wide16x1.wires D2526x18 3 D2526x15 = true := by decide +kernel
theorem D2526v18 : Verified Wide16x1.dims Wide16x1.wires D2526seed1_0 18 D2526x18 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D2526v15 D2526ck18
theorem D2526ck21 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 3 D2526x18 = true := by decide +kernel
theorem D2526v21 : Verified Wide16x1.dims Wide16x1.wires D2526seed1_0 21 (validMask Wide16x1.dims) := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D2526v18 D2526ck21
theorem D2526split1_0 : Full gs net Bench.D2526.init 21 ∧ Full gs net Bench.D3810.init 21 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D2526v21
theorem Bench.D2526.result : Certified Bench.D2526.D2526.patch 21 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2526.program_ok routing D2526split1_0.1
#print axioms Bench.D2526.result
theorem Bench.D3810.result : Certified Bench.D3810.D3810.patch 21 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3810.program_ok routing D2526split1_0.2
#print axioms Bench.D3810.result
