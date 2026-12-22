import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D1354
namespace D1354
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 26), (1, 2), (1, 24), (1, 26), (2, 3), (2, 23), (2, 24), (3, 4), (3, 23), (4, 5), (4, 23), (4, 25), (5, 6), (5, 22), (5, 25), (6, 7), (6, 22), (7, 8), (7, 20), (7, 22), (8, 9), (8, 19), (8, 20), (9, 10), (9, 19), (10, 11), (10, 16), (10, 19), (11, 12), (11, 16), (11, 18), (12, 13), (12, 18), (13, 14), (13, 18), (13, 21), (14, 15), (14, 21), (15, 17), (15, 21), (15, 26), (16, 17), (16, 18), (16, 19), (17, 18), (17, 19), (17, 20), (17, 21), (17, 26), (18, 21), (19, 20), (20, 22), (20, 24), (20, 26), (22, 24), (22, 25), (23, 24), (23, 25), (24, 25), (24, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [43, 45, 47], [[43, 45, 47]]⟩,
  ⟨[(1, 2)], 1, [28, 29], [[28, 29, 45]]⟩,
  ⟨[], 1, [25, 26], [[25, 26, 29]]⟩,
  ⟨[(1, 4)], 1, [48, 52], [[47, 48, 52]]⟩,
  ⟨[(1, 4)], 2, [22, 24], [[23, 24, 52], [22, 23, 26]]⟩,
  ⟨[(1, 5)], 1, [50, 55], [[48, 50, 55]]⟩,
  ⟨[(0, 6)], 1, [44, 46], [[43, 44, 46]]⟩,
  ⟨[(5, 7)], 1, [40, 42], [[40, 42, 50]]⟩,
  ⟨[(5, 8)], 2, [41, 51], [[40, 41, 49], [46, 49, 51]]⟩,
  ⟨[(2, 7), (6, 8)], 2, [27, 32], [[31, 32, 44], [27, 28, 31]]⟩,
  ⟨[(5, 8)], 1, [2], [[1, 2, 42]]⟩,
  ⟨[(0, 8)], 1, [54, 61], [[54, 55, 61]]⟩,
  ⟨[(0, 8)], 2, [0, 4], [[4, 5, 61], [0, 2, 5]]⟩,
  ⟨[(0, 9)], 1, [53, 56], [[53, 54, 56]]⟩,
  ⟨[], 1, [57, 60], [[56, 57, 60]]⟩,
  ⟨[], 1, [58, 59], [[58, 59, 60]]⟩,
  ⟨[(10, 12)], 1, [15, 16], [[15, 16, 57]]⟩,
  ⟨[(10, 12)], 2, [11, 12], [[11, 13, 16], [12, 13, 59]]⟩,
  ⟨[(1, 12), (9, 13)], 2, [19, 21], [[20, 21, 53], [19, 20, 24]]⟩,
  ⟨[(0, 12), (11, 13)], 2, [3, 7], [[7, 8, 58], [3, 4, 8]]⟩,
  ⟨[(10, 12), (11, 13)], 2, [14, 17], [[17, 18, 21], [14, 15, 18]]⟩,
  ⟨[(5, 13)], 1, [30, 34], [[30, 32, 34]]⟩,
  ⟨[(6, 13)], 2, [33, 37], [[33, 34, 36], [36, 37, 51]]⟩,
  ⟨[(9, 13), (11, 14)], 2, [6, 9], [[9, 10, 12], [6, 7, 10]]⟩,
  ⟨[(2, 13), (11, 14)], 2, [35, 38], [[35, 37, 39], [38, 39, 41]]⟩,
  ⟨[(0, 8), (1, 10), (3, 11), (4, 10), (5, 12), (6, 12), (7, 8), (8, 10), (9, 11), (11, 12)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[306858569, 1418585590345, 4467608137, 9062985, 1198665, 147275270729, 35401, 137, 17, 8777, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [20], [], [], [10], [], [3], [], [2, 3], [], [], [], [13], [], [8], [], [], [7, 8], [], [], [12], [], [31], [], [], [31, 33], [], [24], [], [], [6], [], [4, 6], [], [], [0], [], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [0, 1, 4, 5, 6, 23, 24, 25, 26, 28], [23, 24], [31, 33, 34], [0, 1, 4, 5, 6, 25, 26], [0, 1, 4, 5, 6, 23, 24, 25, 26, 28, 31, 33, 34, 35], [0, 1, 4, 5, 6, 12, 23, 24, 25, 26, 28, 30, 31, 32, 33, 34, 35], [0, 1, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35], [4, 5, 6], [12, 30], [7, 8, 11], [2, 3, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18], [2, 3, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21], [2, 3, 9, 10, 13, 14, 15, 16, 17], [13, 15], [9, 10], [2, 3, 14], [2, 3, 9, 10, 14, 16], [19, 20]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1354


open D1354
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1354
namespace Bench.D1495
namespace D1495
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 26), (1, 2), (1, 19), (1, 26), (2, 3), (2, 19), (2, 21), (3, 4), (3, 21), (3, 23), (4, 5), (4, 23), (5, 6), (5, 18), (5, 23), (6, 7), (6, 18), (7, 8), (7, 16), (7, 18), (8, 9), (8, 16), (9, 10), (9, 16), (9, 17), (9, 20), (10, 11), (10, 17), (10, 25), (11, 12), (11, 25), (12, 13), (12, 22), (12, 25), (13, 14), (13, 22), (13, 24), (14, 15), (14, 24), (15, 24), (15, 26), (16, 18), (16, 20), (17, 19), (17, 20), (17, 22), (17, 24), (17, 25), (18, 20), (18, 23), (19, 20), (19, 21), (19, 24), (19, 26), (20, 21), (20, 23), (21, 23), (22, 24), (22, 25), (24, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 42], [[1, 2, 42]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 55], [[4, 5, 55]]⟩,
  ⟨[(0, 2)], 2, [41, 54], [[41, 42, 61], [54, 55, 61]]⟩,
  ⟨[(0, 3)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[], 1, [8, 53], [[7, 8, 53]]⟩,
  ⟨[], 1, [52, 56], [[52, 53, 56]]⟩,
  ⟨[], 1, [57, 58], [[56, 57, 58]]⟩,
  ⟨[(4, 6)], 2, [6, 11], [[10, 11, 58], [6, 8, 10]]⟩,
  ⟨[(0, 6), (5, 7)], 2, [46, 48], [[45, 46, 52], [45, 48, 54]]⟩,
  ⟨[(6, 7)], 1, [26, 27], [[26, 27, 46]]⟩,
  ⟨[(7, 8)], 1, [24, 29], [[24, 26, 29]]⟩,
  ⟨[], 1, [30, 49], [[29, 30, 49]]⟩,
  ⟨[(6, 9)], 2, [59, 60], [[47, 48, 59], [47, 49, 60]]⟩,
  ⟨[(7, 10)], 1, [25, 44], [[25, 27, 44]]⟩,
  ⟨[(4, 10)], 2, [43, 51], [[43, 44, 50], [50, 51, 57]]⟩,
  ⟨[(9, 11)], 1, [37, 38], [[37, 38, 59]]⟩,
  ⟨[(7, 12)], 2, [33, 35], [[34, 35, 60], [33, 34, 37]]⟩,
  ⟨[(2, 11), (7, 12)], 2, [36, 39], [[39, 40, 41], [36, 38, 40]]⟩,
  ⟨[(6, 11), (7, 12)], 2, [28, 31], [[31, 32, 35], [28, 30, 32]]⟩,
  ⟨[(9, 12)], 1, [15, 16], [[15, 16, 51]]⟩,
  ⟨[(12, 13)], 1, [14, 18], [[14, 15, 18]]⟩,
  ⟨[(10, 13)], 2, [17, 20], [[20, 21, 43], [17, 18, 21]]⟩,
  ⟨[(5, 13), (12, 14)], 2, [9, 12], [[9, 11, 13], [12, 13, 16]]⟩,
  ⟨[(4, 13), (12, 14)], 2, [19, 22], [[19, 20, 23], [22, 23, 25]]⟩,
  ⟨[(0, 1), (1, 3), (2, 3), (3, 4), (4, 12), (5, 10), (6, 10), (7, 13), (8, 14), (9, 14), (10, 11), (11, 14), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1200713, 71979593, 37449, 17, 139088457, 265, 19617436233, 2121, 285905408585, 1095389769, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [34], [], [30], [], [], [26], [], [], [2], [], [], [2, 3], [], [6], [], [], [5, 6], [], [0], [], [0, 1], [], [], [], [21], [], [], [9], [], [], [8, 9], [], [13], [], [], [11], [10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [4, 5, 6], [0, 1, 17], [0, 1, 2, 3, 4, 5, 6, 7, 15, 16, 17, 22, 23, 25, 26, 27, 28, 29, 30], [22], [8, 9, 12, 19, 20, 21], [8, 9, 12, 13, 14, 18, 19, 20, 21], [20, 21], [0, 1, 4, 5, 6, 15, 17], [2, 3, 7], [0, 1, 2, 3, 4, 5, 6, 7, 15, 16, 17, 25, 26, 27, 28, 29, 30], [29, 30], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30], [33, 34], [0, 1, 2, 3, 4, 5, 6, 7, 15, 16, 17, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 15, 16, 17], [25, 26], [13, 14], [8, 9, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1495


open D1495
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1495
noncomputable def D1354seed1_0 := weave 24 Bench.D1354.init Bench.D1495.init
theorem D1354v0 : Verified Wide16x1.dims Wide16x1.wires D1354seed1_0 0 D1354seed1_0 := start _ _ _
def D1354x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [43, 45, 47], [[43, 45, 47]]⟩,
  ⟨[(1, 2)], 1, [28, 29], [[28, 29, 45]]⟩,
  ⟨[], 1, [25, 26], [[25, 26, 29]]⟩,
  ⟨[(1, 4)], 1, [48, 52], [[47, 48, 52]]⟩,
  ⟨[(1, 4)], 2, [22, 24], [[23, 24, 52], [22, 23, 26]]⟩,
  ⟨[(1, 5)], 1, [50, 55], [[48, 50, 55]]⟩,
  ⟨[(0, 6)], 1, [44, 46], [[43, 44, 46]]⟩,
  ⟨[(5, 7)], 1, [40, 42], [[40, 42, 50]]⟩,
  ⟨[(5, 8)], 2, [41, 51], [[40, 41, 49], [46, 49, 51]]⟩,
  ⟨[(2, 7), (6, 8)], 2, [27, 32], [[31, 32, 44], [27, 28, 31]]⟩,
  ⟨[(5, 8)], 1, [2], [[1, 2, 42]]⟩,
  ⟨[(0, 8)], 1, [54, 61], [[54, 55, 61]]⟩,
  ⟨[(0, 8)], 2, [0, 4], [[4, 5, 61], [0, 2, 5]]⟩,
  ⟨[(0, 9)], 1, [53, 56], [[53, 54, 56]]⟩,
  ⟨[], 1, [57, 60], [[56, 57, 60]]⟩,
  ⟨[], 1, [58, 59], [[58, 59, 60]]⟩,
  ⟨[(10, 12)], 1, [15, 16], [[15, 16, 57]]⟩,
  ⟨[(10, 12)], 2, [11, 12], [[11, 13, 16], [12, 13, 59]]⟩,
  ⟨[(1, 12), (9, 13)], 2, [19, 21], [[20, 21, 53], [19, 20, 24]]⟩,
  ⟨[(0, 12), (11, 13)], 2, [3, 7], [[7, 8, 58], [3, 4, 8]]⟩,
  ⟨[(10, 12), (11, 13)], 2, [14, 17], [[17, 18, 21], [14, 15, 18]]⟩,
  ⟨[(5, 13)], 1, [30, 34], [[30, 32, 34]]⟩,
  ⟨[(6, 13)], 2, [33, 37], [[33, 34, 36], [36, 37, 51]]⟩,
  ⟨[(9, 13), (11, 14)], 2, [6, 9], [[9, 10, 12], [6, 7, 10]]⟩,
  ⟨[(2, 13), (11, 14)], 2, [35, 38], [[35, 37, 39], [38, 39, 41]]⟩,
  ⟨[(0, 8), (1, 10), (3, 11), (4, 10), (5, 12), (6, 12), (7, 8), (8, 10), (9, 11), (11, 12)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [2, 42], [[1, 2, 42]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 55], [[4, 5, 55]]⟩,
  ⟨[(0, 2)], 2, [41, 54], [[41, 42, 61], [54, 55, 61]]⟩,
  ⟨[(0, 3)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[], 1, [8, 53], [[7, 8, 53]]⟩,
  ⟨[], 1, [52, 56], [[52, 53, 56]]⟩,
  ⟨[], 1, [57, 58], [[56, 57, 58]]⟩,
  ⟨[(4, 6)], 2, [6, 11], [[10, 11, 58], [6, 8, 10]]⟩,
  ⟨[(0, 6), (5, 7)], 2, [46, 48], [[45, 46, 52], [45, 48, 54]]⟩,
  ⟨[(6, 7)], 1, [26, 27], [[26, 27, 46]]⟩,
  ⟨[(7, 8)], 1, [24, 29], [[24, 26, 29]]⟩,
  ⟨[], 1, [30, 49], [[29, 30, 49]]⟩,
  ⟨[(6, 9)], 2, [59, 60], [[47, 48, 59], [47, 49, 60]]⟩,
  ⟨[(7, 10)], 1, [25, 44], [[25, 27, 44]]⟩,
  ⟨[(4, 10)], 2, [43, 51], [[43, 44, 50], [50, 51, 57]]⟩,
  ⟨[(9, 11)], 1, [37, 38], [[37, 38, 59]]⟩,
  ⟨[(7, 12)], 2, [33, 35], [[34, 35, 60], [33, 34, 37]]⟩,
  ⟨[(2, 11), (7, 12)], 2, [36, 39], [[39, 40, 41], [36, 38, 40]]⟩,
  ⟨[(6, 11), (7, 12)], 2, [28, 31], [[31, 32, 35], [28, 30, 32]]⟩,
  ⟨[(9, 12)], 1, [15, 16], [[15, 16, 51]]⟩,
  ⟨[(12, 13)], 1, [14, 18], [[14, 15, 18]]⟩,
  ⟨[(10, 13)], 2, [17, 20], [[20, 21, 43], [17, 18, 21]]⟩,
  ⟨[(5, 13), (12, 14)], 2, [9, 12], [[9, 11, 13], [12, 13, 16]]⟩,
  ⟨[(4, 13), (12, 14)], 2, [19, 22], [[19, 20, 23], [22, 23, 25]]⟩,
  ⟨[(0, 1), (1, 3), (2, 3), (3, 4), (4, 12), (5, 10), (6, 10), (7, 13), (8, 14), (9, 14), (10, 11), (11, 14), (13, 14)], 0, [], []⟩] cnv)))))))
theorem D1354ck3 : checkChunk Wide16x1.dims Wide16x1.wires D1354x3 3 D1354seed1_0 = true := by decide +kernel
theorem D1354v3 : Verified Wide16x1.dims Wide16x1.wires D1354seed1_0 3 D1354x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1354v0 D1354ck3
def D1354x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1354x3)))))
theorem D1354ck6 : checkChunk Wide16x1.dims Wide16x1.wires D1354x6 3 D1354x3 = true := by decide +kernel
theorem D1354v6 : Verified Wide16x1.dims Wide16x1.wires D1354seed1_0 6 D1354x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1354v3 D1354ck6
def D1354x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1354x6)))))
theorem D1354ck9 : checkChunk Wide16x1.dims Wide16x1.wires D1354x9 3 D1354x6 = true := by decide +kernel
theorem D1354v9 : Verified Wide16x1.dims Wide16x1.wires D1354seed1_0 9 D1354x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1354v6 D1354ck9
def D1354x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1354x9)))))
theorem D1354ck12 : checkChunk Wide16x1.dims Wide16x1.wires D1354x12 3 D1354x9 = true := by decide +kernel
theorem D1354v12 : Verified Wide16x1.dims Wide16x1.wires D1354seed1_0 12 D1354x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1354v9 D1354ck12
def D1354x15 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1354x12)))))
theorem D1354ck15 : checkChunk Wide16x1.dims Wide16x1.wires D1354x15 3 D1354x12 = true := by decide +kernel
theorem D1354v15 : Verified Wide16x1.dims Wide16x1.wires D1354seed1_0 15 D1354x15 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1354v12 D1354ck15
theorem D1354ck18 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 3 D1354x15 = true := by decide +kernel
theorem D1354v18 : Verified Wide16x1.dims Wide16x1.wires D1354seed1_0 18 (validMask Wide16x1.dims) := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1354v15 D1354ck18
theorem D1354split1_0 : Full gs net Bench.D1354.init 18 ∧ Full gs net Bench.D1495.init 18 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D1354v18
theorem Bench.D1354.result : Certified Bench.D1354.D1354.patch 18 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1354.program_ok routing D1354split1_0.1
#print axioms Bench.D1354.result
theorem Bench.D1495.result : Certified Bench.D1495.D1495.patch 18 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1495.program_ok routing D1354split1_0.2
#print axioms Bench.D1495.result
