import Wide15x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires15 Routes15
namespace Bench.D0693
namespace D0693
noncomputable def patch : Patch := ⟨15, 10, [(0, 1), (0, 14), (0, 22), (1, 2), (1, 22), (1, 23), (2, 3), (2, 23), (3, 4), (3, 20), (3, 23), (4, 5), (4, 20), (5, 6), (5, 20), (5, 21), (6, 7), (6, 21), (7, 8), (7, 16), (7, 18), (7, 21), (8, 9), (8, 18), (9, 10), (9, 18), (9, 24), (10, 11), (10, 24), (11, 12), (11, 19), (11, 24), (12, 13), (12, 16), (12, 17), (12, 19), (13, 14), (13, 17), (14, 15), (14, 17), (14, 22), (15, 16), (15, 17), (15, 20), (15, 21), (15, 22), (15, 23), (16, 17), (16, 18), (16, 19), (16, 21), (18, 19), (18, 24), (19, 24), (20, 21), (20, 23), (22, 23)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 40], [[1, 2, 40]]⟩,
  ⟨[(0, 1)], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[], 1, [5, 56], [[4, 5, 56]]⟩,
  ⟨[(0, 2)], 2, [38, 46], [[38, 40, 45], [45, 46, 56]]⟩,
  ⟨[(2, 3)], 1, [39, 42], [[38, 39, 42]]⟩,
  ⟨[], 1, [41, 47], [[41, 42, 47]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 47]]⟩,
  ⟨[(4, 6)], 1, [44, 50], [[41, 44, 50]]⟩,
  ⟨[], 1, [19, 21], [[19, 21, 50]]⟩,
  ⟨[(5, 8)], 1, [35, 49], [[33, 35, 49]]⟩,
  ⟨[(7, 8)], 2, [20, 51], [[48, 49, 51], [19, 20, 48]]⟩,
  ⟨[(7, 9)], 1, [29, 30], [[29, 30, 35]]⟩,
  ⟨[(7, 9)], 2, [31, 52], [[30, 31, 53], [51, 52, 53]]⟩,
  ⟨[(2, 9), (6, 10)], 2, [54, 55], [[43, 46, 55], [43, 44, 54]]⟩,
  ⟨[(3, 9), (4, 10)], 2, [32, 36], [[32, 34, 37], [36, 37, 39]]⟩,
  ⟨[(4, 10)], 1, [9, 10], [[9, 10, 55]]⟩,
  ⟨[(0, 10)], 2, [3, 6], [[3, 5, 7], [6, 7, 10]]⟩,
  ⟨[(0, 11)], 1, [8, 12], [[8, 9, 12]]⟩,
  ⟨[(3, 11)], 2, [11, 15], [[11, 12, 14], [14, 15, 54]]⟩,
  ⟨[(5, 11)], 2, [13, 16], [[13, 15, 17], [16, 17, 21]]⟩,
  ⟨[(6, 12)], 1, [25, 26], [[25, 26, 52]]⟩,
  ⟨[(2, 12)], 2, [24, 27], [[27, 28, 31], [24, 26, 28]]⟩,
  ⟨[(2, 12), (8, 13)], 2, [18, 22], [[22, 23, 25], [18, 20, 23]]⟩,
  ⟨[(0, 1), (1, 10), (2, 10), (4, 5), (5, 11), (7, 12), (8, 13), (9, 10), (10, 13), (11, 12), (12, 13)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[348584749385, 600393, 17872267593, 1124681, 1229269321, 585, 35145, 4, 33, 71641417],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32], [], [], [31], [], [], [10], [], [], [10, 11], [], [9], [], [7, 9], [], [], [5], [], [], [], [5, 6], [], [1], [], [0, 1], [], [], [3], [], [], [2, 3], [], [0, 1, 2, 3, 4, 17, 18, 19, 20, 21, 22], [], [19], [], [13], [], [13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [0, 1, 2, 3, 4, 13, 14, 17, 18, 19, 20, 21, 22, 25, 26, 27], [13, 14, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 17, 18, 19, 20, 21, 22, 25], [21], [0, 1, 2, 3, 4, 17, 18, 20, 21], [5, 6, 23], [0, 1, 2, 3, 4, 17, 18], [0, 1, 4], [2, 3, 17], [7, 8, 9], [10, 11, 12], [30, 31]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0693


open D0693
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0693
namespace Bench.D5858
namespace D5858
noncomputable def patch : Patch := ⟨15, 10, [(0, 1), (0, 14), (0, 23), (1, 2), (1, 22), (1, 23), (2, 3), (2, 22), (3, 4), (3, 19), (3, 22), (4, 5), (4, 19), (5, 6), (5, 15), (5, 18), (5, 19), (6, 7), (6, 18), (7, 8), (7, 17), (7, 18), (8, 9), (8, 16), (8, 17), (9, 10), (9, 16), (10, 11), (10, 15), (10, 16), (10, 21), (11, 12), (11, 21), (12, 13), (12, 20), (12, 21), (12, 24), (13, 14), (13, 24), (14, 23), (14, 24), (15, 16), (15, 17), (15, 18), (15, 19), (15, 20), (15, 21), (16, 17), (17, 18), (19, 20), (19, 22), (20, 21), (20, 22), (20, 23), (20, 24), (22, 23), (23, 24)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [42, 43, 48], [[42, 43, 48]]⟩,
  ⟨[], 1, [20, 21], [[20, 21, 48]]⟩,
  ⟨[(0, 3)], 1, [41, 47], [[41, 42, 47]]⟩,
  ⟨[(2, 3)], 2, [19, 23], [[19, 20, 24], [23, 24, 47]]⟩,
  ⟨[(1, 4)], 1, [14, 15], [[14, 15, 43]]⟩,
  ⟨[(0, 4)], 2, [13, 17], [[13, 15, 18], [17, 18, 21]]⟩,
  ⟨[(1, 5)], 1, [22, 26], [[22, 23, 26]]⟩,
  ⟨[(2, 5)], 2, [25, 28], [[25, 26, 29], [28, 29, 41]]⟩,
  ⟨[], 1, [30, 46], [[28, 30, 46]]⟩,
  ⟨[(0, 7)], 1, [16, 44], [[14, 16, 44]]⟩,
  ⟨[(0, 7)], 2, [49, 51], [[44, 45, 49], [45, 46, 51]]⟩,
  ⟨[], 1, [34, 35], [[34, 35, 51]]⟩,
  ⟨[(7, 9)], 1, [50, 52], [[49, 50, 52]]⟩,
  ⟨[], 1, [53, 55], [[52, 53, 55]]⟩,
  ⟨[(8, 11)], 2, [36, 56], [[53, 54, 56], [34, 36, 54]]⟩,
  ⟨[], 1, [39, 40], [[39, 40, 56]]⟩,
  ⟨[(11, 12)], 1, [2], [[1, 2, 39]]⟩,
  ⟨[(8, 11)], 2, [0, 4], [[0, 2, 5], [4, 5, 55]]⟩,
  ⟨[(6, 11), (7, 12)], 2, [27, 31], [[31, 32, 35], [27, 30, 32]]⟩,
  ⟨[(8, 11), (10, 12)], 2, [33, 37], [[33, 36, 38], [37, 38, 40]]⟩,
  ⟨[(9, 12)], 1, [9, 10], [[9, 10, 50]]⟩,
  ⟨[(0, 13)], 2, [8, 11], [[8, 9, 12], [11, 12, 16]]⟩,
  ⟨[(0, 12), (7, 13)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(0, 6), (1, 12), (2, 13), (3, 6), (4, 7), (5, 7), (6, 12), (7, 12), (8, 13), (9, 12), (10, 13), (11, 13), (12, 13)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18761, 9054537, 1190217, 35145, 585, 19499985225, 1112156489, 17, 4, 71039592777],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32], [], [], [], [9], [], [1], [], [], [0, 1], [], [2], [], [], [], [2, 3], [], [25], [], [], [25, 26], [], [], [28], [], [24], [], [22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32], [22, 24], [], [], [8], [], [], [7, 8], [], [], [5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32], [5, 6], [25, 26, 27, 28, 29, 30, 31, 32], [25, 26, 27, 31, 32], [27], [2, 3, 20], [7, 8, 17, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32], [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32], [28, 29], [25, 26, 31], [2, 3, 7, 8, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32], [0, 1, 4], [7, 8, 17], [0, 1, 2, 3, 4, 7, 8, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32], [0, 1, 2, 3, 4, 7, 8, 9, 10, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32], [14], [9, 10], [0, 1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5858


open D5858
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5858
noncomputable def D0693seed1_0 := weave 22 Bench.D0693.init Bench.D5858.init
theorem D0693v0 : Verified Wide15x1.dims Wide15x1.wires D0693seed1_0 0 D0693seed1_0 := start _ _ _
def D0693x4 := expandRows Wide15x1.dims (snapshot% (compressRows Wide15x1.dims (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (weave 22 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [2, 40], [[1, 2, 40]]⟩,
  ⟨[(0, 1)], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[], 1, [5, 56], [[4, 5, 56]]⟩,
  ⟨[(0, 2)], 2, [38, 46], [[38, 40, 45], [45, 46, 56]]⟩,
  ⟨[(2, 3)], 1, [39, 42], [[38, 39, 42]]⟩,
  ⟨[], 1, [41, 47], [[41, 42, 47]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 47]]⟩,
  ⟨[(4, 6)], 1, [44, 50], [[41, 44, 50]]⟩,
  ⟨[], 1, [19, 21], [[19, 21, 50]]⟩,
  ⟨[(5, 8)], 1, [35, 49], [[33, 35, 49]]⟩,
  ⟨[(7, 8)], 2, [20, 51], [[48, 49, 51], [19, 20, 48]]⟩,
  ⟨[(7, 9)], 1, [29, 30], [[29, 30, 35]]⟩,
  ⟨[(7, 9)], 2, [31, 52], [[30, 31, 53], [51, 52, 53]]⟩,
  ⟨[(2, 9), (6, 10)], 2, [54, 55], [[43, 46, 55], [43, 44, 54]]⟩,
  ⟨[(3, 9), (4, 10)], 2, [32, 36], [[32, 34, 37], [36, 37, 39]]⟩,
  ⟨[(4, 10)], 1, [9, 10], [[9, 10, 55]]⟩,
  ⟨[(0, 10)], 2, [3, 6], [[3, 5, 7], [6, 7, 10]]⟩,
  ⟨[(0, 11)], 1, [8, 12], [[8, 9, 12]]⟩,
  ⟨[(3, 11)], 2, [11, 15], [[11, 12, 14], [14, 15, 54]]⟩,
  ⟨[(5, 11)], 2, [13, 16], [[13, 15, 17], [16, 17, 21]]⟩,
  ⟨[(6, 12)], 1, [25, 26], [[25, 26, 52]]⟩,
  ⟨[(2, 12)], 2, [24, 27], [[27, 28, 31], [24, 26, 28]]⟩,
  ⟨[(2, 12), (8, 13)], 2, [18, 22], [[22, 23, 25], [18, 20, 23]]⟩,
  ⟨[(0, 1), (1, 10), (2, 10), (4, 5), (5, 11), (7, 12), (8, 13), (9, 10), (10, 13), (11, 12), (12, 13)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [42, 43, 48], [[42, 43, 48]]⟩,
  ⟨[], 1, [20, 21], [[20, 21, 48]]⟩,
  ⟨[(0, 3)], 1, [41, 47], [[41, 42, 47]]⟩,
  ⟨[(2, 3)], 2, [19, 23], [[19, 20, 24], [23, 24, 47]]⟩,
  ⟨[(1, 4)], 1, [14, 15], [[14, 15, 43]]⟩,
  ⟨[(0, 4)], 2, [13, 17], [[13, 15, 18], [17, 18, 21]]⟩,
  ⟨[(1, 5)], 1, [22, 26], [[22, 23, 26]]⟩,
  ⟨[(2, 5)], 2, [25, 28], [[25, 26, 29], [28, 29, 41]]⟩,
  ⟨[], 1, [30, 46], [[28, 30, 46]]⟩,
  ⟨[(0, 7)], 1, [16, 44], [[14, 16, 44]]⟩,
  ⟨[(0, 7)], 2, [49, 51], [[44, 45, 49], [45, 46, 51]]⟩,
  ⟨[], 1, [34, 35], [[34, 35, 51]]⟩,
  ⟨[(7, 9)], 1, [50, 52], [[49, 50, 52]]⟩,
  ⟨[], 1, [53, 55], [[52, 53, 55]]⟩,
  ⟨[(8, 11)], 2, [36, 56], [[53, 54, 56], [34, 36, 54]]⟩,
  ⟨[], 1, [39, 40], [[39, 40, 56]]⟩,
  ⟨[(11, 12)], 1, [2], [[1, 2, 39]]⟩,
  ⟨[(8, 11)], 2, [0, 4], [[0, 2, 5], [4, 5, 55]]⟩,
  ⟨[(6, 11), (7, 12)], 2, [27, 31], [[31, 32, 35], [27, 30, 32]]⟩,
  ⟨[(8, 11), (10, 12)], 2, [33, 37], [[33, 36, 38], [37, 38, 40]]⟩,
  ⟨[(9, 12)], 1, [9, 10], [[9, 10, 50]]⟩,
  ⟨[(0, 13)], 2, [8, 11], [[8, 9, 12], [11, 12, 16]]⟩,
  ⟨[(0, 12), (7, 13)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(0, 6), (1, 12), (2, 13), (3, 6), (4, 7), (5, 7), (6, 12), (7, 12), (8, 13), (9, 12), (10, 13), (11, 13), (12, 13)], 0, [], []⟩] cnv))))))))
theorem D0693ck4 : checkChunk Wide15x1.dims Wide15x1.wires D0693x4 4 D0693seed1_0 = true := by decide +kernel
theorem D0693v4 : Verified Wide15x1.dims Wide15x1.wires D0693seed1_0 4 D0693x4 := chunk_verified (n:=4) Wide15x1.good Wide15x1.perm D0693v0 D0693ck4
def D0693x8 := expandRows Wide15x1.dims (snapshot% (compressRows Wide15x1.dims (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires D0693x4))))))
theorem D0693ck8 : checkChunk Wide15x1.dims Wide15x1.wires D0693x8 4 D0693x4 = true := by decide +kernel
theorem D0693v8 : Verified Wide15x1.dims Wide15x1.wires D0693seed1_0 8 D0693x8 := chunk_verified (n:=4) Wide15x1.good Wide15x1.perm D0693v4 D0693ck8
def D0693x12 := expandRows Wide15x1.dims (snapshot% (compressRows Wide15x1.dims (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires D0693x8))))))
theorem D0693ck12 : checkChunk Wide15x1.dims Wide15x1.wires D0693x12 4 D0693x8 = true := by decide +kernel
theorem D0693v12 : Verified Wide15x1.dims Wide15x1.wires D0693seed1_0 12 D0693x12 := chunk_verified (n:=4) Wide15x1.good Wide15x1.perm D0693v8 D0693ck12
def D0693x16 := expandRows Wide15x1.dims (snapshot% (compressRows Wide15x1.dims (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires D0693x12))))))
theorem D0693ck16 : checkChunk Wide15x1.dims Wide15x1.wires D0693x16 4 D0693x12 = true := by decide +kernel
theorem D0693v16 : Verified Wide15x1.dims Wide15x1.wires D0693seed1_0 16 D0693x16 := chunk_verified (n:=4) Wide15x1.good Wide15x1.perm D0693v12 D0693ck16
def D0693x20 := expandRows Wide15x1.dims (snapshot% (compressRows Wide15x1.dims (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires D0693x16))))))
theorem D0693ck20 : checkChunk Wide15x1.dims Wide15x1.wires D0693x20 4 D0693x16 = true := by decide +kernel
theorem D0693v20 : Verified Wide15x1.dims Wide15x1.wires D0693seed1_0 20 D0693x20 := chunk_verified (n:=4) Wide15x1.good Wide15x1.perm D0693v16 D0693ck20
theorem D0693ck22 : checkChunk Wide15x1.dims Wide15x1.wires (validMask Wide15x1.dims) 2 D0693x20 = true := by decide +kernel
theorem D0693v22 : Verified Wide15x1.dims Wide15x1.wires D0693seed1_0 22 (validMask Wide15x1.dims) := chunk_verified (n:=2) Wide15x1.good Wide15x1.perm D0693v20 D0693ck22
theorem D0693split1_0 : Full gs net Bench.D0693.init 22 ∧ Full gs net Bench.D5858.init 22 :=
  split_batch (n:=22) routing.layout Wide15x1.good Wide15x1.mapped rfl D0693v22
theorem Bench.D0693.result : Certified Bench.D0693.D0693.patch 22 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0693.program_ok routing D0693split1_0.1
#print axioms Bench.D0693.result
theorem Bench.D5858.result : Certified Bench.D5858.D5858.patch 22 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5858.program_ok routing D0693split1_0.2
#print axioms Bench.D5858.result
