import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D4564
namespace D4564
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 24), (1, 2), (1, 21), (1, 24), (2, 3), (2, 21), (3, 4), (3, 16), (3, 21), (4, 5), (4, 16), (4, 17), (5, 6), (5, 17), (5, 22), (6, 7), (6, 22), (7, 8), (7, 22), (7, 25), (8, 9), (8, 25), (9, 10), (9, 18), (9, 25), (10, 11), (10, 18), (10, 19), (11, 12), (11, 19), (11, 23), (12, 13), (12, 23), (13, 14), (13, 20), (13, 23), (13, 26), (14, 15), (14, 26), (15, 24), (15, 26), (16, 17), (16, 18), (16, 19), (16, 20), (16, 21), (17, 18), (17, 22), (18, 19), (18, 22), (18, 25), (19, 20), (19, 23), (20, 21), (20, 23), (20, 24), (20, 26), (21, 24), (22, 25), (24, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [48, 49, 51], [[48, 49, 51]]⟩,
  ⟨[(0, 2)], 1, [43, 44], [[43, 44, 48]]⟩,
  ⟨[(1, 3)], 1, [15, 16], [[15, 16, 49]]⟩,
  ⟨[(2, 4)], 2, [11, 12], [[12, 13, 43], [11, 13, 15]]⟩,
  ⟨[(0, 4)], 1, [52, 60], [[51, 52, 60]]⟩,
  ⟨[(4, 5)], 1, [25, 26], [[25, 26, 52]]⟩,
  ⟨[(5, 6)], 1, [24, 28], [[24, 25, 28]]⟩,
  ⟨[(1, 6)], 2, [29, 45], [[28, 29, 50], [44, 45, 50]]⟩,
  ⟨[(6, 7)], 1, [27, 31], [[27, 29, 31]]⟩,
  ⟨[], 1, [32, 54], [[31, 32, 54]]⟩,
  ⟨[(6, 8)], 2, [46, 56], [[45, 46, 53], [53, 54, 56]]⟩,
  ⟨[(6, 9)], 1, [30, 34], [[30, 32, 34]]⟩,
  ⟨[(6, 9)], 2, [33, 36], [[36, 37, 56], [33, 34, 37]]⟩,
  ⟨[], 1, [38, 58], [[36, 38, 58]]⟩,
  ⟨[], 1, [57, 61], [[57, 58, 61]]⟩,
  ⟨[(8, 12)], 2, [47, 59], [[46, 47, 55], [55, 57, 59]]⟩,
  ⟨[(0, 12)], 2, [8, 10], [[9, 10, 47], [8, 9, 12]]⟩,
  ⟨[(4, 12)], 1, [20, 21], [[20, 21, 60]]⟩,
  ⟨[(2, 13)], 2, [14, 17], [[17, 18, 20], [14, 16, 18]]⟩,
  ⟨[(2, 12), (5, 13)], 2, [19, 22], [[19, 21, 23], [22, 23, 26]]⟩,
  ⟨[(8, 13)], 1, [41, 42], [[41, 42, 61]]⟩,
  ⟨[(13, 14)], 1, [2], [[1, 2, 41]]⟩,
  ⟨[(0, 13)], 2, [0, 4], [[4, 5, 59], [0, 2, 5]]⟩,
  ⟨[(4, 13)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(0, 13), (10, 14)], 2, [35, 39], [[35, 38, 40], [39, 40, 42]]⟩,
  ⟨[(0, 4), (1, 4), (2, 10), (3, 11), (4, 11), (5, 10), (6, 10), (7, 12), (9, 11), (10, 12), (11, 12)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 8521, 38422857, 558516553, 78539016521, 17, 67913, 4450830665, 4, 2246985, 284697446729],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [5], [], [3], [], [], [2, 3], [], [14], [], [], [32], [], [], [11], [], [10, 11], [], [], [8], [], [], [8, 9], [], [28], [], [], [25], [], [], [21], [], [], [20, 21], [], [], [0], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [0, 1], [14, 31], [8, 9, 10, 11, 12, 14, 29, 30, 31, 32, 33, 34, 35], [8, 9, 10, 11, 12, 14, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [8, 9, 10, 11, 12, 14, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [2, 3, 13], [8, 9, 10, 11, 12, 29, 30, 32, 33, 35], [32, 33], [26, 28], [8, 9, 10, 11, 12, 29, 30], [8, 9, 29], [19, 20, 21, 23, 24, 25], [24, 25], [2, 3, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [19, 20, 21], [2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [18], [4, 5], [10, 11, 12], [2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4564


open D4564
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D4564
namespace Bench.D4834
namespace D4834
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 25), (1, 2), (1, 20), (1, 21), (1, 25), (2, 3), (2, 20), (3, 4), (3, 20), (3, 22), (4, 5), (4, 22), (4, 24), (5, 6), (5, 24), (6, 7), (6, 19), (6, 24), (7, 8), (7, 18), (7, 19), (8, 9), (8, 18), (9, 10), (9, 16), (9, 18), (10, 11), (10, 16), (10, 17), (11, 12), (11, 17), (11, 23), (12, 13), (12, 23), (13, 14), (13, 23), (13, 26), (14, 15), (14, 26), (15, 25), (15, 26), (16, 17), (16, 18), (16, 19), (16, 20), (16, 21), (17, 21), (17, 23), (18, 19), (19, 20), (19, 22), (19, 24), (20, 21), (20, 22), (21, 23), (21, 25), (21, 26), (22, 24), (23, 26), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [13, 14, 59], [[13, 14, 59]]⟩,
  ⟨[], 1, [52, 53], [[52, 53, 59]]⟩,
  ⟨[(0, 3)], 1, [9, 11], [[9, 11, 13]]⟩,
  ⟨[(2, 3)], 2, [10, 51], [[51, 52, 55], [10, 11, 55]]⟩,
  ⟨[], 1, [45, 46], [[45, 46, 51]]⟩,
  ⟨[], 1, [47, 54], [[46, 47, 54]]⟩,
  ⟨[(4, 6)], 1, [44, 50], [[44, 45, 50]]⟩,
  ⟨[(5, 7)], 1, [43, 48], [[43, 47, 48]]⟩,
  ⟨[(7, 8)], 1, [29, 30], [[29, 30, 43]]⟩,
  ⟨[(6, 9)], 2, [25, 27], [[26, 27, 44], [25, 26, 29]]⟩,
  ⟨[(6, 9)], 1, [28, 32], [[28, 30, 32]]⟩,
  ⟨[(7, 9)], 2, [33, 56], [[32, 33, 49], [48, 49, 56]]⟩,
  ⟨[], 1, [58, 60], [[56, 58, 60]]⟩,
  ⟨[(10, 11)], 1, [57, 61], [[57, 58, 61]]⟩,
  ⟨[(4, 12)], 2, [4, 6], [[5, 6, 57], [4, 5, 54]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 6]]⟩,
  ⟨[], 1, [41], [[1, 2, 41]]⟩,
  ⟨[(4, 12)], 2, [42], [[41, 42, 61]]⟩,
  ⟨[(5, 12)], 1, [21, 22], [[21, 22, 50]]⟩,
  ⟨[(0, 12)], 2, [17, 19], [[17, 18, 22], [18, 19, 53]]⟩,
  ⟨[(1, 12)], 2, [12, 15], [[15, 16, 19], [12, 14, 16]]⟩,
  ⟨[(0, 12), (6, 13)], 2, [20, 23], [[23, 24, 27], [20, 21, 24]]⟩,
  ⟨[(3, 12), (11, 13)], 2, [3, 7], [[7, 8, 10], [3, 4, 8]]⟩,
  ⟨[(9, 13)], 1, [31, 35], [[31, 33, 35]]⟩,
  ⟨[(10, 13)], 2, [34, 38], [[37, 38, 60], [34, 35, 37]]⟩,
  ⟨[(5, 13)], 2, [36, 39], [[39, 40, 42], [36, 38, 40]]⟩,
  ⟨[(0, 4), (1, 12), (2, 9), (3, 9), (5, 6), (6, 12), (7, 9), (8, 11), (9, 11), (10, 11)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[76714633, 1116902025, 2265737, 299657, 17, 33, 2185, 8901530249, 17033, 4, 294516855433],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [], [16], [], [6], [], [5, 6], [], [], [33], [], [], [10], [], [], [9, 10], [], [], [11], [], [8], [], [], [7, 8], [], [25], [], [], [23], [], [], [4], [], [3, 4], [], [], [1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [0, 1], [25, 26], [7, 8, 24], [7, 8, 11, 13, 24, 28], [5, 6, 7, 8, 9, 10, 11, 12, 13, 24, 28, 30, 31, 32, 33, 34, 35], [5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 24, 28, 29, 30, 31, 32, 33, 34, 35], [5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [21, 23], [11, 13], [5, 6, 9, 10, 12, 31, 32, 33, 34, 35], [9, 10, 12, 33, 34, 35], [9, 10, 12], [18], [5, 6, 32], [5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [16, 17], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [33, 35], [2, 3, 4], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4834


open D4834
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D4834
noncomputable def D4564seed1_0 := weave 24 Bench.D4564.init Bench.D4834.init
theorem D4564v0 : Verified Wide16x1.dims Wide16x1.wires D4564seed1_0 0 D4564seed1_0 := start _ _ _
def D4564x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [48, 49, 51], [[48, 49, 51]]⟩,
  ⟨[(0, 2)], 1, [43, 44], [[43, 44, 48]]⟩,
  ⟨[(1, 3)], 1, [15, 16], [[15, 16, 49]]⟩,
  ⟨[(2, 4)], 2, [11, 12], [[12, 13, 43], [11, 13, 15]]⟩,
  ⟨[(0, 4)], 1, [52, 60], [[51, 52, 60]]⟩,
  ⟨[(4, 5)], 1, [25, 26], [[25, 26, 52]]⟩,
  ⟨[(5, 6)], 1, [24, 28], [[24, 25, 28]]⟩,
  ⟨[(1, 6)], 2, [29, 45], [[28, 29, 50], [44, 45, 50]]⟩,
  ⟨[(6, 7)], 1, [27, 31], [[27, 29, 31]]⟩,
  ⟨[], 1, [32, 54], [[31, 32, 54]]⟩,
  ⟨[(6, 8)], 2, [46, 56], [[45, 46, 53], [53, 54, 56]]⟩,
  ⟨[(6, 9)], 1, [30, 34], [[30, 32, 34]]⟩,
  ⟨[(6, 9)], 2, [33, 36], [[36, 37, 56], [33, 34, 37]]⟩,
  ⟨[], 1, [38, 58], [[36, 38, 58]]⟩,
  ⟨[], 1, [57, 61], [[57, 58, 61]]⟩,
  ⟨[(8, 12)], 2, [47, 59], [[46, 47, 55], [55, 57, 59]]⟩,
  ⟨[(0, 12)], 2, [8, 10], [[9, 10, 47], [8, 9, 12]]⟩,
  ⟨[(4, 12)], 1, [20, 21], [[20, 21, 60]]⟩,
  ⟨[(2, 13)], 2, [14, 17], [[17, 18, 20], [14, 16, 18]]⟩,
  ⟨[(2, 12), (5, 13)], 2, [19, 22], [[19, 21, 23], [22, 23, 26]]⟩,
  ⟨[(8, 13)], 1, [41, 42], [[41, 42, 61]]⟩,
  ⟨[(13, 14)], 1, [2], [[1, 2, 41]]⟩,
  ⟨[(0, 13)], 2, [0, 4], [[4, 5, 59], [0, 2, 5]]⟩,
  ⟨[(4, 13)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(0, 13), (10, 14)], 2, [35, 39], [[35, 38, 40], [39, 40, 42]]⟩,
  ⟨[(0, 4), (1, 4), (2, 10), (3, 11), (4, 11), (5, 10), (6, 10), (7, 12), (9, 11), (10, 12), (11, 12)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [13, 14, 59], [[13, 14, 59]]⟩,
  ⟨[], 1, [52, 53], [[52, 53, 59]]⟩,
  ⟨[(0, 3)], 1, [9, 11], [[9, 11, 13]]⟩,
  ⟨[(2, 3)], 2, [10, 51], [[51, 52, 55], [10, 11, 55]]⟩,
  ⟨[], 1, [45, 46], [[45, 46, 51]]⟩,
  ⟨[], 1, [47, 54], [[46, 47, 54]]⟩,
  ⟨[(4, 6)], 1, [44, 50], [[44, 45, 50]]⟩,
  ⟨[(5, 7)], 1, [43, 48], [[43, 47, 48]]⟩,
  ⟨[(7, 8)], 1, [29, 30], [[29, 30, 43]]⟩,
  ⟨[(6, 9)], 2, [25, 27], [[26, 27, 44], [25, 26, 29]]⟩,
  ⟨[(6, 9)], 1, [28, 32], [[28, 30, 32]]⟩,
  ⟨[(7, 9)], 2, [33, 56], [[32, 33, 49], [48, 49, 56]]⟩,
  ⟨[], 1, [58, 60], [[56, 58, 60]]⟩,
  ⟨[(10, 11)], 1, [57, 61], [[57, 58, 61]]⟩,
  ⟨[(4, 12)], 2, [4, 6], [[5, 6, 57], [4, 5, 54]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 6]]⟩,
  ⟨[], 1, [41], [[1, 2, 41]]⟩,
  ⟨[(4, 12)], 2, [42], [[41, 42, 61]]⟩,
  ⟨[(5, 12)], 1, [21, 22], [[21, 22, 50]]⟩,
  ⟨[(0, 12)], 2, [17, 19], [[17, 18, 22], [18, 19, 53]]⟩,
  ⟨[(1, 12)], 2, [12, 15], [[15, 16, 19], [12, 14, 16]]⟩,
  ⟨[(0, 12), (6, 13)], 2, [20, 23], [[23, 24, 27], [20, 21, 24]]⟩,
  ⟨[(3, 12), (11, 13)], 2, [3, 7], [[7, 8, 10], [3, 4, 8]]⟩,
  ⟨[(9, 13)], 1, [31, 35], [[31, 33, 35]]⟩,
  ⟨[(10, 13)], 2, [34, 38], [[37, 38, 60], [34, 35, 37]]⟩,
  ⟨[(5, 13)], 2, [36, 39], [[39, 40, 42], [36, 38, 40]]⟩,
  ⟨[(0, 4), (1, 12), (2, 9), (3, 9), (5, 6), (6, 12), (7, 9), (8, 11), (9, 11), (10, 11)], 0, [], []⟩] cnv)))))))
theorem D4564ck3 : checkChunk Wide16x1.dims Wide16x1.wires D4564x3 3 D4564seed1_0 = true := by decide +kernel
theorem D4564v3 : Verified Wide16x1.dims Wide16x1.wires D4564seed1_0 3 D4564x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4564v0 D4564ck3
def D4564x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D4564x3)))))
theorem D4564ck6 : checkChunk Wide16x1.dims Wide16x1.wires D4564x6 3 D4564x3 = true := by decide +kernel
theorem D4564v6 : Verified Wide16x1.dims Wide16x1.wires D4564seed1_0 6 D4564x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4564v3 D4564ck6
def D4564x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D4564x6)))))
theorem D4564ck9 : checkChunk Wide16x1.dims Wide16x1.wires D4564x9 3 D4564x6 = true := by decide +kernel
theorem D4564v9 : Verified Wide16x1.dims Wide16x1.wires D4564seed1_0 9 D4564x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4564v6 D4564ck9
def D4564x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D4564x9)))))
theorem D4564ck12 : checkChunk Wide16x1.dims Wide16x1.wires D4564x12 3 D4564x9 = true := by decide +kernel
theorem D4564v12 : Verified Wide16x1.dims Wide16x1.wires D4564seed1_0 12 D4564x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4564v9 D4564ck12
def D4564x15 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D4564x12)))))
theorem D4564ck15 : checkChunk Wide16x1.dims Wide16x1.wires D4564x15 3 D4564x12 = true := by decide +kernel
theorem D4564v15 : Verified Wide16x1.dims Wide16x1.wires D4564seed1_0 15 D4564x15 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4564v12 D4564ck15
def D4564x18 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D4564x15)))))
theorem D4564ck18 : checkChunk Wide16x1.dims Wide16x1.wires D4564x18 3 D4564x15 = true := by decide +kernel
theorem D4564v18 : Verified Wide16x1.dims Wide16x1.wires D4564seed1_0 18 D4564x18 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4564v15 D4564ck18
theorem D4564ck19 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 1 D4564x18 = true := by decide +kernel
theorem D4564v19 : Verified Wide16x1.dims Wide16x1.wires D4564seed1_0 19 (validMask Wide16x1.dims) := chunk_verified (n:=1) Wide16x1.good Wide16x1.perm D4564v18 D4564ck19
theorem D4564split1_0 : Full gs net Bench.D4564.init 19 ∧ Full gs net Bench.D4834.init 19 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D4564v19
theorem Bench.D4564.result : Certified Bench.D4564.D4564.patch 19 :=
  DFlat.Cache.certify LocalDB.valid Bench.D4564.program_ok routing D4564split1_0.1
#print axioms Bench.D4564.result
theorem Bench.D4834.result : Certified Bench.D4834.D4834.patch 19 :=
  DFlat.Cache.certify LocalDB.valid Bench.D4834.program_ok routing D4564split1_0.2
#print axioms Bench.D4834.result
