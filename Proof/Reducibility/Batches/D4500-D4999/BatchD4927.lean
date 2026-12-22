import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D4927
namespace D4927
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 22), (1, 2), (1, 19), (1, 22), (2, 3), (2, 19), (2, 21), (3, 4), (3, 21), (3, 24), (4, 5), (4, 24), (5, 6), (5, 18), (5, 24), (6, 7), (6, 18), (7, 8), (7, 16), (7, 18), (8, 9), (8, 16), (9, 10), (9, 16), (9, 17), (10, 11), (10, 17), (10, 23), (11, 12), (11, 23), (12, 13), (12, 23), (12, 26), (13, 14), (13, 26), (14, 15), (14, 25), (14, 26), (15, 22), (15, 25), (16, 17), (16, 18), (16, 19), (16, 20), (17, 20), (17, 23), (18, 19), (18, 21), (18, 24), (19, 20), (19, 21), (19, 22), (20, 22), (20, 23), (20, 25), (20, 26), (21, 24), (22, 25), (23, 26), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [54, 56, 59], [[54, 56, 59]]⟩,
  ⟨[(1, 2)], 1, [57, 61], [[56, 57, 61]]⟩,
  ⟨[(1, 3)], 1, [40, 41], [[40, 41, 59]]⟩,
  ⟨[(1, 3)], 2, [37, 39], [[38, 39, 61], [37, 38, 41]]⟩,
  ⟨[(1, 4)], 1, [2], [[1, 2, 40]]⟩,
  ⟨[], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 4)], 2, [4, 51], [[4, 5, 53], [51, 53, 54]]⟩,
  ⟨[], 1, [44, 45], [[44, 45, 51]]⟩,
  ⟨[(5, 6)], 1, [43, 48], [[43, 44, 48]]⟩,
  ⟨[], 1, [49, 52], [[48, 49, 52]]⟩,
  ⟨[(4, 7)], 2, [3, 8], [[7, 8, 52], [3, 4, 7]]⟩,
  ⟨[(2, 8)], 1, [55, 60], [[55, 57, 60]]⟩,
  ⟨[(5, 9)], 2, [42, 47], [[46, 47, 55], [42, 45, 46]]⟩,
  ⟨[(8, 9)], 1, [25, 26], [[25, 26, 42]]⟩,
  ⟨[(8, 9)], 2, [24, 29], [[24, 26, 28], [28, 29, 47]]⟩,
  ⟨[(5, 10)], 1, [33, 34], [[33, 34, 60]]⟩,
  ⟨[(5, 11)], 2, [27, 30], [[30, 31, 33], [27, 29, 31]]⟩,
  ⟨[(1, 10), (5, 11)], 2, [32, 35], [[32, 34, 36], [35, 36, 39]]⟩,
  ⟨[(8, 11)], 1, [22, 23], [[22, 23, 25]]⟩,
  ⟨[(6, 11)], 2, [19, 21], [[20, 21, 43], [19, 20, 23]]⟩,
  ⟨[(2, 12)], 1, [6, 10], [[6, 8, 10]]⟩,
  ⟨[(4, 12)], 2, [11, 50], [[10, 11, 58], [49, 50, 58]]⟩,
  ⟨[(12, 13)], 1, [9, 13], [[9, 11, 13]]⟩,
  ⟨[(12, 13)], 2, [12, 15], [[12, 13, 16], [15, 16, 50]]⟩,
  ⟨[(2, 13)], 2, [14, 17], [[17, 18, 21], [14, 15, 18]]⟩,
  ⟨[(1, 7), (2, 4), (3, 12), (5, 13), (6, 14), (7, 11), (8, 14), (10, 11), (11, 13), (12, 13), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1200713, 71979593, 37449, 17, 35184373289545, 265, 4, 558518857, 2121, 314762220105, 18409476681],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [29], [], [23], [], [], [7], [], [], [4], [], [], [2, 4], [], [1], [], [], [0, 1], [], [9], [], [9, 10], [], [], [16], [], [], [14], [], [13, 14], [], [], [11], [], [], [11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35], [32], [9, 10, 18], [0, 1, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 22, 23, 24, 25], [], [9, 10, 18, 20], [16, 17], [2, 3, 4, 5, 6, 7, 22, 23, 24], [2, 3, 4, 5, 6, 7], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 22, 23, 24, 25, 26], [22, 23], [27, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 22, 23, 24, 25, 26, 27, 28, 29], [9, 10, 16, 17, 18, 19, 20], [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 31, 34], [9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21], [5, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 34, 35], [13, 14, 15], [11, 12, 31]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4927


open D4927
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D4927
namespace Bench.D5404
namespace D5404
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 16), (0, 20), (0, 24), (1, 2), (1, 24), (1, 26), (2, 3), (2, 26), (3, 4), (3, 25), (3, 26), (4, 5), (4, 25), (5, 6), (5, 23), (5, 25), (6, 7), (6, 18), (6, 23), (7, 8), (7, 18), (8, 9), (8, 16), (8, 17), (8, 18), (9, 10), (9, 17), (10, 11), (10, 17), (10, 19), (11, 12), (11, 19), (11, 21), (12, 13), (12, 21), (13, 14), (13, 21), (13, 22), (14, 15), (14, 22), (15, 20), (15, 22), (16, 17), (16, 18), (16, 19), (16, 20), (16, 23), (16, 24), (17, 19), (18, 23), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (23, 24), (23, 25), (24, 25), (24, 26), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 42], [[1, 3, 42]]⟩,
  ⟨[(0, 1)], 1, [2, 47], [[2, 3, 47]]⟩,
  ⟨[], 1, [46, 52], [[46, 47, 52]]⟩,
  ⟨[], 1, [53, 54], [[52, 53, 54]]⟩,
  ⟨[(0, 3)], 2, [43, 56], [[42, 43, 55], [54, 55, 56]]⟩,
  ⟨[(1, 4)], 1, [4, 49], [[2, 4, 49]]⟩,
  ⟨[], 1, [48, 57], [[48, 49, 57]]⟩,
  ⟨[(5, 6)], 1, [45, 51], [[45, 48, 51]]⟩,
  ⟨[], 1, [19, 20], [[19, 20, 51]]⟩,
  ⟨[(7, 8)], 1, [18, 22], [[18, 19, 22]]⟩,
  ⟨[(6, 8)], 2, [21, 24], [[21, 22, 26], [24, 26, 45]]⟩,
  ⟨[(2, 8)], 2, [25, 50], [[24, 25, 44], [44, 46, 50]]⟩,
  ⟨[(5, 9)], 1, [58, 59], [[57, 58, 59]]⟩,
  ⟨[(7, 10)], 2, [15, 17], [[16, 17, 58], [15, 16, 20]]⟩,
  ⟨[(5, 10)], 1, [30, 31], [[30, 31, 50]]⟩,
  ⟨[(8, 11)], 2, [23, 27], [[27, 28, 30], [23, 25, 28]]⟩,
  ⟨[(4, 11)], 1, [0, 6], [[0, 4, 6]]⟩,
  ⟨[(7, 11)], 2, [7, 61], [[6, 7, 60], [59, 60, 61]]⟩,
  ⟨[(0, 12)], 1, [33, 34], [[33, 34, 53]]⟩,
  ⟨[], 1, [32, 36], [[32, 34, 36]]⟩,
  ⟨[(1, 13)], 2, [35, 39], [[38, 39, 56], [35, 36, 38]]⟩,
  ⟨[(8, 13), (12, 14)], 2, [29], [[29, 31, 33]]⟩,
  ⟨[(3, 13)], 2, [37, 40], [[40, 41, 43], [37, 39, 41]]⟩,
  ⟨[(11, 13)], 1, [5, 9], [[5, 7, 9]]⟩,
  ⟨[(0, 13)], 2, [8, 11], [[11, 12, 61], [8, 9, 12]]⟩,
  ⟨[(5, 13)], 2, [10, 13], [[10, 11, 14], [13, 14, 17]]⟩,
  ⟨[(0, 7), (1, 7), (2, 5), (3, 13), (4, 14), (5, 9), (7, 9), (8, 10), (9, 14), (10, 13), (11, 14), (12, 13)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 35956001, 566561, 2292491553, 8, 17861748001, 589092398369, 75041, 16, 2337, 129],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [], [14], [], [], [4], [], [], [3, 4], [], [0], [], [], [0, 1], [], [], [19], [], [25], [], [0, 1, 2, 3, 4, 12, 13, 14, 18, 19, 20, 23, 24, 25, 26, 27, 28, 29], [], [23, 25], [], [16], [], [15, 16], [], [], [7], [], [], [10], [], [9, 10], [], [], [6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [5, 6], [0, 1, 2, 3, 4, 12, 13, 14, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 12, 13, 14, 18, 19, 20, 26, 27, 28, 29], [0, 1, 2, 3, 4, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [34], [0, 1, 2, 3, 4, 12, 13, 14, 18, 20, 28, 29], [29], [15, 16, 17], [19, 26], [0, 1, 2, 3, 4, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 33, 34], [7, 11], [0, 1, 2, 3, 4, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 34], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34], [8, 9, 10], [0, 1, 2, 3, 4, 12, 13, 14, 18, 20], [0, 1, 18], [2, 3, 4, 12, 13, 14], [12, 14], [2, 3, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5404


open D5404
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5404
noncomputable def D4927seed1_0 := weave 24 Bench.D4927.init Bench.D5404.init
theorem D4927v0 : Verified Wide16x1.dims Wide16x1.wires D4927seed1_0 0 D4927seed1_0 := start _ _ _
def D4927x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [54, 56, 59], [[54, 56, 59]]⟩,
  ⟨[(1, 2)], 1, [57, 61], [[56, 57, 61]]⟩,
  ⟨[(1, 3)], 1, [40, 41], [[40, 41, 59]]⟩,
  ⟨[(1, 3)], 2, [37, 39], [[38, 39, 61], [37, 38, 41]]⟩,
  ⟨[(1, 4)], 1, [2], [[1, 2, 40]]⟩,
  ⟨[], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 4)], 2, [4, 51], [[4, 5, 53], [51, 53, 54]]⟩,
  ⟨[], 1, [44, 45], [[44, 45, 51]]⟩,
  ⟨[(5, 6)], 1, [43, 48], [[43, 44, 48]]⟩,
  ⟨[], 1, [49, 52], [[48, 49, 52]]⟩,
  ⟨[(4, 7)], 2, [3, 8], [[7, 8, 52], [3, 4, 7]]⟩,
  ⟨[(2, 8)], 1, [55, 60], [[55, 57, 60]]⟩,
  ⟨[(5, 9)], 2, [42, 47], [[46, 47, 55], [42, 45, 46]]⟩,
  ⟨[(8, 9)], 1, [25, 26], [[25, 26, 42]]⟩,
  ⟨[(8, 9)], 2, [24, 29], [[24, 26, 28], [28, 29, 47]]⟩,
  ⟨[(5, 10)], 1, [33, 34], [[33, 34, 60]]⟩,
  ⟨[(5, 11)], 2, [27, 30], [[30, 31, 33], [27, 29, 31]]⟩,
  ⟨[(1, 10), (5, 11)], 2, [32, 35], [[32, 34, 36], [35, 36, 39]]⟩,
  ⟨[(8, 11)], 1, [22, 23], [[22, 23, 25]]⟩,
  ⟨[(6, 11)], 2, [19, 21], [[20, 21, 43], [19, 20, 23]]⟩,
  ⟨[(2, 12)], 1, [6, 10], [[6, 8, 10]]⟩,
  ⟨[(4, 12)], 2, [11, 50], [[10, 11, 58], [49, 50, 58]]⟩,
  ⟨[(12, 13)], 1, [9, 13], [[9, 11, 13]]⟩,
  ⟨[(12, 13)], 2, [12, 15], [[12, 13, 16], [15, 16, 50]]⟩,
  ⟨[(2, 13)], 2, [14, 17], [[17, 18, 21], [14, 15, 18]]⟩,
  ⟨[(1, 7), (2, 4), (3, 12), (5, 13), (6, 14), (7, 11), (8, 14), (10, 11), (11, 13), (12, 13), (13, 14)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [3, 42], [[1, 3, 42]]⟩,
  ⟨[(0, 1)], 1, [2, 47], [[2, 3, 47]]⟩,
  ⟨[], 1, [46, 52], [[46, 47, 52]]⟩,
  ⟨[], 1, [53, 54], [[52, 53, 54]]⟩,
  ⟨[(0, 3)], 2, [43, 56], [[42, 43, 55], [54, 55, 56]]⟩,
  ⟨[(1, 4)], 1, [4, 49], [[2, 4, 49]]⟩,
  ⟨[], 1, [48, 57], [[48, 49, 57]]⟩,
  ⟨[(5, 6)], 1, [45, 51], [[45, 48, 51]]⟩,
  ⟨[], 1, [19, 20], [[19, 20, 51]]⟩,
  ⟨[(7, 8)], 1, [18, 22], [[18, 19, 22]]⟩,
  ⟨[(6, 8)], 2, [21, 24], [[21, 22, 26], [24, 26, 45]]⟩,
  ⟨[(2, 8)], 2, [25, 50], [[24, 25, 44], [44, 46, 50]]⟩,
  ⟨[(5, 9)], 1, [58, 59], [[57, 58, 59]]⟩,
  ⟨[(7, 10)], 2, [15, 17], [[16, 17, 58], [15, 16, 20]]⟩,
  ⟨[(5, 10)], 1, [30, 31], [[30, 31, 50]]⟩,
  ⟨[(8, 11)], 2, [23, 27], [[27, 28, 30], [23, 25, 28]]⟩,
  ⟨[(4, 11)], 1, [0, 6], [[0, 4, 6]]⟩,
  ⟨[(7, 11)], 2, [7, 61], [[6, 7, 60], [59, 60, 61]]⟩,
  ⟨[(0, 12)], 1, [33, 34], [[33, 34, 53]]⟩,
  ⟨[], 1, [32, 36], [[32, 34, 36]]⟩,
  ⟨[(1, 13)], 2, [35, 39], [[38, 39, 56], [35, 36, 38]]⟩,
  ⟨[(8, 13), (12, 14)], 2, [29], [[29, 31, 33]]⟩,
  ⟨[(3, 13)], 2, [37, 40], [[40, 41, 43], [37, 39, 41]]⟩,
  ⟨[(11, 13)], 1, [5, 9], [[5, 7, 9]]⟩,
  ⟨[(0, 13)], 2, [8, 11], [[11, 12, 61], [8, 9, 12]]⟩,
  ⟨[(5, 13)], 2, [10, 13], [[10, 11, 14], [13, 14, 17]]⟩,
  ⟨[(0, 7), (1, 7), (2, 5), (3, 13), (4, 14), (5, 9), (7, 9), (8, 10), (9, 14), (10, 13), (11, 14), (12, 13)], 0, [], []⟩] cnv)))))))
theorem D4927ck3 : checkChunk Wide16x1.dims Wide16x1.wires D4927x3 3 D4927seed1_0 = true := by decide +kernel
theorem D4927v3 : Verified Wide16x1.dims Wide16x1.wires D4927seed1_0 3 D4927x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4927v0 D4927ck3
def D4927x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D4927x3)))))
theorem D4927ck6 : checkChunk Wide16x1.dims Wide16x1.wires D4927x6 3 D4927x3 = true := by decide +kernel
theorem D4927v6 : Verified Wide16x1.dims Wide16x1.wires D4927seed1_0 6 D4927x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4927v3 D4927ck6
def D4927x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D4927x6)))))
theorem D4927ck9 : checkChunk Wide16x1.dims Wide16x1.wires D4927x9 3 D4927x6 = true := by decide +kernel
theorem D4927v9 : Verified Wide16x1.dims Wide16x1.wires D4927seed1_0 9 D4927x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4927v6 D4927ck9
def D4927x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D4927x9)))))
theorem D4927ck12 : checkChunk Wide16x1.dims Wide16x1.wires D4927x12 3 D4927x9 = true := by decide +kernel
theorem D4927v12 : Verified Wide16x1.dims Wide16x1.wires D4927seed1_0 12 D4927x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4927v9 D4927ck12
theorem D4927ck15 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 3 D4927x12 = true := by decide +kernel
theorem D4927v15 : Verified Wide16x1.dims Wide16x1.wires D4927seed1_0 15 (validMask Wide16x1.dims) := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4927v12 D4927ck15
theorem D4927split1_0 : Full gs net Bench.D4927.init 15 ∧ Full gs net Bench.D5404.init 15 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D4927v15
theorem Bench.D4927.result : Certified Bench.D4927.D4927.patch 15 :=
  DFlat.Cache.certify LocalDB.valid Bench.D4927.program_ok routing D4927split1_0.1
#print axioms Bench.D4927.result
theorem Bench.D5404.result : Certified Bench.D5404.D5404.patch 15 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5404.program_ok routing D4927split1_0.2
#print axioms Bench.D5404.result
