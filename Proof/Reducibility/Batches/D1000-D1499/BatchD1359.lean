import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D1359
namespace D1359
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 26), (1, 2), (1, 25), (1, 26), (2, 3), (2, 25), (3, 4), (3, 23), (3, 25), (4, 5), (4, 23), (5, 6), (5, 16), (5, 17), (5, 23), (6, 7), (6, 17), (7, 8), (7, 17), (7, 20), (8, 9), (8, 20), (9, 10), (9, 20), (9, 21), (10, 11), (10, 19), (10, 21), (11, 12), (11, 19), (12, 13), (12, 18), (12, 19), (13, 14), (13, 18), (13, 24), (14, 15), (14, 24), (15, 22), (15, 24), (15, 26), (16, 17), (16, 18), (16, 19), (16, 20), (16, 21), (16, 23), (17, 20), (18, 19), (18, 22), (18, 23), (18, 24), (19, 21), (20, 21), (22, 23), (22, 24), (22, 25), (22, 26), (23, 25), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 42], [[1, 2, 42]]⟩,
  ⟨[], 1, [40, 59], [[40, 42, 59]]⟩,
  ⟨[], 1, [58, 61], [[58, 59, 61]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[0, 2, 5], [4, 5, 61]]⟩,
  ⟨[(1, 3)], 1, [41, 57], [[40, 41, 57]]⟩,
  ⟨[(3, 4)], 1, [38, 39], [[38, 39, 41]]⟩,
  ⟨[], 1, [35, 37], [[35, 37, 39]]⟩,
  ⟨[(3, 5)], 2, [36, 51], [[36, 37, 53], [51, 53, 57]]⟩,
  ⟨[(5, 6)], 1, [32, 33], [[32, 33, 36]]⟩,
  ⟨[], 1, [34, 50], [[33, 34, 50]]⟩,
  ⟨[(7, 8)], 1, [30, 31], [[30, 31, 34]]⟩,
  ⟨[], 1, [27, 28], [[27, 28, 31]]⟩,
  ⟨[], 1, [29, 54], [[28, 29, 54]]⟩,
  ⟨[(7, 10)], 2, [44, 47], [[45, 47, 54], [44, 45, 50]]⟩,
  ⟨[(0, 10), (5, 11)], 2, [52, 60], [[56, 58, 60], [51, 52, 56]]⟩,
  ⟨[(1, 11)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(1, 11)], 2, [6, 9], [[6, 7, 10], [9, 10, 60]]⟩,
  ⟨[(0, 11), (10, 12)], 2, [48], [[44, 48, 52]]⟩,
  ⟨[(5, 11)], 1, [46, 55], [[46, 47, 55]]⟩,
  ⟨[(11, 12)], 1, [43, 49], [[43, 46, 49]]⟩,
  ⟨[(5, 13)], 2, [15, 16], [[14, 15, 43], [14, 16, 48]]⟩,
  ⟨[(7, 12), (11, 13)], 2, [24, 25], [[25, 26, 55], [24, 26, 29]]⟩,
  ⟨[(10, 12), (11, 13)], 2, [8, 11], [[8, 9, 12], [11, 12, 16]]⟩,
  ⟨[(7, 13)], 1, [13, 18], [[13, 15, 18]]⟩,
  ⟨[(5, 13)], 2, [17, 21], [[17, 18, 20], [20, 21, 49]]⟩,
  ⟨[(11, 13)], 2, [19, 22], [[19, 21, 23], [22, 23, 25]]⟩,
  ⟨[(0, 2), (3, 12), (4, 7), (6, 11), (7, 13), (8, 14), (9, 10), (11, 14), (12, 14), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18761, 35145, 9819531593, 290072905, 2238793, 71969097, 1414273837385, 585, 142963517769, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [31], [], [16], [], [], [14, 16], [], [5], [], [], [], [5, 6], [], [4], [], [2, 4], [], [], [0], [], [0, 1], [], [], [], [8], [], [22], [], [], [22, 23], [], [25], [], [], [28], [], [28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [9], [0, 1, 2, 3, 4, 7, 8, 9, 11, 12, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 7, 8, 9, 11, 12, 19, 21], [2, 3, 4, 9, 11], [0, 1, 2, 3, 4, 7, 9, 11, 12], [5, 6, 10], [2, 3, 4], [22, 23, 24], [25, 26, 27, 28, 29, 30], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 19, 20, 21, 22, 23, 24], [25, 26], [8, 21], [0, 1, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30], [28, 29, 30], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33], [14, 15, 16], [31, 32]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1359


open D1359
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1359
namespace Bench.D1494
namespace D1494
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 26), (1, 2), (1, 24), (1, 26), (2, 3), (2, 20), (2, 22), (2, 24), (3, 4), (3, 22), (4, 5), (4, 21), (4, 22), (5, 6), (5, 21), (6, 7), (6, 18), (6, 21), (7, 8), (7, 18), (8, 9), (8, 16), (8, 18), (9, 10), (9, 16), (10, 11), (10, 16), (10, 25), (11, 12), (11, 25), (12, 13), (12, 17), (12, 19), (12, 25), (13, 14), (13, 19), (13, 23), (14, 15), (14, 23), (15, 23), (15, 26), (16, 17), (16, 18), (16, 25), (17, 18), (17, 19), (17, 25), (18, 19), (18, 21), (19, 20), (19, 21), (19, 23), (20, 21), (20, 22), (20, 23), (20, 24), (21, 22), (23, 24), (23, 26), (24, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [51, 53, 56], [[51, 53, 56]]⟩,
  ⟨[(0, 2)], 1, [52, 54], [[51, 52, 54]]⟩,
  ⟨[(0, 3)], 1, [57, 59], [[56, 57, 59]]⟩,
  ⟨[(3, 4)], 1, [7, 9], [[7, 9, 57]]⟩,
  ⟨[(0, 5)], 2, [8, 58], [[7, 8, 55], [54, 55, 58]]⟩,
  ⟨[(2, 5)], 1, [49, 50], [[49, 50, 52]]⟩,
  ⟨[(5, 6)], 1, [46, 47], [[46, 47, 49]]⟩,
  ⟨[(6, 7)], 1, [43, 44], [[43, 44, 46]]⟩,
  ⟨[(6, 8)], 1, [33, 34], [[33, 34, 47]]⟩,
  ⟨[(7, 9)], 2, [35, 45], [[33, 35, 48], [43, 45, 48]]⟩,
  ⟨[(1, 8), (7, 9)], 2, [32, 38], [[32, 34, 37], [37, 38, 53]]⟩,
  ⟨[], 1, [36, 40], [[36, 38, 40]]⟩,
  ⟨[], 1, [39, 41], [[39, 40, 41]]⟩,
  ⟨[(3, 10)], 2, [42, 61], [[59, 60, 61], [41, 42, 60]]⟩,
  ⟨[(4, 11)], 1, [6, 11], [[6, 8, 11]]⟩,
  ⟨[(2, 11)], 2, [10, 13], [[10, 11, 14], [13, 14, 58]]⟩,
  ⟨[(0, 11), (4, 12)], 2, [3, 5], [[3, 4, 9], [4, 5, 61]]⟩,
  ⟨[(10, 12)], 1, [2], [[1, 2, 42]]⟩,
  ⟨[(10, 11)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(4, 11)], 1, [12, 16], [[12, 13, 16]]⟩,
  ⟨[(5, 11)], 2, [15, 18], [[18, 19, 50], [15, 16, 19]]⟩,
  ⟨[(7, 12)], 1, [28, 29], [[28, 29, 45]]⟩,
  ⟨[(1, 12)], 2, [27, 30], [[30, 31, 35], [27, 29, 31]]⟩,
  ⟨[(6, 13)], 1, [23, 24], [[23, 24, 44]]⟩,
  ⟨[(7, 13)], 2, [17, 20], [[20, 21, 24], [17, 18, 21]]⟩,
  ⟨[(1, 13), (7, 14)], 2, [22, 25], [[22, 23, 26], [25, 26, 28]]⟩,
  ⟨[(0, 4), (1, 10), (3, 4), (4, 5), (5, 11), (6, 10), (8, 13), (9, 14), (10, 12), (11, 12), (12, 13), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9606217, 9836860489, 300105, 18426795081, 137, 9289, 265, 280419800137, 17, 575837257, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [11], [], [], [], [13], [], [17], [], [], [15, 17], [], [10], [], [], [9, 10], [], [3], [], [], [2, 3], [], [0], [], [0, 1], [], [], [6], [], [], [], [5, 6], [], [22], [], [], [21], [20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [0, 1, 5, 6, 7, 24, 25], [2, 3, 4], [0, 1, 7], [0, 1, 2, 3, 4, 5, 6, 7, 24, 25, 27], [26], [5, 6, 24], [0, 1, 2, 3, 4, 5, 6, 7, 24, 25, 26, 27, 28], [8, 9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17, 24, 25, 26, 27, 28, 29, 30, 31, 34], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 24, 25, 26, 27, 28, 29], [22, 23], [15, 16, 17, 30, 31], [30], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35], [13, 32], [15, 16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 15, 16, 17, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [11, 14]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1494


open D1494
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1494
noncomputable def D1359seed1_0 := weave 24 Bench.D1359.init Bench.D1494.init
theorem D1359v0 : Verified Wide16x1.dims Wide16x1.wires D1359seed1_0 0 D1359seed1_0 := start _ _ _
def D1359x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [2, 42], [[1, 2, 42]]⟩,
  ⟨[], 1, [40, 59], [[40, 42, 59]]⟩,
  ⟨[], 1, [58, 61], [[58, 59, 61]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[0, 2, 5], [4, 5, 61]]⟩,
  ⟨[(1, 3)], 1, [41, 57], [[40, 41, 57]]⟩,
  ⟨[(3, 4)], 1, [38, 39], [[38, 39, 41]]⟩,
  ⟨[], 1, [35, 37], [[35, 37, 39]]⟩,
  ⟨[(3, 5)], 2, [36, 51], [[36, 37, 53], [51, 53, 57]]⟩,
  ⟨[(5, 6)], 1, [32, 33], [[32, 33, 36]]⟩,
  ⟨[], 1, [34, 50], [[33, 34, 50]]⟩,
  ⟨[(7, 8)], 1, [30, 31], [[30, 31, 34]]⟩,
  ⟨[], 1, [27, 28], [[27, 28, 31]]⟩,
  ⟨[], 1, [29, 54], [[28, 29, 54]]⟩,
  ⟨[(7, 10)], 2, [44, 47], [[45, 47, 54], [44, 45, 50]]⟩,
  ⟨[(0, 10), (5, 11)], 2, [52, 60], [[56, 58, 60], [51, 52, 56]]⟩,
  ⟨[(1, 11)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(1, 11)], 2, [6, 9], [[6, 7, 10], [9, 10, 60]]⟩,
  ⟨[(0, 11), (10, 12)], 2, [48], [[44, 48, 52]]⟩,
  ⟨[(5, 11)], 1, [46, 55], [[46, 47, 55]]⟩,
  ⟨[(11, 12)], 1, [43, 49], [[43, 46, 49]]⟩,
  ⟨[(5, 13)], 2, [15, 16], [[14, 15, 43], [14, 16, 48]]⟩,
  ⟨[(7, 12), (11, 13)], 2, [24, 25], [[25, 26, 55], [24, 26, 29]]⟩,
  ⟨[(10, 12), (11, 13)], 2, [8, 11], [[8, 9, 12], [11, 12, 16]]⟩,
  ⟨[(7, 13)], 1, [13, 18], [[13, 15, 18]]⟩,
  ⟨[(5, 13)], 2, [17, 21], [[17, 18, 20], [20, 21, 49]]⟩,
  ⟨[(11, 13)], 2, [19, 22], [[19, 21, 23], [22, 23, 25]]⟩,
  ⟨[(0, 2), (3, 12), (4, 7), (6, 11), (7, 13), (8, 14), (9, 10), (11, 14), (12, 14), (13, 14)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [51, 53, 56], [[51, 53, 56]]⟩,
  ⟨[(0, 2)], 1, [52, 54], [[51, 52, 54]]⟩,
  ⟨[(0, 3)], 1, [57, 59], [[56, 57, 59]]⟩,
  ⟨[(3, 4)], 1, [7, 9], [[7, 9, 57]]⟩,
  ⟨[(0, 5)], 2, [8, 58], [[7, 8, 55], [54, 55, 58]]⟩,
  ⟨[(2, 5)], 1, [49, 50], [[49, 50, 52]]⟩,
  ⟨[(5, 6)], 1, [46, 47], [[46, 47, 49]]⟩,
  ⟨[(6, 7)], 1, [43, 44], [[43, 44, 46]]⟩,
  ⟨[(6, 8)], 1, [33, 34], [[33, 34, 47]]⟩,
  ⟨[(7, 9)], 2, [35, 45], [[33, 35, 48], [43, 45, 48]]⟩,
  ⟨[(1, 8), (7, 9)], 2, [32, 38], [[32, 34, 37], [37, 38, 53]]⟩,
  ⟨[], 1, [36, 40], [[36, 38, 40]]⟩,
  ⟨[], 1, [39, 41], [[39, 40, 41]]⟩,
  ⟨[(3, 10)], 2, [42, 61], [[59, 60, 61], [41, 42, 60]]⟩,
  ⟨[(4, 11)], 1, [6, 11], [[6, 8, 11]]⟩,
  ⟨[(2, 11)], 2, [10, 13], [[10, 11, 14], [13, 14, 58]]⟩,
  ⟨[(0, 11), (4, 12)], 2, [3, 5], [[3, 4, 9], [4, 5, 61]]⟩,
  ⟨[(10, 12)], 1, [2], [[1, 2, 42]]⟩,
  ⟨[(10, 11)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(4, 11)], 1, [12, 16], [[12, 13, 16]]⟩,
  ⟨[(5, 11)], 2, [15, 18], [[18, 19, 50], [15, 16, 19]]⟩,
  ⟨[(7, 12)], 1, [28, 29], [[28, 29, 45]]⟩,
  ⟨[(1, 12)], 2, [27, 30], [[30, 31, 35], [27, 29, 31]]⟩,
  ⟨[(6, 13)], 1, [23, 24], [[23, 24, 44]]⟩,
  ⟨[(7, 13)], 2, [17, 20], [[20, 21, 24], [17, 18, 21]]⟩,
  ⟨[(1, 13), (7, 14)], 2, [22, 25], [[22, 23, 26], [25, 26, 28]]⟩,
  ⟨[(0, 4), (1, 10), (3, 4), (4, 5), (5, 11), (6, 10), (8, 13), (9, 14), (10, 12), (11, 12), (12, 13), (13, 14)], 0, [], []⟩] cnv)))))))
theorem D1359ck3 : checkChunk Wide16x1.dims Wide16x1.wires D1359x3 3 D1359seed1_0 = true := by decide +kernel
theorem D1359v3 : Verified Wide16x1.dims Wide16x1.wires D1359seed1_0 3 D1359x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1359v0 D1359ck3
def D1359x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1359x3)))))
theorem D1359ck6 : checkChunk Wide16x1.dims Wide16x1.wires D1359x6 3 D1359x3 = true := by decide +kernel
theorem D1359v6 : Verified Wide16x1.dims Wide16x1.wires D1359seed1_0 6 D1359x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1359v3 D1359ck6
def D1359x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1359x6)))))
theorem D1359ck9 : checkChunk Wide16x1.dims Wide16x1.wires D1359x9 3 D1359x6 = true := by decide +kernel
theorem D1359v9 : Verified Wide16x1.dims Wide16x1.wires D1359seed1_0 9 D1359x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1359v6 D1359ck9
def D1359x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1359x9)))))
theorem D1359ck12 : checkChunk Wide16x1.dims Wide16x1.wires D1359x12 3 D1359x9 = true := by decide +kernel
theorem D1359v12 : Verified Wide16x1.dims Wide16x1.wires D1359seed1_0 12 D1359x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1359v9 D1359ck12
def D1359x15 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1359x12)))))
theorem D1359ck15 : checkChunk Wide16x1.dims Wide16x1.wires D1359x15 3 D1359x12 = true := by decide +kernel
theorem D1359v15 : Verified Wide16x1.dims Wide16x1.wires D1359seed1_0 15 D1359x15 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1359v12 D1359ck15
def D1359x18 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1359x15)))))
theorem D1359ck18 : checkChunk Wide16x1.dims Wide16x1.wires D1359x18 3 D1359x15 = true := by decide +kernel
theorem D1359v18 : Verified Wide16x1.dims Wide16x1.wires D1359seed1_0 18 D1359x18 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1359v15 D1359ck18
theorem D1359ck20 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 2 D1359x18 = true := by decide +kernel
theorem D1359v20 : Verified Wide16x1.dims Wide16x1.wires D1359seed1_0 20 (validMask Wide16x1.dims) := chunk_verified (n:=2) Wide16x1.good Wide16x1.perm D1359v18 D1359ck20
theorem D1359split1_0 : Full gs net Bench.D1359.init 20 ∧ Full gs net Bench.D1494.init 20 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D1359v20
theorem Bench.D1359.result : Certified Bench.D1359.D1359.patch 20 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1359.program_ok routing D1359split1_0.1
#print axioms Bench.D1359.result
theorem Bench.D1494.result : Certified Bench.D1494.D1494.patch 20 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1494.program_ok routing D1359split1_0.2
#print axioms Bench.D1494.result
