import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D4402
namespace D4402
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 19), (0, 22), (1, 2), (1, 18), (1, 19), (2, 3), (2, 18), (3, 4), (3, 18), (3, 21), (4, 5), (4, 21), (5, 6), (5, 16), (5, 21), (5, 24), (6, 7), (6, 24), (7, 8), (7, 24), (7, 25), (8, 9), (8, 25), (9, 10), (9, 17), (9, 25), (10, 11), (10, 17), (10, 26), (11, 12), (11, 26), (12, 13), (12, 23), (12, 26), (13, 14), (13, 16), (13, 20), (13, 23), (14, 15), (14, 20), (14, 22), (15, 22), (16, 19), (16, 20), (16, 21), (16, 23), (16, 24), (17, 23), (17, 25), (17, 26), (18, 19), (18, 21), (19, 20), (19, 21), (19, 22), (20, 22), (23, 24), (23, 25), (23, 26), (24, 25)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 43], [[1, 3, 43]]⟩,
  ⟨[(0, 1)], 1, [2, 56], [[2, 3, 56]]⟩,
  ⟨[], 1, [54, 57], [[54, 56, 57]]⟩,
  ⟨[(0, 2)], 2, [40, 41], [[40, 42, 43], [41, 42, 57]]⟩,
  ⟨[(0, 3)], 1, [44, 45], [[44, 45, 54]]⟩,
  ⟨[(3, 4)], 1, [46, 55], [[44, 46, 55]]⟩,
  ⟨[(4, 5)], 1, [15, 16], [[15, 16, 46]]⟩,
  ⟨[], 1, [12, 13], [[12, 13, 16]]⟩,
  ⟨[], 1, [9, 11], [[9, 11, 13]]⟩,
  ⟨[(4, 7)], 2, [10, 52], [[52, 53, 55], [10, 11, 53]]⟩,
  ⟨[(1, 7)], 2, [0, 5], [[0, 2, 6], [5, 6, 52]]⟩,
  ⟨[(0, 7), (3, 8)], 2, [36, 37], [[36, 38, 41], [37, 38, 45]]⟩,
  ⟨[], 1, [39, 47], [[37, 39, 47]]⟩,
  ⟨[(5, 8)], 2, [17, 58], [[47, 48, 58], [15, 17, 48]]⟩,
  ⟨[(1, 8), (3, 9)], 2, [4, 7], [[4, 5, 8], [7, 8, 10]]⟩,
  ⟨[(1, 9)], 1, [14, 19], [[14, 17, 19]]⟩,
  ⟨[(3, 10)], 1, [59, 61], [[58, 59, 61]]⟩,
  ⟨[(3, 10)], 2, [18, 22], [[21, 22, 61], [18, 19, 21]]⟩,
  ⟨[], 1, [20, 24], [[20, 22, 24]]⟩,
  ⟨[], 1, [23, 27], [[23, 24, 27]]⟩,
  ⟨[(3, 12)], 2, [26, 49], [[49, 50, 59], [26, 27, 50]]⟩,
  ⟨[], 1, [51, 60], [[49, 51, 60]]⟩,
  ⟨[(12, 14)], 2, [25, 30], [[29, 30, 51], [25, 26, 29]]⟩,
  ⟨[(5, 13), (12, 14)], 2, [33, 35], [[33, 34, 39], [34, 35, 60]]⟩,
  ⟨[(12, 13)], 2, [28, 31], [[28, 30, 32], [31, 32, 35]]⟩,
  ⟨[(1, 8), (2, 8), (3, 4), (4, 6), (5, 9), (6, 10), (7, 11), (8, 10), (10, 13), (11, 14), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[37521, 76829329, 33, 4, 285927035537, 2193, 8, 19639063185, 135825, 4477585, 1117016721],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [], [22], [], [15], [], [15, 16], [], [], [26], [], [], [26, 27], [], [], [14], [], [12, 14], [], [], [10], [], [], [9, 10], [], [5], [], [], [0], [], [], [0, 1], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19], [], [2], [], [20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [15, 16, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 21], [26, 27, 28], [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18], [18], [0, 1, 3, 4, 5, 6], [8, 9, 10], [4, 5], [22, 23], [15, 16, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30], [15, 16, 22, 23, 24, 25], [34], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 34], [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [0, 1, 3, 4, 5, 6, 7, 8, 9, 10], [0, 1, 3], [11, 12, 14]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4402


open D4402
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D4402
namespace Bench.D4403
namespace D4403
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 19), (0, 20), (1, 2), (1, 18), (1, 19), (2, 3), (2, 18), (3, 4), (3, 18), (3, 25), (4, 5), (4, 16), (4, 22), (4, 25), (5, 6), (5, 22), (6, 7), (6, 22), (6, 23), (7, 8), (7, 23), (8, 9), (8, 17), (8, 23), (9, 10), (9, 17), (9, 24), (10, 11), (10, 24), (11, 12), (11, 21), (11, 24), (12, 13), (12, 16), (12, 21), (12, 26), (13, 14), (13, 26), (14, 15), (14, 20), (14, 26), (15, 20), (16, 19), (16, 21), (16, 22), (16, 25), (16, 26), (17, 21), (17, 23), (17, 24), (18, 19), (18, 25), (19, 20), (19, 25), (19, 26), (20, 26), (21, 22), (21, 23), (21, 24), (22, 23)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [58, 59, 61], [[58, 59, 61]]⟩,
  ⟨[(0, 2)], 1, [45, 46], [[45, 46, 58]]⟩,
  ⟨[(2, 3)], 1, [35, 36], [[35, 36, 45]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 36]]⟩,
  ⟨[(1, 5)], 1, [49, 50], [[49, 50, 59]]⟩,
  ⟨[(1, 6)], 2, [33, 51], [[32, 33, 60], [49, 51, 60]]⟩,
  ⟨[], 0, [3, 43], [[1, 3, 43]]⟩,
  ⟨[(7, 8)], 1, [2, 54], [[2, 3, 54]]⟩,
  ⟨[], 1, [56, 57], [[54, 56, 57]]⟩,
  ⟨[(7, 9)], 2, [40, 42], [[40, 41, 43], [41, 42, 57]]⟩,
  ⟨[(3, 9), (7, 10)], 2, [37, 44], [[35, 37, 48], [44, 48, 56]]⟩,
  ⟨[(2, 10)], 1, [13, 14], [[13, 14, 46]]⟩,
  ⟨[(2, 11)], 2, [15, 55], [[13, 15, 47], [44, 47, 55]]⟩,
  ⟨[(8, 11)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[(8, 11)], 2, [5, 53], [[52, 53, 55], [5, 6, 52]]⟩,
  ⟨[(6, 12)], 1, [27, 28], [[27, 28, 51]]⟩,
  ⟨[(5, 12)], 2, [26, 29], [[26, 28, 30], [29, 30, 33]]⟩,
  ⟨[(6, 12), (10, 13)], 2, [9, 10], [[9, 11, 15], [10, 11, 53]]⟩,
  ⟨[(7, 12), (9, 13)], 2, [34, 38], [[34, 37, 39], [38, 39, 42]]⟩,
  ⟨[(1, 12), (5, 13)], 2, [23, 25], [[24, 25, 50], [23, 24, 27]]⟩,
  ⟨[], 1, [21, 22], [[21, 22, 25]]⟩,
  ⟨[(0, 13)], 2, [18, 19], [[18, 20, 22], [19, 20, 61]]⟩,
  ⟨[(2, 13)], 2, [12, 16], [[16, 17, 19], [12, 14, 17]]⟩,
  ⟨[(9, 13), (11, 14)], 2, [4, 7], [[4, 5, 8], [7, 8, 10]]⟩,
  ⟨[(0, 8), (1, 13), (2, 14), (3, 7), (4, 9), (5, 11), (6, 14), (7, 8), (8, 12), (9, 14), (11, 14), (12, 13), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[8849, 19206801, 33, 4, 8, 4909765265, 17041, 1118865, 279253649, 2193, 140201235089],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [], [18], [], [0], [], [0, 1], [], [], [], [], [11], [], [3], [], [2, 3], [], [], [4], [], [], [4, 6], [], [8], [], [], [13], [], [], [13, 14], [], [2, 3, 4, 5, 6, 7, 8, 13, 14, 15, 21, 29, 30, 31, 32, 33, 34, 35], [32], [], [], [9], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35], [9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35], [0, 1, 11, 12, 16, 17, 18, 19, 20], [2, 3, 4, 5, 6, 7, 8, 13, 14, 15, 21, 29, 30, 31, 34, 35], [21], [11, 19], [2, 3, 4, 5, 6, 7, 8, 13, 14, 15, 21, 22, 29, 30, 31, 32, 33, 34, 35], [8, 13, 14, 15, 29, 30], [4, 6, 7], [8, 15], [17, 18], [0, 1, 12], [27], [0, 1, 12, 16, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 29, 30, 31, 32, 33, 34, 35], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 29, 30, 31, 32, 33, 34, 35], [2, 3, 4, 5, 6, 7, 8, 13, 14, 15, 29, 30, 31, 35], [4, 6, 7, 8, 13, 14, 15, 29, 30, 31], [13, 14, 29], [2, 3, 5]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4403


open D4403
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D4403
noncomputable def D4402seed1_0 := weave 24 Bench.D4402.init Bench.D4403.init
theorem D4402v0 : Verified Wide16x1.dims Wide16x1.wires D4402seed1_0 0 D4402seed1_0 := start _ _ _
def D4402x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [3, 43], [[1, 3, 43]]⟩,
  ⟨[(0, 1)], 1, [2, 56], [[2, 3, 56]]⟩,
  ⟨[], 1, [54, 57], [[54, 56, 57]]⟩,
  ⟨[(0, 2)], 2, [40, 41], [[40, 42, 43], [41, 42, 57]]⟩,
  ⟨[(0, 3)], 1, [44, 45], [[44, 45, 54]]⟩,
  ⟨[(3, 4)], 1, [46, 55], [[44, 46, 55]]⟩,
  ⟨[(4, 5)], 1, [15, 16], [[15, 16, 46]]⟩,
  ⟨[], 1, [12, 13], [[12, 13, 16]]⟩,
  ⟨[], 1, [9, 11], [[9, 11, 13]]⟩,
  ⟨[(4, 7)], 2, [10, 52], [[52, 53, 55], [10, 11, 53]]⟩,
  ⟨[(1, 7)], 2, [0, 5], [[0, 2, 6], [5, 6, 52]]⟩,
  ⟨[(0, 7), (3, 8)], 2, [36, 37], [[36, 38, 41], [37, 38, 45]]⟩,
  ⟨[], 1, [39, 47], [[37, 39, 47]]⟩,
  ⟨[(5, 8)], 2, [17, 58], [[47, 48, 58], [15, 17, 48]]⟩,
  ⟨[(1, 8), (3, 9)], 2, [4, 7], [[4, 5, 8], [7, 8, 10]]⟩,
  ⟨[(1, 9)], 1, [14, 19], [[14, 17, 19]]⟩,
  ⟨[(3, 10)], 1, [59, 61], [[58, 59, 61]]⟩,
  ⟨[(3, 10)], 2, [18, 22], [[21, 22, 61], [18, 19, 21]]⟩,
  ⟨[], 1, [20, 24], [[20, 22, 24]]⟩,
  ⟨[], 1, [23, 27], [[23, 24, 27]]⟩,
  ⟨[(3, 12)], 2, [26, 49], [[49, 50, 59], [26, 27, 50]]⟩,
  ⟨[], 1, [51, 60], [[49, 51, 60]]⟩,
  ⟨[(12, 14)], 2, [25, 30], [[29, 30, 51], [25, 26, 29]]⟩,
  ⟨[(5, 13), (12, 14)], 2, [33, 35], [[33, 34, 39], [34, 35, 60]]⟩,
  ⟨[(12, 13)], 2, [28, 31], [[28, 30, 32], [31, 32, 35]]⟩,
  ⟨[(1, 8), (2, 8), (3, 4), (4, 6), (5, 9), (6, 10), (7, 11), (8, 10), (10, 13), (11, 14), (13, 14)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [58, 59, 61], [[58, 59, 61]]⟩,
  ⟨[(0, 2)], 1, [45, 46], [[45, 46, 58]]⟩,
  ⟨[(2, 3)], 1, [35, 36], [[35, 36, 45]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 36]]⟩,
  ⟨[(1, 5)], 1, [49, 50], [[49, 50, 59]]⟩,
  ⟨[(1, 6)], 2, [33, 51], [[32, 33, 60], [49, 51, 60]]⟩,
  ⟨[], 0, [3, 43], [[1, 3, 43]]⟩,
  ⟨[(7, 8)], 1, [2, 54], [[2, 3, 54]]⟩,
  ⟨[], 1, [56, 57], [[54, 56, 57]]⟩,
  ⟨[(7, 9)], 2, [40, 42], [[40, 41, 43], [41, 42, 57]]⟩,
  ⟨[(3, 9), (7, 10)], 2, [37, 44], [[35, 37, 48], [44, 48, 56]]⟩,
  ⟨[(2, 10)], 1, [13, 14], [[13, 14, 46]]⟩,
  ⟨[(2, 11)], 2, [15, 55], [[13, 15, 47], [44, 47, 55]]⟩,
  ⟨[(8, 11)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[(8, 11)], 2, [5, 53], [[52, 53, 55], [5, 6, 52]]⟩,
  ⟨[(6, 12)], 1, [27, 28], [[27, 28, 51]]⟩,
  ⟨[(5, 12)], 2, [26, 29], [[26, 28, 30], [29, 30, 33]]⟩,
  ⟨[(6, 12), (10, 13)], 2, [9, 10], [[9, 11, 15], [10, 11, 53]]⟩,
  ⟨[(7, 12), (9, 13)], 2, [34, 38], [[34, 37, 39], [38, 39, 42]]⟩,
  ⟨[(1, 12), (5, 13)], 2, [23, 25], [[24, 25, 50], [23, 24, 27]]⟩,
  ⟨[], 1, [21, 22], [[21, 22, 25]]⟩,
  ⟨[(0, 13)], 2, [18, 19], [[18, 20, 22], [19, 20, 61]]⟩,
  ⟨[(2, 13)], 2, [12, 16], [[16, 17, 19], [12, 14, 17]]⟩,
  ⟨[(9, 13), (11, 14)], 2, [4, 7], [[4, 5, 8], [7, 8, 10]]⟩,
  ⟨[(0, 8), (1, 13), (2, 14), (3, 7), (4, 9), (5, 11), (6, 14), (7, 8), (8, 12), (9, 14), (11, 14), (12, 13), (13, 14)], 0, [], []⟩] cnv)))))))
theorem D4402ck3 : checkChunk Wide16x1.dims Wide16x1.wires D4402x3 3 D4402seed1_0 = true := by decide +kernel
theorem D4402v3 : Verified Wide16x1.dims Wide16x1.wires D4402seed1_0 3 D4402x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4402v0 D4402ck3
def D4402x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D4402x3)))))
theorem D4402ck6 : checkChunk Wide16x1.dims Wide16x1.wires D4402x6 3 D4402x3 = true := by decide +kernel
theorem D4402v6 : Verified Wide16x1.dims Wide16x1.wires D4402seed1_0 6 D4402x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4402v3 D4402ck6
def D4402x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D4402x6)))))
theorem D4402ck9 : checkChunk Wide16x1.dims Wide16x1.wires D4402x9 3 D4402x6 = true := by decide +kernel
theorem D4402v9 : Verified Wide16x1.dims Wide16x1.wires D4402seed1_0 9 D4402x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4402v6 D4402ck9
def D4402x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D4402x9)))))
theorem D4402ck12 : checkChunk Wide16x1.dims Wide16x1.wires D4402x12 3 D4402x9 = true := by decide +kernel
theorem D4402v12 : Verified Wide16x1.dims Wide16x1.wires D4402seed1_0 12 D4402x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4402v9 D4402ck12
def D4402x15 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D4402x12)))))
theorem D4402ck15 : checkChunk Wide16x1.dims Wide16x1.wires D4402x15 3 D4402x12 = true := by decide +kernel
theorem D4402v15 : Verified Wide16x1.dims Wide16x1.wires D4402seed1_0 15 D4402x15 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4402v12 D4402ck15
def D4402x18 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D4402x15)))))
theorem D4402ck18 : checkChunk Wide16x1.dims Wide16x1.wires D4402x18 3 D4402x15 = true := by decide +kernel
theorem D4402v18 : Verified Wide16x1.dims Wide16x1.wires D4402seed1_0 18 D4402x18 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4402v15 D4402ck18
theorem D4402ck20 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 2 D4402x18 = true := by decide +kernel
theorem D4402v20 : Verified Wide16x1.dims Wide16x1.wires D4402seed1_0 20 (validMask Wide16x1.dims) := chunk_verified (n:=2) Wide16x1.good Wide16x1.perm D4402v18 D4402ck20
theorem D4402split1_0 : Full gs net Bench.D4402.init 20 ∧ Full gs net Bench.D4403.init 20 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D4402v20
theorem Bench.D4402.result : Certified Bench.D4402.D4402.patch 20 :=
  DFlat.Cache.certify LocalDB.valid Bench.D4402.program_ok routing D4402split1_0.1
#print axioms Bench.D4402.result
theorem Bench.D4403.result : Certified Bench.D4403.D4403.patch 20 :=
  DFlat.Cache.certify LocalDB.valid Bench.D4403.program_ok routing D4402split1_0.2
#print axioms Bench.D4403.result
