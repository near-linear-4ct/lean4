import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D1522
namespace D1522
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 23), (1, 2), (1, 19), (1, 23), (2, 3), (2, 19), (2, 21), (3, 4), (3, 21), (4, 5), (4, 20), (4, 21), (5, 6), (5, 20), (6, 7), (6, 18), (6, 20), (7, 8), (7, 18), (8, 9), (8, 16), (8, 18), (9, 10), (9, 16), (9, 25), (10, 11), (10, 25), (11, 12), (11, 25), (11, 26), (12, 13), (12, 26), (13, 14), (13, 22), (13, 24), (13, 26), (14, 15), (14, 22), (15, 22), (15, 23), (16, 17), (16, 18), (16, 25), (17, 18), (17, 19), (17, 22), (17, 23), (17, 24), (17, 25), (18, 19), (18, 20), (19, 20), (19, 21), (19, 23), (20, 21), (22, 23), (22, 24), (24, 25), (24, 26), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [42, 43, 45], [[42, 43, 45]]⟩,
  ⟨[(0, 2)], 1, [44, 50], [[42, 44, 50]]⟩,
  ⟨[(0, 3)], 1, [46, 51], [[45, 46, 51]]⟩,
  ⟨[(0, 4)], 1, [49, 59], [[49, 50, 59]]⟩,
  ⟨[(3, 5)], 1, [48, 55], [[46, 48, 55]]⟩,
  ⟨[(4, 6)], 2, [57, 58], [[47, 49, 58], [47, 48, 57]]⟩,
  ⟨[(4, 6)], 1, [4, 5], [[4, 5, 55]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [41], [[1, 2, 41]]⟩,
  ⟨[(5, 7)], 2, [40], [[40, 41, 57]]⟩,
  ⟨[(0, 7)], 1, [52, 53], [[51, 52, 53]]⟩,
  ⟨[], 1, [54, 56], [[53, 54, 56]]⟩,
  ⟨[(8, 9)], 1, [7, 8], [[7, 8, 54]]⟩,
  ⟨[], 1, [6, 10], [[6, 8, 10]]⟩,
  ⟨[(8, 10)], 2, [9, 12], [[9, 10, 13], [12, 13, 56]]⟩,
  ⟨[(6, 10), (9, 11)], 2, [3], [[3, 4, 7]]⟩,
  ⟨[(4, 10)], 1, [35, 36], [[35, 36, 58]]⟩,
  ⟨[(3, 10)], 2, [37, 61], [[36, 37, 60], [59, 60, 61]]⟩,
  ⟨[(0, 10), (3, 11)], 2, [34, 38], [[34, 35, 39], [38, 39, 40]]⟩,
  ⟨[(2, 11)], 1, [25, 26], [[25, 26, 44]]⟩,
  ⟨[(1, 12)], 2, [21, 23], [[21, 22, 25], [22, 23, 43]]⟩,
  ⟨[(9, 12)], 1, [11, 15], [[11, 12, 15]]⟩,
  ⟨[(7, 12)], 2, [14, 17], [[14, 15, 18], [17, 18, 52]]⟩,
  ⟨[(9, 12)], 2, [16, 19], [[16, 17, 20], [19, 20, 23]]⟩,
  ⟨[(3, 13)], 1, [30, 31], [[30, 31, 61]]⟩,
  ⟨[(1, 14)], 2, [24, 27], [[27, 28, 30], [24, 26, 28]]⟩,
  ⟨[(0, 13), (1, 14)], 2, [29, 32], [[29, 31, 33], [32, 33, 37]]⟩,
  ⟨[(0, 5), (1, 4), (2, 8), (3, 6), (4, 7), (5, 9), (6, 12), (7, 12), (8, 11), (10, 12), (11, 13), (12, 14), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4803145, 4398051314249, 150089, 17, 4681, 265, 39345277513, 4, 73705015881, 69814857, 2301184585],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [27], [], [18], [], [], [21], [], [], [19, 21], [], [9], [], [], [7, 9], [], [5], [], [], [5, 6], [], [10], [], [], [3], [], [2, 3], [], [], [0], [], [], [], [0, 1], [], [13], [13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [5, 6, 11], [10, 12], [5, 6, 11, 35], [5, 6, 7, 8, 9, 11, 18, 19, 20, 21, 22, 23, 24, 33, 35], [0, 1, 2, 3, 4, 10, 12, 15, 16, 17, 29, 32, 34], [5, 6, 7, 8, 9, 11, 18, 19, 20, 21, 22, 23, 24, 27, 28, 31, 33, 35], [0, 1, 2, 3, 4, 10, 12, 15, 16, 32, 34], [10, 12, 34], [7, 8, 9, 18, 19, 20, 21, 22, 23, 24], [7, 8, 9], [18, 19, 20, 21, 22, 23], [18, 22], [27, 28], [19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 30, 31, 32, 33, 34, 35], [17], [0, 1, 2, 3, 4, 15, 16], [0, 1, 15], [2, 3, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1522


open D1522
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1522
namespace Bench.D1524
namespace D1524
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 26), (1, 2), (1, 18), (1, 26), (2, 3), (2, 18), (2, 19), (3, 4), (3, 19), (4, 5), (4, 19), (4, 20), (5, 6), (5, 17), (5, 20), (6, 7), (6, 17), (7, 8), (7, 17), (7, 22), (8, 9), (8, 21), (8, 22), (9, 10), (9, 21), (10, 11), (10, 21), (10, 24), (11, 12), (11, 24), (11, 25), (12, 13), (12, 25), (13, 14), (13, 23), (13, 25), (14, 15), (14, 23), (15, 23), (15, 26), (16, 17), (16, 18), (16, 21), (16, 22), (16, 23), (16, 24), (16, 26), (17, 18), (17, 20), (17, 22), (18, 19), (18, 20), (18, 26), (19, 20), (21, 22), (21, 24), (23, 24), (23, 25), (23, 26), (24, 25)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [58, 59, 61], [[58, 59, 61]]⟩,
  ⟨[(1, 2)], 1, [36, 37], [[36, 37, 59]]⟩,
  ⟨[(2, 3)], 1, [35, 39], [[35, 36, 39]]⟩,
  ⟨[(0, 4)], 1, [46, 47], [[46, 47, 58]]⟩,
  ⟨[(4, 5)], 1, [48, 60], [[46, 48, 60]]⟩,
  ⟨[(0, 5)], 2, [38, 41], [[40, 41, 60], [38, 39, 40]]⟩,
  ⟨[(4, 6)], 1, [44, 57], [[44, 47, 57]]⟩,
  ⟨[(6, 7)], 1, [45, 56], [[44, 45, 56]]⟩,
  ⟨[(0, 8)], 1, [43, 54], [[43, 48, 54]]⟩,
  ⟨[(7, 9)], 2, [49, 51], [[42, 45, 51], [42, 43, 49]]⟩,
  ⟨[(1, 9)], 1, [31, 32], [[31, 32, 61]]⟩,
  ⟨[(2, 9)], 2, [30, 33], [[30, 32, 34], [33, 34, 37]]⟩,
  ⟨[(4, 10)], 1, [2], [[1, 2, 41]]⟩,
  ⟨[(7, 9)], 2, [0, 4], [[0, 2, 5], [4, 5, 54]]⟩,
  ⟨[(0, 10)], 1, [23, 24], [[23, 24, 56]]⟩,
  ⟨[(1, 10)], 2, [19, 20], [[20, 21, 51], [19, 21, 24]]⟩,
  ⟨[(6, 11)], 1, [28, 29], [[28, 29, 57]]⟩,
  ⟨[(1, 12)], 2, [22, 25], [[25, 26, 28], [22, 23, 26]]⟩,
  ⟨[(1, 11), (2, 12)], 2, [27], [[27, 29, 31]]⟩,
  ⟨[(0, 11)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[], 1, [8, 52], [[7, 8, 52]]⟩,
  ⟨[(8, 12)], 2, [50, 55], [[52, 53, 55], [49, 50, 53]]⟩,
  ⟨[(12, 13)], 1, [15, 16], [[15, 16, 50]]⟩,
  ⟨[(12, 13)], 2, [11, 12], [[12, 13, 55], [11, 13, 16]]⟩,
  ⟨[(6, 13), (12, 14)], 2, [14, 17], [[17, 18, 20], [14, 15, 18]]⟩,
  ⟨[(8, 13), (12, 14)], 2, [6, 9], [[6, 8, 10], [9, 10, 12]]⟩,
  ⟨[(0, 9), (1, 11), (2, 13), (3, 14), (4, 6), (5, 8), (6, 12), (7, 10), (8, 11), (9, 13), (10, 13), (11, 13), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4398046546505, 35401, 17, 265, 8777, 9062985, 2247241, 78555793993, 575294025, 4467608137, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [18], [], [10], [], [], [0], [], [0, 1], [], [], [], [5], [], [3], [], [2, 3], [], [], [], [16], [], [13], [], [12, 13], [], [], [11], [], [], [21], [], [], [21, 22], [], [33], [30, 33], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [0, 1, 4, 5, 6, 7, 8, 9, 10, 25], [2, 3, 15, 16, 17, 24, 27], [2, 3, 15, 24], [2, 3, 11, 12, 13, 14, 15, 16, 17, 21, 22, 23, 24, 27, 28, 32, 34, 35], [2, 3, 12, 13, 14, 15, 16, 17, 24, 27, 28], [0, 1, 4, 5, 6, 7, 8, 9, 10, 18, 19, 25, 26], [0, 1, 4, 5, 6, 7, 8, 9, 10], [5, 6], [2, 3, 15], [9, 10], [0, 1, 4, 7, 9, 10], [18, 19], [0, 1, 4], [16, 17], [12, 13, 14], [11, 21, 22, 23, 34, 35], [21, 22, 34], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 34, 35], [11, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1524


open D1524
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1524
noncomputable def D1522seed1_0 := weave 24 Bench.D1522.init Bench.D1524.init
theorem D1522v0 : Verified Wide16x1.dims Wide16x1.wires D1522seed1_0 0 D1522seed1_0 := start _ _ _
def D1522x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [42, 43, 45], [[42, 43, 45]]⟩,
  ⟨[(0, 2)], 1, [44, 50], [[42, 44, 50]]⟩,
  ⟨[(0, 3)], 1, [46, 51], [[45, 46, 51]]⟩,
  ⟨[(0, 4)], 1, [49, 59], [[49, 50, 59]]⟩,
  ⟨[(3, 5)], 1, [48, 55], [[46, 48, 55]]⟩,
  ⟨[(4, 6)], 2, [57, 58], [[47, 49, 58], [47, 48, 57]]⟩,
  ⟨[(4, 6)], 1, [4, 5], [[4, 5, 55]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [41], [[1, 2, 41]]⟩,
  ⟨[(5, 7)], 2, [40], [[40, 41, 57]]⟩,
  ⟨[(0, 7)], 1, [52, 53], [[51, 52, 53]]⟩,
  ⟨[], 1, [54, 56], [[53, 54, 56]]⟩,
  ⟨[(8, 9)], 1, [7, 8], [[7, 8, 54]]⟩,
  ⟨[], 1, [6, 10], [[6, 8, 10]]⟩,
  ⟨[(8, 10)], 2, [9, 12], [[9, 10, 13], [12, 13, 56]]⟩,
  ⟨[(6, 10), (9, 11)], 2, [3], [[3, 4, 7]]⟩,
  ⟨[(4, 10)], 1, [35, 36], [[35, 36, 58]]⟩,
  ⟨[(3, 10)], 2, [37, 61], [[36, 37, 60], [59, 60, 61]]⟩,
  ⟨[(0, 10), (3, 11)], 2, [34, 38], [[34, 35, 39], [38, 39, 40]]⟩,
  ⟨[(2, 11)], 1, [25, 26], [[25, 26, 44]]⟩,
  ⟨[(1, 12)], 2, [21, 23], [[21, 22, 25], [22, 23, 43]]⟩,
  ⟨[(9, 12)], 1, [11, 15], [[11, 12, 15]]⟩,
  ⟨[(7, 12)], 2, [14, 17], [[14, 15, 18], [17, 18, 52]]⟩,
  ⟨[(9, 12)], 2, [16, 19], [[16, 17, 20], [19, 20, 23]]⟩,
  ⟨[(3, 13)], 1, [30, 31], [[30, 31, 61]]⟩,
  ⟨[(1, 14)], 2, [24, 27], [[27, 28, 30], [24, 26, 28]]⟩,
  ⟨[(0, 13), (1, 14)], 2, [29, 32], [[29, 31, 33], [32, 33, 37]]⟩,
  ⟨[(0, 5), (1, 4), (2, 8), (3, 6), (4, 7), (5, 9), (6, 12), (7, 12), (8, 11), (10, 12), (11, 13), (12, 14), (13, 14)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [58, 59, 61], [[58, 59, 61]]⟩,
  ⟨[(1, 2)], 1, [36, 37], [[36, 37, 59]]⟩,
  ⟨[(2, 3)], 1, [35, 39], [[35, 36, 39]]⟩,
  ⟨[(0, 4)], 1, [46, 47], [[46, 47, 58]]⟩,
  ⟨[(4, 5)], 1, [48, 60], [[46, 48, 60]]⟩,
  ⟨[(0, 5)], 2, [38, 41], [[40, 41, 60], [38, 39, 40]]⟩,
  ⟨[(4, 6)], 1, [44, 57], [[44, 47, 57]]⟩,
  ⟨[(6, 7)], 1, [45, 56], [[44, 45, 56]]⟩,
  ⟨[(0, 8)], 1, [43, 54], [[43, 48, 54]]⟩,
  ⟨[(7, 9)], 2, [49, 51], [[42, 45, 51], [42, 43, 49]]⟩,
  ⟨[(1, 9)], 1, [31, 32], [[31, 32, 61]]⟩,
  ⟨[(2, 9)], 2, [30, 33], [[30, 32, 34], [33, 34, 37]]⟩,
  ⟨[(4, 10)], 1, [2], [[1, 2, 41]]⟩,
  ⟨[(7, 9)], 2, [0, 4], [[0, 2, 5], [4, 5, 54]]⟩,
  ⟨[(0, 10)], 1, [23, 24], [[23, 24, 56]]⟩,
  ⟨[(1, 10)], 2, [19, 20], [[20, 21, 51], [19, 21, 24]]⟩,
  ⟨[(6, 11)], 1, [28, 29], [[28, 29, 57]]⟩,
  ⟨[(1, 12)], 2, [22, 25], [[25, 26, 28], [22, 23, 26]]⟩,
  ⟨[(1, 11), (2, 12)], 2, [27], [[27, 29, 31]]⟩,
  ⟨[(0, 11)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[], 1, [8, 52], [[7, 8, 52]]⟩,
  ⟨[(8, 12)], 2, [50, 55], [[52, 53, 55], [49, 50, 53]]⟩,
  ⟨[(12, 13)], 1, [15, 16], [[15, 16, 50]]⟩,
  ⟨[(12, 13)], 2, [11, 12], [[12, 13, 55], [11, 13, 16]]⟩,
  ⟨[(6, 13), (12, 14)], 2, [14, 17], [[17, 18, 20], [14, 15, 18]]⟩,
  ⟨[(8, 13), (12, 14)], 2, [6, 9], [[6, 8, 10], [9, 10, 12]]⟩,
  ⟨[(0, 9), (1, 11), (2, 13), (3, 14), (4, 6), (5, 8), (6, 12), (7, 10), (8, 11), (9, 13), (10, 13), (11, 13), (13, 14)], 0, [], []⟩] cnv)))))))
theorem D1522ck3 : checkChunk Wide16x1.dims Wide16x1.wires D1522x3 3 D1522seed1_0 = true := by decide +kernel
theorem D1522v3 : Verified Wide16x1.dims Wide16x1.wires D1522seed1_0 3 D1522x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1522v0 D1522ck3
def D1522x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1522x3)))))
theorem D1522ck6 : checkChunk Wide16x1.dims Wide16x1.wires D1522x6 3 D1522x3 = true := by decide +kernel
theorem D1522v6 : Verified Wide16x1.dims Wide16x1.wires D1522seed1_0 6 D1522x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1522v3 D1522ck6
def D1522x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1522x6)))))
theorem D1522ck9 : checkChunk Wide16x1.dims Wide16x1.wires D1522x9 3 D1522x6 = true := by decide +kernel
theorem D1522v9 : Verified Wide16x1.dims Wide16x1.wires D1522seed1_0 9 D1522x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1522v6 D1522ck9
def D1522x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1522x9)))))
theorem D1522ck12 : checkChunk Wide16x1.dims Wide16x1.wires D1522x12 3 D1522x9 = true := by decide +kernel
theorem D1522v12 : Verified Wide16x1.dims Wide16x1.wires D1522seed1_0 12 D1522x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1522v9 D1522ck12
theorem D1522ck15 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 3 D1522x12 = true := by decide +kernel
theorem D1522v15 : Verified Wide16x1.dims Wide16x1.wires D1522seed1_0 15 (validMask Wide16x1.dims) := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1522v12 D1522ck15
theorem D1522split1_0 : Full gs net Bench.D1522.init 15 ∧ Full gs net Bench.D1524.init 15 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D1522v15
theorem Bench.D1522.result : Certified Bench.D1522.D1522.patch 15 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1522.program_ok routing D1522split1_0.1
#print axioms Bench.D1522.result
theorem Bench.D1524.result : Certified Bench.D1524.D1524.patch 15 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1524.program_ok routing D1522split1_0.2
#print axioms Bench.D1524.result
