import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D1520
namespace D1520
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 26), (1, 2), (1, 20), (1, 23), (1, 26), (2, 3), (2, 20), (3, 4), (3, 20), (3, 22), (4, 5), (4, 21), (4, 22), (5, 6), (5, 21), (6, 7), (6, 18), (6, 21), (7, 8), (7, 18), (8, 9), (8, 16), (8, 18), (9, 10), (9, 16), (10, 11), (10, 16), (10, 24), (11, 12), (11, 24), (12, 13), (12, 17), (12, 24), (13, 14), (13, 17), (13, 25), (14, 15), (14, 25), (15, 25), (15, 26), (16, 17), (16, 18), (16, 19), (16, 24), (17, 19), (17, 24), (17, 25), (18, 19), (18, 21), (18, 22), (19, 20), (19, 22), (19, 23), (19, 25), (20, 22), (20, 23), (21, 22), (23, 25), (23, 26), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [42, 45, 47], [[42, 45, 47]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 47]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 34]]⟩,
  ⟨[(1, 3)], 2, [27, 28], [[27, 29, 31], [28, 29, 45]]⟩,
  ⟨[(0, 4)], 1, [44, 46], [[42, 44, 46]]⟩,
  ⟨[], 1, [48, 55], [[46, 48, 55]]⟩,
  ⟨[], 1, [54, 59], [[54, 55, 59]]⟩,
  ⟨[(6, 7)], 1, [52, 57], [[52, 54, 57]]⟩,
  ⟨[(7, 8)], 1, [53, 56], [[52, 53, 56]]⟩,
  ⟨[], 1, [10, 11], [[10, 11, 56]]⟩,
  ⟨[(9, 10)], 1, [7, 8], [[7, 8, 10]]⟩,
  ⟨[(7, 10)], 2, [3, 5], [[4, 5, 57], [3, 4, 8]]⟩,
  ⟨[(4, 10), (8, 11)], 2, [43, 51], [[43, 44, 49], [49, 51, 53]]⟩,
  ⟨[(6, 10), (8, 11)], 2, [6, 61], [[59, 60, 61], [5, 6, 60]]⟩,
  ⟨[(10, 11)], 1, [0, 2], [[0, 2, 6]]⟩,
  ⟨[], 1, [41], [[1, 2, 41]]⟩,
  ⟨[(10, 11)], 2, [40], [[40, 41, 61]]⟩,
  ⟨[(2, 10), (5, 11)], 2, [32, 37], [[36, 37, 48], [32, 33, 36]]⟩,
  ⟨[(0, 11)], 1, [25, 26], [[25, 26, 28]]⟩,
  ⟨[(6, 11)], 2, [22, 24], [[22, 23, 26], [23, 24, 43]]⟩,
  ⟨[(0, 11), (5, 12)], 2, [35, 38], [[35, 37, 39], [38, 39, 40]]⟩,
  ⟨[(8, 12)], 1, [50, 58], [[50, 51, 58]]⟩,
  ⟨[(9, 12)], 2, [9, 13], [[13, 14, 58], [9, 11, 14]]⟩,
  ⟨[(9, 13)], 1, [18, 19], [[18, 19, 50]]⟩,
  ⟨[(9, 13)], 2, [12, 15], [[12, 13, 16], [15, 16, 19]]⟩,
  ⟨[(5, 13), (9, 14)], 2, [17, 20], [[17, 18, 21], [20, 21, 24]]⟩,
  ⟨[(0, 2), (1, 4), (2, 7), (3, 12), (4, 5), (5, 9), (6, 13), (7, 14), (8, 14), (9, 13), (10, 12), (11, 13)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9605769, 9836860041, 299657, 17592195650185, 17, 8841, 2185, 33, 575836809, 142980846217, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [], [17], [], [23], [], [23, 24], [], [], [], [6], [], [2], [], [], [2, 3], [], [0], [], [], [0, 1], [], [10], [], [10, 12], [], [], [31], [], [], [31, 33], [], [14], [], [], [8], [8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [10, 12, 31, 32, 33, 34, 35], [0, 1, 11], [], [10, 12, 32], [10, 12, 30, 31, 32, 33, 34, 35], [31, 33, 34], [13, 14], [0, 1, 11, 20], [2, 3, 4], [2, 3, 4, 5, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7, 11, 20, 21, 23, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 11, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 11, 20, 21, 22, 23, 24, 25, 26, 27], [10, 12, 13, 14, 29, 30, 31, 32, 33, 34, 35], [23, 24, 25], [22], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [17, 19], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1520


open D1520
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1520
namespace Bench.D1521
namespace D1521
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 26), (1, 2), (1, 24), (1, 26), (2, 3), (2, 23), (2, 24), (3, 4), (3, 23), (4, 5), (4, 23), (4, 25), (5, 6), (5, 25), (6, 7), (6, 20), (6, 25), (7, 8), (7, 20), (8, 9), (8, 19), (8, 20), (9, 10), (9, 19), (10, 11), (10, 16), (10, 19), (11, 12), (11, 16), (11, 22), (12, 13), (12, 22), (13, 14), (13, 17), (13, 21), (13, 22), (14, 15), (14, 21), (15, 21), (15, 26), (16, 17), (16, 18), (16, 19), (16, 20), (16, 22), (17, 18), (17, 21), (17, 22), (18, 20), (18, 21), (18, 24), (18, 25), (18, 26), (19, 20), (20, 25), (21, 26), (23, 24), (23, 25), (24, 25), (24, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [44, 45, 55], [[44, 45, 55]]⟩,
  ⟨[(1, 2)], 1, [43, 50], [[43, 45, 50]]⟩,
  ⟨[(2, 3)], 1, [42, 47], [[42, 43, 47]]⟩,
  ⟨[(0, 4)], 1, [27, 28], [[27, 28, 44]]⟩,
  ⟨[(3, 5)], 1, [46, 49], [[42, 46, 49]]⟩,
  ⟨[(4, 6)], 2, [26, 31], [[30, 31, 46], [26, 27, 30]]⟩,
  ⟨[(0, 6)], 1, [48, 51], [[47, 48, 51]]⟩,
  ⟨[], 1, [54, 57], [[51, 54, 57]]⟩,
  ⟨[(2, 8)], 1, [53, 56], [[50, 53, 56]]⟩,
  ⟨[(7, 9)], 2, [60, 61], [[52, 54, 61], [52, 53, 60]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 61]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [41], [[1, 2, 41]]⟩,
  ⟨[(2, 10)], 2, [40], [[40, 41, 57]]⟩,
  ⟨[(9, 10)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(8, 10)], 2, [7, 59], [[7, 8, 58], [58, 59, 60]]⟩,
  ⟨[(4, 10), (6, 11)], 2, [36, 37], [[35, 37, 49], [35, 36, 48]]⟩,
  ⟨[(1, 11)], 1, [22, 23], [[22, 23, 55]]⟩,
  ⟨[(3, 12)], 2, [21, 24], [[21, 22, 25], [24, 25, 28]]⟩,
  ⟨[(4, 12)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(6, 12)], 2, [9, 13], [[9, 10, 12], [12, 13, 59]]⟩,
  ⟨[(0, 12), (1, 13)], 2, [29, 32], [[32, 33, 37], [29, 31, 33]]⟩,
  ⟨[(9, 12), (10, 13)], 2, [34, 38], [[38, 39, 40], [34, 36, 39]]⟩,
  ⟨[(1, 13)], 1, [11, 15], [[11, 13, 15]]⟩,
  ⟨[(7, 13)], 2, [14, 17], [[14, 15, 18], [17, 18, 56]]⟩,
  ⟨[(3, 13)], 2, [16, 19], [[16, 17, 20], [19, 20, 23]]⟩,
  ⟨[(0, 2), (1, 8), (2, 6), (3, 6), (4, 7), (5, 6), (6, 13), (7, 14), (8, 11), (9, 14), (10, 13), (11, 14), (12, 13)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[153700937, 39278168649, 8796246723145, 4803145, 150089, 73637907017, 2234075721, 137, 17, 8777, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [22], [], [], [19], [], [11], [], [9, 11], [], [], [4], [], [], [2, 4], [], [0], [], [], [0, 1], [], [12], [], [], [12, 13], [], [30], [], [], [8], [], [], [], [7, 8], [], [6], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [7, 8, 15, 29, 30, 31], [], [12, 13, 32], [0, 1, 12, 13, 14, 32, 35], [29, 30], [7, 8, 15, 29, 30, 31, 33], [16], [7, 8, 15], [0, 1, 12, 13, 14, 32, 34, 35], [7, 8, 15, 16, 28, 29, 30, 31, 33], [0, 1, 2, 3, 4, 9, 10, 11, 12, 13, 14, 17, 18, 19, 25, 26, 32, 34, 35], [0, 1, 2, 3, 4, 12, 13, 14, 26, 32, 34, 35], [0, 1, 2, 3, 4, 9, 10, 11, 12, 13, 14, 17, 18, 19, 22, 23, 24, 25, 26, 32, 34, 35], [0, 1, 14], [2, 3, 4], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [17, 19], [9, 10, 11], [9, 10, 11, 17, 18, 19], [22, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1521


open D1521
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1521
noncomputable def D1520seed1_0 := weave 24 Bench.D1520.init Bench.D1521.init
theorem D1520v0 : Verified Wide16x1.dims Wide16x1.wires D1520seed1_0 0 D1520seed1_0 := start _ _ _
def D1520x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [42, 45, 47], [[42, 45, 47]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 47]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 34]]⟩,
  ⟨[(1, 3)], 2, [27, 28], [[27, 29, 31], [28, 29, 45]]⟩,
  ⟨[(0, 4)], 1, [44, 46], [[42, 44, 46]]⟩,
  ⟨[], 1, [48, 55], [[46, 48, 55]]⟩,
  ⟨[], 1, [54, 59], [[54, 55, 59]]⟩,
  ⟨[(6, 7)], 1, [52, 57], [[52, 54, 57]]⟩,
  ⟨[(7, 8)], 1, [53, 56], [[52, 53, 56]]⟩,
  ⟨[], 1, [10, 11], [[10, 11, 56]]⟩,
  ⟨[(9, 10)], 1, [7, 8], [[7, 8, 10]]⟩,
  ⟨[(7, 10)], 2, [3, 5], [[4, 5, 57], [3, 4, 8]]⟩,
  ⟨[(4, 10), (8, 11)], 2, [43, 51], [[43, 44, 49], [49, 51, 53]]⟩,
  ⟨[(6, 10), (8, 11)], 2, [6, 61], [[59, 60, 61], [5, 6, 60]]⟩,
  ⟨[(10, 11)], 1, [0, 2], [[0, 2, 6]]⟩,
  ⟨[], 1, [41], [[1, 2, 41]]⟩,
  ⟨[(10, 11)], 2, [40], [[40, 41, 61]]⟩,
  ⟨[(2, 10), (5, 11)], 2, [32, 37], [[36, 37, 48], [32, 33, 36]]⟩,
  ⟨[(0, 11)], 1, [25, 26], [[25, 26, 28]]⟩,
  ⟨[(6, 11)], 2, [22, 24], [[22, 23, 26], [23, 24, 43]]⟩,
  ⟨[(0, 11), (5, 12)], 2, [35, 38], [[35, 37, 39], [38, 39, 40]]⟩,
  ⟨[(8, 12)], 1, [50, 58], [[50, 51, 58]]⟩,
  ⟨[(9, 12)], 2, [9, 13], [[13, 14, 58], [9, 11, 14]]⟩,
  ⟨[(9, 13)], 1, [18, 19], [[18, 19, 50]]⟩,
  ⟨[(9, 13)], 2, [12, 15], [[12, 13, 16], [15, 16, 19]]⟩,
  ⟨[(5, 13), (9, 14)], 2, [17, 20], [[17, 18, 21], [20, 21, 24]]⟩,
  ⟨[(0, 2), (1, 4), (2, 7), (3, 12), (4, 5), (5, 9), (6, 13), (7, 14), (8, 14), (9, 13), (10, 12), (11, 13)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [44, 45, 55], [[44, 45, 55]]⟩,
  ⟨[(1, 2)], 1, [43, 50], [[43, 45, 50]]⟩,
  ⟨[(2, 3)], 1, [42, 47], [[42, 43, 47]]⟩,
  ⟨[(0, 4)], 1, [27, 28], [[27, 28, 44]]⟩,
  ⟨[(3, 5)], 1, [46, 49], [[42, 46, 49]]⟩,
  ⟨[(4, 6)], 2, [26, 31], [[30, 31, 46], [26, 27, 30]]⟩,
  ⟨[(0, 6)], 1, [48, 51], [[47, 48, 51]]⟩,
  ⟨[], 1, [54, 57], [[51, 54, 57]]⟩,
  ⟨[(2, 8)], 1, [53, 56], [[50, 53, 56]]⟩,
  ⟨[(7, 9)], 2, [60, 61], [[52, 54, 61], [52, 53, 60]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 61]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [41], [[1, 2, 41]]⟩,
  ⟨[(2, 10)], 2, [40], [[40, 41, 57]]⟩,
  ⟨[(9, 10)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(8, 10)], 2, [7, 59], [[7, 8, 58], [58, 59, 60]]⟩,
  ⟨[(4, 10), (6, 11)], 2, [36, 37], [[35, 37, 49], [35, 36, 48]]⟩,
  ⟨[(1, 11)], 1, [22, 23], [[22, 23, 55]]⟩,
  ⟨[(3, 12)], 2, [21, 24], [[21, 22, 25], [24, 25, 28]]⟩,
  ⟨[(4, 12)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(6, 12)], 2, [9, 13], [[9, 10, 12], [12, 13, 59]]⟩,
  ⟨[(0, 12), (1, 13)], 2, [29, 32], [[32, 33, 37], [29, 31, 33]]⟩,
  ⟨[(9, 12), (10, 13)], 2, [34, 38], [[38, 39, 40], [34, 36, 39]]⟩,
  ⟨[(1, 13)], 1, [11, 15], [[11, 13, 15]]⟩,
  ⟨[(7, 13)], 2, [14, 17], [[14, 15, 18], [17, 18, 56]]⟩,
  ⟨[(3, 13)], 2, [16, 19], [[16, 17, 20], [19, 20, 23]]⟩,
  ⟨[(0, 2), (1, 8), (2, 6), (3, 6), (4, 7), (5, 6), (6, 13), (7, 14), (8, 11), (9, 14), (10, 13), (11, 14), (12, 13)], 0, [], []⟩] cnv)))))))
theorem D1520ck3 : checkChunk Wide16x1.dims Wide16x1.wires D1520x3 3 D1520seed1_0 = true := by decide +kernel
theorem D1520v3 : Verified Wide16x1.dims Wide16x1.wires D1520seed1_0 3 D1520x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1520v0 D1520ck3
def D1520x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1520x3)))))
theorem D1520ck6 : checkChunk Wide16x1.dims Wide16x1.wires D1520x6 3 D1520x3 = true := by decide +kernel
theorem D1520v6 : Verified Wide16x1.dims Wide16x1.wires D1520seed1_0 6 D1520x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1520v3 D1520ck6
def D1520x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1520x6)))))
theorem D1520ck9 : checkChunk Wide16x1.dims Wide16x1.wires D1520x9 3 D1520x6 = true := by decide +kernel
theorem D1520v9 : Verified Wide16x1.dims Wide16x1.wires D1520seed1_0 9 D1520x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1520v6 D1520ck9
def D1520x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1520x9)))))
theorem D1520ck12 : checkChunk Wide16x1.dims Wide16x1.wires D1520x12 3 D1520x9 = true := by decide +kernel
theorem D1520v12 : Verified Wide16x1.dims Wide16x1.wires D1520seed1_0 12 D1520x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1520v9 D1520ck12
theorem D1520ck15 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 3 D1520x12 = true := by decide +kernel
theorem D1520v15 : Verified Wide16x1.dims Wide16x1.wires D1520seed1_0 15 (validMask Wide16x1.dims) := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1520v12 D1520ck15
theorem D1520split1_0 : Full gs net Bench.D1520.init 15 ∧ Full gs net Bench.D1521.init 15 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D1520v15
theorem Bench.D1520.result : Certified Bench.D1520.D1520.patch 15 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1520.program_ok routing D1520split1_0.1
#print axioms Bench.D1520.result
theorem Bench.D1521.result : Certified Bench.D1521.D1521.patch 15 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1521.program_ok routing D1520split1_0.2
#print axioms Bench.D1521.result
