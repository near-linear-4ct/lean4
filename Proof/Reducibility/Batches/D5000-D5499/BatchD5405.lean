import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D5405
namespace D5405
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 23), (1, 2), (1, 18), (1, 23), (1, 24), (2, 3), (2, 24), (3, 4), (3, 19), (3, 24), (4, 5), (4, 19), (5, 6), (5, 16), (5, 19), (5, 20), (6, 7), (6, 20), (7, 8), (7, 20), (7, 25), (8, 9), (8, 25), (9, 10), (9, 21), (9, 25), (9, 26), (10, 11), (10, 26), (11, 12), (11, 22), (11, 26), (12, 13), (12, 22), (13, 14), (13, 16), (13, 17), (13, 22), (14, 15), (14, 17), (15, 17), (15, 23), (16, 17), (16, 18), (16, 19), (16, 20), (16, 21), (16, 22), (17, 18), (17, 23), (18, 19), (18, 23), (18, 24), (19, 24), (20, 21), (20, 25), (21, 22), (21, 25), (21, 26), (22, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 43], [[1, 2, 43]]⟩,
  ⟨[], 1, [42, 51], [[42, 43, 51]]⟩,
  ⟨[], 1, [50, 53], [[50, 51, 53]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[4, 5, 53], [0, 2, 5]]⟩,
  ⟨[(1, 3)], 1, [40, 41], [[40, 41, 42]]⟩,
  ⟨[(0, 4)], 1, [44, 45], [[44, 45, 50]]⟩,
  ⟨[(0, 5)], 2, [36, 37], [[37, 38, 44], [36, 38, 41]]⟩,
  ⟨[], 1, [39, 49], [[37, 39, 49]]⟩,
  ⟨[], 1, [48, 58], [[48, 49, 58]]⟩,
  ⟨[(6, 7)], 1, [47, 56], [[47, 48, 56]]⟩,
  ⟨[], 1, [57, 59], [[56, 57, 59]]⟩,
  ⟨[], 1, [26, 27], [[26, 27, 59]]⟩,
  ⟨[(6, 10)], 2, [28, 61], [[58, 60, 61], [26, 28, 60]]⟩,
  ⟨[(7, 10)], 1, [15, 17], [[15, 17, 47]]⟩,
  ⟨[], 1, [14, 19], [[14, 17, 19]]⟩,
  ⟨[(8, 11)], 2, [18, 22], [[18, 19, 21], [21, 22, 57]]⟩,
  ⟨[(0, 11), (10, 12)], 2, [16, 52], [[45, 46, 52], [15, 16, 46]]⟩,
  ⟨[(1, 11)], 2, [6, 55], [[52, 54, 55], [4, 6, 54]]⟩,
  ⟨[(1, 12)], 1, [12, 13], [[12, 13, 16]]⟩,
  ⟨[(1, 12)], 2, [9, 11], [[10, 11, 55], [9, 10, 13]]⟩,
  ⟨[(11, 12)], 2, [3, 7], [[7, 8, 11], [3, 6, 8]]⟩,
  ⟨[(6, 12), (10, 13)], 2, [20, 23], [[23, 24, 27], [20, 22, 24]]⟩,
  ⟨[(7, 13)], 1, [32, 33], [[32, 33, 61]]⟩,
  ⟨[(5, 14)], 2, [31, 34], [[31, 32, 35], [34, 35, 39]]⟩,
  ⟨[(5, 13), (9, 14)], 2, [25, 29], [[29, 30, 33], [25, 28, 30]]⟩,
  ⟨[(0, 2), (1, 6), (2, 10), (3, 11), (4, 6), (5, 8), (6, 10), (7, 12), (8, 12), (9, 13), (10, 14), (11, 12), (12, 13), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[37513, 294785405577, 17, 1161, 135817, 76829321, 4875113097, 4, 65, 4477577, 278155913],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [32], [], [], [8], [], [], [7, 8], [], [10], [], [], [10, 11], [], [], [18], [], [16, 18], [], [], [6], [], [], [5, 6], [], [], [1], [], [], [0, 1], [], [2], [], [0, 1, 2, 3, 4, 5, 6, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [2, 3], [], [28], [28, 30], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [0, 1, 2, 3, 4, 5, 6, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [7, 8, 9, 10, 11, 12, 13, 14, 15], [10, 11, 15], [19], [5, 6, 16, 17, 18, 19, 22, 23, 24], [0, 1, 4, 5, 6, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 31, 32, 33], [7, 8, 9, 12, 13], [31, 32], [13], [7, 8, 9], [5, 6, 16, 17, 18, 22, 23], [16, 17, 18], [0, 1, 4, 20, 21], [5, 6, 22], [21], [0, 1, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5405


open D5405
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5405
namespace Bench.D6242
namespace D6242
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 16), (0, 17), (0, 26), (1, 2), (1, 26), (2, 3), (2, 25), (2, 26), (3, 4), (3, 21), (3, 25), (4, 5), (4, 21), (5, 6), (5, 20), (5, 21), (6, 7), (6, 20), (7, 8), (7, 19), (7, 20), (8, 9), (8, 19), (9, 10), (9, 18), (9, 19), (10, 11), (10, 18), (10, 22), (11, 12), (11, 22), (12, 13), (12, 22), (12, 23), (13, 14), (13, 23), (13, 24), (14, 15), (14, 24), (15, 17), (15, 24), (16, 17), (16, 18), (16, 19), (16, 20), (16, 21), (16, 25), (16, 26), (17, 18), (17, 22), (17, 23), (17, 24), (18, 19), (18, 22), (19, 20), (20, 21), (21, 25), (22, 23), (23, 24), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [50, 51, 55], [[50, 51, 55]]⟩,
  ⟨[(0, 2)], 1, [43, 44], [[43, 44, 50]]⟩,
  ⟨[], 1, [45, 54], [[44, 45, 54]]⟩,
  ⟨[], 1, [26, 27], [[26, 27, 54]]⟩,
  ⟨[(0, 5)], 2, [25, 30], [[25, 26, 29], [29, 30, 55]]⟩,
  ⟨[(0, 5)], 1, [23, 24], [[23, 24, 27]]⟩,
  ⟨[], 1, [20, 21], [[20, 21, 24]]⟩,
  ⟨[(3, 6)], 2, [22, 46], [[45, 46, 56], [21, 22, 56]]⟩,
  ⟨[(2, 7)], 1, [2, 3], [[2, 3, 43]]⟩,
  ⟨[(2, 8)], 1, [47, 57], [[46, 47, 57]]⟩,
  ⟨[(8, 9)], 1, [48, 58], [[47, 48, 58]]⟩,
  ⟨[(7, 10)], 2, [4, 61], [[2, 4, 49], [48, 49, 61]]⟩,
  ⟨[(9, 10)], 1, [0, 6], [[0, 4, 6]]⟩,
  ⟨[(9, 10)], 2, [5, 8], [[8, 9, 61], [5, 6, 9]]⟩,
  ⟨[(2, 11)], 1, [41], [[1, 3, 41]]⟩,
  ⟨[], 1, [42, 53], [[41, 42, 53]]⟩,
  ⟨[(1, 11)], 2, [59, 60], [[51, 52, 59], [52, 53, 60]]⟩,
  ⟨[(2, 11), (7, 12)], 2, [7, 11], [[11, 12, 58], [7, 8, 12]]⟩,
  ⟨[(0, 12)], 1, [28, 32], [[28, 30, 32]]⟩,
  ⟨[(2, 12)], 2, [31, 35], [[31, 32, 34], [34, 35, 59]]⟩,
  ⟨[(7, 12)], 2, [33, 38], [[37, 38, 60], [33, 35, 37]]⟩,
  ⟨[(1, 12)], 2, [36, 39], [[39, 40, 42], [36, 38, 40]]⟩,
  ⟨[(8, 13)], 1, [16, 17], [[16, 17, 57]]⟩,
  ⟨[(6, 14)], 2, [15, 18], [[15, 16, 19], [18, 19, 22]]⟩,
  ⟨[(0, 13), (6, 14)], 2, [10, 13], [[13, 14, 17], [10, 11, 14]]⟩,
  ⟨[(0, 9), (1, 10), (2, 11), (3, 13), (4, 14), (5, 9), (7, 13), (8, 9), (9, 14), (10, 11), (11, 13), (12, 13)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 8, 76850337, 2401441, 74913, 2209, 1117037729, 36818953377, 285927056545, 289, 16],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [], [20], [], [], [19, 20], [], [], [13], [], [1], [], [], [0, 1], [], [2], [], [], [2, 3], [], [28], [], [], [28, 29], [], [30], [], [], [11], [], [9, 11], [], [], [8], [], [], [6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [5, 6], [25], [0, 1, 2, 3, 4, 12, 13, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 32, 33], [0, 1, 2, 3, 4, 12, 13, 18, 19, 20, 21, 22, 23, 24, 26, 27], [0, 1, 4, 12, 13, 18, 19, 20, 21, 22, 23, 24], [12, 13, 18, 19, 20, 21, 22, 23], [18, 19, 20, 21, 22], [21], [0, 1, 2, 3, 4, 12, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 34], [0, 1, 2, 3, 4, 12, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [0, 1, 2, 3, 4, 9, 10, 11, 12, 13, 14, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [28, 29, 32], [30, 31], [2, 3, 27], [0, 1, 4], [12, 13], [9, 10, 11], [7, 8], [18, 19, 20]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D6242


open D6242
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D6242
noncomputable def D5405seed1_0 := weave 24 Bench.D5405.init Bench.D6242.init
theorem D5405v0 : Verified Wide16x1.dims Wide16x1.wires D5405seed1_0 0 D5405seed1_0 := start _ _ _
def D5405x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [2, 43], [[1, 2, 43]]⟩,
  ⟨[], 1, [42, 51], [[42, 43, 51]]⟩,
  ⟨[], 1, [50, 53], [[50, 51, 53]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[4, 5, 53], [0, 2, 5]]⟩,
  ⟨[(1, 3)], 1, [40, 41], [[40, 41, 42]]⟩,
  ⟨[(0, 4)], 1, [44, 45], [[44, 45, 50]]⟩,
  ⟨[(0, 5)], 2, [36, 37], [[37, 38, 44], [36, 38, 41]]⟩,
  ⟨[], 1, [39, 49], [[37, 39, 49]]⟩,
  ⟨[], 1, [48, 58], [[48, 49, 58]]⟩,
  ⟨[(6, 7)], 1, [47, 56], [[47, 48, 56]]⟩,
  ⟨[], 1, [57, 59], [[56, 57, 59]]⟩,
  ⟨[], 1, [26, 27], [[26, 27, 59]]⟩,
  ⟨[(6, 10)], 2, [28, 61], [[58, 60, 61], [26, 28, 60]]⟩,
  ⟨[(7, 10)], 1, [15, 17], [[15, 17, 47]]⟩,
  ⟨[], 1, [14, 19], [[14, 17, 19]]⟩,
  ⟨[(8, 11)], 2, [18, 22], [[18, 19, 21], [21, 22, 57]]⟩,
  ⟨[(0, 11), (10, 12)], 2, [16, 52], [[45, 46, 52], [15, 16, 46]]⟩,
  ⟨[(1, 11)], 2, [6, 55], [[52, 54, 55], [4, 6, 54]]⟩,
  ⟨[(1, 12)], 1, [12, 13], [[12, 13, 16]]⟩,
  ⟨[(1, 12)], 2, [9, 11], [[10, 11, 55], [9, 10, 13]]⟩,
  ⟨[(11, 12)], 2, [3, 7], [[7, 8, 11], [3, 6, 8]]⟩,
  ⟨[(6, 12), (10, 13)], 2, [20, 23], [[23, 24, 27], [20, 22, 24]]⟩,
  ⟨[(7, 13)], 1, [32, 33], [[32, 33, 61]]⟩,
  ⟨[(5, 14)], 2, [31, 34], [[31, 32, 35], [34, 35, 39]]⟩,
  ⟨[(5, 13), (9, 14)], 2, [25, 29], [[29, 30, 33], [25, 28, 30]]⟩,
  ⟨[(0, 2), (1, 6), (2, 10), (3, 11), (4, 6), (5, 8), (6, 10), (7, 12), (8, 12), (9, 13), (10, 14), (11, 12), (12, 13), (13, 14)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [50, 51, 55], [[50, 51, 55]]⟩,
  ⟨[(0, 2)], 1, [43, 44], [[43, 44, 50]]⟩,
  ⟨[], 1, [45, 54], [[44, 45, 54]]⟩,
  ⟨[], 1, [26, 27], [[26, 27, 54]]⟩,
  ⟨[(0, 5)], 2, [25, 30], [[25, 26, 29], [29, 30, 55]]⟩,
  ⟨[(0, 5)], 1, [23, 24], [[23, 24, 27]]⟩,
  ⟨[], 1, [20, 21], [[20, 21, 24]]⟩,
  ⟨[(3, 6)], 2, [22, 46], [[45, 46, 56], [21, 22, 56]]⟩,
  ⟨[(2, 7)], 1, [2, 3], [[2, 3, 43]]⟩,
  ⟨[(2, 8)], 1, [47, 57], [[46, 47, 57]]⟩,
  ⟨[(8, 9)], 1, [48, 58], [[47, 48, 58]]⟩,
  ⟨[(7, 10)], 2, [4, 61], [[2, 4, 49], [48, 49, 61]]⟩,
  ⟨[(9, 10)], 1, [0, 6], [[0, 4, 6]]⟩,
  ⟨[(9, 10)], 2, [5, 8], [[8, 9, 61], [5, 6, 9]]⟩,
  ⟨[(2, 11)], 1, [41], [[1, 3, 41]]⟩,
  ⟨[], 1, [42, 53], [[41, 42, 53]]⟩,
  ⟨[(1, 11)], 2, [59, 60], [[51, 52, 59], [52, 53, 60]]⟩,
  ⟨[(2, 11), (7, 12)], 2, [7, 11], [[11, 12, 58], [7, 8, 12]]⟩,
  ⟨[(0, 12)], 1, [28, 32], [[28, 30, 32]]⟩,
  ⟨[(2, 12)], 2, [31, 35], [[31, 32, 34], [34, 35, 59]]⟩,
  ⟨[(7, 12)], 2, [33, 38], [[37, 38, 60], [33, 35, 37]]⟩,
  ⟨[(1, 12)], 2, [36, 39], [[39, 40, 42], [36, 38, 40]]⟩,
  ⟨[(8, 13)], 1, [16, 17], [[16, 17, 57]]⟩,
  ⟨[(6, 14)], 2, [15, 18], [[15, 16, 19], [18, 19, 22]]⟩,
  ⟨[(0, 13), (6, 14)], 2, [10, 13], [[13, 14, 17], [10, 11, 14]]⟩,
  ⟨[(0, 9), (1, 10), (2, 11), (3, 13), (4, 14), (5, 9), (7, 13), (8, 9), (9, 14), (10, 11), (11, 13), (12, 13)], 0, [], []⟩] cnv)))))))
theorem D5405ck3 : checkChunk Wide16x1.dims Wide16x1.wires D5405x3 3 D5405seed1_0 = true := by decide +kernel
theorem D5405v3 : Verified Wide16x1.dims Wide16x1.wires D5405seed1_0 3 D5405x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D5405v0 D5405ck3
def D5405x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D5405x3)))))
theorem D5405ck6 : checkChunk Wide16x1.dims Wide16x1.wires D5405x6 3 D5405x3 = true := by decide +kernel
theorem D5405v6 : Verified Wide16x1.dims Wide16x1.wires D5405seed1_0 6 D5405x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D5405v3 D5405ck6
def D5405x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D5405x6)))))
theorem D5405ck9 : checkChunk Wide16x1.dims Wide16x1.wires D5405x9 3 D5405x6 = true := by decide +kernel
theorem D5405v9 : Verified Wide16x1.dims Wide16x1.wires D5405seed1_0 9 D5405x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D5405v6 D5405ck9
def D5405x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D5405x9)))))
theorem D5405ck12 : checkChunk Wide16x1.dims Wide16x1.wires D5405x12 3 D5405x9 = true := by decide +kernel
theorem D5405v12 : Verified Wide16x1.dims Wide16x1.wires D5405seed1_0 12 D5405x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D5405v9 D5405ck12
def D5405x15 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D5405x12)))))
theorem D5405ck15 : checkChunk Wide16x1.dims Wide16x1.wires D5405x15 3 D5405x12 = true := by decide +kernel
theorem D5405v15 : Verified Wide16x1.dims Wide16x1.wires D5405seed1_0 15 D5405x15 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D5405v12 D5405ck15
theorem D5405ck16 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 1 D5405x15 = true := by decide +kernel
theorem D5405v16 : Verified Wide16x1.dims Wide16x1.wires D5405seed1_0 16 (validMask Wide16x1.dims) := chunk_verified (n:=1) Wide16x1.good Wide16x1.perm D5405v15 D5405ck16
theorem D5405split1_0 : Full gs net Bench.D5405.init 16 ∧ Full gs net Bench.D6242.init 16 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D5405v16
theorem Bench.D5405.result : Certified Bench.D5405.D5405.patch 16 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5405.program_ok routing D5405split1_0.1
#print axioms Bench.D5405.result
theorem Bench.D6242.result : Certified Bench.D6242.D6242.patch 16 :=
  DFlat.Cache.certify LocalDB.valid Bench.D6242.program_ok routing D5405split1_0.2
#print axioms Bench.D6242.result
