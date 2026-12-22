import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D1349
namespace D1349
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 25), (1, 2), (1, 25), (1, 26), (2, 3), (2, 23), (2, 26), (3, 4), (3, 23), (4, 5), (4, 16), (4, 19), (4, 23), (5, 6), (5, 16), (6, 7), (6, 16), (6, 22), (6, 24), (7, 8), (7, 24), (8, 9), (8, 21), (8, 24), (9, 10), (9, 21), (10, 11), (10, 18), (10, 21), (11, 12), (11, 18), (12, 13), (12, 18), (12, 20), (13, 14), (13, 20), (14, 15), (14, 17), (14, 20), (15, 17), (15, 25), (16, 19), (16, 22), (17, 19), (17, 20), (17, 23), (17, 25), (17, 26), (18, 20), (18, 21), (18, 22), (19, 20), (19, 22), (19, 23), (20, 22), (21, 22), (21, 24), (22, 24), (23, 26), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 42], [[1, 2, 42]]⟩,
  ⟨[(0, 1)], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[], 1, [5, 61], [[4, 5, 61]]⟩,
  ⟨[(0, 2)], 2, [41, 49], [[48, 49, 61], [41, 42, 48]]⟩,
  ⟨[], 1, [47, 60], [[47, 49, 60]]⟩,
  ⟨[(0, 3)], 2, [3, 7], [[7, 8, 60], [3, 5, 8]]⟩,
  ⟨[(2, 4)], 1, [38, 39], [[38, 39, 41]]⟩,
  ⟨[], 1, [40, 46], [[39, 40, 46]]⟩,
  ⟨[(0, 5)], 2, [53, 55], [[45, 46, 53], [45, 47, 55]]⟩,
  ⟨[(5, 6)], 1, [54, 56], [[53, 54, 56]]⟩,
  ⟨[], 1, [50, 52], [[50, 52, 56]]⟩,
  ⟨[], 1, [51, 57], [[51, 52, 57]]⟩,
  ⟨[], 1, [58, 59], [[57, 58, 59]]⟩,
  ⟨[(6, 10)], 1, [43, 44], [[43, 44, 54]]⟩,
  ⟨[(6, 10)], 2, [18, 20], [[19, 20, 59], [18, 19, 44]]⟩,
  ⟨[(7, 11)], 1, [34, 35], [[34, 35, 50]]⟩,
  ⟨[(0, 11)], 2, [33, 36], [[33, 35, 37], [36, 37, 40]]⟩,
  ⟨[(6, 12)], 1, [12, 13], [[12, 13, 43]]⟩,
  ⟨[(10, 13)], 2, [11, 15], [[11, 12, 16], [15, 16, 18]]⟩,
  ⟨[(5, 12), (10, 13)], 2, [14], [[13, 14, 55]]⟩,
  ⟨[(2, 11)], 2, [6, 9], [[6, 7, 10], [9, 10, 14]]⟩,
  ⟨[(0, 12)], 1, [31, 32], [[31, 32, 34]]⟩,
  ⟨[(8, 12)], 2, [28, 30], [[28, 29, 32], [29, 30, 51]]⟩,
  ⟨[(9, 13)], 1, [24, 25], [[24, 25, 58]]⟩,
  ⟨[(9, 14)], 2, [23, 26], [[26, 27, 30], [23, 24, 27]]⟩,
  ⟨[(7, 13), (9, 14)], 2, [17, 21], [[17, 20, 22], [21, 22, 25]]⟩,
  ⟨[(0, 1), (1, 3), (2, 11), (4, 5), (5, 10), (6, 13), (7, 14), (8, 14), (10, 12), (11, 14), (12, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4681, 629558905417, 614632009, 8777, 36853418569, 19040841, 559689, 137, 1083977, 4, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [34], [], [], [], [29], [], [8], [], [], [], [8, 9], [], [11], [], [11, 12], [], [], [], [0], [], [], [0, 1], [], [3], [], [], [2, 3], [], [5], [], [5, 7], [], [], [14], [], [], [14, 15], [27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [13], [11, 12, 18], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26], [14, 15, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 33, 34], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30], [5, 7, 16], [2, 3, 6], [0, 1, 2, 3, 4, 6, 17, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23], [11, 12, 13, 18, 19], [8, 9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 20, 21, 22], [0, 1, 4, 17, 20], [0, 1, 4], [17], [28, 29], [33, 34]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1349


open D1349
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1349
namespace Bench.D1351
namespace D1351
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 16), (1, 2), (1, 16), (1, 18), (2, 3), (2, 18), (3, 4), (3, 18), (3, 21), (4, 5), (4, 20), (4, 21), (5, 6), (5, 20), (6, 7), (6, 20), (6, 25), (7, 8), (7, 25), (8, 9), (8, 25), (8, 26), (9, 10), (9, 26), (10, 11), (10, 19), (10, 23), (10, 24), (10, 26), (11, 12), (11, 23), (12, 13), (12, 22), (12, 23), (13, 14), (13, 17), (13, 22), (14, 15), (14, 17), (15, 16), (15, 17), (16, 17), (16, 18), (16, 24), (17, 22), (17, 24), (18, 19), (18, 21), (18, 24), (19, 20), (19, 21), (19, 24), (19, 25), (19, 26), (20, 21), (20, 25), (22, 23), (22, 24), (23, 24), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [28, 29, 60], [[28, 29, 60]]⟩,
  ⟨[], 1, [58, 59], [[58, 59, 60]]⟩,
  ⟨[(0, 3)], 1, [26, 32], [[26, 28, 32]]⟩,
  ⟨[(2, 3)], 2, [31, 34], [[34, 35, 58], [31, 32, 35]]⟩,
  ⟨[(1, 4)], 1, [27, 53], [[27, 29, 53]]⟩,
  ⟨[], 1, [48, 50], [[48, 50, 53]]⟩,
  ⟨[], 1, [44, 45], [[44, 45, 50]]⟩,
  ⟨[(0, 6)], 2, [43, 46], [[46, 47, 59], [43, 45, 47]]⟩,
  ⟨[(4, 7)], 1, [30, 55], [[27, 30, 55]]⟩,
  ⟨[(5, 8)], 1, [49, 52], [[48, 49, 52]]⟩,
  ⟨[], 1, [51, 56], [[51, 52, 56]]⟩,
  ⟨[(5, 10)], 2, [57, 61], [[54, 55, 61], [51, 54, 57]]⟩,
  ⟨[(1, 9), (4, 10)], 2, [33, 37], [[37, 38, 46], [33, 34, 38]]⟩,
  ⟨[(4, 10)], 1, [22, 23], [[22, 23, 61]]⟩,
  ⟨[(7, 10)], 2, [21, 24], [[21, 23, 25], [24, 25, 30]]⟩,
  ⟨[(6, 11)], 1, [41, 42], [[41, 42, 43]]⟩,
  ⟨[(11, 12)], 1, [2], [[1, 2, 41]]⟩,
  ⟨[(0, 11)], 2, [0, 5], [[4, 5, 44], [0, 2, 4]]⟩,
  ⟨[(8, 12)], 1, [9, 10], [[9, 10, 49]]⟩,
  ⟨[(5, 12)], 2, [8, 12], [[8, 10, 13], [12, 13, 56]]⟩,
  ⟨[(0, 12), (4, 13)], 2, [36, 39], [[39, 40, 42], [36, 37, 40]]⟩,
  ⟨[(1, 13)], 1, [17, 18], [[17, 18, 57]]⟩,
  ⟨[(7, 13)], 2, [16, 19], [[16, 18, 20], [19, 20, 22]]⟩,
  ⟨[(5, 13), (8, 14)], 2, [3, 6], [[3, 5, 7], [6, 7, 9]]⟩,
  ⟨[(4, 13), (7, 14)], 2, [11, 14], [[14, 15, 17], [11, 12, 15]]⟩,
  ⟨[(0, 11), (1, 4), (2, 7), (3, 11), (4, 13), (5, 14), (6, 14), (7, 8), (8, 10), (9, 14), (12, 14), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 148262963529, 33, 153700681, 4425, 1097, 19413944649, 287918409, 556353865, 280905, 8997193],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [13], [], [], [2], [], [2, 3], [], [], [], [9], [], [1], [], [0, 1], [], [], [4], [], [4, 5], [], [], [16], [], [], [], [], [16, 17], [], [33], [], [], [32, 33], [], [], [20], [], [8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [7, 8], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [12, 13], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 16, 17, 18, 21, 22, 23, 24, 25, 28, 29, 30], [19, 20], [19, 20, 26, 31, 32, 33, 34, 35], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 16, 17, 18, 21, 22, 23, 24, 25], [2, 3, 11], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 16, 17, 18, 21, 22, 23, 24, 25, 29, 30], [0, 1, 4, 5, 6, 16, 17, 18, 21, 22, 25], [0, 1, 4, 5, 6, 9, 10, 16, 17, 18, 21, 22, 23, 25], [30], [4, 5, 16, 17, 18, 21, 25], [16, 17, 25], [9, 10], [0, 1, 6], [31, 32, 33], [31, 32, 33, 34, 35], [35], [4, 5, 18]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1351


open D1351
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1351
noncomputable def D1349seed1_0 := weave 24 Bench.D1349.init Bench.D1351.init
theorem D1349v0 : Verified Wide16x1.dims Wide16x1.wires D1349seed1_0 0 D1349seed1_0 := start _ _ _
def D1349x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [2, 42], [[1, 2, 42]]⟩,
  ⟨[(0, 1)], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[], 1, [5, 61], [[4, 5, 61]]⟩,
  ⟨[(0, 2)], 2, [41, 49], [[48, 49, 61], [41, 42, 48]]⟩,
  ⟨[], 1, [47, 60], [[47, 49, 60]]⟩,
  ⟨[(0, 3)], 2, [3, 7], [[7, 8, 60], [3, 5, 8]]⟩,
  ⟨[(2, 4)], 1, [38, 39], [[38, 39, 41]]⟩,
  ⟨[], 1, [40, 46], [[39, 40, 46]]⟩,
  ⟨[(0, 5)], 2, [53, 55], [[45, 46, 53], [45, 47, 55]]⟩,
  ⟨[(5, 6)], 1, [54, 56], [[53, 54, 56]]⟩,
  ⟨[], 1, [50, 52], [[50, 52, 56]]⟩,
  ⟨[], 1, [51, 57], [[51, 52, 57]]⟩,
  ⟨[], 1, [58, 59], [[57, 58, 59]]⟩,
  ⟨[(6, 10)], 1, [43, 44], [[43, 44, 54]]⟩,
  ⟨[(6, 10)], 2, [18, 20], [[19, 20, 59], [18, 19, 44]]⟩,
  ⟨[(7, 11)], 1, [34, 35], [[34, 35, 50]]⟩,
  ⟨[(0, 11)], 2, [33, 36], [[33, 35, 37], [36, 37, 40]]⟩,
  ⟨[(6, 12)], 1, [12, 13], [[12, 13, 43]]⟩,
  ⟨[(10, 13)], 2, [11, 15], [[11, 12, 16], [15, 16, 18]]⟩,
  ⟨[(5, 12), (10, 13)], 2, [14], [[13, 14, 55]]⟩,
  ⟨[(2, 11)], 2, [6, 9], [[6, 7, 10], [9, 10, 14]]⟩,
  ⟨[(0, 12)], 1, [31, 32], [[31, 32, 34]]⟩,
  ⟨[(8, 12)], 2, [28, 30], [[28, 29, 32], [29, 30, 51]]⟩,
  ⟨[(9, 13)], 1, [24, 25], [[24, 25, 58]]⟩,
  ⟨[(9, 14)], 2, [23, 26], [[26, 27, 30], [23, 24, 27]]⟩,
  ⟨[(7, 13), (9, 14)], 2, [17, 21], [[17, 20, 22], [21, 22, 25]]⟩,
  ⟨[(0, 1), (1, 3), (2, 11), (4, 5), (5, 10), (6, 13), (7, 14), (8, 14), (10, 12), (11, 14), (12, 14)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [28, 29, 60], [[28, 29, 60]]⟩,
  ⟨[], 1, [58, 59], [[58, 59, 60]]⟩,
  ⟨[(0, 3)], 1, [26, 32], [[26, 28, 32]]⟩,
  ⟨[(2, 3)], 2, [31, 34], [[34, 35, 58], [31, 32, 35]]⟩,
  ⟨[(1, 4)], 1, [27, 53], [[27, 29, 53]]⟩,
  ⟨[], 1, [48, 50], [[48, 50, 53]]⟩,
  ⟨[], 1, [44, 45], [[44, 45, 50]]⟩,
  ⟨[(0, 6)], 2, [43, 46], [[46, 47, 59], [43, 45, 47]]⟩,
  ⟨[(4, 7)], 1, [30, 55], [[27, 30, 55]]⟩,
  ⟨[(5, 8)], 1, [49, 52], [[48, 49, 52]]⟩,
  ⟨[], 1, [51, 56], [[51, 52, 56]]⟩,
  ⟨[(5, 10)], 2, [57, 61], [[54, 55, 61], [51, 54, 57]]⟩,
  ⟨[(1, 9), (4, 10)], 2, [33, 37], [[37, 38, 46], [33, 34, 38]]⟩,
  ⟨[(4, 10)], 1, [22, 23], [[22, 23, 61]]⟩,
  ⟨[(7, 10)], 2, [21, 24], [[21, 23, 25], [24, 25, 30]]⟩,
  ⟨[(6, 11)], 1, [41, 42], [[41, 42, 43]]⟩,
  ⟨[(11, 12)], 1, [2], [[1, 2, 41]]⟩,
  ⟨[(0, 11)], 2, [0, 5], [[4, 5, 44], [0, 2, 4]]⟩,
  ⟨[(8, 12)], 1, [9, 10], [[9, 10, 49]]⟩,
  ⟨[(5, 12)], 2, [8, 12], [[8, 10, 13], [12, 13, 56]]⟩,
  ⟨[(0, 12), (4, 13)], 2, [36, 39], [[39, 40, 42], [36, 37, 40]]⟩,
  ⟨[(1, 13)], 1, [17, 18], [[17, 18, 57]]⟩,
  ⟨[(7, 13)], 2, [16, 19], [[16, 18, 20], [19, 20, 22]]⟩,
  ⟨[(5, 13), (8, 14)], 2, [3, 6], [[3, 5, 7], [6, 7, 9]]⟩,
  ⟨[(4, 13), (7, 14)], 2, [11, 14], [[14, 15, 17], [11, 12, 15]]⟩,
  ⟨[(0, 11), (1, 4), (2, 7), (3, 11), (4, 13), (5, 14), (6, 14), (7, 8), (8, 10), (9, 14), (12, 14), (13, 14)], 0, [], []⟩] cnv)))))))
theorem D1349ck3 : checkChunk Wide16x1.dims Wide16x1.wires D1349x3 3 D1349seed1_0 = true := by decide +kernel
theorem D1349v3 : Verified Wide16x1.dims Wide16x1.wires D1349seed1_0 3 D1349x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1349v0 D1349ck3
def D1349x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1349x3)))))
theorem D1349ck6 : checkChunk Wide16x1.dims Wide16x1.wires D1349x6 3 D1349x3 = true := by decide +kernel
theorem D1349v6 : Verified Wide16x1.dims Wide16x1.wires D1349seed1_0 6 D1349x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1349v3 D1349ck6
def D1349x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1349x6)))))
theorem D1349ck9 : checkChunk Wide16x1.dims Wide16x1.wires D1349x9 3 D1349x6 = true := by decide +kernel
theorem D1349v9 : Verified Wide16x1.dims Wide16x1.wires D1349seed1_0 9 D1349x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1349v6 D1349ck9
def D1349x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1349x9)))))
theorem D1349ck12 : checkChunk Wide16x1.dims Wide16x1.wires D1349x12 3 D1349x9 = true := by decide +kernel
theorem D1349v12 : Verified Wide16x1.dims Wide16x1.wires D1349seed1_0 12 D1349x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1349v9 D1349ck12
def D1349x15 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1349x12)))))
theorem D1349ck15 : checkChunk Wide16x1.dims Wide16x1.wires D1349x15 3 D1349x12 = true := by decide +kernel
theorem D1349v15 : Verified Wide16x1.dims Wide16x1.wires D1349seed1_0 15 D1349x15 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1349v12 D1349ck15
theorem D1349ck17 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 2 D1349x15 = true := by decide +kernel
theorem D1349v17 : Verified Wide16x1.dims Wide16x1.wires D1349seed1_0 17 (validMask Wide16x1.dims) := chunk_verified (n:=2) Wide16x1.good Wide16x1.perm D1349v15 D1349ck17
theorem D1349split1_0 : Full gs net Bench.D1349.init 17 ∧ Full gs net Bench.D1351.init 17 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D1349v17
theorem Bench.D1349.result : Certified Bench.D1349.D1349.patch 17 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1349.program_ok routing D1349split1_0.1
#print axioms Bench.D1349.result
theorem Bench.D1351.result : Certified Bench.D1351.D1351.patch 17 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1351.program_ok routing D1349split1_0.2
#print axioms Bench.D1351.result
