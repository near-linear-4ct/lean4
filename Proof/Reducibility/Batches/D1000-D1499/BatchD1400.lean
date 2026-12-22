import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D1400
namespace D1400
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 26), (1, 2), (1, 21), (1, 26), (2, 3), (2, 21), (3, 4), (3, 19), (3, 21), (4, 5), (4, 19), (5, 6), (5, 18), (5, 19), (6, 7), (6, 18), (6, 22), (7, 8), (7, 22), (8, 9), (8, 22), (8, 23), (9, 10), (9, 23), (10, 11), (10, 20), (10, 23), (11, 12), (11, 20), (11, 25), (12, 13), (12, 24), (12, 25), (13, 14), (13, 24), (14, 15), (14, 16), (14, 24), (15, 16), (15, 26), (16, 17), (16, 24), (16, 25), (16, 26), (17, 18), (17, 20), (17, 21), (17, 22), (17, 25), (17, 26), (18, 19), (18, 21), (18, 22), (19, 21), (20, 22), (20, 23), (20, 25), (21, 26), (22, 23), (24, 25)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [47, 50, 58], [[47, 50, 58]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 58]]⟩,
  ⟨[], 1, [29, 34], [[29, 31, 34]]⟩,
  ⟨[(1, 4)], 1, [42, 44], [[42, 44, 50]]⟩,
  ⟨[(1, 4)], 2, [33, 43], [[43, 44, 61], [33, 34, 61]]⟩,
  ⟨[(1, 5)], 1, [45, 51], [[42, 45, 51]]⟩,
  ⟨[(5, 6)], 1, [40, 41], [[40, 41, 45]]⟩,
  ⟨[], 1, [2], [[1, 2, 41]]⟩,
  ⟨[], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(5, 7)], 2, [4, 48], [[4, 5, 59], [48, 51, 59]]⟩,
  ⟨[(1, 7), (6, 8)], 2, [37, 39], [[37, 38, 40], [38, 39, 43]]⟩,
  ⟨[(4, 7)], 2, [32, 35], [[32, 33, 36], [35, 36, 39]]⟩,
  ⟨[(0, 8)], 1, [49, 56], [[47, 49, 56]]⟩,
  ⟨[(6, 9)], 2, [53, 54], [[46, 48, 53], [46, 49, 54]]⟩,
  ⟨[(6, 9)], 1, [57, 60], [[56, 57, 60]]⟩,
  ⟨[(2, 10)], 2, [26, 28], [[27, 28, 57], [26, 27, 30]]⟩,
  ⟨[(6, 10)], 1, [17, 18], [[17, 18, 54]]⟩,
  ⟨[(10, 11)], 1, [13, 14], [[13, 14, 17]]⟩,
  ⟨[(8, 11)], 2, [15, 55], [[14, 15, 52], [52, 53, 55]]⟩,
  ⟨[(2, 12)], 1, [22, 23], [[22, 23, 60]]⟩,
  ⟨[(6, 12)], 2, [21, 24], [[21, 23, 25], [24, 25, 28]]⟩,
  ⟨[(6, 12), (10, 13)], 2, [16, 19], [[19, 20, 22], [16, 18, 20]]⟩,
  ⟨[(11, 13)], 1, [11, 12], [[11, 12, 15]]⟩,
  ⟨[(2, 13)], 2, [8, 10], [[8, 9, 12], [9, 10, 55]]⟩,
  ⟨[(1, 13)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(0, 5), (1, 13), (2, 14), (3, 13), (4, 14), (5, 8), (6, 12), (7, 11), (8, 12), (9, 10), (11, 13), (12, 13)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[314156067145, 4712202578249, 18761, 585, 153692489, 17, 272713, 8989001, 9213389129, 2234067273, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [26], [], [1], [], [], [0, 1], [], [2], [], [], [2, 4], [], [12], [], [], [6], [], [5, 6], [], [], [7], [], [], [7, 8], [], [15], [], [], [], [33], [], [20], [], [], [20, 21], [22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35], [], [20, 21, 23], [20, 21, 23, 30, 31, 33], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 29, 30, 31, 32, 33, 34, 35], [5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 30, 31, 32, 33, 34, 35], [15, 20, 21, 23, 30, 31, 32, 33, 34, 35], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 30, 31, 32, 33, 34, 35], [5, 6, 7, 8, 9, 14, 15, 16, 19, 20, 21, 23, 30, 31, 32, 33, 34, 35], [20, 21, 23, 30, 31, 32, 33], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 30, 31, 32, 33, 34, 35], [2, 4, 10], [0, 1, 2, 3, 4, 10, 11], [12, 13], [0, 1, 3], [5, 6, 7, 8, 9, 14, 16], [7, 8, 14], [15, 34], [24, 26], [5, 6, 9], [31, 33]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1400


open D1400
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1400
namespace Bench.D1401
namespace D1401
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 26), (1, 2), (1, 23), (1, 26), (2, 3), (2, 23), (3, 4), (3, 18), (3, 23), (4, 5), (4, 18), (5, 6), (5, 18), (5, 19), (6, 7), (6, 16), (6, 19), (7, 8), (7, 16), (8, 9), (8, 16), (8, 22), (9, 10), (9, 22), (9, 24), (10, 11), (10, 24), (11, 12), (11, 21), (11, 24), (11, 25), (12, 13), (12, 21), (13, 14), (13, 20), (13, 21), (14, 15), (14, 20), (15, 20), (15, 26), (16, 17), (16, 19), (16, 22), (17, 18), (17, 19), (17, 22), (17, 23), (17, 24), (17, 25), (18, 19), (18, 23), (20, 21), (20, 25), (20, 26), (21, 25), (22, 24), (23, 25), (23, 26), (24, 25), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [21, 23, 25], [[21, 23, 25]]⟩,
  ⟨[(1, 2)], 1, [22, 44], [[22, 23, 44]]⟩,
  ⟨[(1, 3)], 1, [26, 57], [[25, 26, 57]]⟩,
  ⟨[(1, 3)], 2, [42, 49], [[47, 49, 57], [42, 44, 47]]⟩,
  ⟨[(2, 4)], 1, [19, 20], [[19, 20, 22]]⟩,
  ⟨[], 1, [16, 17], [[16, 17, 20]]⟩,
  ⟨[(3, 5)], 2, [18, 46], [[17, 18, 43], [42, 43, 46]]⟩,
  ⟨[], 1, [45, 51], [[45, 46, 51]]⟩,
  ⟨[(5, 6)], 2, [13, 14], [[14, 15, 51], [13, 15, 18]]⟩,
  ⟨[(5, 7)], 1, [48, 52], [[45, 48, 52]]⟩,
  ⟨[(2, 8)], 2, [58, 60], [[48, 50, 58], [49, 50, 60]]⟩,
  ⟨[(7, 8)], 1, [59, 61], [[58, 59, 61]]⟩,
  ⟨[(8, 9)], 1, [4, 5], [[4, 5, 59]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [41], [[1, 2, 41]]⟩,
  ⟨[(8, 10)], 2, [40, 54], [[54, 55, 61], [40, 41, 55]]⟩,
  ⟨[(1, 11)], 1, [24, 28], [[24, 26, 28]]⟩,
  ⟨[(7, 11)], 2, [27, 32], [[31, 32, 60], [27, 28, 31]]⟩,
  ⟨[(1, 11)], 2, [30, 53], [[53, 54, 56], [30, 32, 56]]⟩,
  ⟨[(2, 12)], 1, [9, 10], [[9, 10, 52]]⟩,
  ⟨[(9, 12)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(5, 12), (9, 13)], 2, [8, 11], [[11, 12, 14], [8, 9, 12]]⟩,
  ⟨[(2, 13)], 1, [36, 37], [[36, 37, 53]]⟩,
  ⟨[(11, 13)], 2, [29, 33], [[33, 34, 37], [29, 30, 34]]⟩,
  ⟨[(10, 13), (11, 14)], 2, [35, 38], [[38, 39, 40], [35, 36, 39]]⟩,
  ⟨[(0, 8), (1, 5), (2, 9), (3, 12), (4, 9), (5, 6), (6, 12), (7, 9), (10, 12), (11, 12)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[141641, 4398046652745, 585, 35145, 77999974729, 1227434313, 8989001, 17, 69806409, 4448659785, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [18], [], [8], [], [], [7, 8], [], [6], [], [5, 6], [], [], [], [25], [], [29], [], [29, 30], [], [], [35], [], [], [14], [], [], [13, 14], [], [], [3], [], [], [2, 3], [], [1], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [25, 27], [29, 30, 34], [5, 6, 24, 25, 26, 27, 28], [25, 27, 28], [29, 30, 32, 34], [5, 6, 7, 8, 9, 23, 24, 25, 26, 27, 28], [29, 30, 31, 32, 33, 34, 35], [12, 13, 14, 22, 29, 30, 31, 32, 33, 34, 35], [5, 6, 24], [7, 8, 9], [2, 3, 4], [2, 3, 4, 10, 11], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [11], [33, 35], [5, 6, 7, 8, 9, 12, 13, 14, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [18, 19], [12, 13, 14], [5, 6, 7, 8, 9, 12, 13, 14, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1401


open D1401
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1401
noncomputable def D1400seed1_0 := weave 24 Bench.D1400.init Bench.D1401.init
theorem D1400v0 : Verified Wide16x1.dims Wide16x1.wires D1400seed1_0 0 D1400seed1_0 := start _ _ _
def D1400x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [47, 50, 58], [[47, 50, 58]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 58]]⟩,
  ⟨[], 1, [29, 34], [[29, 31, 34]]⟩,
  ⟨[(1, 4)], 1, [42, 44], [[42, 44, 50]]⟩,
  ⟨[(1, 4)], 2, [33, 43], [[43, 44, 61], [33, 34, 61]]⟩,
  ⟨[(1, 5)], 1, [45, 51], [[42, 45, 51]]⟩,
  ⟨[(5, 6)], 1, [40, 41], [[40, 41, 45]]⟩,
  ⟨[], 1, [2], [[1, 2, 41]]⟩,
  ⟨[], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(5, 7)], 2, [4, 48], [[4, 5, 59], [48, 51, 59]]⟩,
  ⟨[(1, 7), (6, 8)], 2, [37, 39], [[37, 38, 40], [38, 39, 43]]⟩,
  ⟨[(4, 7)], 2, [32, 35], [[32, 33, 36], [35, 36, 39]]⟩,
  ⟨[(0, 8)], 1, [49, 56], [[47, 49, 56]]⟩,
  ⟨[(6, 9)], 2, [53, 54], [[46, 48, 53], [46, 49, 54]]⟩,
  ⟨[(6, 9)], 1, [57, 60], [[56, 57, 60]]⟩,
  ⟨[(2, 10)], 2, [26, 28], [[27, 28, 57], [26, 27, 30]]⟩,
  ⟨[(6, 10)], 1, [17, 18], [[17, 18, 54]]⟩,
  ⟨[(10, 11)], 1, [13, 14], [[13, 14, 17]]⟩,
  ⟨[(8, 11)], 2, [15, 55], [[14, 15, 52], [52, 53, 55]]⟩,
  ⟨[(2, 12)], 1, [22, 23], [[22, 23, 60]]⟩,
  ⟨[(6, 12)], 2, [21, 24], [[21, 23, 25], [24, 25, 28]]⟩,
  ⟨[(6, 12), (10, 13)], 2, [16, 19], [[19, 20, 22], [16, 18, 20]]⟩,
  ⟨[(11, 13)], 1, [11, 12], [[11, 12, 15]]⟩,
  ⟨[(2, 13)], 2, [8, 10], [[8, 9, 12], [9, 10, 55]]⟩,
  ⟨[(1, 13)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(0, 5), (1, 13), (2, 14), (3, 13), (4, 14), (5, 8), (6, 12), (7, 11), (8, 12), (9, 10), (11, 13), (12, 13)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [21, 23, 25], [[21, 23, 25]]⟩,
  ⟨[(1, 2)], 1, [22, 44], [[22, 23, 44]]⟩,
  ⟨[(1, 3)], 1, [26, 57], [[25, 26, 57]]⟩,
  ⟨[(1, 3)], 2, [42, 49], [[47, 49, 57], [42, 44, 47]]⟩,
  ⟨[(2, 4)], 1, [19, 20], [[19, 20, 22]]⟩,
  ⟨[], 1, [16, 17], [[16, 17, 20]]⟩,
  ⟨[(3, 5)], 2, [18, 46], [[17, 18, 43], [42, 43, 46]]⟩,
  ⟨[], 1, [45, 51], [[45, 46, 51]]⟩,
  ⟨[(5, 6)], 2, [13, 14], [[14, 15, 51], [13, 15, 18]]⟩,
  ⟨[(5, 7)], 1, [48, 52], [[45, 48, 52]]⟩,
  ⟨[(2, 8)], 2, [58, 60], [[48, 50, 58], [49, 50, 60]]⟩,
  ⟨[(7, 8)], 1, [59, 61], [[58, 59, 61]]⟩,
  ⟨[(8, 9)], 1, [4, 5], [[4, 5, 59]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [41], [[1, 2, 41]]⟩,
  ⟨[(8, 10)], 2, [40, 54], [[54, 55, 61], [40, 41, 55]]⟩,
  ⟨[(1, 11)], 1, [24, 28], [[24, 26, 28]]⟩,
  ⟨[(7, 11)], 2, [27, 32], [[31, 32, 60], [27, 28, 31]]⟩,
  ⟨[(1, 11)], 2, [30, 53], [[53, 54, 56], [30, 32, 56]]⟩,
  ⟨[(2, 12)], 1, [9, 10], [[9, 10, 52]]⟩,
  ⟨[(9, 12)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(5, 12), (9, 13)], 2, [8, 11], [[11, 12, 14], [8, 9, 12]]⟩,
  ⟨[(2, 13)], 1, [36, 37], [[36, 37, 53]]⟩,
  ⟨[(11, 13)], 2, [29, 33], [[33, 34, 37], [29, 30, 34]]⟩,
  ⟨[(10, 13), (11, 14)], 2, [35, 38], [[38, 39, 40], [35, 36, 39]]⟩,
  ⟨[(0, 8), (1, 5), (2, 9), (3, 12), (4, 9), (5, 6), (6, 12), (7, 9), (10, 12), (11, 12)], 0, [], []⟩] cnv)))))))
theorem D1400ck3 : checkChunk Wide16x1.dims Wide16x1.wires D1400x3 3 D1400seed1_0 = true := by decide +kernel
theorem D1400v3 : Verified Wide16x1.dims Wide16x1.wires D1400seed1_0 3 D1400x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1400v0 D1400ck3
def D1400x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1400x3)))))
theorem D1400ck6 : checkChunk Wide16x1.dims Wide16x1.wires D1400x6 3 D1400x3 = true := by decide +kernel
theorem D1400v6 : Verified Wide16x1.dims Wide16x1.wires D1400seed1_0 6 D1400x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1400v3 D1400ck6
def D1400x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1400x6)))))
theorem D1400ck9 : checkChunk Wide16x1.dims Wide16x1.wires D1400x9 3 D1400x6 = true := by decide +kernel
theorem D1400v9 : Verified Wide16x1.dims Wide16x1.wires D1400seed1_0 9 D1400x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1400v6 D1400ck9
def D1400x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1400x9)))))
theorem D1400ck12 : checkChunk Wide16x1.dims Wide16x1.wires D1400x12 3 D1400x9 = true := by decide +kernel
theorem D1400v12 : Verified Wide16x1.dims Wide16x1.wires D1400seed1_0 12 D1400x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1400v9 D1400ck12
theorem D1400ck15 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 3 D1400x12 = true := by decide +kernel
theorem D1400v15 : Verified Wide16x1.dims Wide16x1.wires D1400seed1_0 15 (validMask Wide16x1.dims) := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1400v12 D1400ck15
theorem D1400split1_0 : Full gs net Bench.D1400.init 15 ∧ Full gs net Bench.D1401.init 15 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D1400v15
theorem Bench.D1400.result : Certified Bench.D1400.D1400.patch 15 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1400.program_ok routing D1400split1_0.1
#print axioms Bench.D1400.result
theorem Bench.D1401.result : Certified Bench.D1401.D1401.patch 15 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1401.program_ok routing D1400split1_0.2
#print axioms Bench.D1401.result
