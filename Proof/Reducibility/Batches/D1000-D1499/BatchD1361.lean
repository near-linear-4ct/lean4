import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D1361
namespace D1361
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 26), (1, 2), (1, 24), (1, 26), (2, 3), (2, 24), (3, 4), (3, 24), (3, 25), (4, 5), (4, 25), (5, 6), (5, 21), (5, 25), (6, 7), (6, 20), (6, 21), (7, 8), (7, 20), (8, 9), (8, 16), (8, 18), (8, 20), (9, 10), (9, 18), (10, 11), (10, 17), (10, 18), (11, 12), (11, 17), (12, 13), (12, 17), (12, 19), (13, 14), (13, 19), (14, 15), (14, 19), (14, 22), (14, 23), (15, 22), (15, 26), (16, 17), (16, 18), (16, 19), (16, 20), (16, 21), (16, 23), (17, 18), (17, 19), (19, 23), (20, 21), (21, 22), (21, 23), (21, 25), (22, 23), (22, 24), (22, 25), (22, 26), (24, 25), (24, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [25, 26, 29], [[25, 26, 29]]⟩,
  ⟨[(1, 2)], 1, [21, 23], [[21, 23, 26]]⟩,
  ⟨[], 1, [22, 44], [[22, 23, 44]]⟩,
  ⟨[(1, 3)], 2, [28, 43], [[28, 29, 49], [43, 44, 49]]⟩,
  ⟨[], 1, [45, 50], [[43, 45, 50]]⟩,
  ⟨[(4, 5)], 1, [48, 51], [[45, 48, 51]]⟩,
  ⟨[(5, 6)], 1, [47, 54], [[47, 48, 54]]⟩,
  ⟨[(1, 7)], 2, [24, 52], [[22, 24, 46], [46, 47, 52]]⟩,
  ⟨[(1, 7)], 1, [53, 56], [[53, 54, 56]]⟩,
  ⟨[(7, 8)], 1, [55, 58], [[53, 55, 58]]⟩,
  ⟨[(8, 9)], 1, [14, 15], [[14, 15, 55]]⟩,
  ⟨[(1, 10)], 2, [13, 17], [[13, 14, 18], [17, 18, 52]]⟩,
  ⟨[(5, 9), (7, 10)], 2, [38, 39], [[39, 40, 56], [38, 40, 51]]⟩,
  ⟨[(4, 10)], 1, [33, 34], [[33, 34, 50]]⟩,
  ⟨[(9, 10)], 2, [32, 35], [[32, 34, 36], [35, 36, 38]]⟩,
  ⟨[(4, 11)], 1, [37, 41], [[37, 39, 41]]⟩,
  ⟨[], 1, [42, 59], [[41, 42, 59]]⟩,
  ⟨[(12, 13)], 1, [2], [[1, 2, 42]]⟩,
  ⟨[(12, 13)], 1, [57, 61], [[57, 59, 61]]⟩,
  ⟨[(12, 13)], 2, [0, 4], [[4, 5, 61], [0, 2, 5]]⟩,
  ⟨[(3, 13), (9, 14)], 2, [27, 30], [[27, 28, 31], [30, 31, 33]]⟩,
  ⟨[(6, 13), (7, 14)], 2, [16, 19], [[19, 20, 24], [16, 17, 20]]⟩,
  ⟨[(8, 13), (12, 14)], 2, [60], [[57, 58, 60]]⟩,
  ⟨[], 1, [9, 10], [[9, 10, 60]]⟩,
  ⟨[(1, 13)], 2, [8, 11], [[8, 10, 12], [11, 12, 15]]⟩,
  ⟨[(1, 13), (9, 14)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(0, 3), (1, 13), (2, 14), (3, 13), (4, 9), (6, 8), (7, 12), (8, 14), (9, 13), (10, 14), (11, 12), (12, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4794697, 304687433, 8989001, 18424080713, 141641, 18761, 589654731081, 1139410544969, 17, 1097, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [11], [], [1], [], [0, 1], [], [], [2], [], [], [2, 3], [], [], [21], [], [7], [], [], [], [6, 7], [], [34], [], [], [34, 35], [], [8], [], [8, 9], [], [], [16], [], [16, 17], [], [], [15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [31, 32, 33, 34, 35], [33], [8, 9, 18, 30, 31, 32, 33, 34, 35], [6, 7, 26], [6, 7, 21, 22, 26, 27], [8, 9, 16, 17, 18, 20, 29, 30, 31, 32, 33, 34, 35], [31, 34, 35], [8, 9, 18], [16, 17, 20], [21, 22], [6, 7, 8, 9, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [6, 7, 8, 9, 16, 17, 18, 20, 21, 22, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [2, 3, 23], [19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [2, 3, 6, 7, 8, 9, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [0, 1, 4], [10, 11]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1361


open D1361
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1361
namespace Bench.D1362
namespace D1362
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 26), (1, 2), (1, 17), (1, 26), (2, 3), (2, 17), (2, 19), (3, 4), (3, 19), (4, 5), (4, 19), (4, 20), (5, 6), (5, 16), (5, 20), (6, 7), (6, 16), (7, 8), (7, 16), (7, 25), (8, 9), (8, 25), (9, 10), (9, 22), (9, 25), (10, 11), (10, 22), (11, 12), (11, 21), (11, 22), (11, 23), (11, 24), (12, 13), (12, 24), (13, 14), (13, 18), (13, 24), (14, 15), (14, 18), (15, 18), (15, 26), (16, 20), (16, 25), (17, 19), (17, 21), (17, 26), (18, 21), (18, 24), (18, 26), (19, 20), (19, 21), (19, 23), (20, 22), (20, 23), (20, 25), (21, 23), (21, 24), (21, 26), (22, 23), (22, 25)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [41, 42, 50], [[41, 42, 50]]⟩,
  ⟨[(0, 2)], 1, [39, 40], [[39, 40, 41]]⟩,
  ⟨[], 1, [36, 37], [[36, 37, 40]]⟩,
  ⟨[], 1, [38, 49], [[37, 38, 49]]⟩,
  ⟨[(0, 4)], 2, [58, 59], [[48, 49, 58], [48, 50, 59]]⟩,
  ⟨[(4, 5)], 1, [30, 33], [[30, 33, 58]]⟩,
  ⟨[(5, 6)], 1, [32, 57], [[30, 32, 57]]⟩,
  ⟨[(4, 7)], 1, [46, 47], [[46, 47, 59]]⟩,
  ⟨[(4, 8)], 2, [45, 53], [[52, 53, 57], [45, 46, 52]]⟩,
  ⟨[], 1, [51, 55], [[51, 53, 55]]⟩,
  ⟨[(6, 8)], 2, [31, 54], [[54, 55, 60], [31, 32, 60]]⟩,
  ⟨[], 1, [56, 61], [[54, 56, 61]]⟩,
  ⟨[(6, 10)], 1, [12, 13], [[12, 13, 51]]⟩,
  ⟨[(9, 11)], 1, [43, 44], [[43, 44, 56]]⟩,
  ⟨[(9, 12)], 2, [11, 15], [[15, 16, 43], [11, 13, 16]]⟩,
  ⟨[(1, 12)], 1, [2], [[1, 2, 42]]⟩,
  ⟨[(4, 11)], 2, [0, 4], [[4, 5, 47], [0, 2, 5]]⟩,
  ⟨[(7, 11)], 2, [3, 8], [[3, 4, 7], [7, 8, 45]]⟩,
  ⟨[(0, 11), (5, 12)], 2, [29, 34], [[34, 35, 38], [29, 33, 35]]⟩,
  ⟨[(5, 11), (10, 12)], 2, [6, 9], [[9, 10, 12], [6, 8, 10]]⟩,
  ⟨[(6, 12)], 1, [25, 26], [[25, 26, 61]]⟩,
  ⟨[(8, 13)], 2, [24, 27], [[24, 25, 28], [27, 28, 31]]⟩,
  ⟨[(9, 13)], 1, [20, 21], [[20, 21, 44]]⟩,
  ⟨[(8, 13)], 2, [19, 22], [[19, 21, 23], [22, 23, 26]]⟩,
  ⟨[(1, 13), (8, 14)], 2, [14, 17], [[14, 15, 18], [17, 18, 20]]⟩,
  ⟨[(0, 7), (1, 7), (2, 11), (3, 6), (5, 13), (6, 14), (9, 12), (10, 12), (11, 13), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[35401, 17, 155311557193, 265, 8777, 1229605449, 38423113, 4450830921, 8745798217, 2247241, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [15], [], [12], [], [], [9], [], [8, 9], [], [], [], [18], [], [0], [], [0, 1], [], [], [2], [], [], [2, 3], [], [5], [], [], [5, 6], [], [], [], [11], [], [], [10, 11], [], [33], [33, 34], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [17, 18], [0, 1, 4], [12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28], [14, 15], [10, 11, 29, 30, 32], [10, 11, 32], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32], [8, 9, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 7, 17, 18, 19, 21], [0, 1, 2, 3, 4, 5, 6, 7, 17, 18, 19, 21, 22, 23], [0, 1, 4, 17, 18, 19], [28], [29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [5, 6, 23], [2, 3, 7]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1362


open D1362
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1362
noncomputable def D1361seed1_0 := weave 24 Bench.D1361.init Bench.D1362.init
theorem D1361v0 : Verified Wide16x1.dims Wide16x1.wires D1361seed1_0 0 D1361seed1_0 := start _ _ _
def D1361x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [25, 26, 29], [[25, 26, 29]]⟩,
  ⟨[(1, 2)], 1, [21, 23], [[21, 23, 26]]⟩,
  ⟨[], 1, [22, 44], [[22, 23, 44]]⟩,
  ⟨[(1, 3)], 2, [28, 43], [[28, 29, 49], [43, 44, 49]]⟩,
  ⟨[], 1, [45, 50], [[43, 45, 50]]⟩,
  ⟨[(4, 5)], 1, [48, 51], [[45, 48, 51]]⟩,
  ⟨[(5, 6)], 1, [47, 54], [[47, 48, 54]]⟩,
  ⟨[(1, 7)], 2, [24, 52], [[22, 24, 46], [46, 47, 52]]⟩,
  ⟨[(1, 7)], 1, [53, 56], [[53, 54, 56]]⟩,
  ⟨[(7, 8)], 1, [55, 58], [[53, 55, 58]]⟩,
  ⟨[(8, 9)], 1, [14, 15], [[14, 15, 55]]⟩,
  ⟨[(1, 10)], 2, [13, 17], [[13, 14, 18], [17, 18, 52]]⟩,
  ⟨[(5, 9), (7, 10)], 2, [38, 39], [[39, 40, 56], [38, 40, 51]]⟩,
  ⟨[(4, 10)], 1, [33, 34], [[33, 34, 50]]⟩,
  ⟨[(9, 10)], 2, [32, 35], [[32, 34, 36], [35, 36, 38]]⟩,
  ⟨[(4, 11)], 1, [37, 41], [[37, 39, 41]]⟩,
  ⟨[], 1, [42, 59], [[41, 42, 59]]⟩,
  ⟨[(12, 13)], 1, [2], [[1, 2, 42]]⟩,
  ⟨[(12, 13)], 1, [57, 61], [[57, 59, 61]]⟩,
  ⟨[(12, 13)], 2, [0, 4], [[4, 5, 61], [0, 2, 5]]⟩,
  ⟨[(3, 13), (9, 14)], 2, [27, 30], [[27, 28, 31], [30, 31, 33]]⟩,
  ⟨[(6, 13), (7, 14)], 2, [16, 19], [[19, 20, 24], [16, 17, 20]]⟩,
  ⟨[(8, 13), (12, 14)], 2, [60], [[57, 58, 60]]⟩,
  ⟨[], 1, [9, 10], [[9, 10, 60]]⟩,
  ⟨[(1, 13)], 2, [8, 11], [[8, 10, 12], [11, 12, 15]]⟩,
  ⟨[(1, 13), (9, 14)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(0, 3), (1, 13), (2, 14), (3, 13), (4, 9), (6, 8), (7, 12), (8, 14), (9, 13), (10, 14), (11, 12), (12, 14)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [41, 42, 50], [[41, 42, 50]]⟩,
  ⟨[(0, 2)], 1, [39, 40], [[39, 40, 41]]⟩,
  ⟨[], 1, [36, 37], [[36, 37, 40]]⟩,
  ⟨[], 1, [38, 49], [[37, 38, 49]]⟩,
  ⟨[(0, 4)], 2, [58, 59], [[48, 49, 58], [48, 50, 59]]⟩,
  ⟨[(4, 5)], 1, [30, 33], [[30, 33, 58]]⟩,
  ⟨[(5, 6)], 1, [32, 57], [[30, 32, 57]]⟩,
  ⟨[(4, 7)], 1, [46, 47], [[46, 47, 59]]⟩,
  ⟨[(4, 8)], 2, [45, 53], [[52, 53, 57], [45, 46, 52]]⟩,
  ⟨[], 1, [51, 55], [[51, 53, 55]]⟩,
  ⟨[(6, 8)], 2, [31, 54], [[54, 55, 60], [31, 32, 60]]⟩,
  ⟨[], 1, [56, 61], [[54, 56, 61]]⟩,
  ⟨[(6, 10)], 1, [12, 13], [[12, 13, 51]]⟩,
  ⟨[(9, 11)], 1, [43, 44], [[43, 44, 56]]⟩,
  ⟨[(9, 12)], 2, [11, 15], [[15, 16, 43], [11, 13, 16]]⟩,
  ⟨[(1, 12)], 1, [2], [[1, 2, 42]]⟩,
  ⟨[(4, 11)], 2, [0, 4], [[4, 5, 47], [0, 2, 5]]⟩,
  ⟨[(7, 11)], 2, [3, 8], [[3, 4, 7], [7, 8, 45]]⟩,
  ⟨[(0, 11), (5, 12)], 2, [29, 34], [[34, 35, 38], [29, 33, 35]]⟩,
  ⟨[(5, 11), (10, 12)], 2, [6, 9], [[9, 10, 12], [6, 8, 10]]⟩,
  ⟨[(6, 12)], 1, [25, 26], [[25, 26, 61]]⟩,
  ⟨[(8, 13)], 2, [24, 27], [[24, 25, 28], [27, 28, 31]]⟩,
  ⟨[(9, 13)], 1, [20, 21], [[20, 21, 44]]⟩,
  ⟨[(8, 13)], 2, [19, 22], [[19, 21, 23], [22, 23, 26]]⟩,
  ⟨[(1, 13), (8, 14)], 2, [14, 17], [[14, 15, 18], [17, 18, 20]]⟩,
  ⟨[(0, 7), (1, 7), (2, 11), (3, 6), (5, 13), (6, 14), (9, 12), (10, 12), (11, 13), (13, 14)], 0, [], []⟩] cnv)))))))
theorem D1361ck3 : checkChunk Wide16x1.dims Wide16x1.wires D1361x3 3 D1361seed1_0 = true := by decide +kernel
theorem D1361v3 : Verified Wide16x1.dims Wide16x1.wires D1361seed1_0 3 D1361x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1361v0 D1361ck3
def D1361x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1361x3)))))
theorem D1361ck6 : checkChunk Wide16x1.dims Wide16x1.wires D1361x6 3 D1361x3 = true := by decide +kernel
theorem D1361v6 : Verified Wide16x1.dims Wide16x1.wires D1361seed1_0 6 D1361x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1361v3 D1361ck6
def D1361x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1361x6)))))
theorem D1361ck9 : checkChunk Wide16x1.dims Wide16x1.wires D1361x9 3 D1361x6 = true := by decide +kernel
theorem D1361v9 : Verified Wide16x1.dims Wide16x1.wires D1361seed1_0 9 D1361x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1361v6 D1361ck9
def D1361x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1361x9)))))
theorem D1361ck12 : checkChunk Wide16x1.dims Wide16x1.wires D1361x12 3 D1361x9 = true := by decide +kernel
theorem D1361v12 : Verified Wide16x1.dims Wide16x1.wires D1361seed1_0 12 D1361x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1361v9 D1361ck12
def D1361x15 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1361x12)))))
theorem D1361ck15 : checkChunk Wide16x1.dims Wide16x1.wires D1361x15 3 D1361x12 = true := by decide +kernel
theorem D1361v15 : Verified Wide16x1.dims Wide16x1.wires D1361seed1_0 15 D1361x15 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1361v12 D1361ck15
theorem D1361ck16 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 1 D1361x15 = true := by decide +kernel
theorem D1361v16 : Verified Wide16x1.dims Wide16x1.wires D1361seed1_0 16 (validMask Wide16x1.dims) := chunk_verified (n:=1) Wide16x1.good Wide16x1.perm D1361v15 D1361ck16
theorem D1361split1_0 : Full gs net Bench.D1361.init 16 ∧ Full gs net Bench.D1362.init 16 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D1361v16
theorem Bench.D1361.result : Certified Bench.D1361.D1361.patch 16 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1361.program_ok routing D1361split1_0.1
#print axioms Bench.D1361.result
theorem Bench.D1362.result : Certified Bench.D1362.D1362.patch 16 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1362.program_ok routing D1361split1_0.2
#print axioms Bench.D1362.result
