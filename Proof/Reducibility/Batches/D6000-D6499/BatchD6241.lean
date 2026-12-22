import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D6241
namespace D6241
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 16), (0, 17), (1, 2), (1, 17), (2, 3), (2, 17), (2, 26), (3, 4), (3, 26), (4, 5), (4, 18), (4, 26), (5, 6), (5, 18), (5, 25), (6, 7), (6, 25), (7, 8), (7, 19), (7, 25), (8, 9), (8, 19), (8, 20), (9, 10), (9, 20), (9, 24), (10, 11), (10, 24), (11, 12), (11, 21), (11, 23), (11, 24), (12, 13), (12, 23), (13, 14), (13, 22), (13, 23), (14, 15), (14, 22), (15, 16), (15, 22), (16, 17), (16, 18), (16, 19), (16, 20), (16, 21), (16, 22), (17, 18), (17, 26), (18, 19), (18, 25), (18, 26), (19, 20), (19, 25), (20, 21), (20, 24), (21, 22), (21, 23), (21, 24), (22, 23)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [23, 24, 54], [[23, 24, 54]]⟩,
  ⟨[], 1, [45, 46], [[45, 46, 54]]⟩,
  ⟨[], 1, [47, 56], [[46, 47, 56]]⟩,
  ⟨[], 1, [57, 60], [[56, 57, 60]]⟩,
  ⟨[(1, 5)], 2, [22, 27], [[22, 24, 26], [26, 27, 57]]⟩,
  ⟨[(2, 5)], 1, [44, 51], [[44, 45, 51]]⟩,
  ⟨[], 1, [52, 55], [[51, 52, 55]]⟩,
  ⟨[(0, 6)], 2, [19, 21], [[20, 21, 55], [19, 20, 23]]⟩,
  ⟨[(1, 7)], 1, [31, 33], [[31, 33, 60]]⟩,
  ⟨[(2, 7)], 2, [25, 28], [[25, 27, 29], [28, 29, 33]]⟩,
  ⟨[(3, 8)], 1, [48, 58], [[47, 48, 58]]⟩,
  ⟨[(8, 9)], 1, [41, 42], [[41, 42, 48]]⟩,
  ⟨[(9, 10)], 1, [2], [[1, 2, 41]]⟩,
  ⟨[(5, 9)], 2, [3, 49], [[2, 3, 43], [43, 44, 49]]⟩,
  ⟨[(2, 9), (8, 10)], 2, [32, 61], [[31, 32, 59], [58, 59, 61]]⟩,
  ⟨[(0, 10)], 1, [15, 16], [[15, 16, 52]]⟩,
  ⟨[(1, 10)], 2, [14, 17], [[17, 18, 21], [14, 16, 18]]⟩,
  ⟨[(8, 11)], 1, [50, 53], [[49, 50, 53]]⟩,
  ⟨[(1, 11)], 2, [11, 13], [[12, 13, 53], [11, 12, 15]]⟩,
  ⟨[(2, 12)], 1, [0, 5], [[0, 3, 5]]⟩,
  ⟨[(1, 12)], 2, [4, 8], [[7, 8, 50], [4, 5, 7]]⟩,
  ⟨[(2, 12)], 2, [6, 9], [[9, 10, 13], [6, 8, 10]]⟩,
  ⟨[(9, 13)], 1, [30, 35], [[30, 32, 35]]⟩,
  ⟨[(0, 13)], 2, [34, 37], [[34, 35, 38], [37, 38, 61]]⟩,
  ⟨[(5, 13)], 2, [36, 39], [[39, 40, 42], [36, 37, 40]]⟩,
  ⟨[(0, 1), (1, 2), (2, 12), (3, 9), (4, 11), (5, 10), (6, 8), (7, 8), (8, 11), (9, 11), (10, 11), (11, 12)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 8, 4689, 1198673, 17451601, 2454342225, 155999423057, 4601825873, 139086417, 68177, 273],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [9], [], [8, 9], [], [], [6], [], [], [5, 6], [], [11], [], [], [14], [], [], [13, 14], [], [27], [], [], [30], [], [], [23], [], [], [], [23, 24], [], [4], [], [], [2, 4], [], [1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [0, 1], [18], [5, 6, 7, 8, 9, 10, 12, 18, 19], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 26, 28, 29], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 26, 27, 28, 29, 34, 35], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [5, 6, 7, 8, 9, 10, 12], [7, 8, 9], [11, 13, 14, 15, 26, 28], [11, 15], [5, 6, 10], [27, 35], [13, 14, 26], [23, 24, 25, 30, 31, 32], [30, 31], [2, 3, 4, 16, 17], [16], [23, 24, 25], [2, 3, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D6241


open D6241
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D6241
namespace Bench.D6959
namespace D6959
noncomputable def patch : Patch := ⟨16, 12, [(0, 1), (0, 15), (0, 25), (1, 2), (1, 20), (1, 25), (2, 3), (2, 20), (3, 4), (3, 20), (3, 21), (4, 5), (4, 21), (4, 22), (5, 6), (5, 22), (6, 7), (6, 22), (6, 26), (7, 8), (7, 26), (8, 9), (8, 23), (8, 26), (9, 10), (9, 16), (9, 17), (9, 23), (10, 11), (10, 17), (10, 24), (11, 12), (11, 24), (12, 13), (12, 18), (12, 19), (12, 24), (13, 14), (13, 19), (13, 27), (14, 15), (14, 27), (15, 25), (15, 27), (16, 17), (16, 18), (16, 19), (16, 20), (16, 21), (16, 22), (16, 23), (17, 18), (17, 24), (18, 19), (18, 24), (19, 20), (19, 25), (19, 27), (20, 21), (20, 25), (21, 22), (22, 23), (22, 26), (23, 26), (25, 27)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [56, 57, 64], [[56, 57, 64]]⟩,
  ⟨[(0, 2)], 1, [55, 59], [[55, 56, 59]]⟩,
  ⟨[(2, 3)], 1, [46, 47], [[46, 47, 55]]⟩,
  ⟨[(3, 4)], 1, [45, 53], [[45, 46, 53]]⟩,
  ⟨[], 1, [34, 35], [[34, 35, 53]]⟩,
  ⟨[(1, 5)], 2, [33, 39], [[38, 39, 57], [33, 35, 38]]⟩,
  ⟨[(3, 6)], 1, [48, 58], [[47, 48, 58]]⟩,
  ⟨[(6, 7)], 1, [49, 60], [[48, 49, 60]]⟩,
  ⟨[(4, 8)], 1, [44, 51], [[44, 45, 51]]⟩,
  ⟨[(7, 9)], 1, [50, 61], [[49, 50, 61]]⟩,
  ⟨[(8, 10)], 2, [26, 27], [[25, 27, 50], [25, 26, 44]]⟩,
  ⟨[(1, 9), (7, 10)], 2, [36, 52], [[51, 52, 54], [34, 36, 54]]⟩,
  ⟨[(0, 10)], 1, [42, 43], [[42, 43, 64]]⟩,
  ⟨[(3, 10)], 2, [37, 40], [[40, 41, 43], [37, 39, 41]]⟩,
  ⟨[(0, 10), (1, 11)], 2, [24, 30], [[24, 26, 29], [29, 30, 52]]⟩,
  ⟨[(7, 11)], 1, [21, 22], [[21, 22, 27]]⟩,
  ⟨[(8, 11)], 2, [23, 62], [[22, 23, 63], [61, 62, 63]]⟩,
  ⟨[(3, 12)], 1, [2], [[1, 2, 42]]⟩,
  ⟨[(2, 11)], 2, [0, 4], [[0, 2, 5], [4, 5, 59]]⟩,
  ⟨[(7, 11), (9, 12)], 2, [28, 31], [[31, 32, 36], [28, 30, 32]]⟩,
  ⟨[(6, 12)], 1, [9, 10], [[9, 10, 58]]⟩,
  ⟨[(4, 12)], 2, [8, 13], [[8, 10, 12], [12, 13, 60]]⟩,
  ⟨[(4, 12), (9, 13)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(2, 13)], 1, [19, 20], [[19, 20, 23]]⟩,
  ⟨[(3, 13)], 2, [16, 17], [[16, 18, 20], [17, 18, 62]]⟩,
  ⟨[(9, 13)], 2, [11, 14], [[11, 13, 15], [14, 15, 17]]⟩,
  ⟨[(0, 7), (1, 12), (3, 4), (4, 13), (5, 14), (6, 9), (7, 13), (9, 10), (10, 11), (12, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[36260169, 69814601, 19615271241, 36795140425, 17, 1097, 8521, 4802889, 1093224777, 4, 280905, 560781150537],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37], [], [], [], [12], [], [6], [], [5, 6], [], [], [7], [], [], [0], [], [0, 1], [], [], [2], [], [], [2, 4], [], [], [], [17], [], [18], [], [], [11], [], [], [], [10, 11], [], [32], [], [], [21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37], [20, 21], [26], [10, 11, 18, 19, 23, 24, 26, 28], [10, 11, 18, 19, 23, 24, 26, 28, 33, 34], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 25, 27, 29, 30], [0, 1, 2, 3, 4, 7, 8, 15, 16, 17, 25, 27, 29], [0, 1, 2, 3, 4, 15, 16, 17, 25, 27], [17, 25], [10, 11, 18, 19, 23, 24], [18, 19], [33], [10, 11, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 18, 19, 23, 24, 25, 26, 27, 28, 29, 30, 33, 34, 35], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 23, 24, 25, 26, 27, 28, 29, 30, 33, 34, 35, 36], [31, 32], [5, 6, 9], [12, 13], [7, 8], [0, 1, 2, 3, 4, 15, 16], [0, 1, 3], [2, 4, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D6959


open D6959
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D6959
noncomputable def D6241seed1_0 := weave 24 Bench.D6241.init Bench.D6959.init
theorem D6241v0 : Verified Wide16x1.dims Wide16x1.wires D6241seed1_0 0 D6241seed1_0 := start _ _ _
def D6241x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [23, 24, 54], [[23, 24, 54]]⟩,
  ⟨[], 1, [45, 46], [[45, 46, 54]]⟩,
  ⟨[], 1, [47, 56], [[46, 47, 56]]⟩,
  ⟨[], 1, [57, 60], [[56, 57, 60]]⟩,
  ⟨[(1, 5)], 2, [22, 27], [[22, 24, 26], [26, 27, 57]]⟩,
  ⟨[(2, 5)], 1, [44, 51], [[44, 45, 51]]⟩,
  ⟨[], 1, [52, 55], [[51, 52, 55]]⟩,
  ⟨[(0, 6)], 2, [19, 21], [[20, 21, 55], [19, 20, 23]]⟩,
  ⟨[(1, 7)], 1, [31, 33], [[31, 33, 60]]⟩,
  ⟨[(2, 7)], 2, [25, 28], [[25, 27, 29], [28, 29, 33]]⟩,
  ⟨[(3, 8)], 1, [48, 58], [[47, 48, 58]]⟩,
  ⟨[(8, 9)], 1, [41, 42], [[41, 42, 48]]⟩,
  ⟨[(9, 10)], 1, [2], [[1, 2, 41]]⟩,
  ⟨[(5, 9)], 2, [3, 49], [[2, 3, 43], [43, 44, 49]]⟩,
  ⟨[(2, 9), (8, 10)], 2, [32, 61], [[31, 32, 59], [58, 59, 61]]⟩,
  ⟨[(0, 10)], 1, [15, 16], [[15, 16, 52]]⟩,
  ⟨[(1, 10)], 2, [14, 17], [[17, 18, 21], [14, 16, 18]]⟩,
  ⟨[(8, 11)], 1, [50, 53], [[49, 50, 53]]⟩,
  ⟨[(1, 11)], 2, [11, 13], [[12, 13, 53], [11, 12, 15]]⟩,
  ⟨[(2, 12)], 1, [0, 5], [[0, 3, 5]]⟩,
  ⟨[(1, 12)], 2, [4, 8], [[7, 8, 50], [4, 5, 7]]⟩,
  ⟨[(2, 12)], 2, [6, 9], [[9, 10, 13], [6, 8, 10]]⟩,
  ⟨[(9, 13)], 1, [30, 35], [[30, 32, 35]]⟩,
  ⟨[(0, 13)], 2, [34, 37], [[34, 35, 38], [37, 38, 61]]⟩,
  ⟨[(5, 13)], 2, [36, 39], [[39, 40, 42], [36, 37, 40]]⟩,
  ⟨[(0, 1), (1, 2), (2, 12), (3, 9), (4, 11), (5, 10), (6, 8), (7, 8), (8, 11), (9, 11), (10, 11), (11, 12)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [56, 57, 64], [[56, 57, 64]]⟩,
  ⟨[(0, 2)], 1, [55, 59], [[55, 56, 59]]⟩,
  ⟨[(2, 3)], 1, [46, 47], [[46, 47, 55]]⟩,
  ⟨[(3, 4)], 1, [45, 53], [[45, 46, 53]]⟩,
  ⟨[], 1, [34, 35], [[34, 35, 53]]⟩,
  ⟨[(1, 5)], 2, [33, 39], [[38, 39, 57], [33, 35, 38]]⟩,
  ⟨[(3, 6)], 1, [48, 58], [[47, 48, 58]]⟩,
  ⟨[(6, 7)], 1, [49, 60], [[48, 49, 60]]⟩,
  ⟨[(4, 8)], 1, [44, 51], [[44, 45, 51]]⟩,
  ⟨[(7, 9)], 1, [50, 61], [[49, 50, 61]]⟩,
  ⟨[(8, 10)], 2, [26, 27], [[25, 27, 50], [25, 26, 44]]⟩,
  ⟨[(1, 9), (7, 10)], 2, [36, 52], [[51, 52, 54], [34, 36, 54]]⟩,
  ⟨[(0, 10)], 1, [42, 43], [[42, 43, 64]]⟩,
  ⟨[(3, 10)], 2, [37, 40], [[40, 41, 43], [37, 39, 41]]⟩,
  ⟨[(0, 10), (1, 11)], 2, [24, 30], [[24, 26, 29], [29, 30, 52]]⟩,
  ⟨[(7, 11)], 1, [21, 22], [[21, 22, 27]]⟩,
  ⟨[(8, 11)], 2, [23, 62], [[22, 23, 63], [61, 62, 63]]⟩,
  ⟨[(3, 12)], 1, [2], [[1, 2, 42]]⟩,
  ⟨[(2, 11)], 2, [0, 4], [[0, 2, 5], [4, 5, 59]]⟩,
  ⟨[(7, 11), (9, 12)], 2, [28, 31], [[31, 32, 36], [28, 30, 32]]⟩,
  ⟨[(6, 12)], 1, [9, 10], [[9, 10, 58]]⟩,
  ⟨[(4, 12)], 2, [8, 13], [[8, 10, 12], [12, 13, 60]]⟩,
  ⟨[(4, 12), (9, 13)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(2, 13)], 1, [19, 20], [[19, 20, 23]]⟩,
  ⟨[(3, 13)], 2, [16, 17], [[16, 18, 20], [17, 18, 62]]⟩,
  ⟨[(9, 13)], 2, [11, 14], [[11, 13, 15], [14, 15, 17]]⟩,
  ⟨[(0, 7), (1, 12), (3, 4), (4, 13), (5, 14), (6, 9), (7, 13), (9, 10), (10, 11), (12, 14)], 0, [], []⟩] cnv)))))))
theorem D6241ck3 : checkChunk Wide16x1.dims Wide16x1.wires D6241x3 3 D6241seed1_0 = true := by decide +kernel
theorem D6241v3 : Verified Wide16x1.dims Wide16x1.wires D6241seed1_0 3 D6241x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D6241v0 D6241ck3
def D6241x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D6241x3)))))
theorem D6241ck6 : checkChunk Wide16x1.dims Wide16x1.wires D6241x6 3 D6241x3 = true := by decide +kernel
theorem D6241v6 : Verified Wide16x1.dims Wide16x1.wires D6241seed1_0 6 D6241x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D6241v3 D6241ck6
def D6241x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D6241x6)))))
theorem D6241ck9 : checkChunk Wide16x1.dims Wide16x1.wires D6241x9 3 D6241x6 = true := by decide +kernel
theorem D6241v9 : Verified Wide16x1.dims Wide16x1.wires D6241seed1_0 9 D6241x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D6241v6 D6241ck9
def D6241x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D6241x9)))))
theorem D6241ck12 : checkChunk Wide16x1.dims Wide16x1.wires D6241x12 3 D6241x9 = true := by decide +kernel
theorem D6241v12 : Verified Wide16x1.dims Wide16x1.wires D6241seed1_0 12 D6241x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D6241v9 D6241ck12
def D6241x15 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D6241x12)))))
theorem D6241ck15 : checkChunk Wide16x1.dims Wide16x1.wires D6241x15 3 D6241x12 = true := by decide +kernel
theorem D6241v15 : Verified Wide16x1.dims Wide16x1.wires D6241seed1_0 15 D6241x15 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D6241v12 D6241ck15
theorem D6241ck18 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 3 D6241x15 = true := by decide +kernel
theorem D6241v18 : Verified Wide16x1.dims Wide16x1.wires D6241seed1_0 18 (validMask Wide16x1.dims) := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D6241v15 D6241ck18
theorem D6241split1_0 : Full gs net Bench.D6241.init 18 ∧ Full gs net Bench.D6959.init 18 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D6241v18
theorem Bench.D6241.result : Certified Bench.D6241.D6241.patch 18 :=
  DFlat.Cache.certify LocalDB.valid Bench.D6241.program_ok routing D6241split1_0.1
#print axioms Bench.D6241.result
theorem Bench.D6959.result : Certified Bench.D6959.D6959.patch 18 :=
  DFlat.Cache.certify LocalDB.valid Bench.D6959.program_ok routing D6241split1_0.2
#print axioms Bench.D6959.result
