import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D1291
namespace D1291
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 26), (1, 2), (1, 23), (1, 26), (2, 3), (2, 21), (2, 23), (3, 4), (3, 21), (4, 5), (4, 21), (4, 25), (5, 6), (5, 17), (5, 24), (5, 25), (6, 7), (6, 17), (6, 20), (7, 8), (7, 20), (8, 9), (8, 18), (8, 20), (9, 10), (9, 18), (10, 11), (10, 16), (10, 18), (11, 12), (11, 16), (12, 13), (12, 16), (12, 19), (13, 14), (13, 19), (13, 22), (13, 24), (14, 15), (14, 22), (15, 22), (15, 26), (16, 18), (16, 19), (17, 19), (17, 20), (17, 24), (18, 19), (18, 20), (19, 20), (19, 24), (21, 23), (21, 25), (22, 23), (22, 24), (22, 26), (23, 24), (23, 25), (23, 26), (24, 25)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 43], [[1, 2, 43]]⟩,
  ⟨[], 1, [42, 57], [[42, 43, 57]]⟩,
  ⟨[], 1, [55, 60], [[55, 57, 60]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[4, 5, 60], [0, 2, 5]]⟩,
  ⟨[(0, 3)], 1, [56, 58], [[55, 56, 58]]⟩,
  ⟨[], 1, [59, 61], [[58, 59, 61]]⟩,
  ⟨[], 1, [16, 17], [[16, 17, 61]]⟩,
  ⟨[], 1, [11, 13], [[11, 13, 17]]⟩,
  ⟨[(4, 6)], 2, [12, 53], [[12, 13, 54], [53, 54, 59]]⟩,
  ⟨[(3, 7)], 1, [38, 39], [[38, 39, 56]]⟩,
  ⟨[(1, 8)], 2, [36, 40], [[36, 38, 41], [40, 41, 42]]⟩,
  ⟨[(5, 8)], 1, [15, 48], [[15, 16, 48]]⟩,
  ⟨[], 1, [46, 52], [[46, 48, 52]]⟩,
  ⟨[(9, 10)], 1, [47, 51], [[46, 47, 51]]⟩,
  ⟨[(8, 11)], 2, [14, 20], [[19, 20, 47], [14, 15, 19]]⟩,
  ⟨[(0, 10), (3, 11)], 2, [3, 7], [[7, 8, 53], [3, 4, 8]]⟩,
  ⟨[(6, 10)], 2, [6, 9], [[9, 10, 12], [6, 7, 10]]⟩,
  ⟨[(1, 10), (9, 11)], 2, [37], [[37, 39, 52]]⟩,
  ⟨[(8, 10)], 1, [49, 50], [[49, 50, 51]]⟩,
  ⟨[(8, 11)], 1, [33, 35], [[33, 35, 37]]⟩,
  ⟨[(10, 11)], 2, [34, 44], [[44, 45, 49], [34, 35, 45]]⟩,
  ⟨[(8, 12)], 1, [24, 25], [[24, 25, 50]]⟩,
  ⟨[(12, 13)], 1, [23, 27], [[23, 24, 27]]⟩,
  ⟨[(8, 13)], 2, [26, 29], [[29, 30, 44], [26, 27, 30]]⟩,
  ⟨[(3, 13), (12, 14)], 2, [18, 21], [[21, 22, 25], [18, 20, 22]]⟩,
  ⟨[(11, 13), (12, 14)], 2, [28, 31], [[31, 32, 34], [28, 29, 32]]⟩,
  ⟨[(0, 2), (1, 6), (2, 6), (3, 9), (5, 6), (6, 11), (7, 12), (10, 13), (11, 14), (12, 13)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[614746697, 35401, 19155529, 36853533257, 1067593, 137, 285961636425, 17, 68169, 8777, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [32], [], [], [16], [], [14], [], [13, 14], [], [], [], [], [27], [], [18], [], [], [3], [], [], [2, 3], [], [6], [], [], [5, 6], [], [1], [], [0, 1], [], [], [10], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 18, 19, 20, 21], [], [22], [22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [4, 5, 6], [0, 1, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 17, 18, 19], [17, 18], [21], [0, 1, 4, 5, 6, 8, 9], [2, 3, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 17, 18, 19, 20, 21], [15, 16], [13, 14, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29, 30], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 18, 19, 20, 21, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33], [13, 14, 15, 16, 25, 26, 27, 28, 29], [13, 14, 15, 16, 25, 26], [31, 32], [27, 28]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1291


open D1291
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1291
namespace Bench.D1360
namespace D1360
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 25), (1, 2), (1, 17), (1, 18), (1, 25), (2, 3), (2, 17), (3, 4), (3, 17), (3, 21), (4, 5), (4, 21), (5, 6), (5, 21), (5, 23), (6, 7), (6, 22), (6, 23), (7, 8), (7, 19), (7, 22), (8, 9), (8, 19), (9, 10), (9, 19), (9, 26), (10, 11), (10, 26), (11, 12), (11, 20), (11, 26), (12, 13), (12, 20), (12, 24), (13, 14), (13, 16), (13, 24), (14, 15), (14, 16), (15, 16), (15, 25), (16, 18), (16, 24), (16, 25), (17, 18), (17, 21), (18, 21), (18, 23), (18, 24), (18, 25), (19, 22), (19, 26), (20, 22), (20, 24), (20, 26), (21, 23), (22, 23), (22, 24), (22, 26), (23, 24)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 42], [[1, 2, 42]]⟩,
  ⟨[], 1, [41, 45], [[41, 42, 45]]⟩,
  ⟨[], 1, [43, 51], [[43, 45, 51]]⟩,
  ⟨[(0, 2)], 2, [0, 5], [[0, 2, 6], [5, 6, 51]]⟩,
  ⟨[(1, 3)], 1, [39, 40], [[39, 40, 41]]⟩,
  ⟨[], 1, [36, 37], [[36, 37, 40]]⟩,
  ⟨[(0, 4)], 2, [38, 50], [[43, 44, 50], [37, 38, 44]]⟩,
  ⟨[(4, 5)], 1, [33, 35], [[33, 35, 38]]⟩,
  ⟨[], 1, [34, 55], [[34, 35, 55]]⟩,
  ⟨[], 1, [54, 59], [[54, 55, 59]]⟩,
  ⟨[(4, 7)], 2, [49, 58], [[58, 59, 61], [49, 50, 61]]⟩,
  ⟨[], 1, [18, 19], [[18, 19, 58]]⟩,
  ⟨[(8, 9)], 1, [17, 22], [[17, 18, 22]]⟩,
  ⟨[], 1, [21, 52], [[21, 22, 52]]⟩,
  ⟨[(4, 10)], 2, [53, 56], [[52, 53, 60], [54, 56, 60]]⟩,
  ⟨[(7, 11)], 1, [48, 57], [[48, 49, 57]]⟩,
  ⟨[(1, 12)], 2, [4, 47], [[46, 47, 48], [4, 5, 46]]⟩,
  ⟨[(1, 11), (8, 12)], 2, [14, 15], [[14, 16, 19], [15, 16, 57]]⟩,
  ⟨[(10, 12)], 1, [26, 27], [[26, 27, 53]]⟩,
  ⟨[(4, 13)], 2, [20, 23], [[20, 21, 24], [23, 24, 26]]⟩,
  ⟨[(6, 12), (7, 13)], 2, [30, 32], [[30, 31, 34], [31, 32, 56]]⟩,
  ⟨[(8, 13)], 1, [10, 11], [[10, 11, 47]]⟩,
  ⟨[(10, 13)], 2, [9, 12], [[12, 13, 15], [9, 11, 13]]⟩,
  ⟨[(1, 13), (10, 14)], 2, [3, 7], [[3, 4, 8], [7, 8, 10]]⟩,
  ⟨[(4, 13), (8, 14)], 2, [25, 28], [[28, 29, 32], [25, 27, 29]]⟩,
  ⟨[(0, 2), (1, 4), (2, 8), (3, 4), (4, 10), (5, 11), (6, 9), (7, 9), (8, 9), (9, 13), (10, 14), (11, 12)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[147414209161, 17, 33, 2249353, 2459062921, 2185, 283273, 70281, 35745059465, 4, 143807113],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [], [31], [], [2], [], [2, 3], [], [], [5], [], [4, 5], [], [], [], [12], [], [], [20], [], [9], [], [9, 10], [], [], [1], [], [], [0, 1], [], [7], [], [], [], [26], [], [29], [29, 30], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [26, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 33], [15], [2, 3, 6], [2, 3, 6, 14, 15], [2, 3, 4, 5, 6, 13, 14, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [31, 32], [19, 20], [9, 10, 11], [0, 1, 8, 9, 10, 11, 17, 18, 19, 20], [7, 25], [0, 1, 8], [4, 5, 13], [12, 21], [0, 1, 7, 8, 9, 10, 11, 17, 18, 19, 20, 24, 25], [9, 10, 11, 17, 19, 20], [0, 1, 7, 8, 9, 10, 11, 12, 17, 18, 19, 20, 21, 22, 24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1360


open D1360
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1360
noncomputable def D1291seed1_0 := weave 24 Bench.D1291.init Bench.D1360.init
theorem D1291v0 : Verified Wide16x1.dims Wide16x1.wires D1291seed1_0 0 D1291seed1_0 := start _ _ _
def D1291x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [2, 43], [[1, 2, 43]]⟩,
  ⟨[], 1, [42, 57], [[42, 43, 57]]⟩,
  ⟨[], 1, [55, 60], [[55, 57, 60]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[4, 5, 60], [0, 2, 5]]⟩,
  ⟨[(0, 3)], 1, [56, 58], [[55, 56, 58]]⟩,
  ⟨[], 1, [59, 61], [[58, 59, 61]]⟩,
  ⟨[], 1, [16, 17], [[16, 17, 61]]⟩,
  ⟨[], 1, [11, 13], [[11, 13, 17]]⟩,
  ⟨[(4, 6)], 2, [12, 53], [[12, 13, 54], [53, 54, 59]]⟩,
  ⟨[(3, 7)], 1, [38, 39], [[38, 39, 56]]⟩,
  ⟨[(1, 8)], 2, [36, 40], [[36, 38, 41], [40, 41, 42]]⟩,
  ⟨[(5, 8)], 1, [15, 48], [[15, 16, 48]]⟩,
  ⟨[], 1, [46, 52], [[46, 48, 52]]⟩,
  ⟨[(9, 10)], 1, [47, 51], [[46, 47, 51]]⟩,
  ⟨[(8, 11)], 2, [14, 20], [[19, 20, 47], [14, 15, 19]]⟩,
  ⟨[(0, 10), (3, 11)], 2, [3, 7], [[7, 8, 53], [3, 4, 8]]⟩,
  ⟨[(6, 10)], 2, [6, 9], [[9, 10, 12], [6, 7, 10]]⟩,
  ⟨[(1, 10), (9, 11)], 2, [37], [[37, 39, 52]]⟩,
  ⟨[(8, 10)], 1, [49, 50], [[49, 50, 51]]⟩,
  ⟨[(8, 11)], 1, [33, 35], [[33, 35, 37]]⟩,
  ⟨[(10, 11)], 2, [34, 44], [[44, 45, 49], [34, 35, 45]]⟩,
  ⟨[(8, 12)], 1, [24, 25], [[24, 25, 50]]⟩,
  ⟨[(12, 13)], 1, [23, 27], [[23, 24, 27]]⟩,
  ⟨[(8, 13)], 2, [26, 29], [[29, 30, 44], [26, 27, 30]]⟩,
  ⟨[(3, 13), (12, 14)], 2, [18, 21], [[21, 22, 25], [18, 20, 22]]⟩,
  ⟨[(11, 13), (12, 14)], 2, [28, 31], [[31, 32, 34], [28, 29, 32]]⟩,
  ⟨[(0, 2), (1, 6), (2, 6), (3, 9), (5, 6), (6, 11), (7, 12), (10, 13), (11, 14), (12, 13)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [2, 42], [[1, 2, 42]]⟩,
  ⟨[], 1, [41, 45], [[41, 42, 45]]⟩,
  ⟨[], 1, [43, 51], [[43, 45, 51]]⟩,
  ⟨[(0, 2)], 2, [0, 5], [[0, 2, 6], [5, 6, 51]]⟩,
  ⟨[(1, 3)], 1, [39, 40], [[39, 40, 41]]⟩,
  ⟨[], 1, [36, 37], [[36, 37, 40]]⟩,
  ⟨[(0, 4)], 2, [38, 50], [[43, 44, 50], [37, 38, 44]]⟩,
  ⟨[(4, 5)], 1, [33, 35], [[33, 35, 38]]⟩,
  ⟨[], 1, [34, 55], [[34, 35, 55]]⟩,
  ⟨[], 1, [54, 59], [[54, 55, 59]]⟩,
  ⟨[(4, 7)], 2, [49, 58], [[58, 59, 61], [49, 50, 61]]⟩,
  ⟨[], 1, [18, 19], [[18, 19, 58]]⟩,
  ⟨[(8, 9)], 1, [17, 22], [[17, 18, 22]]⟩,
  ⟨[], 1, [21, 52], [[21, 22, 52]]⟩,
  ⟨[(4, 10)], 2, [53, 56], [[52, 53, 60], [54, 56, 60]]⟩,
  ⟨[(7, 11)], 1, [48, 57], [[48, 49, 57]]⟩,
  ⟨[(1, 12)], 2, [4, 47], [[46, 47, 48], [4, 5, 46]]⟩,
  ⟨[(1, 11), (8, 12)], 2, [14, 15], [[14, 16, 19], [15, 16, 57]]⟩,
  ⟨[(10, 12)], 1, [26, 27], [[26, 27, 53]]⟩,
  ⟨[(4, 13)], 2, [20, 23], [[20, 21, 24], [23, 24, 26]]⟩,
  ⟨[(6, 12), (7, 13)], 2, [30, 32], [[30, 31, 34], [31, 32, 56]]⟩,
  ⟨[(8, 13)], 1, [10, 11], [[10, 11, 47]]⟩,
  ⟨[(10, 13)], 2, [9, 12], [[12, 13, 15], [9, 11, 13]]⟩,
  ⟨[(1, 13), (10, 14)], 2, [3, 7], [[3, 4, 8], [7, 8, 10]]⟩,
  ⟨[(4, 13), (8, 14)], 2, [25, 28], [[28, 29, 32], [25, 27, 29]]⟩,
  ⟨[(0, 2), (1, 4), (2, 8), (3, 4), (4, 10), (5, 11), (6, 9), (7, 9), (8, 9), (9, 13), (10, 14), (11, 12)], 0, [], []⟩] cnv)))))))
theorem D1291ck3 : checkChunk Wide16x1.dims Wide16x1.wires D1291x3 3 D1291seed1_0 = true := by decide +kernel
theorem D1291v3 : Verified Wide16x1.dims Wide16x1.wires D1291seed1_0 3 D1291x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1291v0 D1291ck3
def D1291x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1291x3)))))
theorem D1291ck6 : checkChunk Wide16x1.dims Wide16x1.wires D1291x6 3 D1291x3 = true := by decide +kernel
theorem D1291v6 : Verified Wide16x1.dims Wide16x1.wires D1291seed1_0 6 D1291x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1291v3 D1291ck6
def D1291x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1291x6)))))
theorem D1291ck9 : checkChunk Wide16x1.dims Wide16x1.wires D1291x9 3 D1291x6 = true := by decide +kernel
theorem D1291v9 : Verified Wide16x1.dims Wide16x1.wires D1291seed1_0 9 D1291x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1291v6 D1291ck9
def D1291x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1291x9)))))
theorem D1291ck12 : checkChunk Wide16x1.dims Wide16x1.wires D1291x12 3 D1291x9 = true := by decide +kernel
theorem D1291v12 : Verified Wide16x1.dims Wide16x1.wires D1291seed1_0 12 D1291x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1291v9 D1291ck12
def D1291x15 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1291x12)))))
theorem D1291ck15 : checkChunk Wide16x1.dims Wide16x1.wires D1291x15 3 D1291x12 = true := by decide +kernel
theorem D1291v15 : Verified Wide16x1.dims Wide16x1.wires D1291seed1_0 15 D1291x15 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1291v12 D1291ck15
def D1291x18 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1291x15)))))
theorem D1291ck18 : checkChunk Wide16x1.dims Wide16x1.wires D1291x18 3 D1291x15 = true := by decide +kernel
theorem D1291v18 : Verified Wide16x1.dims Wide16x1.wires D1291seed1_0 18 D1291x18 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1291v15 D1291ck18
theorem D1291ck19 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 1 D1291x18 = true := by decide +kernel
theorem D1291v19 : Verified Wide16x1.dims Wide16x1.wires D1291seed1_0 19 (validMask Wide16x1.dims) := chunk_verified (n:=1) Wide16x1.good Wide16x1.perm D1291v18 D1291ck19
theorem D1291split1_0 : Full gs net Bench.D1291.init 19 ∧ Full gs net Bench.D1360.init 19 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D1291v19
theorem Bench.D1291.result : Certified Bench.D1291.D1291.patch 19 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1291.program_ok routing D1291split1_0.1
#print axioms Bench.D1291.result
theorem Bench.D1360.result : Certified Bench.D1360.D1360.patch 19 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1360.program_ok routing D1291split1_0.2
#print axioms Bench.D1360.result
