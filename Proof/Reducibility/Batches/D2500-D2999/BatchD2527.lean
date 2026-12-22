import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D2527
namespace D2527
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 22), (1, 2), (1, 18), (1, 22), (1, 26), (2, 3), (2, 26), (3, 4), (3, 17), (3, 26), (4, 5), (4, 17), (5, 6), (5, 16), (5, 17), (5, 20), (6, 7), (6, 16), (7, 8), (7, 16), (7, 21), (8, 9), (8, 21), (8, 24), (9, 10), (9, 24), (10, 11), (10, 23), (10, 24), (11, 12), (11, 19), (11, 23), (12, 13), (12, 19), (13, 14), (13, 19), (13, 25), (14, 15), (14, 25), (15, 22), (15, 25), (16, 20), (16, 21), (17, 18), (17, 20), (17, 26), (18, 19), (18, 20), (18, 22), (18, 25), (18, 26), (19, 20), (19, 23), (19, 25), (20, 21), (20, 23), (20, 24), (21, 24), (22, 25), (23, 24)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [43, 44, 56], [[43, 44, 56]]⟩,
  ⟨[(0, 2)], 1, [15, 17], [[15, 17, 43]]⟩,
  ⟨[(2, 3)], 1, [14, 19], [[14, 15, 19]]⟩,
  ⟨[(1, 3)], 2, [18, 22], [[18, 19, 21], [21, 22, 44]]⟩,
  ⟨[(0, 4)], 1, [58, 59], [[56, 58, 59]]⟩,
  ⟨[(0, 4)], 2, [20, 25], [[24, 25, 59], [20, 22, 24]]⟩,
  ⟨[(2, 5)], 1, [16, 46], [[16, 17, 46]]⟩,
  ⟨[], 1, [45, 49], [[45, 46, 49]]⟩,
  ⟨[], 1, [48, 53], [[48, 49, 53]]⟩,
  ⟨[(7, 8)], 1, [51, 55], [[48, 51, 55]]⟩,
  ⟨[(8, 9)], 1, [50, 60], [[50, 51, 60]]⟩,
  ⟨[(9, 10)], 1, [4, 5], [[4, 5, 50]]⟩,
  ⟨[(6, 11)], 2, [6, 47], [[45, 47, 52], [4, 6, 52]]⟩,
  ⟨[(0, 11)], 1, [57, 61], [[57, 58, 61]]⟩,
  ⟨[], 1, [29, 30], [[29, 30, 61]]⟩,
  ⟨[(2, 12)], 2, [23, 26], [[23, 25, 27], [26, 27, 30]]⟩,
  ⟨[(7, 12), (11, 13)], 2, [54], [[53, 54, 57]]⟩,
  ⟨[(10, 12)], 1, [3, 8], [[3, 6, 8]]⟩,
  ⟨[(0, 12)], 2, [7, 10], [[10, 11, 47], [7, 8, 11]]⟩,
  ⟨[(5, 12)], 2, [9, 12], [[9, 10, 13], [12, 13, 16]]⟩,
  ⟨[(2, 12), (10, 13)], 2, [28, 32], [[32, 33, 54], [28, 29, 33]]⟩,
  ⟨[(6, 13)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [41], [[1, 2, 41]]⟩,
  ⟨[(9, 13)], 2, [42], [[41, 42, 60]]⟩,
  ⟨[(8, 13)], 1, [37, 38], [[37, 38, 55]]⟩,
  ⟨[(8, 13)], 2, [36, 39], [[36, 38, 40], [39, 40, 42]]⟩,
  ⟨[(6, 13), (8, 14)], 2, [31, 34], [[34, 35, 37], [31, 32, 35]]⟩,
  ⟨[(0, 9), (1, 9), (2, 5), (3, 5), (4, 10), (5, 9), (6, 9), (7, 10), (8, 10), (9, 11), (10, 12), (11, 13), (12, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[37513, 1161, 17, 4640232073, 135817, 4477577, 4, 613700233, 34886281, 294550524553, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [7], [], [], [14], [], [], [13, 14], [], [10], [], [], [10, 11], [], [], [33], [], [31, 33], [], [], [29], [], [], [16], [], [], [16, 17], [], [], [9], [], [1], [], [0, 1], [], [], [2], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [2, 3], [34], [31, 32, 33], [12, 13, 14, 20, 21], [10, 11, 27], [12, 13, 14], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [10, 11, 12, 13, 14, 20, 21, 26, 27], [7, 22], [0, 1, 4, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [21], [8, 9, 15, 16, 17, 18, 19, 28, 29, 30, 31, 32, 33, 34, 35], [8, 9], [0, 1, 4], [31, 32, 33, 34, 35], [16, 17, 18, 19, 28, 29, 30, 31, 32, 33, 34, 35], [28, 29, 30, 31, 32, 33, 34, 35], [28, 29], [0, 1, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [16, 17, 18]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2527


open D2527
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2527
namespace Bench.D2573
namespace D2573
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 26), (1, 2), (1, 21), (1, 24), (1, 26), (2, 3), (2, 21), (3, 4), (3, 21), (3, 23), (4, 5), (4, 23), (5, 6), (5, 23), (5, 25), (6, 7), (6, 25), (7, 8), (7, 16), (7, 25), (8, 9), (8, 16), (8, 17), (8, 20), (9, 10), (9, 17), (9, 22), (10, 11), (10, 22), (11, 12), (11, 18), (11, 22), (12, 13), (12, 18), (13, 14), (13, 18), (13, 19), (14, 15), (14, 19), (15, 19), (15, 26), (16, 20), (16, 23), (16, 25), (17, 18), (17, 20), (17, 22), (18, 19), (18, 20), (18, 22), (19, 20), (19, 24), (19, 26), (20, 21), (20, 23), (20, 24), (21, 23), (21, 24), (23, 25), (24, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 42], [[1, 2, 42]]⟩,
  ⟨[(0, 1)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[(0, 2)], 1, [41, 54], [[41, 42, 54]]⟩,
  ⟨[(0, 2)], 2, [5, 53], [[53, 54, 61], [5, 6, 61]]⟩,
  ⟨[], 1, [52, 57], [[52, 53, 57]]⟩,
  ⟨[], 1, [55, 59], [[55, 57, 59]]⟩,
  ⟨[(4, 5)], 1, [56, 58], [[55, 56, 58]]⟩,
  ⟨[(5, 6)], 1, [43, 44], [[43, 44, 56]]⟩,
  ⟨[(6, 7)], 1, [23, 25], [[23, 25, 43]]⟩,
  ⟨[], 1, [24, 47], [[24, 25, 47]]⟩,
  ⟨[(3, 8)], 2, [46, 49], [[49, 50, 52], [46, 47, 50]]⟩,
  ⟨[(2, 8), (4, 9)], 2, [4], [[4, 5, 59]]⟩,
  ⟨[(2, 8)], 1, [48, 51], [[46, 48, 51]]⟩,
  ⟨[], 1, [32, 33], [[32, 33, 51]]⟩,
  ⟨[(9, 10)], 1, [31, 35], [[31, 32, 35]]⟩,
  ⟨[(4, 10)], 2, [34, 38], [[34, 35, 37], [37, 38, 49]]⟩,
  ⟨[(6, 11)], 1, [45, 60], [[44, 45, 60]]⟩,
  ⟨[(7, 12)], 2, [19, 21], [[20, 21, 45], [19, 20, 23]]⟩,
  ⟨[(8, 12)], 1, [27, 28], [[27, 28, 48]]⟩,
  ⟨[(9, 12)], 2, [26, 29], [[29, 30, 33], [26, 28, 30]]⟩,
  ⟨[(3, 12), (9, 13)], 2, [22], [[22, 24, 27]]⟩,
  ⟨[(0, 11), (6, 12)], 2, [36, 39], [[39, 40, 41], [36, 38, 40]]⟩,
  ⟨[(8, 12)], 1, [17, 18], [[17, 18, 21]]⟩,
  ⟨[(7, 12)], 2, [14, 15], [[14, 16, 18], [15, 16, 60]]⟩,
  ⟨[(5, 13)], 1, [10, 11], [[10, 11, 58]]⟩,
  ⟨[(2, 14)], 2, [3, 7], [[7, 8, 10], [3, 4, 8]]⟩,
  ⟨[(2, 13), (5, 14)], 2, [9, 12], [[9, 11, 13], [12, 13, 15]]⟩,
  ⟨[(0, 1), (1, 2), (2, 5), (3, 13), (4, 14), (5, 12), (6, 7), (7, 12), (8, 12), (9, 13), (10, 13), (11, 14), (12, 13), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1200777, 17453705, 4903817865, 294814110345, 34230921, 17, 273306249, 2185, 33, 70281, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [], [34], [], [3], [], [2, 3], [], [], [0], [], [0, 1], [], [], [5], [], [], [5, 7], [], [15], [], [], [], [10], [], [], [12], [], [], [11, 12], [], [19], [], [17, 19], [], [], [9], [8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [15, 26], [0, 1, 5, 6, 7, 14, 16], [5, 7, 14], [10, 11, 12, 13, 20, 21], [25], [10, 13], [17, 18, 19], [10, 11, 12, 13, 20, 21, 24, 25], [11, 12, 20], [10, 11, 12, 13, 17, 18, 19, 20, 21, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34], [0, 1, 2, 3, 4, 5, 6, 7, 14, 15, 16, 26, 27, 28], [0, 1, 5, 6, 7, 14, 15, 16, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 14, 15, 16, 22, 26, 27, 28, 29], [2, 3, 4], [22], [0, 1, 6], [32, 34]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2573


open D2573
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2573
noncomputable def D2527seed1_0 := weave 24 Bench.D2527.init Bench.D2573.init
theorem D2527v0 : Verified Wide16x1.dims Wide16x1.wires D2527seed1_0 0 D2527seed1_0 := start _ _ _
def D2527x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [43, 44, 56], [[43, 44, 56]]⟩,
  ⟨[(0, 2)], 1, [15, 17], [[15, 17, 43]]⟩,
  ⟨[(2, 3)], 1, [14, 19], [[14, 15, 19]]⟩,
  ⟨[(1, 3)], 2, [18, 22], [[18, 19, 21], [21, 22, 44]]⟩,
  ⟨[(0, 4)], 1, [58, 59], [[56, 58, 59]]⟩,
  ⟨[(0, 4)], 2, [20, 25], [[24, 25, 59], [20, 22, 24]]⟩,
  ⟨[(2, 5)], 1, [16, 46], [[16, 17, 46]]⟩,
  ⟨[], 1, [45, 49], [[45, 46, 49]]⟩,
  ⟨[], 1, [48, 53], [[48, 49, 53]]⟩,
  ⟨[(7, 8)], 1, [51, 55], [[48, 51, 55]]⟩,
  ⟨[(8, 9)], 1, [50, 60], [[50, 51, 60]]⟩,
  ⟨[(9, 10)], 1, [4, 5], [[4, 5, 50]]⟩,
  ⟨[(6, 11)], 2, [6, 47], [[45, 47, 52], [4, 6, 52]]⟩,
  ⟨[(0, 11)], 1, [57, 61], [[57, 58, 61]]⟩,
  ⟨[], 1, [29, 30], [[29, 30, 61]]⟩,
  ⟨[(2, 12)], 2, [23, 26], [[23, 25, 27], [26, 27, 30]]⟩,
  ⟨[(7, 12), (11, 13)], 2, [54], [[53, 54, 57]]⟩,
  ⟨[(10, 12)], 1, [3, 8], [[3, 6, 8]]⟩,
  ⟨[(0, 12)], 2, [7, 10], [[10, 11, 47], [7, 8, 11]]⟩,
  ⟨[(5, 12)], 2, [9, 12], [[9, 10, 13], [12, 13, 16]]⟩,
  ⟨[(2, 12), (10, 13)], 2, [28, 32], [[32, 33, 54], [28, 29, 33]]⟩,
  ⟨[(6, 13)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [41], [[1, 2, 41]]⟩,
  ⟨[(9, 13)], 2, [42], [[41, 42, 60]]⟩,
  ⟨[(8, 13)], 1, [37, 38], [[37, 38, 55]]⟩,
  ⟨[(8, 13)], 2, [36, 39], [[36, 38, 40], [39, 40, 42]]⟩,
  ⟨[(6, 13), (8, 14)], 2, [31, 34], [[34, 35, 37], [31, 32, 35]]⟩,
  ⟨[(0, 9), (1, 9), (2, 5), (3, 5), (4, 10), (5, 9), (6, 9), (7, 10), (8, 10), (9, 11), (10, 12), (11, 13), (12, 14)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [2, 42], [[1, 2, 42]]⟩,
  ⟨[(0, 1)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[(0, 2)], 1, [41, 54], [[41, 42, 54]]⟩,
  ⟨[(0, 2)], 2, [5, 53], [[53, 54, 61], [5, 6, 61]]⟩,
  ⟨[], 1, [52, 57], [[52, 53, 57]]⟩,
  ⟨[], 1, [55, 59], [[55, 57, 59]]⟩,
  ⟨[(4, 5)], 1, [56, 58], [[55, 56, 58]]⟩,
  ⟨[(5, 6)], 1, [43, 44], [[43, 44, 56]]⟩,
  ⟨[(6, 7)], 1, [23, 25], [[23, 25, 43]]⟩,
  ⟨[], 1, [24, 47], [[24, 25, 47]]⟩,
  ⟨[(3, 8)], 2, [46, 49], [[49, 50, 52], [46, 47, 50]]⟩,
  ⟨[(2, 8), (4, 9)], 2, [4], [[4, 5, 59]]⟩,
  ⟨[(2, 8)], 1, [48, 51], [[46, 48, 51]]⟩,
  ⟨[], 1, [32, 33], [[32, 33, 51]]⟩,
  ⟨[(9, 10)], 1, [31, 35], [[31, 32, 35]]⟩,
  ⟨[(4, 10)], 2, [34, 38], [[34, 35, 37], [37, 38, 49]]⟩,
  ⟨[(6, 11)], 1, [45, 60], [[44, 45, 60]]⟩,
  ⟨[(7, 12)], 2, [19, 21], [[20, 21, 45], [19, 20, 23]]⟩,
  ⟨[(8, 12)], 1, [27, 28], [[27, 28, 48]]⟩,
  ⟨[(9, 12)], 2, [26, 29], [[29, 30, 33], [26, 28, 30]]⟩,
  ⟨[(3, 12), (9, 13)], 2, [22], [[22, 24, 27]]⟩,
  ⟨[(0, 11), (6, 12)], 2, [36, 39], [[39, 40, 41], [36, 38, 40]]⟩,
  ⟨[(8, 12)], 1, [17, 18], [[17, 18, 21]]⟩,
  ⟨[(7, 12)], 2, [14, 15], [[14, 16, 18], [15, 16, 60]]⟩,
  ⟨[(5, 13)], 1, [10, 11], [[10, 11, 58]]⟩,
  ⟨[(2, 14)], 2, [3, 7], [[7, 8, 10], [3, 4, 8]]⟩,
  ⟨[(2, 13), (5, 14)], 2, [9, 12], [[9, 11, 13], [12, 13, 15]]⟩,
  ⟨[(0, 1), (1, 2), (2, 5), (3, 13), (4, 14), (5, 12), (6, 7), (7, 12), (8, 12), (9, 13), (10, 13), (11, 14), (12, 13), (13, 14)], 0, [], []⟩] cnv)))))))
theorem D2527ck3 : checkChunk Wide16x1.dims Wide16x1.wires D2527x3 3 D2527seed1_0 = true := by decide +kernel
theorem D2527v3 : Verified Wide16x1.dims Wide16x1.wires D2527seed1_0 3 D2527x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D2527v0 D2527ck3
def D2527x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D2527x3)))))
theorem D2527ck6 : checkChunk Wide16x1.dims Wide16x1.wires D2527x6 3 D2527x3 = true := by decide +kernel
theorem D2527v6 : Verified Wide16x1.dims Wide16x1.wires D2527seed1_0 6 D2527x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D2527v3 D2527ck6
def D2527x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D2527x6)))))
theorem D2527ck9 : checkChunk Wide16x1.dims Wide16x1.wires D2527x9 3 D2527x6 = true := by decide +kernel
theorem D2527v9 : Verified Wide16x1.dims Wide16x1.wires D2527seed1_0 9 D2527x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D2527v6 D2527ck9
def D2527x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D2527x9)))))
theorem D2527ck12 : checkChunk Wide16x1.dims Wide16x1.wires D2527x12 3 D2527x9 = true := by decide +kernel
theorem D2527v12 : Verified Wide16x1.dims Wide16x1.wires D2527seed1_0 12 D2527x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D2527v9 D2527ck12
def D2527x15 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D2527x12)))))
theorem D2527ck15 : checkChunk Wide16x1.dims Wide16x1.wires D2527x15 3 D2527x12 = true := by decide +kernel
theorem D2527v15 : Verified Wide16x1.dims Wide16x1.wires D2527seed1_0 15 D2527x15 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D2527v12 D2527ck15
def D2527x18 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D2527x15)))))
theorem D2527ck18 : checkChunk Wide16x1.dims Wide16x1.wires D2527x18 3 D2527x15 = true := by decide +kernel
theorem D2527v18 : Verified Wide16x1.dims Wide16x1.wires D2527seed1_0 18 D2527x18 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D2527v15 D2527ck18
theorem D2527ck19 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 1 D2527x18 = true := by decide +kernel
theorem D2527v19 : Verified Wide16x1.dims Wide16x1.wires D2527seed1_0 19 (validMask Wide16x1.dims) := chunk_verified (n:=1) Wide16x1.good Wide16x1.perm D2527v18 D2527ck19
theorem D2527split1_0 : Full gs net Bench.D2527.init 19 ∧ Full gs net Bench.D2573.init 19 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D2527v19
theorem Bench.D2527.result : Certified Bench.D2527.D2527.patch 19 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2527.program_ok routing D2527split1_0.1
#print axioms Bench.D2527.result
theorem Bench.D2573.result : Certified Bench.D2573.D2573.patch 19 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2573.program_ok routing D2527split1_0.2
#print axioms Bench.D2573.result
