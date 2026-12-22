import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D1527
namespace D1527
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 26), (1, 2), (1, 22), (1, 26), (2, 3), (2, 19), (2, 22), (3, 4), (3, 19), (3, 21), (4, 5), (4, 20), (4, 21), (5, 6), (5, 20), (6, 7), (6, 17), (6, 20), (7, 8), (7, 17), (8, 9), (8, 17), (8, 25), (9, 10), (9, 16), (9, 25), (10, 11), (10, 16), (11, 12), (11, 16), (11, 24), (12, 13), (12, 24), (13, 14), (13, 23), (13, 24), (14, 15), (14, 23), (15, 23), (15, 26), (16, 24), (16, 25), (17, 18), (17, 20), (17, 21), (17, 25), (18, 19), (18, 21), (18, 22), (18, 23), (18, 24), (18, 25), (19, 21), (19, 22), (20, 21), (22, 23), (22, 26), (23, 24), (23, 26), (24, 25)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 41], [[1, 2, 41]]⟩,
  ⟨[], 1, [40, 60], [[40, 41, 60]]⟩,
  ⟨[], 1, [57, 58], [[57, 58, 60]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[4, 5, 58], [0, 2, 5]]⟩,
  ⟨[(0, 3)], 1, [50, 51], [[50, 51, 57]]⟩,
  ⟨[(3, 4)], 1, [48, 55], [[48, 50, 55]]⟩,
  ⟨[(0, 4)], 2, [3, 7], [[7, 8, 55], [3, 4, 8]]⟩,
  ⟨[(0, 5)], 1, [49, 54], [[48, 49, 54]]⟩,
  ⟨[(0, 5)], 2, [6, 11], [[10, 11, 54], [6, 7, 10]]⟩,
  ⟨[(1, 6)], 1, [38, 39], [[38, 39, 40]]⟩,
  ⟨[], 1, [35, 36], [[35, 36, 39]]⟩,
  ⟨[(3, 7)], 2, [37, 52], [[36, 37, 59], [51, 52, 59]]⟩,
  ⟨[], 1, [53, 61], [[52, 53, 61]]⟩,
  ⟨[(0, 9)], 2, [46, 47], [[44, 47, 53], [44, 46, 49]]⟩,
  ⟨[(8, 9)], 1, [45, 56], [[45, 46, 56]]⟩,
  ⟨[(1, 9)], 2, [9, 13], [[13, 14, 56], [9, 11, 14]]⟩,
  ⟨[(1, 10)], 1, [18, 19], [[18, 19, 45]]⟩,
  ⟨[(1, 10)], 2, [12, 15], [[15, 16, 19], [12, 13, 16]]⟩,
  ⟨[(1, 11)], 1, [17, 21], [[17, 18, 21]]⟩,
  ⟨[(8, 11)], 2, [20, 24], [[23, 24, 47], [20, 21, 23]]⟩,
  ⟨[(0, 12)], 1, [42, 43], [[42, 43, 61]]⟩,
  ⟨[(12, 13)], 1, [31, 32], [[31, 32, 42]]⟩,
  ⟨[(7, 13)], 2, [30, 33], [[33, 34, 37], [30, 32, 34]]⟩,
  ⟨[(0, 13), (12, 14)], 2, [22, 26], [[26, 27, 43], [22, 24, 27]]⟩,
  ⟨[(7, 13)], 2, [25, 28], [[25, 26, 29], [28, 29, 31]]⟩,
  ⟨[(0, 2), (1, 4), (2, 5), (3, 9), (4, 10), (5, 10), (6, 8), (7, 11), (8, 11), (9, 13), (10, 14), (11, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[72520265, 299593, 17592186344009, 137, 8777, 2121, 17, 78690554441, 4602368585, 17994313, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [32], [], [], [28], [], [25], [], [], [], [15], [], [12], [], [], [11, 12], [], [10], [], [9, 10], [], [], [], [3], [], [0], [], [0, 1], [], [], [5], [], [], [4, 5], [], [22], [22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [0, 1, 6], [2, 3], [], [11, 12, 13], [11, 12, 13, 14, 15, 16], [8, 9, 10], [11, 12, 13, 14, 15, 16, 18, 24, 25, 26], [11, 12, 13, 14, 15, 16, 18], [11, 12, 13, 14, 15, 16, 18, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 19, 20, 21], [0, 1, 2, 3, 6, 7, 8, 9, 10, 17, 19], [8, 9, 10, 17], [24, 25], [27, 28], [14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29, 30], [31, 32], [4, 5, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33], [0, 1, 2, 3, 6, 7]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1527


open D1527
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1527
namespace Bench.D1530
namespace D1530
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 24), (1, 2), (1, 18), (1, 24), (2, 3), (2, 18), (2, 20), (3, 4), (3, 20), (3, 21), (4, 5), (4, 21), (5, 6), (5, 17), (5, 21), (6, 7), (6, 17), (7, 8), (7, 17), (7, 26), (8, 9), (8, 26), (9, 10), (9, 16), (9, 23), (9, 26), (10, 11), (10, 23), (11, 12), (11, 23), (11, 25), (12, 13), (12, 25), (13, 14), (13, 22), (13, 25), (14, 15), (14, 22), (15, 22), (15, 24), (16, 17), (16, 19), (16, 23), (16, 25), (16, 26), (17, 19), (17, 21), (17, 26), (18, 19), (18, 20), (18, 22), (18, 24), (19, 20), (19, 21), (19, 22), (19, 25), (20, 21), (22, 24), (22, 25), (23, 25)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [7, 8, 51], [[7, 8, 51]]⟩,
  ⟨[(0, 2)], 1, [3, 4], [[3, 4, 7]]⟩,
  ⟨[], 1, [5, 53], [[4, 5, 53]]⟩,
  ⟨[], 1, [52, 59], [[52, 53, 59]]⟩,
  ⟨[(0, 5)], 2, [54, 56], [[50, 52, 56], [50, 51, 54]]⟩,
  ⟨[(3, 5)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [41], [[1, 2, 41]]⟩,
  ⟨[(0, 5)], 2, [40], [[40, 41, 59]]⟩,
  ⟨[(1, 5)], 1, [6, 10], [[6, 8, 10]]⟩,
  ⟨[(4, 5)], 2, [11, 55], [[10, 11, 58], [54, 55, 58]]⟩,
  ⟨[(1, 6)], 1, [38, 39], [[38, 39, 40]]⟩,
  ⟨[], 1, [35, 36], [[35, 36, 39]]⟩,
  ⟨[(3, 7)], 2, [37, 57], [[36, 37, 60], [56, 57, 60]]⟩,
  ⟨[(1, 8)], 1, [47, 48], [[47, 48, 55]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 48]]⟩,
  ⟨[(5, 9)], 2, [9, 12], [[9, 11, 13], [12, 13, 16]]⟩,
  ⟨[(1, 9), (8, 10)], 2, [42, 45], [[43, 45, 57], [42, 43, 47]]⟩,
  ⟨[], 1, [44, 61], [[44, 45, 61]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 61]]⟩,
  ⟨[(7, 11)], 2, [30, 33], [[30, 32, 34], [33, 34, 37]]⟩,
  ⟨[(7, 12)], 1, [28, 29], [[28, 29, 31]]⟩,
  ⟨[(10, 12)], 2, [24, 25], [[25, 26, 44], [24, 26, 29]]⟩,
  ⟨[(9, 12)], 2, [27, 49], [[25, 27, 46], [42, 46, 49]]⟩,
  ⟨[], 1, [20, 21], [[20, 21, 49]]⟩,
  ⟨[(5, 14)], 2, [14, 17], [[17, 18, 20], [14, 15, 18]]⟩,
  ⟨[(5, 13), (12, 14)], 2, [19, 22], [[19, 21, 23], [22, 23, 27]]⟩,
  ⟨[(1, 2), (2, 4), (3, 4), (4, 8), (6, 12), (7, 13), (8, 14), (12, 13), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[38425161, 37449, 17, 8796131447369, 265, 2121, 78673236553, 71979593, 4, 4585050697, 2249289],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [29], [], [34], [], [], [26], [], [], [16], [], [], [16, 17], [], [3], [], [2, 3], [], [], [0], [], [], [], [0, 1], [], [8], [], [8, 9], [], [], [10], [], [], [10, 11], [], [22], [22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35], [0, 1, 2, 3, 4, 5, 6], [], [7], [7, 8, 9, 12, 13], [0, 1, 5], [0, 1, 2, 3, 4, 5, 6, 15], [16, 17, 18], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 15, 16, 17, 18, 19, 24, 25, 26, 31, 34, 35], [34, 35], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 30, 31, 34, 35], [29, 33], [0, 1, 2, 3, 4, 5, 6, 15, 16, 17, 18, 19, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 15, 16, 17, 18, 19], [7, 8, 9, 10, 11, 12, 13, 14, 20, 21], [7, 8, 9, 12, 13, 14], [24, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 29, 30, 31, 32, 33, 34, 35], [10, 11, 20], [8, 9, 12]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1530


open D1530
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1530
noncomputable def D1527seed1_0 := weave 24 Bench.D1527.init Bench.D1530.init
theorem D1527v0 : Verified Wide16x1.dims Wide16x1.wires D1527seed1_0 0 D1527seed1_0 := start _ _ _
def D1527x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [2, 41], [[1, 2, 41]]⟩,
  ⟨[], 1, [40, 60], [[40, 41, 60]]⟩,
  ⟨[], 1, [57, 58], [[57, 58, 60]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[4, 5, 58], [0, 2, 5]]⟩,
  ⟨[(0, 3)], 1, [50, 51], [[50, 51, 57]]⟩,
  ⟨[(3, 4)], 1, [48, 55], [[48, 50, 55]]⟩,
  ⟨[(0, 4)], 2, [3, 7], [[7, 8, 55], [3, 4, 8]]⟩,
  ⟨[(0, 5)], 1, [49, 54], [[48, 49, 54]]⟩,
  ⟨[(0, 5)], 2, [6, 11], [[10, 11, 54], [6, 7, 10]]⟩,
  ⟨[(1, 6)], 1, [38, 39], [[38, 39, 40]]⟩,
  ⟨[], 1, [35, 36], [[35, 36, 39]]⟩,
  ⟨[(3, 7)], 2, [37, 52], [[36, 37, 59], [51, 52, 59]]⟩,
  ⟨[], 1, [53, 61], [[52, 53, 61]]⟩,
  ⟨[(0, 9)], 2, [46, 47], [[44, 47, 53], [44, 46, 49]]⟩,
  ⟨[(8, 9)], 1, [45, 56], [[45, 46, 56]]⟩,
  ⟨[(1, 9)], 2, [9, 13], [[13, 14, 56], [9, 11, 14]]⟩,
  ⟨[(1, 10)], 1, [18, 19], [[18, 19, 45]]⟩,
  ⟨[(1, 10)], 2, [12, 15], [[15, 16, 19], [12, 13, 16]]⟩,
  ⟨[(1, 11)], 1, [17, 21], [[17, 18, 21]]⟩,
  ⟨[(8, 11)], 2, [20, 24], [[23, 24, 47], [20, 21, 23]]⟩,
  ⟨[(0, 12)], 1, [42, 43], [[42, 43, 61]]⟩,
  ⟨[(12, 13)], 1, [31, 32], [[31, 32, 42]]⟩,
  ⟨[(7, 13)], 2, [30, 33], [[33, 34, 37], [30, 32, 34]]⟩,
  ⟨[(0, 13), (12, 14)], 2, [22, 26], [[26, 27, 43], [22, 24, 27]]⟩,
  ⟨[(7, 13)], 2, [25, 28], [[25, 26, 29], [28, 29, 31]]⟩,
  ⟨[(0, 2), (1, 4), (2, 5), (3, 9), (4, 10), (5, 10), (6, 8), (7, 11), (8, 11), (9, 13), (10, 14), (11, 14)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [7, 8, 51], [[7, 8, 51]]⟩,
  ⟨[(0, 2)], 1, [3, 4], [[3, 4, 7]]⟩,
  ⟨[], 1, [5, 53], [[4, 5, 53]]⟩,
  ⟨[], 1, [52, 59], [[52, 53, 59]]⟩,
  ⟨[(0, 5)], 2, [54, 56], [[50, 52, 56], [50, 51, 54]]⟩,
  ⟨[(3, 5)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [41], [[1, 2, 41]]⟩,
  ⟨[(0, 5)], 2, [40], [[40, 41, 59]]⟩,
  ⟨[(1, 5)], 1, [6, 10], [[6, 8, 10]]⟩,
  ⟨[(4, 5)], 2, [11, 55], [[10, 11, 58], [54, 55, 58]]⟩,
  ⟨[(1, 6)], 1, [38, 39], [[38, 39, 40]]⟩,
  ⟨[], 1, [35, 36], [[35, 36, 39]]⟩,
  ⟨[(3, 7)], 2, [37, 57], [[36, 37, 60], [56, 57, 60]]⟩,
  ⟨[(1, 8)], 1, [47, 48], [[47, 48, 55]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 48]]⟩,
  ⟨[(5, 9)], 2, [9, 12], [[9, 11, 13], [12, 13, 16]]⟩,
  ⟨[(1, 9), (8, 10)], 2, [42, 45], [[43, 45, 57], [42, 43, 47]]⟩,
  ⟨[], 1, [44, 61], [[44, 45, 61]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 61]]⟩,
  ⟨[(7, 11)], 2, [30, 33], [[30, 32, 34], [33, 34, 37]]⟩,
  ⟨[(7, 12)], 1, [28, 29], [[28, 29, 31]]⟩,
  ⟨[(10, 12)], 2, [24, 25], [[25, 26, 44], [24, 26, 29]]⟩,
  ⟨[(9, 12)], 2, [27, 49], [[25, 27, 46], [42, 46, 49]]⟩,
  ⟨[], 1, [20, 21], [[20, 21, 49]]⟩,
  ⟨[(5, 14)], 2, [14, 17], [[17, 18, 20], [14, 15, 18]]⟩,
  ⟨[(5, 13), (12, 14)], 2, [19, 22], [[19, 21, 23], [22, 23, 27]]⟩,
  ⟨[(1, 2), (2, 4), (3, 4), (4, 8), (6, 12), (7, 13), (8, 14), (12, 13), (13, 14)], 0, [], []⟩] cnv)))))))
theorem D1527ck3 : checkChunk Wide16x1.dims Wide16x1.wires D1527x3 3 D1527seed1_0 = true := by decide +kernel
theorem D1527v3 : Verified Wide16x1.dims Wide16x1.wires D1527seed1_0 3 D1527x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1527v0 D1527ck3
def D1527x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1527x3)))))
theorem D1527ck6 : checkChunk Wide16x1.dims Wide16x1.wires D1527x6 3 D1527x3 = true := by decide +kernel
theorem D1527v6 : Verified Wide16x1.dims Wide16x1.wires D1527seed1_0 6 D1527x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1527v3 D1527ck6
def D1527x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1527x6)))))
theorem D1527ck9 : checkChunk Wide16x1.dims Wide16x1.wires D1527x9 3 D1527x6 = true := by decide +kernel
theorem D1527v9 : Verified Wide16x1.dims Wide16x1.wires D1527seed1_0 9 D1527x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1527v6 D1527ck9
def D1527x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1527x9)))))
theorem D1527ck12 : checkChunk Wide16x1.dims Wide16x1.wires D1527x12 3 D1527x9 = true := by decide +kernel
theorem D1527v12 : Verified Wide16x1.dims Wide16x1.wires D1527seed1_0 12 D1527x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1527v9 D1527ck12
def D1527x15 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1527x12)))))
theorem D1527ck15 : checkChunk Wide16x1.dims Wide16x1.wires D1527x15 3 D1527x12 = true := by decide +kernel
theorem D1527v15 : Verified Wide16x1.dims Wide16x1.wires D1527seed1_0 15 D1527x15 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1527v12 D1527ck15
theorem D1527ck16 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 1 D1527x15 = true := by decide +kernel
theorem D1527v16 : Verified Wide16x1.dims Wide16x1.wires D1527seed1_0 16 (validMask Wide16x1.dims) := chunk_verified (n:=1) Wide16x1.good Wide16x1.perm D1527v15 D1527ck16
theorem D1527split1_0 : Full gs net Bench.D1527.init 16 ∧ Full gs net Bench.D1530.init 16 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D1527v16
theorem Bench.D1527.result : Certified Bench.D1527.D1527.patch 16 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1527.program_ok routing D1527split1_0.1
#print axioms Bench.D1527.result
theorem Bench.D1530.result : Certified Bench.D1530.D1530.patch 16 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1530.program_ok routing D1527split1_0.2
#print axioms Bench.D1530.result
