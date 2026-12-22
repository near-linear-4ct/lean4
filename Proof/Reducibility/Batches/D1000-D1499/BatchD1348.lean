import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D1348
namespace D1348
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 26), (1, 2), (1, 24), (1, 26), (2, 3), (2, 24), (3, 4), (3, 24), (3, 25), (4, 5), (4, 25), (5, 6), (5, 22), (5, 25), (6, 7), (6, 21), (6, 22), (7, 8), (7, 21), (8, 9), (8, 18), (8, 21), (9, 10), (9, 17), (9, 18), (10, 11), (10, 17), (11, 12), (11, 16), (11, 17), (12, 13), (12, 16), (12, 20), (13, 14), (13, 20), (14, 15), (14, 19), (14, 20), (15, 19), (15, 23), (15, 26), (16, 17), (16, 18), (16, 20), (17, 18), (18, 19), (18, 20), (18, 21), (19, 20), (19, 21), (19, 23), (21, 22), (21, 23), (22, 23), (22, 25), (23, 24), (23, 25), (23, 26), (24, 25), (24, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [30, 31, 43], [[30, 31, 43]]⟩,
  ⟨[], 1, [44, 46], [[43, 44, 46]]⟩,
  ⟨[], 1, [25, 26], [[25, 26, 46]]⟩,
  ⟨[(1, 4)], 2, [24, 27], [[24, 25, 28], [27, 28, 31]]⟩,
  ⟨[(2, 4)], 1, [45, 48], [[44, 45, 48]]⟩,
  ⟨[], 1, [47, 50], [[47, 48, 50]]⟩,
  ⟨[(5, 6)], 1, [49, 51], [[47, 49, 51]]⟩,
  ⟨[], 1, [52, 54], [[51, 52, 54]]⟩,
  ⟨[(7, 8)], 1, [40, 41], [[40, 41, 52]]⟩,
  ⟨[(5, 9)], 2, [37, 39], [[38, 39, 50], [37, 38, 40]]⟩,
  ⟨[(4, 9)], 1, [33, 34], [[33, 34, 45]]⟩,
  ⟨[(4, 9)], 2, [32, 35], [[32, 34, 36], [35, 36, 39]]⟩,
  ⟨[(0, 9), (4, 10)], 2, [29], [[29, 30, 33]]⟩,
  ⟨[(5, 9)], 1, [42, 59], [[41, 42, 59]]⟩,
  ⟨[(7, 10)], 1, [53, 55], [[53, 54, 55]]⟩,
  ⟨[], 1, [56, 58], [[55, 56, 58]]⟩,
  ⟨[(7, 11)], 2, [60, 61], [[57, 59, 61], [57, 58, 60]]⟩,
  ⟨[(1, 11), (6, 12)], 2, [21, 23], [[21, 22, 26], [22, 23, 49]]⟩,
  ⟨[(9, 12)], 1, [2], [[1, 2, 42]]⟩,
  ⟨[(6, 11)], 2, [0, 4], [[0, 2, 5], [4, 5, 61]]⟩,
  ⟨[(10, 12)], 1, [17, 18], [[17, 18, 53]]⟩,
  ⟨[(9, 13)], 2, [16, 19], [[16, 17, 20], [19, 20, 23]]⟩,
  ⟨[(7, 12), (9, 13)], 2, [13, 15], [[13, 14, 18], [14, 15, 56]]⟩,
  ⟨[(10, 13)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(1, 13)], 2, [6, 10], [[6, 7, 9], [9, 10, 60]]⟩,
  ⟨[(10, 13)], 2, [8, 11], [[11, 12, 15], [8, 10, 12]]⟩,
  ⟨[(0, 11), (2, 10), (3, 13), (4, 14), (5, 12), (6, 7), (7, 9), (8, 9), (9, 13), (11, 12), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1227434313, 36251977, 4794697, 314223176009, 17870432585, 141641, 18761, 2375807478089, 17, 1097, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [10], [], [4], [], [2, 4], [], [], [1], [], [], [0, 1], [], [], [5], [], [7], [], [], [7, 8], [], [], [13], [], [31], [], [], [31, 32], [], [20], [], [], [21], [], [], [21, 22], [25], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [31, 32, 35], [13, 31, 32, 33, 34, 35], [20, 23], [13, 33], [13, 20, 21, 22, 23, 24, 29, 30, 31, 32, 33, 34, 35], [13, 20, 23, 30, 31, 32, 33, 34, 35], [7, 8, 14], [21, 22, 24], [7, 8, 13, 14, 20, 21, 22, 23, 24, 28, 29, 30, 31, 32, 33, 34, 35], [25, 26], [5, 9], [7, 8, 13, 14, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [5, 7, 8, 9, 13, 14, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [0, 1, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [0, 1, 5, 6, 7, 8, 9, 13, 14, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [2, 3, 4], [10, 11]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1348


open D1348
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1348
namespace Bench.D1350
namespace D1350
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 25), (1, 2), (1, 25), (1, 26), (2, 3), (2, 23), (2, 26), (3, 4), (3, 23), (4, 5), (4, 16), (4, 22), (4, 23), (5, 6), (5, 16), (6, 7), (6, 16), (6, 20), (7, 8), (7, 20), (8, 9), (8, 18), (8, 19), (8, 20), (9, 10), (9, 18), (10, 11), (10, 17), (10, 18), (11, 12), (11, 17), (12, 13), (12, 17), (12, 21), (13, 14), (13, 21), (14, 15), (14, 21), (14, 24), (15, 24), (15, 25), (16, 19), (16, 20), (16, 22), (17, 18), (17, 19), (17, 21), (18, 19), (19, 20), (19, 21), (19, 22), (21, 22), (21, 24), (22, 23), (22, 24), (23, 24), (23, 26), (24, 25), (24, 26), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 42], [[1, 2, 42]]⟩,
  ⟨[(0, 1)], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[], 1, [5, 61], [[4, 5, 61]]⟩,
  ⟨[(0, 2)], 2, [41, 60], [[59, 60, 61], [41, 42, 59]]⟩,
  ⟨[(2, 3)], 1, [38, 40], [[38, 40, 41]]⟩,
  ⟨[], 1, [39, 54], [[39, 40, 54]]⟩,
  ⟨[], 1, [53, 56], [[53, 54, 56]]⟩,
  ⟨[(2, 5)], 2, [55, 58], [[55, 56, 57], [57, 58, 60]]⟩,
  ⟨[(0, 5)], 2, [3, 7], [[3, 5, 8], [7, 8, 58]]⟩,
  ⟨[(0, 6)], 1, [13, 14], [[13, 14, 55]]⟩,
  ⟨[(0, 6)], 2, [6, 9], [[9, 10, 14], [6, 7, 10]]⟩,
  ⟨[(0, 7)], 1, [12, 45], [[12, 13, 45]]⟩,
  ⟨[(2, 7)], 2, [43, 51], [[43, 45, 52], [51, 52, 53]]⟩,
  ⟨[], 1, [47, 48], [[47, 48, 51]]⟩,
  ⟨[(8, 9)], 1, [46, 49], [[46, 47, 49]]⟩,
  ⟨[(9, 10)], 1, [29, 30], [[29, 30, 46]]⟩,
  ⟨[], 1, [26, 27], [[26, 27, 30]]⟩,
  ⟨[(9, 11)], 2, [22, 24], [[22, 23, 27], [23, 24, 49]]⟩,
  ⟨[(7, 11)], 2, [25, 44], [[24, 25, 50], [43, 44, 50]]⟩,
  ⟨[(11, 12)], 1, [20, 21], [[20, 21, 25]]⟩,
  ⟨[(11, 12)], 2, [17, 18], [[18, 19, 44], [17, 19, 21]]⟩,
  ⟨[(2, 12)], 2, [11, 15], [[15, 16, 18], [11, 12, 16]]⟩,
  ⟨[(10, 13)], 1, [28, 32], [[28, 29, 32]]⟩,
  ⟨[(8, 13)], 2, [31, 35], [[31, 32, 34], [34, 35, 48]]⟩,
  ⟨[(4, 13)], 2, [33, 36], [[36, 37, 39], [33, 35, 37]]⟩,
  ⟨[(0, 1), (1, 5), (2, 6), (3, 5), (4, 12), (5, 10), (7, 11), (8, 11), (10, 11), (11, 12), (12, 13), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4681, 609389129, 9603657, 17992265, 559689, 36848175689, 8777, 137, 1179309476425, 4, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [34], [], [], [], [24], [], [22], [], [], [], [21, 22], [], [6], [], [5, 6], [], [], [8], [], [], [], [8, 9], [], [12], [], [], [12, 14], [], [4], [], [2, 4], [], [], [1], [], [0, 1], [], [30], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [5, 6, 7, 8, 9, 10, 11], [5, 6, 7], [20], [12, 14, 15], [12, 13, 14, 15, 16], [2, 3, 4], [13], [8, 9, 10], [2, 3, 4, 12, 13, 14, 15, 16, 17], [5, 6, 7, 8, 9, 10, 11, 18, 20], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [0, 1, 29], [21, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 28, 29], [24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 33, 34], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [33, 34]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1350


open D1350
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1350
noncomputable def D1348seed1_0 := weave 24 Bench.D1348.init Bench.D1350.init
theorem D1348v0 : Verified Wide16x1.dims Wide16x1.wires D1348seed1_0 0 D1348seed1_0 := start _ _ _
def D1348x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [30, 31, 43], [[30, 31, 43]]⟩,
  ⟨[], 1, [44, 46], [[43, 44, 46]]⟩,
  ⟨[], 1, [25, 26], [[25, 26, 46]]⟩,
  ⟨[(1, 4)], 2, [24, 27], [[24, 25, 28], [27, 28, 31]]⟩,
  ⟨[(2, 4)], 1, [45, 48], [[44, 45, 48]]⟩,
  ⟨[], 1, [47, 50], [[47, 48, 50]]⟩,
  ⟨[(5, 6)], 1, [49, 51], [[47, 49, 51]]⟩,
  ⟨[], 1, [52, 54], [[51, 52, 54]]⟩,
  ⟨[(7, 8)], 1, [40, 41], [[40, 41, 52]]⟩,
  ⟨[(5, 9)], 2, [37, 39], [[38, 39, 50], [37, 38, 40]]⟩,
  ⟨[(4, 9)], 1, [33, 34], [[33, 34, 45]]⟩,
  ⟨[(4, 9)], 2, [32, 35], [[32, 34, 36], [35, 36, 39]]⟩,
  ⟨[(0, 9), (4, 10)], 2, [29], [[29, 30, 33]]⟩,
  ⟨[(5, 9)], 1, [42, 59], [[41, 42, 59]]⟩,
  ⟨[(7, 10)], 1, [53, 55], [[53, 54, 55]]⟩,
  ⟨[], 1, [56, 58], [[55, 56, 58]]⟩,
  ⟨[(7, 11)], 2, [60, 61], [[57, 59, 61], [57, 58, 60]]⟩,
  ⟨[(1, 11), (6, 12)], 2, [21, 23], [[21, 22, 26], [22, 23, 49]]⟩,
  ⟨[(9, 12)], 1, [2], [[1, 2, 42]]⟩,
  ⟨[(6, 11)], 2, [0, 4], [[0, 2, 5], [4, 5, 61]]⟩,
  ⟨[(10, 12)], 1, [17, 18], [[17, 18, 53]]⟩,
  ⟨[(9, 13)], 2, [16, 19], [[16, 17, 20], [19, 20, 23]]⟩,
  ⟨[(7, 12), (9, 13)], 2, [13, 15], [[13, 14, 18], [14, 15, 56]]⟩,
  ⟨[(10, 13)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(1, 13)], 2, [6, 10], [[6, 7, 9], [9, 10, 60]]⟩,
  ⟨[(10, 13)], 2, [8, 11], [[11, 12, 15], [8, 10, 12]]⟩,
  ⟨[(0, 11), (2, 10), (3, 13), (4, 14), (5, 12), (6, 7), (7, 9), (8, 9), (9, 13), (11, 12), (13, 14)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [2, 42], [[1, 2, 42]]⟩,
  ⟨[(0, 1)], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[], 1, [5, 61], [[4, 5, 61]]⟩,
  ⟨[(0, 2)], 2, [41, 60], [[59, 60, 61], [41, 42, 59]]⟩,
  ⟨[(2, 3)], 1, [38, 40], [[38, 40, 41]]⟩,
  ⟨[], 1, [39, 54], [[39, 40, 54]]⟩,
  ⟨[], 1, [53, 56], [[53, 54, 56]]⟩,
  ⟨[(2, 5)], 2, [55, 58], [[55, 56, 57], [57, 58, 60]]⟩,
  ⟨[(0, 5)], 2, [3, 7], [[3, 5, 8], [7, 8, 58]]⟩,
  ⟨[(0, 6)], 1, [13, 14], [[13, 14, 55]]⟩,
  ⟨[(0, 6)], 2, [6, 9], [[9, 10, 14], [6, 7, 10]]⟩,
  ⟨[(0, 7)], 1, [12, 45], [[12, 13, 45]]⟩,
  ⟨[(2, 7)], 2, [43, 51], [[43, 45, 52], [51, 52, 53]]⟩,
  ⟨[], 1, [47, 48], [[47, 48, 51]]⟩,
  ⟨[(8, 9)], 1, [46, 49], [[46, 47, 49]]⟩,
  ⟨[(9, 10)], 1, [29, 30], [[29, 30, 46]]⟩,
  ⟨[], 1, [26, 27], [[26, 27, 30]]⟩,
  ⟨[(9, 11)], 2, [22, 24], [[22, 23, 27], [23, 24, 49]]⟩,
  ⟨[(7, 11)], 2, [25, 44], [[24, 25, 50], [43, 44, 50]]⟩,
  ⟨[(11, 12)], 1, [20, 21], [[20, 21, 25]]⟩,
  ⟨[(11, 12)], 2, [17, 18], [[18, 19, 44], [17, 19, 21]]⟩,
  ⟨[(2, 12)], 2, [11, 15], [[15, 16, 18], [11, 12, 16]]⟩,
  ⟨[(10, 13)], 1, [28, 32], [[28, 29, 32]]⟩,
  ⟨[(8, 13)], 2, [31, 35], [[31, 32, 34], [34, 35, 48]]⟩,
  ⟨[(4, 13)], 2, [33, 36], [[36, 37, 39], [33, 35, 37]]⟩,
  ⟨[(0, 1), (1, 5), (2, 6), (3, 5), (4, 12), (5, 10), (7, 11), (8, 11), (10, 11), (11, 12), (12, 13), (13, 14)], 0, [], []⟩] cnv)))))))
theorem D1348ck3 : checkChunk Wide16x1.dims Wide16x1.wires D1348x3 3 D1348seed1_0 = true := by decide +kernel
theorem D1348v3 : Verified Wide16x1.dims Wide16x1.wires D1348seed1_0 3 D1348x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1348v0 D1348ck3
def D1348x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1348x3)))))
theorem D1348ck6 : checkChunk Wide16x1.dims Wide16x1.wires D1348x6 3 D1348x3 = true := by decide +kernel
theorem D1348v6 : Verified Wide16x1.dims Wide16x1.wires D1348seed1_0 6 D1348x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1348v3 D1348ck6
def D1348x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1348x6)))))
theorem D1348ck9 : checkChunk Wide16x1.dims Wide16x1.wires D1348x9 3 D1348x6 = true := by decide +kernel
theorem D1348v9 : Verified Wide16x1.dims Wide16x1.wires D1348seed1_0 9 D1348x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1348v6 D1348ck9
def D1348x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1348x9)))))
theorem D1348ck12 : checkChunk Wide16x1.dims Wide16x1.wires D1348x12 3 D1348x9 = true := by decide +kernel
theorem D1348v12 : Verified Wide16x1.dims Wide16x1.wires D1348seed1_0 12 D1348x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1348v9 D1348ck12
def D1348x15 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1348x12)))))
theorem D1348ck15 : checkChunk Wide16x1.dims Wide16x1.wires D1348x15 3 D1348x12 = true := by decide +kernel
theorem D1348v15 : Verified Wide16x1.dims Wide16x1.wires D1348seed1_0 15 D1348x15 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1348v12 D1348ck15
theorem D1348ck18 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 3 D1348x15 = true := by decide +kernel
theorem D1348v18 : Verified Wide16x1.dims Wide16x1.wires D1348seed1_0 18 (validMask Wide16x1.dims) := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1348v15 D1348ck18
theorem D1348split1_0 : Full gs net Bench.D1348.init 18 ∧ Full gs net Bench.D1350.init 18 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D1348v18
theorem Bench.D1348.result : Certified Bench.D1348.D1348.patch 18 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1348.program_ok routing D1348split1_0.1
#print axioms Bench.D1348.result
theorem Bench.D1350.result : Certified Bench.D1350.D1350.patch 18 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1350.program_ok routing D1348split1_0.2
#print axioms Bench.D1350.result
