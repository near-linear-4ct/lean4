import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D1363
namespace D1363
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 18), (1, 2), (1, 18), (1, 22), (2, 3), (2, 22), (2, 23), (3, 4), (3, 16), (3, 19), (3, 23), (4, 5), (4, 19), (5, 6), (5, 19), (5, 25), (6, 7), (6, 25), (7, 8), (7, 25), (7, 26), (8, 9), (8, 26), (9, 10), (9, 20), (9, 26), (10, 11), (10, 20), (10, 24), (11, 12), (11, 21), (11, 24), (12, 13), (12, 21), (13, 14), (13, 17), (13, 21), (14, 15), (14, 17), (15, 17), (15, 18), (16, 19), (16, 20), (16, 23), (16, 24), (16, 25), (16, 26), (17, 18), (17, 21), (17, 22), (18, 22), (19, 25), (20, 24), (20, 26), (21, 22), (21, 24), (22, 23), (22, 24), (23, 24), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 42], [[1, 2, 42]]⟩,
  ⟨[], 1, [41, 49], [[41, 42, 49]]⟩,
  ⟨[], 1, [51, 52], [[49, 51, 52]]⟩,
  ⟨[(0, 2)], 2, [0, 5], [[0, 2, 4], [4, 5, 52]]⟩,
  ⟨[(0, 3)], 1, [50, 56], [[50, 51, 56]]⟩,
  ⟨[], 1, [57, 59], [[56, 57, 59]]⟩,
  ⟨[], 1, [58, 60], [[58, 59, 60]]⟩,
  ⟨[(0, 6)], 2, [3, 8], [[7, 8, 58], [3, 5, 7]]⟩,
  ⟨[(0, 6)], 1, [45, 46], [[45, 46, 60]]⟩,
  ⟨[], 1, [44, 54], [[44, 46, 54]]⟩,
  ⟨[], 1, [29, 30], [[29, 30, 54]]⟩,
  ⟨[(4, 8)], 2, [28, 32], [[32, 33, 57], [28, 30, 33]]⟩,
  ⟨[(0, 8), (6, 9)], 2, [6, 10], [[6, 8, 12], [10, 12, 45]]⟩,
  ⟨[(4, 9)], 1, [25, 26], [[25, 26, 29]]⟩,
  ⟨[(7, 9)], 2, [27, 48], [[26, 27, 55], [44, 48, 55]]⟩,
  ⟨[], 1, [47, 61], [[47, 48, 61]]⟩,
  ⟨[(4, 11)], 2, [11, 53], [[43, 47, 53], [10, 11, 43]]⟩,
  ⟨[(3, 11)], 1, [37, 38], [[37, 38, 50]]⟩,
  ⟨[(6, 11)], 2, [31, 34], [[34, 35, 38], [31, 32, 35]]⟩,
  ⟨[(1, 11), (6, 12)], 2, [36, 39], [[39, 40, 41], [36, 37, 40]]⟩,
  ⟨[(4, 12)], 1, [21, 22], [[21, 22, 61]]⟩,
  ⟨[(12, 13)], 1, [18, 19], [[18, 19, 21]]⟩,
  ⟨[(3, 13)], 2, [15, 16], [[15, 17, 19], [16, 17, 53]]⟩,
  ⟨[(10, 13)], 2, [9, 13], [[9, 11, 14], [13, 14, 16]]⟩,
  ⟨[(9, 13), (12, 14)], 2, [20, 23], [[23, 24, 27], [20, 22, 24]]⟩,
  ⟨[(0, 2), (1, 5), (2, 8), (3, 9), (4, 12), (5, 10), (6, 9), (7, 13), (8, 14), (9, 13), (10, 14), (11, 14), (12, 13), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1097, 157078037065, 4, 2121, 76849737, 4606698057, 33, 265, 1117037129, 139849, 4497993],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [31], [], [], [27], [], [], [], [], [19], [], [2], [], [2, 3], [], [], [4], [], [4, 6], [], [], [1], [], [], [0, 1], [], [18], [], [], [], [22], [], [11], [], [], [10, 11], [], [9], [8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [14], [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 15, 16, 17], [19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 15, 16, 17, 18, 23, 24], [2, 3, 5, 13, 14], [2, 3, 4, 5, 6, 7, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33], [10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30], [31, 32], [2, 3, 5], [18, 23], [0, 1, 16], [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [21, 22], [26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28], [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25], [4, 6, 7]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1363


open D1363
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1363
namespace Bench.D1526
namespace D1526
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 26), (1, 2), (1, 20), (1, 26), (2, 3), (2, 20), (2, 22), (3, 4), (3, 21), (3, 22), (4, 5), (4, 21), (5, 6), (5, 17), (5, 21), (6, 7), (6, 16), (6, 17), (7, 8), (7, 16), (8, 9), (8, 16), (8, 19), (9, 10), (9, 18), (9, 19), (10, 11), (10, 18), (11, 12), (11, 18), (11, 25), (12, 13), (12, 25), (13, 14), (13, 23), (13, 25), (14, 15), (14, 23), (15, 23), (15, 26), (16, 17), (16, 19), (16, 24), (17, 21), (17, 24), (18, 19), (18, 24), (18, 25), (19, 24), (20, 22), (20, 23), (20, 26), (21, 22), (21, 24), (22, 23), (22, 24), (22, 25), (23, 25), (23, 26), (24, 25)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 41], [[1, 2, 41]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 53], [[4, 5, 53]]⟩,
  ⟨[(0, 2)], 2, [40, 52], [[52, 53, 60], [40, 41, 60]]⟩,
  ⟨[], 1, [51, 56], [[51, 52, 56]]⟩,
  ⟨[(0, 4)], 2, [3, 8], [[7, 8, 51], [3, 4, 7]]⟩,
  ⟨[(0, 4)], 1, [58, 59], [[56, 58, 59]]⟩,
  ⟨[(4, 5)], 1, [57, 61], [[57, 58, 61]]⟩,
  ⟨[(5, 6)], 1, [54, 55], [[54, 55, 57]]⟩,
  ⟨[(0, 7)], 2, [6, 10], [[6, 8, 11], [10, 11, 54]]⟩,
  ⟨[(4, 7)], 1, [36, 37], [[36, 37, 59]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 37]]⟩,
  ⟨[], 1, [30, 32], [[30, 32, 34]]⟩,
  ⟨[(5, 9)], 2, [31, 48], [[31, 32, 49], [48, 49, 61]]⟩,
  ⟨[(2, 9), (7, 10)], 2, [35, 38], [[38, 39, 40], [35, 36, 39]]⟩,
  ⟨[(7, 10)], 1, [47, 50], [[47, 48, 50]]⟩,
  ⟨[], 1, [43, 44], [[43, 44, 50]]⟩,
  ⟨[(0, 11)], 2, [42, 45], [[42, 44, 46], [45, 46, 55]]⟩,
  ⟨[(10, 12)], 1, [26, 27], [[26, 27, 47]]⟩,
  ⟨[(0, 12)], 2, [22, 23], [[22, 24, 27], [23, 24, 43]]⟩,
  ⟨[(0, 12), (2, 13)], 2, [25, 28], [[28, 29, 31], [25, 26, 29]]⟩,
  ⟨[(11, 13)], 1, [18, 19], [[18, 19, 42]]⟩,
  ⟨[(2, 14)], 2, [17, 20], [[20, 21, 23], [17, 18, 21]]⟩,
  ⟨[(2, 13), (10, 14)], 2, [14, 16], [[14, 15, 19], [15, 16, 45]]⟩,
  ⟨[(4, 13)], 2, [9, 12], [[9, 10, 13], [12, 13, 16]]⟩,
  ⟨[(0, 1), (1, 3), (2, 6), (3, 13), (4, 14), (5, 14), (7, 10), (8, 13), (9, 12), (10, 11), (11, 14), (12, 13)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[283209, 37449, 72503881, 17977929, 17, 1097, 265, 78690538057, 17592186327625, 4602352201, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [34], [], [29], [], [], [], [23], [], [0], [], [], [0, 1], [], [], [2], [], [5], [], [4, 5], [], [], [], [9], [], [8], [], [7, 8], [], [], [20], [], [], [20, 21], [], [17], [16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [2, 6], [4, 5, 10], [], [0, 1, 3], [2, 6, 12], [9, 11], [4, 5, 9, 10, 11, 14, 15], [7, 8, 18], [4, 5, 10, 14], [28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30], [33, 34], [23, 24], [0, 1, 2, 3, 6, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 6, 12, 13, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 23, 24, 25, 26], [20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34], [4, 5, 7, 8, 9, 10, 11, 14, 15, 18, 19]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1526


open D1526
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1526
noncomputable def D1363seed1_0 := weave 24 Bench.D1363.init Bench.D1526.init
theorem D1363v0 : Verified Wide16x1.dims Wide16x1.wires D1363seed1_0 0 D1363seed1_0 := start _ _ _
def D1363x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [2, 42], [[1, 2, 42]]⟩,
  ⟨[], 1, [41, 49], [[41, 42, 49]]⟩,
  ⟨[], 1, [51, 52], [[49, 51, 52]]⟩,
  ⟨[(0, 2)], 2, [0, 5], [[0, 2, 4], [4, 5, 52]]⟩,
  ⟨[(0, 3)], 1, [50, 56], [[50, 51, 56]]⟩,
  ⟨[], 1, [57, 59], [[56, 57, 59]]⟩,
  ⟨[], 1, [58, 60], [[58, 59, 60]]⟩,
  ⟨[(0, 6)], 2, [3, 8], [[7, 8, 58], [3, 5, 7]]⟩,
  ⟨[(0, 6)], 1, [45, 46], [[45, 46, 60]]⟩,
  ⟨[], 1, [44, 54], [[44, 46, 54]]⟩,
  ⟨[], 1, [29, 30], [[29, 30, 54]]⟩,
  ⟨[(4, 8)], 2, [28, 32], [[32, 33, 57], [28, 30, 33]]⟩,
  ⟨[(0, 8), (6, 9)], 2, [6, 10], [[6, 8, 12], [10, 12, 45]]⟩,
  ⟨[(4, 9)], 1, [25, 26], [[25, 26, 29]]⟩,
  ⟨[(7, 9)], 2, [27, 48], [[26, 27, 55], [44, 48, 55]]⟩,
  ⟨[], 1, [47, 61], [[47, 48, 61]]⟩,
  ⟨[(4, 11)], 2, [11, 53], [[43, 47, 53], [10, 11, 43]]⟩,
  ⟨[(3, 11)], 1, [37, 38], [[37, 38, 50]]⟩,
  ⟨[(6, 11)], 2, [31, 34], [[34, 35, 38], [31, 32, 35]]⟩,
  ⟨[(1, 11), (6, 12)], 2, [36, 39], [[39, 40, 41], [36, 37, 40]]⟩,
  ⟨[(4, 12)], 1, [21, 22], [[21, 22, 61]]⟩,
  ⟨[(12, 13)], 1, [18, 19], [[18, 19, 21]]⟩,
  ⟨[(3, 13)], 2, [15, 16], [[15, 17, 19], [16, 17, 53]]⟩,
  ⟨[(10, 13)], 2, [9, 13], [[9, 11, 14], [13, 14, 16]]⟩,
  ⟨[(9, 13), (12, 14)], 2, [20, 23], [[23, 24, 27], [20, 22, 24]]⟩,
  ⟨[(0, 2), (1, 5), (2, 8), (3, 9), (4, 12), (5, 10), (6, 9), (7, 13), (8, 14), (9, 13), (10, 14), (11, 14), (12, 13), (13, 14)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [2, 41], [[1, 2, 41]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 53], [[4, 5, 53]]⟩,
  ⟨[(0, 2)], 2, [40, 52], [[52, 53, 60], [40, 41, 60]]⟩,
  ⟨[], 1, [51, 56], [[51, 52, 56]]⟩,
  ⟨[(0, 4)], 2, [3, 8], [[7, 8, 51], [3, 4, 7]]⟩,
  ⟨[(0, 4)], 1, [58, 59], [[56, 58, 59]]⟩,
  ⟨[(4, 5)], 1, [57, 61], [[57, 58, 61]]⟩,
  ⟨[(5, 6)], 1, [54, 55], [[54, 55, 57]]⟩,
  ⟨[(0, 7)], 2, [6, 10], [[6, 8, 11], [10, 11, 54]]⟩,
  ⟨[(4, 7)], 1, [36, 37], [[36, 37, 59]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 37]]⟩,
  ⟨[], 1, [30, 32], [[30, 32, 34]]⟩,
  ⟨[(5, 9)], 2, [31, 48], [[31, 32, 49], [48, 49, 61]]⟩,
  ⟨[(2, 9), (7, 10)], 2, [35, 38], [[38, 39, 40], [35, 36, 39]]⟩,
  ⟨[(7, 10)], 1, [47, 50], [[47, 48, 50]]⟩,
  ⟨[], 1, [43, 44], [[43, 44, 50]]⟩,
  ⟨[(0, 11)], 2, [42, 45], [[42, 44, 46], [45, 46, 55]]⟩,
  ⟨[(10, 12)], 1, [26, 27], [[26, 27, 47]]⟩,
  ⟨[(0, 12)], 2, [22, 23], [[22, 24, 27], [23, 24, 43]]⟩,
  ⟨[(0, 12), (2, 13)], 2, [25, 28], [[28, 29, 31], [25, 26, 29]]⟩,
  ⟨[(11, 13)], 1, [18, 19], [[18, 19, 42]]⟩,
  ⟨[(2, 14)], 2, [17, 20], [[20, 21, 23], [17, 18, 21]]⟩,
  ⟨[(2, 13), (10, 14)], 2, [14, 16], [[14, 15, 19], [15, 16, 45]]⟩,
  ⟨[(4, 13)], 2, [9, 12], [[9, 10, 13], [12, 13, 16]]⟩,
  ⟨[(0, 1), (1, 3), (2, 6), (3, 13), (4, 14), (5, 14), (7, 10), (8, 13), (9, 12), (10, 11), (11, 14), (12, 13)], 0, [], []⟩] cnv)))))))
theorem D1363ck3 : checkChunk Wide16x1.dims Wide16x1.wires D1363x3 3 D1363seed1_0 = true := by decide +kernel
theorem D1363v3 : Verified Wide16x1.dims Wide16x1.wires D1363seed1_0 3 D1363x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1363v0 D1363ck3
def D1363x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1363x3)))))
theorem D1363ck6 : checkChunk Wide16x1.dims Wide16x1.wires D1363x6 3 D1363x3 = true := by decide +kernel
theorem D1363v6 : Verified Wide16x1.dims Wide16x1.wires D1363seed1_0 6 D1363x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1363v3 D1363ck6
def D1363x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1363x6)))))
theorem D1363ck9 : checkChunk Wide16x1.dims Wide16x1.wires D1363x9 3 D1363x6 = true := by decide +kernel
theorem D1363v9 : Verified Wide16x1.dims Wide16x1.wires D1363seed1_0 9 D1363x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1363v6 D1363ck9
def D1363x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1363x9)))))
theorem D1363ck12 : checkChunk Wide16x1.dims Wide16x1.wires D1363x12 3 D1363x9 = true := by decide +kernel
theorem D1363v12 : Verified Wide16x1.dims Wide16x1.wires D1363seed1_0 12 D1363x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1363v9 D1363ck12
def D1363x15 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D1363x12)))))
theorem D1363ck15 : checkChunk Wide16x1.dims Wide16x1.wires D1363x15 3 D1363x12 = true := by decide +kernel
theorem D1363v15 : Verified Wide16x1.dims Wide16x1.wires D1363seed1_0 15 D1363x15 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D1363v12 D1363ck15
theorem D1363ck16 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 1 D1363x15 = true := by decide +kernel
theorem D1363v16 : Verified Wide16x1.dims Wide16x1.wires D1363seed1_0 16 (validMask Wide16x1.dims) := chunk_verified (n:=1) Wide16x1.good Wide16x1.perm D1363v15 D1363ck16
theorem D1363split1_0 : Full gs net Bench.D1363.init 16 ∧ Full gs net Bench.D1526.init 16 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D1363v16
theorem Bench.D1363.result : Certified Bench.D1363.D1363.patch 16 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1363.program_ok routing D1363split1_0.1
#print axioms Bench.D1363.result
theorem Bench.D1526.result : Certified Bench.D1526.D1526.patch 16 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1526.program_ok routing D1363split1_0.2
#print axioms Bench.D1526.result
