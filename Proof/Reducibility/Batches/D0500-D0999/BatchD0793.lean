import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D0793
namespace D0793
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 26), (1, 2), (1, 19), (1, 26), (2, 3), (2, 19), (3, 4), (3, 19), (3, 24), (4, 5), (4, 24), (5, 6), (5, 17), (5, 18), (5, 24), (6, 7), (6, 18), (7, 8), (7, 16), (7, 18), (8, 9), (8, 16), (9, 10), (9, 16), (9, 25), (10, 11), (10, 25), (11, 12), (11, 23), (11, 25), (12, 13), (12, 20), (12, 22), (12, 23), (13, 14), (13, 22), (14, 15), (14, 21), (14, 22), (15, 21), (15, 26), (16, 17), (16, 18), (16, 25), (17, 18), (17, 23), (17, 24), (17, 25), (19, 20), (19, 24), (19, 26), (20, 21), (20, 22), (20, 23), (20, 24), (20, 26), (21, 22), (21, 26), (23, 24), (23, 25)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 42], [[1, 2, 42]]⟩,
  ⟨[], 1, [41, 59], [[41, 42, 59]]⟩,
  ⟨[], 1, [53, 57], [[53, 57, 59]]⟩,
  ⟨[(0, 3)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 3)], 2, [4, 50], [[50, 52, 57], [4, 5, 52]]⟩,
  ⟨[(2, 4)], 1, [54, 58], [[53, 54, 58]]⟩,
  ⟨[(1, 4)], 2, [38, 40], [[38, 39, 41], [39, 40, 58]]⟩,
  ⟨[], 1, [36, 37], [[36, 37, 40]]⟩,
  ⟨[(1, 5)], 2, [32, 33], [[32, 34, 37], [33, 34, 54]]⟩,
  ⟨[], 1, [35, 55], [[33, 35, 55]]⟩,
  ⟨[(2, 6)], 2, [51, 60], [[50, 51, 56], [55, 56, 60]]⟩,
  ⟨[(6, 7)], 1, [9, 10], [[9, 10, 51]]⟩,
  ⟨[(3, 8)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(6, 8)], 1, [47, 48], [[47, 48, 60]]⟩,
  ⟨[(8, 9)], 1, [49, 61], [[47, 49, 61]]⟩,
  ⟨[(2, 9)], 2, [29, 31], [[30, 31, 61], [29, 30, 35]]⟩,
  ⟨[], 1, [27, 28], [[27, 28, 31]]⟩,
  ⟨[(2, 11)], 1, [43, 45], [[43, 45, 49]]⟩,
  ⟨[(2, 11)], 2, [24, 25], [[24, 26, 28], [25, 26, 45]]⟩,
  ⟨[(8, 12)], 1, [14, 16], [[14, 16, 48]]⟩,
  ⟨[(2, 13)], 2, [15, 44], [[14, 15, 46], [43, 44, 46]]⟩,
  ⟨[(8, 13)], 1, [22, 23], [[22, 23, 25]]⟩,
  ⟨[(8, 13)], 2, [19, 21], [[19, 20, 23], [20, 21, 44]]⟩,
  ⟨[(2, 13), (3, 14)], 2, [8, 11], [[11, 12, 16], [8, 10, 12]]⟩,
  ⟨[(3, 13), (12, 14)], 2, [13, 17], [[17, 18, 21], [13, 15, 18]]⟩,
  ⟨[(1, 7), (2, 6), (4, 12), (5, 13), (6, 14), (7, 14), (9, 11), (12, 13), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1190217, 18761, 35145, 17, 9282660681, 623462984009, 17872595273, 1229597001, 1097, 71969097, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [32], [], [19], [], [18, 19], [], [], [3], [], [], [], [2, 3], [], [1], [], [], [0, 1], [], [4], [], [4, 6], [], [], [10], [], [], [10, 13], [], [], [], [15], [], [24], [], [], [24, 26], [27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [0, 1, 5, 7, 8], [0, 1, 5], [4, 6, 11], [7], [0, 1, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16], [2, 3, 9], [0, 1, 4, 5, 6, 7, 8, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [18, 19, 20], [31, 32], [24, 25, 26, 28, 29], [25], [15, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 30, 31, 32], [24, 26, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17], [10, 13, 14]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0793


open D0793
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0793
namespace Bench.D0796
namespace D0796
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 26), (1, 2), (1, 22), (1, 26), (2, 3), (2, 20), (2, 22), (3, 4), (3, 20), (3, 23), (3, 25), (4, 5), (4, 25), (5, 6), (5, 17), (5, 25), (6, 7), (6, 17), (7, 8), (7, 17), (7, 21), (8, 9), (8, 21), (9, 10), (9, 16), (9, 21), (10, 11), (10, 16), (10, 24), (11, 12), (11, 19), (11, 24), (12, 13), (12, 19), (13, 14), (13, 18), (13, 19), (14, 15), (14, 18), (15, 18), (15, 26), (16, 20), (16, 21), (16, 23), (16, 24), (17, 21), (17, 23), (17, 25), (18, 19), (18, 22), (18, 26), (19, 20), (19, 22), (19, 24), (20, 22), (20, 23), (20, 24), (21, 23), (22, 26), (23, 25)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 42], [[1, 2, 42]]⟩,
  ⟨[], 1, [41, 52], [[41, 42, 52]]⟩,
  ⟨[], 1, [51, 60], [[51, 52, 60]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[4, 5, 60], [0, 2, 5]]⟩,
  ⟨[(0, 3)], 1, [50, 54], [[50, 51, 54]]⟩,
  ⟨[(0, 4)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(0, 4)], 2, [7, 53], [[7, 8, 56], [53, 54, 56]]⟩,
  ⟨[], 0, [44, 45, 59], [[44, 45, 59]]⟩,
  ⟨[], 1, [47, 48], [[47, 48, 59]]⟩,
  ⟨[(8, 9)], 1, [21, 22], [[21, 22, 47]]⟩,
  ⟨[], 1, [20, 24], [[20, 22, 24]]⟩,
  ⟨[(6, 10)], 2, [23, 26], [[23, 24, 27], [26, 27, 44]]⟩,
  ⟨[(8, 11)], 1, [49, 61], [[48, 49, 61]]⟩,
  ⟨[], 1, [11, 12], [[11, 12, 61]]⟩,
  ⟨[(4, 13)], 2, [6, 57], [[6, 7, 10], [10, 11, 57]]⟩,
  ⟨[(7, 12)], 2, [43], [[43, 45, 57]]⟩,
  ⟨[(5, 11)], 2, [46, 55], [[53, 55, 58], [43, 46, 58]]⟩,
  ⟨[(8, 12)], 2, [25, 30], [[25, 26, 29], [29, 30, 46]]⟩,
  ⟨[(9, 12)], 1, [18, 19], [[18, 19, 21]]⟩,
  ⟨[(5, 12)], 2, [15, 17], [[15, 16, 19], [16, 17, 49]]⟩,
  ⟨[(8, 12), (9, 13)], 2, [28, 32], [[32, 33, 55], [28, 30, 33]]⟩,
  ⟨[(4, 12), (9, 13)], 2, [9, 13], [[13, 14, 17], [9, 12, 14]]⟩,
  ⟨[(9, 13)], 1, [31, 35], [[31, 32, 35]]⟩,
  ⟨[(3, 13)], 2, [34, 37], [[34, 35, 38], [37, 38, 50]]⟩,
  ⟨[(1, 13)], 2, [36, 39], [[39, 40, 41], [36, 37, 40]]⟩,
  ⟨[(0, 2), (1, 2), (2, 7), (3, 12), (4, 9), (5, 8), (6, 8), (7, 8), (8, 10), (9, 11), (10, 11), (11, 12)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[76849737, 74313, 157078037065, 4606698057, 137, 4497993, 17, 2121, 1117037129, 4169, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [32], [], [], [29], [], [17], [], [], [], [6], [], [], [5, 6], [], [9], [], [9, 11], [], [], [23], [], [], [21, 23], [], [12], [], [], [], [8], [], [4], [], [], [2, 4], [], [1], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [5, 6, 9, 10, 11, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [21, 22, 23], [5, 6, 9, 10, 11, 19, 20, 21, 22, 23, 24, 25, 26], [12, 13], [9, 11, 24], [5, 6, 10, 19, 20], [5, 6, 10], [2, 3, 4], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [7, 8], [27, 29], [17, 18], [5, 6, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [5, 6, 9, 10, 11, 19, 20, 24, 25], [31, 32], [19]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0796


open D0796
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0796
noncomputable def D0793seed1_0 := weave 24 Bench.D0793.init Bench.D0796.init
theorem D0793v0 : Verified Wide16x1.dims Wide16x1.wires D0793seed1_0 0 D0793seed1_0 := start _ _ _
def D0793x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [2, 42], [[1, 2, 42]]⟩,
  ⟨[], 1, [41, 59], [[41, 42, 59]]⟩,
  ⟨[], 1, [53, 57], [[53, 57, 59]]⟩,
  ⟨[(0, 3)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 3)], 2, [4, 50], [[50, 52, 57], [4, 5, 52]]⟩,
  ⟨[(2, 4)], 1, [54, 58], [[53, 54, 58]]⟩,
  ⟨[(1, 4)], 2, [38, 40], [[38, 39, 41], [39, 40, 58]]⟩,
  ⟨[], 1, [36, 37], [[36, 37, 40]]⟩,
  ⟨[(1, 5)], 2, [32, 33], [[32, 34, 37], [33, 34, 54]]⟩,
  ⟨[], 1, [35, 55], [[33, 35, 55]]⟩,
  ⟨[(2, 6)], 2, [51, 60], [[50, 51, 56], [55, 56, 60]]⟩,
  ⟨[(6, 7)], 1, [9, 10], [[9, 10, 51]]⟩,
  ⟨[(3, 8)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(6, 8)], 1, [47, 48], [[47, 48, 60]]⟩,
  ⟨[(8, 9)], 1, [49, 61], [[47, 49, 61]]⟩,
  ⟨[(2, 9)], 2, [29, 31], [[30, 31, 61], [29, 30, 35]]⟩,
  ⟨[], 1, [27, 28], [[27, 28, 31]]⟩,
  ⟨[(2, 11)], 1, [43, 45], [[43, 45, 49]]⟩,
  ⟨[(2, 11)], 2, [24, 25], [[24, 26, 28], [25, 26, 45]]⟩,
  ⟨[(8, 12)], 1, [14, 16], [[14, 16, 48]]⟩,
  ⟨[(2, 13)], 2, [15, 44], [[14, 15, 46], [43, 44, 46]]⟩,
  ⟨[(8, 13)], 1, [22, 23], [[22, 23, 25]]⟩,
  ⟨[(8, 13)], 2, [19, 21], [[19, 20, 23], [20, 21, 44]]⟩,
  ⟨[(2, 13), (3, 14)], 2, [8, 11], [[11, 12, 16], [8, 10, 12]]⟩,
  ⟨[(3, 13), (12, 14)], 2, [13, 17], [[17, 18, 21], [13, 15, 18]]⟩,
  ⟨[(1, 7), (2, 6), (4, 12), (5, 13), (6, 14), (7, 14), (9, 11), (12, 13), (13, 14)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [2, 42], [[1, 2, 42]]⟩,
  ⟨[], 1, [41, 52], [[41, 42, 52]]⟩,
  ⟨[], 1, [51, 60], [[51, 52, 60]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[4, 5, 60], [0, 2, 5]]⟩,
  ⟨[(0, 3)], 1, [50, 54], [[50, 51, 54]]⟩,
  ⟨[(0, 4)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(0, 4)], 2, [7, 53], [[7, 8, 56], [53, 54, 56]]⟩,
  ⟨[], 0, [44, 45, 59], [[44, 45, 59]]⟩,
  ⟨[], 1, [47, 48], [[47, 48, 59]]⟩,
  ⟨[(8, 9)], 1, [21, 22], [[21, 22, 47]]⟩,
  ⟨[], 1, [20, 24], [[20, 22, 24]]⟩,
  ⟨[(6, 10)], 2, [23, 26], [[23, 24, 27], [26, 27, 44]]⟩,
  ⟨[(8, 11)], 1, [49, 61], [[48, 49, 61]]⟩,
  ⟨[], 1, [11, 12], [[11, 12, 61]]⟩,
  ⟨[(4, 13)], 2, [6, 57], [[6, 7, 10], [10, 11, 57]]⟩,
  ⟨[(7, 12)], 2, [43], [[43, 45, 57]]⟩,
  ⟨[(5, 11)], 2, [46, 55], [[53, 55, 58], [43, 46, 58]]⟩,
  ⟨[(8, 12)], 2, [25, 30], [[25, 26, 29], [29, 30, 46]]⟩,
  ⟨[(9, 12)], 1, [18, 19], [[18, 19, 21]]⟩,
  ⟨[(5, 12)], 2, [15, 17], [[15, 16, 19], [16, 17, 49]]⟩,
  ⟨[(8, 12), (9, 13)], 2, [28, 32], [[32, 33, 55], [28, 30, 33]]⟩,
  ⟨[(4, 12), (9, 13)], 2, [9, 13], [[13, 14, 17], [9, 12, 14]]⟩,
  ⟨[(9, 13)], 1, [31, 35], [[31, 32, 35]]⟩,
  ⟨[(3, 13)], 2, [34, 37], [[34, 35, 38], [37, 38, 50]]⟩,
  ⟨[(1, 13)], 2, [36, 39], [[39, 40, 41], [36, 37, 40]]⟩,
  ⟨[(0, 2), (1, 2), (2, 7), (3, 12), (4, 9), (5, 8), (6, 8), (7, 8), (8, 10), (9, 11), (10, 11), (11, 12)], 0, [], []⟩] cnv)))))))
theorem D0793ck3 : checkChunk Wide16x1.dims Wide16x1.wires D0793x3 3 D0793seed1_0 = true := by decide +kernel
theorem D0793v3 : Verified Wide16x1.dims Wide16x1.wires D0793seed1_0 3 D0793x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D0793v0 D0793ck3
def D0793x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D0793x3)))))
theorem D0793ck6 : checkChunk Wide16x1.dims Wide16x1.wires D0793x6 3 D0793x3 = true := by decide +kernel
theorem D0793v6 : Verified Wide16x1.dims Wide16x1.wires D0793seed1_0 6 D0793x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D0793v3 D0793ck6
def D0793x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D0793x6)))))
theorem D0793ck9 : checkChunk Wide16x1.dims Wide16x1.wires D0793x9 3 D0793x6 = true := by decide +kernel
theorem D0793v9 : Verified Wide16x1.dims Wide16x1.wires D0793seed1_0 9 D0793x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D0793v6 D0793ck9
def D0793x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D0793x9)))))
theorem D0793ck12 : checkChunk Wide16x1.dims Wide16x1.wires D0793x12 3 D0793x9 = true := by decide +kernel
theorem D0793v12 : Verified Wide16x1.dims Wide16x1.wires D0793seed1_0 12 D0793x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D0793v9 D0793ck12
theorem D0793ck15 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 3 D0793x12 = true := by decide +kernel
theorem D0793v15 : Verified Wide16x1.dims Wide16x1.wires D0793seed1_0 15 (validMask Wide16x1.dims) := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D0793v12 D0793ck15
theorem D0793split1_0 : Full gs net Bench.D0793.init 15 ∧ Full gs net Bench.D0796.init 15 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D0793v15
theorem Bench.D0793.result : Certified Bench.D0793.D0793.patch 15 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0793.program_ok routing D0793split1_0.1
#print axioms Bench.D0793.result
theorem Bench.D0796.result : Certified Bench.D0796.D0796.patch 15 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0796.program_ok routing D0793split1_0.2
#print axioms Bench.D0796.result
