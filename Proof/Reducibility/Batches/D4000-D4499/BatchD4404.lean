import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D4404
namespace D4404
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 22), (1, 2), (1, 22), (1, 24), (2, 3), (2, 24), (3, 4), (3, 24), (3, 25), (4, 5), (4, 25), (5, 6), (5, 19), (5, 20), (5, 25), (6, 7), (6, 20), (7, 8), (7, 16), (7, 20), (7, 21), (8, 9), (8, 21), (9, 10), (9, 21), (9, 26), (10, 11), (10, 26), (11, 12), (11, 23), (11, 26), (12, 13), (12, 17), (12, 23), (13, 14), (13, 16), (13, 17), (13, 18), (14, 15), (14, 18), (15, 18), (15, 22), (16, 17), (16, 18), (16, 19), (16, 20), (16, 21), (17, 21), (17, 23), (18, 19), (18, 22), (19, 20), (19, 22), (19, 24), (19, 25), (21, 23), (21, 26), (22, 24), (23, 26), (24, 25)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [37, 38, 44], [[37, 38, 44]]⟩,
  ⟨[(1, 2)], 1, [33, 34], [[33, 34, 38]]⟩,
  ⟨[(1, 3)], 1, [48, 49], [[44, 48, 49]]⟩,
  ⟨[(1, 3)], 2, [35, 57], [[49, 50, 57], [34, 35, 50]]⟩,
  ⟨[(0, 4)], 1, [39, 45], [[37, 39, 45]]⟩,
  ⟨[], 1, [46, 51], [[45, 46, 51]]⟩,
  ⟨[], 1, [52, 54], [[51, 52, 54]]⟩,
  ⟨[(6, 7)], 1, [42, 43], [[42, 43, 52]]⟩,
  ⟨[], 1, [2], [[1, 2, 43]]⟩,
  ⟨[], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[(6, 8)], 2, [5, 55], [[4, 5, 59], [54, 55, 59]]⟩,
  ⟨[(3, 9)], 1, [30, 31], [[30, 31, 35]]⟩,
  ⟨[(0, 9)], 2, [32, 58], [[31, 32, 60], [57, 58, 60]]⟩,
  ⟨[(5, 10)], 1, [47, 53], [[46, 47, 53]]⟩,
  ⟨[(1, 11)], 2, [21, 22], [[20, 21, 47], [20, 22, 48]]⟩,
  ⟨[(8, 11)], 1, [3, 7], [[3, 5, 7]]⟩,
  ⟨[], 1, [6, 9], [[6, 7, 9]]⟩,
  ⟨[(3, 12)], 2, [10, 56], [[9, 10, 61], [55, 56, 61]]⟩,
  ⟨[(1, 12)], 2, [15, 16], [[14, 16, 56], [14, 15, 53]]⟩,
  ⟨[(10, 13)], 2, [13, 17], [[17, 18, 21], [13, 15, 18]]⟩,
  ⟨[(4, 12), (7, 13)], 2, [36, 40], [[36, 39, 41], [40, 41, 42]]⟩,
  ⟨[(1, 12), (10, 13)], 2, [8, 11], [[8, 10, 12], [11, 12, 16]]⟩,
  ⟨[(8, 13)], 1, [19, 24], [[19, 22, 24]]⟩,
  ⟨[(5, 13)], 2, [23, 27], [[23, 24, 26], [26, 27, 58]]⟩,
  ⟨[(9, 13)], 2, [25, 28], [[25, 27, 29], [28, 29, 32]]⟩,
  ⟨[(0, 6), (1, 11), (2, 3), (3, 12), (4, 8), (5, 8), (6, 7), (7, 8), (8, 9), (9, 13), (10, 14), (11, 13)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1190217, 18564655433, 559730534729, 18761, 35145, 4335945, 4, 2458528073, 33, 1097, 143272265],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [25], [], [], [16], [], [15, 16], [], [], [5], [], [], [], [5, 6], [], [10], [], [], [9, 10], [], [], [4], [], [2, 4], [], [], [0], [], [], [0, 1], [], [], [22], [], [0, 1, 2, 3, 4, 18, 20, 21, 22, 31, 32, 33, 34, 35], [34], [], [], [7], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35], [0, 1, 2, 3, 4, 18, 20, 21, 22, 31, 32, 33], [0, 1, 2, 3, 4, 18, 20, 21, 22, 30, 31, 32, 33, 34, 35], [9, 10, 12, 17, 19], [9, 10, 17], [18], [0, 1, 2, 3, 4, 20, 21, 22, 31, 32], [22, 32], [0, 1, 2, 3, 4, 9, 10, 12, 17, 18, 19, 20, 21, 22, 29, 30, 31, 32, 33, 34, 35], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 31, 32, 33, 34, 35], [12], [5, 6, 11, 13, 14, 15, 16, 23, 24, 25], [5, 6, 11, 13, 14, 15, 16], [5, 6, 11], [0, 1, 2, 3, 4, 20, 21], [2, 3, 4], [23, 25], [0, 1, 20], [13, 15, 16]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4404


open D4404
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D4404
namespace Bench.D6133
namespace D6133
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 24), (0, 25), (1, 2), (1, 25), (2, 3), (2, 25), (2, 26), (3, 4), (3, 26), (4, 5), (4, 20), (4, 21), (4, 26), (5, 6), (5, 21), (5, 22), (6, 7), (6, 22), (7, 8), (7, 16), (7, 17), (7, 22), (8, 9), (8, 17), (8, 18), (9, 10), (9, 18), (10, 11), (10, 18), (10, 19), (11, 12), (11, 19), (12, 13), (12, 16), (12, 19), (12, 23), (13, 14), (13, 23), (14, 15), (14, 23), (14, 24), (15, 24), (16, 17), (16, 19), (16, 20), (16, 21), (16, 22), (16, 23), (17, 18), (17, 19), (18, 19), (20, 21), (20, 23), (20, 24), (20, 25), (20, 26), (21, 22), (23, 24), (24, 25), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [35, 37, 49], [[35, 37, 49]]⟩,
  ⟨[(1, 2)], 1, [34, 39], [[34, 37, 39]]⟩,
  ⟨[], 1, [38, 41], [[38, 39, 41]]⟩,
  ⟨[], 1, [42, 59], [[41, 42, 59]]⟩,
  ⟨[(1, 4)], 2, [46, 55], [[54, 55, 59], [46, 49, 54]]⟩,
  ⟨[], 1, [56, 60], [[55, 56, 60]]⟩,
  ⟨[], 1, [2, 3], [[2, 3, 60]]⟩,
  ⟨[(6, 7)], 1, [43], [[1, 2, 43]]⟩,
  ⟨[(1, 6)], 2, [40], [[40, 42, 43]]⟩,
  ⟨[(4, 6)], 1, [47, 53], [[46, 47, 53]]⟩,
  ⟨[], 1, [12, 13], [[12, 13, 53]]⟩,
  ⟨[(5, 8)], 2, [14, 61], [[56, 57, 61], [12, 14, 57]]⟩,
  ⟨[(6, 8)], 1, [48, 58], [[47, 48, 58]]⟩,
  ⟨[(5, 8)], 2, [11, 17], [[16, 17, 58], [11, 13, 16]]⟩,
  ⟨[], 1, [15, 19], [[15, 17, 19]]⟩,
  ⟨[(5, 9)], 2, [18, 21], [[21, 23, 48], [18, 19, 23]]⟩,
  ⟨[(6, 10)], 1, [7, 8], [[7, 8, 61]]⟩,
  ⟨[(7, 10)], 2, [6, 9], [[6, 8, 10], [9, 10, 14]]⟩,
  ⟨[(0, 11)], 1, [36, 45], [[35, 36, 45]]⟩,
  ⟨[(6, 11)], 2, [22, 51], [[44, 45, 51], [21, 22, 44]]⟩,
  ⟨[(1, 11), (7, 12)], 2, [0, 4], [[4, 5, 7], [0, 3, 5]]⟩,
  ⟨[(7, 12)], 1, [50, 52], [[50, 51, 52]]⟩,
  ⟨[(1, 13)], 2, [20, 26], [[25, 26, 50], [20, 22, 25]]⟩,
  ⟨[(1, 13)], 1, [30, 31], [[30, 31, 52]]⟩,
  ⟨[(6, 13)], 2, [29, 32], [[32, 33, 36], [29, 31, 33]]⟩,
  ⟨[(1, 13), (6, 14)], 2, [24, 27], [[27, 28, 30], [24, 26, 28]]⟩,
  ⟨[(0, 11), (1, 7), (2, 10), (3, 11), (4, 8), (6, 9), (7, 12), (8, 13), (9, 14), (10, 12), (11, 14), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2394705, 4491857, 68454993, 2299824721, 4689, 8785, 133713, 142423132753, 4, 8, 273],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [9], [], [8, 9], [], [], [13], [], [], [], [13, 14], [], [20], [], [], [18], [], [], [], [17, 18], [], [6], [], [], [1], [], [0, 1], [], [], [3], [], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12], [2, 3], [], [], [34], [], [33, 34], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 31, 32, 33, 34, 35], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35], [11], [0, 1, 4, 5, 6, 7, 10, 11], [16, 17, 18, 19, 20, 21, 24, 25], [16, 17, 18, 19, 20, 21], [16, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 35], [5, 6], [0, 1, 4, 5, 6, 7], [0, 1, 4], [24], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 16, 17, 18, 19, 20, 21, 24, 25, 31, 35], [8, 9, 13, 14, 15, 22, 23, 28, 29], [8, 9, 13, 14, 15, 22, 23], [13, 14, 23], [19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 31, 35], [28], [8, 9, 15]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D6133


open D6133
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D6133
noncomputable def D4404seed1_0 := weave 24 Bench.D4404.init Bench.D6133.init
theorem D4404v0 : Verified Wide16x1.dims Wide16x1.wires D4404seed1_0 0 D4404seed1_0 := start _ _ _
def D4404x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [37, 38, 44], [[37, 38, 44]]⟩,
  ⟨[(1, 2)], 1, [33, 34], [[33, 34, 38]]⟩,
  ⟨[(1, 3)], 1, [48, 49], [[44, 48, 49]]⟩,
  ⟨[(1, 3)], 2, [35, 57], [[49, 50, 57], [34, 35, 50]]⟩,
  ⟨[(0, 4)], 1, [39, 45], [[37, 39, 45]]⟩,
  ⟨[], 1, [46, 51], [[45, 46, 51]]⟩,
  ⟨[], 1, [52, 54], [[51, 52, 54]]⟩,
  ⟨[(6, 7)], 1, [42, 43], [[42, 43, 52]]⟩,
  ⟨[], 1, [2], [[1, 2, 43]]⟩,
  ⟨[], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[(6, 8)], 2, [5, 55], [[4, 5, 59], [54, 55, 59]]⟩,
  ⟨[(3, 9)], 1, [30, 31], [[30, 31, 35]]⟩,
  ⟨[(0, 9)], 2, [32, 58], [[31, 32, 60], [57, 58, 60]]⟩,
  ⟨[(5, 10)], 1, [47, 53], [[46, 47, 53]]⟩,
  ⟨[(1, 11)], 2, [21, 22], [[20, 21, 47], [20, 22, 48]]⟩,
  ⟨[(8, 11)], 1, [3, 7], [[3, 5, 7]]⟩,
  ⟨[], 1, [6, 9], [[6, 7, 9]]⟩,
  ⟨[(3, 12)], 2, [10, 56], [[9, 10, 61], [55, 56, 61]]⟩,
  ⟨[(1, 12)], 2, [15, 16], [[14, 16, 56], [14, 15, 53]]⟩,
  ⟨[(10, 13)], 2, [13, 17], [[17, 18, 21], [13, 15, 18]]⟩,
  ⟨[(4, 12), (7, 13)], 2, [36, 40], [[36, 39, 41], [40, 41, 42]]⟩,
  ⟨[(1, 12), (10, 13)], 2, [8, 11], [[8, 10, 12], [11, 12, 16]]⟩,
  ⟨[(8, 13)], 1, [19, 24], [[19, 22, 24]]⟩,
  ⟨[(5, 13)], 2, [23, 27], [[23, 24, 26], [26, 27, 58]]⟩,
  ⟨[(9, 13)], 2, [25, 28], [[25, 27, 29], [28, 29, 32]]⟩,
  ⟨[(0, 6), (1, 11), (2, 3), (3, 12), (4, 8), (5, 8), (6, 7), (7, 8), (8, 9), (9, 13), (10, 14), (11, 13)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [35, 37, 49], [[35, 37, 49]]⟩,
  ⟨[(1, 2)], 1, [34, 39], [[34, 37, 39]]⟩,
  ⟨[], 1, [38, 41], [[38, 39, 41]]⟩,
  ⟨[], 1, [42, 59], [[41, 42, 59]]⟩,
  ⟨[(1, 4)], 2, [46, 55], [[54, 55, 59], [46, 49, 54]]⟩,
  ⟨[], 1, [56, 60], [[55, 56, 60]]⟩,
  ⟨[], 1, [2, 3], [[2, 3, 60]]⟩,
  ⟨[(6, 7)], 1, [43], [[1, 2, 43]]⟩,
  ⟨[(1, 6)], 2, [40], [[40, 42, 43]]⟩,
  ⟨[(4, 6)], 1, [47, 53], [[46, 47, 53]]⟩,
  ⟨[], 1, [12, 13], [[12, 13, 53]]⟩,
  ⟨[(5, 8)], 2, [14, 61], [[56, 57, 61], [12, 14, 57]]⟩,
  ⟨[(6, 8)], 1, [48, 58], [[47, 48, 58]]⟩,
  ⟨[(5, 8)], 2, [11, 17], [[16, 17, 58], [11, 13, 16]]⟩,
  ⟨[], 1, [15, 19], [[15, 17, 19]]⟩,
  ⟨[(5, 9)], 2, [18, 21], [[21, 23, 48], [18, 19, 23]]⟩,
  ⟨[(6, 10)], 1, [7, 8], [[7, 8, 61]]⟩,
  ⟨[(7, 10)], 2, [6, 9], [[6, 8, 10], [9, 10, 14]]⟩,
  ⟨[(0, 11)], 1, [36, 45], [[35, 36, 45]]⟩,
  ⟨[(6, 11)], 2, [22, 51], [[44, 45, 51], [21, 22, 44]]⟩,
  ⟨[(1, 11), (7, 12)], 2, [0, 4], [[4, 5, 7], [0, 3, 5]]⟩,
  ⟨[(7, 12)], 1, [50, 52], [[50, 51, 52]]⟩,
  ⟨[(1, 13)], 2, [20, 26], [[25, 26, 50], [20, 22, 25]]⟩,
  ⟨[(1, 13)], 1, [30, 31], [[30, 31, 52]]⟩,
  ⟨[(6, 13)], 2, [29, 32], [[32, 33, 36], [29, 31, 33]]⟩,
  ⟨[(1, 13), (6, 14)], 2, [24, 27], [[27, 28, 30], [24, 26, 28]]⟩,
  ⟨[(0, 11), (1, 7), (2, 10), (3, 11), (4, 8), (6, 9), (7, 12), (8, 13), (9, 14), (10, 12), (11, 14), (13, 14)], 0, [], []⟩] cnv)))))))
theorem D4404ck3 : checkChunk Wide16x1.dims Wide16x1.wires D4404x3 3 D4404seed1_0 = true := by decide +kernel
theorem D4404v3 : Verified Wide16x1.dims Wide16x1.wires D4404seed1_0 3 D4404x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4404v0 D4404ck3
def D4404x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D4404x3)))))
theorem D4404ck6 : checkChunk Wide16x1.dims Wide16x1.wires D4404x6 3 D4404x3 = true := by decide +kernel
theorem D4404v6 : Verified Wide16x1.dims Wide16x1.wires D4404seed1_0 6 D4404x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4404v3 D4404ck6
def D4404x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D4404x6)))))
theorem D4404ck9 : checkChunk Wide16x1.dims Wide16x1.wires D4404x9 3 D4404x6 = true := by decide +kernel
theorem D4404v9 : Verified Wide16x1.dims Wide16x1.wires D4404seed1_0 9 D4404x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4404v6 D4404ck9
def D4404x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D4404x9)))))
theorem D4404ck12 : checkChunk Wide16x1.dims Wide16x1.wires D4404x12 3 D4404x9 = true := by decide +kernel
theorem D4404v12 : Verified Wide16x1.dims Wide16x1.wires D4404seed1_0 12 D4404x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4404v9 D4404ck12
def D4404x15 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D4404x12)))))
theorem D4404ck15 : checkChunk Wide16x1.dims Wide16x1.wires D4404x15 3 D4404x12 = true := by decide +kernel
theorem D4404v15 : Verified Wide16x1.dims Wide16x1.wires D4404seed1_0 15 D4404x15 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4404v12 D4404ck15
def D4404x18 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D4404x15)))))
theorem D4404ck18 : checkChunk Wide16x1.dims Wide16x1.wires D4404x18 3 D4404x15 = true := by decide +kernel
theorem D4404v18 : Verified Wide16x1.dims Wide16x1.wires D4404seed1_0 18 D4404x18 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4404v15 D4404ck18
theorem D4404ck21 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 3 D4404x18 = true := by decide +kernel
theorem D4404v21 : Verified Wide16x1.dims Wide16x1.wires D4404seed1_0 21 (validMask Wide16x1.dims) := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4404v18 D4404ck21
theorem D4404split1_0 : Full gs net Bench.D4404.init 21 ∧ Full gs net Bench.D6133.init 21 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D4404v21
theorem Bench.D4404.result : Certified Bench.D4404.D4404.patch 21 :=
  DFlat.Cache.certify LocalDB.valid Bench.D4404.program_ok routing D4404split1_0.1
#print axioms Bench.D4404.result
theorem Bench.D6133.result : Certified Bench.D6133.D6133.patch 21 :=
  DFlat.Cache.certify LocalDB.valid Bench.D6133.program_ok routing D4404split1_0.2
#print axioms Bench.D6133.result
