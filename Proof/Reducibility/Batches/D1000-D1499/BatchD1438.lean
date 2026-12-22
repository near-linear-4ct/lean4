import Wide15x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires15 Routes15
namespace Bench.D1438
namespace D1438
noncomputable def patch : Patch := ⟨15, 10, [(0, 1), (0, 14), (0, 24), (1, 2), (1, 20), (1, 24), (2, 3), (2, 18), (2, 20), (3, 4), (3, 18), (3, 19), (4, 5), (4, 19), (5, 6), (5, 19), (5, 21), (6, 7), (6, 21), (7, 8), (7, 21), (7, 22), (8, 9), (8, 15), (8, 22), (8, 23), (9, 10), (9, 23), (10, 11), (10, 16), (10, 23), (11, 12), (11, 16), (12, 13), (12, 16), (12, 17), (13, 14), (13, 17), (14, 17), (14, 24), (15, 16), (15, 18), (15, 19), (15, 22), (15, 23), (16, 17), (16, 18), (16, 23), (17, 18), (17, 20), (17, 24), (18, 19), (18, 20), (19, 21), (19, 22), (20, 24), (21, 22)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [45, 46, 48], [[45, 46, 48]]⟩,
  ⟨[(1, 2)], 1, [40, 41], [[40, 41, 46]]⟩,
  ⟨[(1, 3)], 1, [49, 52], [[48, 49, 52]]⟩,
  ⟨[(1, 4)], 1, [42, 51], [[41, 42, 51]]⟩,
  ⟨[(1, 5)], 1, [7, 8], [[7, 8, 52]]⟩,
  ⟨[(1, 6)], 2, [6, 11], [[10, 11, 51], [6, 7, 10]]⟩,
  ⟨[(3, 6)], 1, [50, 55], [[49, 50, 55]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 55]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [39], [[1, 2, 39]]⟩,
  ⟨[(6, 8)], 2, [38], [[38, 39, 50]]⟩,
  ⟨[(4, 8)], 1, [43, 54], [[42, 43, 54]]⟩,
  ⟨[(8, 9)], 1, [23, 24], [[23, 24, 43]]⟩,
  ⟨[(2, 10)], 2, [25, 47], [[40, 44, 47], [23, 25, 44]]⟩,
  ⟨[(1, 9), (7, 10)], 2, [3], [[3, 4, 8]]⟩,
  ⟨[(2, 9)], 1, [19, 21], [[19, 21, 24]]⟩,
  ⟨[(8, 9)], 2, [20, 53], [[20, 21, 56], [53, 54, 56]]⟩,
  ⟨[(7, 10)], 1, [29, 30], [[29, 30, 47]]⟩,
  ⟨[(10, 11)], 1, [28, 32], [[28, 29, 32]]⟩,
  ⟨[(0, 11)], 2, [31, 35], [[31, 32, 34], [34, 35, 45]]⟩,
  ⟨[(4, 11)], 2, [33, 36], [[36, 37, 38], [33, 35, 37]]⟩,
  ⟨[(9, 12)], 1, [17, 18], [[17, 18, 20]]⟩,
  ⟨[(7, 12)], 2, [14, 15], [[15, 16, 53], [14, 16, 18]]⟩,
  ⟨[(1, 12), (10, 13)], 2, [22, 26], [[26, 27, 30], [22, 25, 27]]⟩,
  ⟨[(3, 12), (10, 13)], 2, [9, 12], [[9, 11, 13], [12, 13, 15]]⟩,
  ⟨[(0, 6), (1, 2), (2, 5), (3, 12), (4, 13), (6, 7), (7, 8), (8, 12), (9, 10), (10, 12), (11, 13), (12, 13)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9065033, 608850505, 36847637065, 137, 2121, 17, 70217, 2249289, 34230857, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32], [], [], [], [23], [], [], [16], [], [27], [], [], [0], [], [0, 1], [], [], [5], [], [5, 6], [], [], [], [15], [], [], [3], [], [], [2, 3], [], [11], [], [9, 11], [], [], [8], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32], [2, 3, 12, 17, 18], [0, 1, 4, 5, 6, 13, 14, 15, 19, 20, 26, 27, 29], [0, 1, 4, 5, 6, 13, 14, 15, 19, 20], [15, 19], [18], [9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 12, 13, 14, 15, 17, 18, 19, 20, 26, 27, 29, 31], [2, 3, 12], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 26, 27, 29, 31, 32], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 26, 27, 28, 29, 30, 31, 32], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32], [26, 27], [16, 28], [0, 1, 4], [0, 1, 4, 5, 6, 13, 14], [23, 24], [5, 6, 13]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1438


open D1438
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1438
namespace Bench.D4231
namespace D4231
noncomputable def patch : Patch := ⟨15, 10, [(0, 1), (0, 14), (0, 21), (1, 2), (1, 21), (1, 23), (2, 3), (2, 23), (3, 4), (3, 17), (3, 20), (3, 23), (4, 5), (4, 20), (5, 6), (5, 16), (5, 20), (6, 7), (6, 16), (7, 8), (7, 15), (7, 16), (8, 9), (8, 15), (9, 10), (9, 15), (9, 19), (10, 11), (10, 19), (10, 24), (11, 12), (11, 24), (12, 13), (12, 22), (12, 24), (13, 14), (13, 18), (13, 22), (14, 18), (14, 21), (15, 16), (15, 17), (15, 18), (15, 19), (16, 17), (16, 20), (17, 18), (17, 20), (17, 21), (17, 23), (18, 19), (18, 21), (18, 22), (19, 22), (19, 24), (21, 23), (22, 24)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [50, 52, 53], [[50, 52, 53]]⟩,
  ⟨[(1, 2)], 1, [36, 37], [[36, 37, 52]]⟩,
  ⟨[(0, 3)], 1, [42, 43], [[42, 43, 50]]⟩,
  ⟨[(3, 4)], 1, [41, 46], [[41, 42, 46]]⟩,
  ⟨[(2, 5)], 1, [35, 38], [[35, 36, 38]]⟩,
  ⟨[(2, 5)], 2, [39, 48], [[46, 48, 51], [38, 39, 51]]⟩,
  ⟨[(1, 6)], 1, [54, 56], [[53, 54, 56]]⟩,
  ⟨[(0, 6)], 2, [32, 34], [[33, 34, 56], [32, 33, 37]]⟩,
  ⟨[(5, 7)], 1, [2], [[1, 2, 39]]⟩,
  ⟨[(1, 7)], 1, [49, 55], [[48, 49, 55]]⟩,
  ⟨[(1, 7)], 2, [0, 5], [[0, 2, 4], [4, 5, 55]]⟩,
  ⟨[(0, 8)], 1, [28, 29], [[28, 29, 54]]⟩,
  ⟨[(5, 8)], 2, [27, 30], [[27, 29, 31], [30, 31, 34]]⟩,
  ⟨[(1, 9)], 1, [9, 11], [[9, 11, 49]]⟩,
  ⟨[(0, 9)], 2, [3, 6], [[6, 7, 11], [3, 5, 7]]⟩,
  ⟨[(3, 9), (5, 10)], 2, [24, 25], [[25, 26, 43], [24, 26, 28]]⟩,
  ⟨[(4, 10)], 1, [40, 44], [[40, 41, 44]]⟩,
  ⟨[(0, 10)], 2, [10, 45], [[44, 45, 47], [9, 10, 47]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 45]]⟩,
  ⟨[(10, 11)], 2, [8, 12], [[12, 13, 16], [8, 10, 13]]⟩,
  ⟨[(10, 12)], 1, [14, 18], [[14, 15, 18]]⟩,
  ⟨[(0, 12)], 2, [17, 20], [[20, 21, 40], [17, 18, 21]]⟩,
  ⟨[(4, 12)], 2, [19, 22], [[22, 23, 25], [19, 20, 23]]⟩,
  ⟨[(0, 7), (1, 3), (2, 5), (3, 11), (4, 10), (5, 7), (6, 10), (7, 12), (8, 13), (10, 13), (12, 13)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1200457, 37193, 585, 74244051273, 71979337, 1097, 4, 9819541833, 33, 558518601],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32], [], [], [19], [], [], [14], [], [], [], [13, 14], [], [6], [], [], [5, 6], [], [4], [], [], [3, 4], [], [1], [], [0, 1], [], [], [12], [], [], [16], [], [], [16, 17], [], [], [24], [28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32], [2, 3, 4], [2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 1, 11, 12, 16, 17, 18, 23, 24, 25, 30, 31, 32], [0, 1, 11], [5, 6, 7, 8, 9], [5, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 23, 24, 25, 29, 30, 31, 32], [9], [13, 14, 15, 19, 20, 21], [13, 14, 15], [12, 16, 17, 18, 23, 24, 25, 31, 32], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 29, 30, 31, 32], [24, 31], [12, 16, 17, 18, 23, 25], [12, 18], [19, 20], [16, 17, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4231


open D4231
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D4231
noncomputable def D1438seed1_0 := weave 22 Bench.D1438.init Bench.D4231.init
theorem D1438v0 : Verified Wide15x1.dims Wide15x1.wires D1438seed1_0 0 D1438seed1_0 := start _ _ _
def D1438x4 := expandRows Wide15x1.dims (snapshot% (compressRows Wide15x1.dims (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (weave 22 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [45, 46, 48], [[45, 46, 48]]⟩,
  ⟨[(1, 2)], 1, [40, 41], [[40, 41, 46]]⟩,
  ⟨[(1, 3)], 1, [49, 52], [[48, 49, 52]]⟩,
  ⟨[(1, 4)], 1, [42, 51], [[41, 42, 51]]⟩,
  ⟨[(1, 5)], 1, [7, 8], [[7, 8, 52]]⟩,
  ⟨[(1, 6)], 2, [6, 11], [[10, 11, 51], [6, 7, 10]]⟩,
  ⟨[(3, 6)], 1, [50, 55], [[49, 50, 55]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 55]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [39], [[1, 2, 39]]⟩,
  ⟨[(6, 8)], 2, [38], [[38, 39, 50]]⟩,
  ⟨[(4, 8)], 1, [43, 54], [[42, 43, 54]]⟩,
  ⟨[(8, 9)], 1, [23, 24], [[23, 24, 43]]⟩,
  ⟨[(2, 10)], 2, [25, 47], [[40, 44, 47], [23, 25, 44]]⟩,
  ⟨[(1, 9), (7, 10)], 2, [3], [[3, 4, 8]]⟩,
  ⟨[(2, 9)], 1, [19, 21], [[19, 21, 24]]⟩,
  ⟨[(8, 9)], 2, [20, 53], [[20, 21, 56], [53, 54, 56]]⟩,
  ⟨[(7, 10)], 1, [29, 30], [[29, 30, 47]]⟩,
  ⟨[(10, 11)], 1, [28, 32], [[28, 29, 32]]⟩,
  ⟨[(0, 11)], 2, [31, 35], [[31, 32, 34], [34, 35, 45]]⟩,
  ⟨[(4, 11)], 2, [33, 36], [[36, 37, 38], [33, 35, 37]]⟩,
  ⟨[(9, 12)], 1, [17, 18], [[17, 18, 20]]⟩,
  ⟨[(7, 12)], 2, [14, 15], [[15, 16, 53], [14, 16, 18]]⟩,
  ⟨[(1, 12), (10, 13)], 2, [22, 26], [[26, 27, 30], [22, 25, 27]]⟩,
  ⟨[(3, 12), (10, 13)], 2, [9, 12], [[9, 11, 13], [12, 13, 15]]⟩,
  ⟨[(0, 6), (1, 2), (2, 5), (3, 12), (4, 13), (6, 7), (7, 8), (8, 12), (9, 10), (10, 12), (11, 13), (12, 13)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [50, 52, 53], [[50, 52, 53]]⟩,
  ⟨[(1, 2)], 1, [36, 37], [[36, 37, 52]]⟩,
  ⟨[(0, 3)], 1, [42, 43], [[42, 43, 50]]⟩,
  ⟨[(3, 4)], 1, [41, 46], [[41, 42, 46]]⟩,
  ⟨[(2, 5)], 1, [35, 38], [[35, 36, 38]]⟩,
  ⟨[(2, 5)], 2, [39, 48], [[46, 48, 51], [38, 39, 51]]⟩,
  ⟨[(1, 6)], 1, [54, 56], [[53, 54, 56]]⟩,
  ⟨[(0, 6)], 2, [32, 34], [[33, 34, 56], [32, 33, 37]]⟩,
  ⟨[(5, 7)], 1, [2], [[1, 2, 39]]⟩,
  ⟨[(1, 7)], 1, [49, 55], [[48, 49, 55]]⟩,
  ⟨[(1, 7)], 2, [0, 5], [[0, 2, 4], [4, 5, 55]]⟩,
  ⟨[(0, 8)], 1, [28, 29], [[28, 29, 54]]⟩,
  ⟨[(5, 8)], 2, [27, 30], [[27, 29, 31], [30, 31, 34]]⟩,
  ⟨[(1, 9)], 1, [9, 11], [[9, 11, 49]]⟩,
  ⟨[(0, 9)], 2, [3, 6], [[6, 7, 11], [3, 5, 7]]⟩,
  ⟨[(3, 9), (5, 10)], 2, [24, 25], [[25, 26, 43], [24, 26, 28]]⟩,
  ⟨[(4, 10)], 1, [40, 44], [[40, 41, 44]]⟩,
  ⟨[(0, 10)], 2, [10, 45], [[44, 45, 47], [9, 10, 47]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 45]]⟩,
  ⟨[(10, 11)], 2, [8, 12], [[12, 13, 16], [8, 10, 13]]⟩,
  ⟨[(10, 12)], 1, [14, 18], [[14, 15, 18]]⟩,
  ⟨[(0, 12)], 2, [17, 20], [[20, 21, 40], [17, 18, 21]]⟩,
  ⟨[(4, 12)], 2, [19, 22], [[22, 23, 25], [19, 20, 23]]⟩,
  ⟨[(0, 7), (1, 3), (2, 5), (3, 11), (4, 10), (5, 7), (6, 10), (7, 12), (8, 13), (10, 13), (12, 13)], 0, [], []⟩] cnv))))))))
theorem D1438ck4 : checkChunk Wide15x1.dims Wide15x1.wires D1438x4 4 D1438seed1_0 = true := by decide +kernel
theorem D1438v4 : Verified Wide15x1.dims Wide15x1.wires D1438seed1_0 4 D1438x4 := chunk_verified (n:=4) Wide15x1.good Wide15x1.perm D1438v0 D1438ck4
def D1438x8 := expandRows Wide15x1.dims (snapshot% (compressRows Wide15x1.dims (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires D1438x4))))))
theorem D1438ck8 : checkChunk Wide15x1.dims Wide15x1.wires D1438x8 4 D1438x4 = true := by decide +kernel
theorem D1438v8 : Verified Wide15x1.dims Wide15x1.wires D1438seed1_0 8 D1438x8 := chunk_verified (n:=4) Wide15x1.good Wide15x1.perm D1438v4 D1438ck8
def D1438x12 := expandRows Wide15x1.dims (snapshot% (compressRows Wide15x1.dims (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires D1438x8))))))
theorem D1438ck12 : checkChunk Wide15x1.dims Wide15x1.wires D1438x12 4 D1438x8 = true := by decide +kernel
theorem D1438v12 : Verified Wide15x1.dims Wide15x1.wires D1438seed1_0 12 D1438x12 := chunk_verified (n:=4) Wide15x1.good Wide15x1.perm D1438v8 D1438ck12
def D1438x16 := expandRows Wide15x1.dims (snapshot% (compressRows Wide15x1.dims (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires D1438x12))))))
theorem D1438ck16 : checkChunk Wide15x1.dims Wide15x1.wires D1438x16 4 D1438x12 = true := by decide +kernel
theorem D1438v16 : Verified Wide15x1.dims Wide15x1.wires D1438seed1_0 16 D1438x16 := chunk_verified (n:=4) Wide15x1.good Wide15x1.perm D1438v12 D1438ck16
def D1438x20 := expandRows Wide15x1.dims (snapshot% (compressRows Wide15x1.dims (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires D1438x16))))))
theorem D1438ck20 : checkChunk Wide15x1.dims Wide15x1.wires D1438x20 4 D1438x16 = true := by decide +kernel
theorem D1438v20 : Verified Wide15x1.dims Wide15x1.wires D1438seed1_0 20 D1438x20 := chunk_verified (n:=4) Wide15x1.good Wide15x1.perm D1438v16 D1438ck20
theorem D1438ck21 : checkChunk Wide15x1.dims Wide15x1.wires (validMask Wide15x1.dims) 1 D1438x20 = true := by decide +kernel
theorem D1438v21 : Verified Wide15x1.dims Wide15x1.wires D1438seed1_0 21 (validMask Wide15x1.dims) := chunk_verified (n:=1) Wide15x1.good Wide15x1.perm D1438v20 D1438ck21
theorem D1438split1_0 : Full gs net Bench.D1438.init 21 ∧ Full gs net Bench.D4231.init 21 :=
  split_batch (n:=22) routing.layout Wide15x1.good Wide15x1.mapped rfl D1438v21
theorem Bench.D1438.result : Certified Bench.D1438.D1438.patch 21 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1438.program_ok routing D1438split1_0.1
#print axioms Bench.D1438.result
theorem Bench.D4231.result : Certified Bench.D4231.D4231.patch 21 :=
  DFlat.Cache.certify LocalDB.valid Bench.D4231.program_ok routing D1438split1_0.2
#print axioms Bench.D4231.result
