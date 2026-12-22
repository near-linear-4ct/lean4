import Wide15x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires15 Routes15
namespace Bench.D4232
namespace D4232
noncomputable def patch : Patch := ⟨15, 10, [(0, 1), (0, 14), (0, 22), (1, 2), (1, 18), (1, 22), (2, 3), (2, 18), (2, 21), (3, 4), (3, 21), (4, 5), (4, 17), (4, 21), (5, 6), (5, 16), (5, 17), (6, 7), (6, 16), (7, 8), (7, 15), (7, 16), (8, 9), (8, 15), (8, 20), (9, 10), (9, 20), (10, 11), (10, 20), (10, 23), (11, 12), (11, 23), (12, 13), (12, 19), (12, 23), (12, 24), (13, 14), (13, 24), (14, 22), (14, 24), (15, 16), (15, 17), (15, 18), (15, 19), (15, 20), (16, 17), (17, 18), (17, 21), (18, 19), (18, 21), (18, 22), (19, 20), (19, 22), (19, 23), (19, 24), (20, 23), (22, 24)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 34, 53], [[33, 34, 53]]⟩,
  ⟨[], 1, [51, 55], [[51, 53, 55]]⟩,
  ⟨[(0, 3)], 1, [35, 54], [[33, 35, 54]]⟩,
  ⟨[], 1, [52, 56], [[52, 54, 56]]⟩,
  ⟨[(2, 5)], 1, [43, 44], [[43, 44, 51]]⟩,
  ⟨[(4, 6)], 2, [42, 50], [[48, 50, 52], [42, 43, 48]]⟩,
  ⟨[(5, 6)], 1, [41, 46], [[41, 42, 46]]⟩,
  ⟨[], 1, [47, 49], [[46, 47, 49]]⟩,
  ⟨[(7, 8)], 1, [12, 13], [[12, 13, 47]]⟩,
  ⟨[], 1, [9, 10], [[9, 10, 13]]⟩,
  ⟨[(7, 9)], 2, [6, 7], [[6, 8, 10], [7, 8, 49]]⟩,
  ⟨[(8, 10)], 1, [11, 16], [[11, 12, 16]]⟩,
  ⟨[(6, 10)], 2, [15, 40], [[40, 41, 45], [15, 16, 45]]⟩,
  ⟨[(5, 10), (8, 11)], 2, [3, 5], [[4, 5, 50], [3, 4, 7]]⟩,
  ⟨[(2, 11)], 1, [38, 39], [[38, 39, 56]]⟩,
  ⟨[(11, 12)], 1, [2], [[1, 2, 38]]⟩,
  ⟨[(2, 11)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(2, 10), (3, 11)], 2, [32, 36], [[32, 35, 37], [36, 37, 39]]⟩,
  ⟨[(8, 11)], 1, [20, 21], [[20, 21, 40]]⟩,
  ⟨[(4, 12)], 2, [19, 24], [[19, 20, 23], [23, 24, 44]]⟩,
  ⟨[(4, 11), (5, 12)], 2, [14, 17], [[17, 18, 21], [14, 15, 18]]⟩,
  ⟨[(0, 12)], 1, [28, 29], [[28, 29, 55]]⟩,
  ⟨[(1, 12)], 2, [27, 30], [[27, 29, 31], [30, 31, 34]]⟩,
  ⟨[(1, 12), (5, 13)], 2, [22, 25], [[25, 26, 28], [22, 24, 26]]⟩,
  ⟨[(0, 3), (1, 2), (2, 9), (3, 7), (4, 6), (5, 11), (6, 7), (8, 12), (9, 13), (10, 13), (12, 13)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1198665, 35401, 4681, 17, 9836317257, 17451593, 265, 4, 575294025, 35606121033],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32], [], [], [], [12], [], [16], [], [], [20], [], [], [20, 22], [], [], [19], [], [6], [], [], [5, 6], [], [7], [], [], [1], [], [0, 1], [], [], [2], [], [], [2, 3], [], [], [10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32], [10, 11], [5, 6, 9], [5, 6, 9, 17, 18, 19], [5, 6, 9, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 7, 8, 28, 31, 32], [7, 8], [18, 19], [16, 20, 21, 22, 23, 24], [20, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 31, 32], [16, 21], [12, 15], [0, 1, 2, 3, 4, 31, 32], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32], [2, 3, 32], [30], [0, 1, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4232


open D4232
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D4232
namespace Bench.D5957
namespace D5957
noncomputable def patch : Patch := ⟨15, 11, [(0, 1), (0, 14), (0, 24), (0, 25), (1, 2), (1, 25), (2, 3), (2, 16), (2, 17), (2, 25), (3, 4), (3, 17), (3, 18), (4, 5), (4, 18), (5, 6), (5, 15), (5, 18), (5, 20), (6, 7), (6, 20), (6, 21), (7, 8), (7, 21), (8, 9), (8, 19), (8, 21), (9, 10), (9, 15), (9, 19), (9, 22), (10, 11), (10, 22), (11, 12), (11, 22), (11, 23), (12, 13), (12, 23), (13, 14), (13, 23), (13, 24), (14, 24), (15, 16), (15, 17), (15, 18), (15, 19), (15, 20), (15, 22), (16, 17), (16, 22), (16, 23), (16, 24), (16, 25), (17, 18), (19, 20), (19, 21), (20, 21), (22, 23), (23, 24), (24, 25)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [13, 14, 17], [[13, 14, 17]]⟩,
  ⟨[(1, 2)], 1, [10, 12], [[10, 12, 14]]⟩,
  ⟨[], 1, [11, 53], [[11, 12, 53]]⟩,
  ⟨[(1, 3)], 2, [16, 43], [[43, 44, 53], [16, 17, 44]]⟩,
  ⟨[], 1, [42, 48], [[42, 43, 48]]⟩,
  ⟨[(1, 4)], 2, [6, 7], [[6, 8, 11], [7, 8, 48]]⟩,
  ⟨[(3, 5)], 1, [18, 46], [[16, 18, 46]]⟩,
  ⟨[], 1, [45, 54], [[45, 46, 54]]⟩,
  ⟨[(5, 7)], 1, [15, 20], [[15, 18, 20]]⟩,
  ⟨[(5, 7)], 2, [21, 55], [[20, 21, 56], [54, 55, 56]]⟩,
  ⟨[(1, 8)], 1, [47, 49], [[42, 47, 49]]⟩,
  ⟨[], 1, [50, 57], [[49, 50, 57]]⟩,
  ⟨[(9, 10)], 1, [51, 58], [[50, 51, 58]]⟩,
  ⟨[(3, 11)], 2, [9, 59], [[51, 52, 59], [7, 9, 52]]⟩,
  ⟨[(1, 11)], 1, [25, 26], [[25, 26, 55]]⟩,
  ⟨[(7, 11)], 2, [19, 22], [[22, 23, 26], [19, 21, 23]]⟩,
  ⟨[(6, 11), (7, 12)], 2, [24, 28], [[28, 29, 45], [24, 25, 29]]⟩,
  ⟨[(1, 12)], 1, [2, 3], [[2, 3, 59]]⟩,
  ⟨[(12, 13)], 1, [41], [[1, 2, 41]]⟩,
  ⟨[(3, 12)], 2, [38, 39], [[38, 40, 41], [39, 40, 58]]⟩,
  ⟨[(1, 12), (8, 13)], 2, [30], [[28, 30, 47]]⟩,
  ⟨[(3, 11), (10, 12)], 2, [0, 4], [[4, 5, 9], [0, 3, 5]]⟩,
  ⟨[(10, 12)], 1, [27, 32], [[27, 30, 32]]⟩,
  ⟨[(9, 12)], 2, [31, 35], [[31, 32, 34], [34, 35, 57]]⟩,
  ⟨[(8, 12)], 2, [33, 36], [[36, 37, 39], [33, 35, 37]]⟩,
  ⟨[(0, 11), (1, 10), (2, 4), (3, 4), (4, 11), (8, 11), (10, 11), (11, 12), (12, 13)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[74833, 145, 273, 4177, 38315089, 271441, 2139217, 1095279697, 36662977617, 4, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [], [], [], [6], [], [], [], [5, 6], [], [27], [], [], [33], [], [], [33, 34], [], [], [24], [], [], [15], [], [], [14, 15], [], [12, 13, 14, 15, 16, 22, 23, 24, 25, 26], [13], [], [], [4], [], [2, 4], [], [], [1], [], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [27, 28, 29, 30, 31, 32, 33, 34], [27, 30, 31, 32, 33, 34], [31, 33, 34], [14, 15, 16, 22, 23, 24, 25, 26], [26], [7, 12, 13, 14, 15, 16, 22, 23, 24, 25, 26], [28], [7, 12, 13, 14, 15, 16, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [2, 3, 4, 7, 12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [5, 6, 11, 17, 18], [5, 6, 18], [27, 32], [14, 15, 16, 22, 23, 24], [14, 15, 16], [22, 24], [2, 3, 4], [2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [11]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5957


open D5957
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5957
noncomputable def D4232seed1_0 := weave 22 Bench.D4232.init Bench.D5957.init
theorem D4232v0 : Verified Wide15x1.dims Wide15x1.wires D4232seed1_0 0 D4232seed1_0 := start _ _ _
def D4232x4 := expandRows Wide15x1.dims (snapshot% (compressRows Wide15x1.dims (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (weave 22 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [33, 34, 53], [[33, 34, 53]]⟩,
  ⟨[], 1, [51, 55], [[51, 53, 55]]⟩,
  ⟨[(0, 3)], 1, [35, 54], [[33, 35, 54]]⟩,
  ⟨[], 1, [52, 56], [[52, 54, 56]]⟩,
  ⟨[(2, 5)], 1, [43, 44], [[43, 44, 51]]⟩,
  ⟨[(4, 6)], 2, [42, 50], [[48, 50, 52], [42, 43, 48]]⟩,
  ⟨[(5, 6)], 1, [41, 46], [[41, 42, 46]]⟩,
  ⟨[], 1, [47, 49], [[46, 47, 49]]⟩,
  ⟨[(7, 8)], 1, [12, 13], [[12, 13, 47]]⟩,
  ⟨[], 1, [9, 10], [[9, 10, 13]]⟩,
  ⟨[(7, 9)], 2, [6, 7], [[6, 8, 10], [7, 8, 49]]⟩,
  ⟨[(8, 10)], 1, [11, 16], [[11, 12, 16]]⟩,
  ⟨[(6, 10)], 2, [15, 40], [[40, 41, 45], [15, 16, 45]]⟩,
  ⟨[(5, 10), (8, 11)], 2, [3, 5], [[4, 5, 50], [3, 4, 7]]⟩,
  ⟨[(2, 11)], 1, [38, 39], [[38, 39, 56]]⟩,
  ⟨[(11, 12)], 1, [2], [[1, 2, 38]]⟩,
  ⟨[(2, 11)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(2, 10), (3, 11)], 2, [32, 36], [[32, 35, 37], [36, 37, 39]]⟩,
  ⟨[(8, 11)], 1, [20, 21], [[20, 21, 40]]⟩,
  ⟨[(4, 12)], 2, [19, 24], [[19, 20, 23], [23, 24, 44]]⟩,
  ⟨[(4, 11), (5, 12)], 2, [14, 17], [[17, 18, 21], [14, 15, 18]]⟩,
  ⟨[(0, 12)], 1, [28, 29], [[28, 29, 55]]⟩,
  ⟨[(1, 12)], 2, [27, 30], [[27, 29, 31], [30, 31, 34]]⟩,
  ⟨[(1, 12), (5, 13)], 2, [22, 25], [[25, 26, 28], [22, 24, 26]]⟩,
  ⟨[(0, 3), (1, 2), (2, 9), (3, 7), (4, 6), (5, 11), (6, 7), (8, 12), (9, 13), (10, 13), (12, 13)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [13, 14, 17], [[13, 14, 17]]⟩,
  ⟨[(1, 2)], 1, [10, 12], [[10, 12, 14]]⟩,
  ⟨[], 1, [11, 53], [[11, 12, 53]]⟩,
  ⟨[(1, 3)], 2, [16, 43], [[43, 44, 53], [16, 17, 44]]⟩,
  ⟨[], 1, [42, 48], [[42, 43, 48]]⟩,
  ⟨[(1, 4)], 2, [6, 7], [[6, 8, 11], [7, 8, 48]]⟩,
  ⟨[(3, 5)], 1, [18, 46], [[16, 18, 46]]⟩,
  ⟨[], 1, [45, 54], [[45, 46, 54]]⟩,
  ⟨[(5, 7)], 1, [15, 20], [[15, 18, 20]]⟩,
  ⟨[(5, 7)], 2, [21, 55], [[20, 21, 56], [54, 55, 56]]⟩,
  ⟨[(1, 8)], 1, [47, 49], [[42, 47, 49]]⟩,
  ⟨[], 1, [50, 57], [[49, 50, 57]]⟩,
  ⟨[(9, 10)], 1, [51, 58], [[50, 51, 58]]⟩,
  ⟨[(3, 11)], 2, [9, 59], [[51, 52, 59], [7, 9, 52]]⟩,
  ⟨[(1, 11)], 1, [25, 26], [[25, 26, 55]]⟩,
  ⟨[(7, 11)], 2, [19, 22], [[22, 23, 26], [19, 21, 23]]⟩,
  ⟨[(6, 11), (7, 12)], 2, [24, 28], [[28, 29, 45], [24, 25, 29]]⟩,
  ⟨[(1, 12)], 1, [2, 3], [[2, 3, 59]]⟩,
  ⟨[(12, 13)], 1, [41], [[1, 2, 41]]⟩,
  ⟨[(3, 12)], 2, [38, 39], [[38, 40, 41], [39, 40, 58]]⟩,
  ⟨[(1, 12), (8, 13)], 2, [30], [[28, 30, 47]]⟩,
  ⟨[(3, 11), (10, 12)], 2, [0, 4], [[4, 5, 9], [0, 3, 5]]⟩,
  ⟨[(10, 12)], 1, [27, 32], [[27, 30, 32]]⟩,
  ⟨[(9, 12)], 2, [31, 35], [[31, 32, 34], [34, 35, 57]]⟩,
  ⟨[(8, 12)], 2, [33, 36], [[36, 37, 39], [33, 35, 37]]⟩,
  ⟨[(0, 11), (1, 10), (2, 4), (3, 4), (4, 11), (8, 11), (10, 11), (11, 12), (12, 13)], 0, [], []⟩] cnv))))))))
theorem D4232ck4 : checkChunk Wide15x1.dims Wide15x1.wires D4232x4 4 D4232seed1_0 = true := by decide +kernel
theorem D4232v4 : Verified Wide15x1.dims Wide15x1.wires D4232seed1_0 4 D4232x4 := chunk_verified (n:=4) Wide15x1.good Wide15x1.perm D4232v0 D4232ck4
def D4232x8 := expandRows Wide15x1.dims (snapshot% (compressRows Wide15x1.dims (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires D4232x4))))))
theorem D4232ck8 : checkChunk Wide15x1.dims Wide15x1.wires D4232x8 4 D4232x4 = true := by decide +kernel
theorem D4232v8 : Verified Wide15x1.dims Wide15x1.wires D4232seed1_0 8 D4232x8 := chunk_verified (n:=4) Wide15x1.good Wide15x1.perm D4232v4 D4232ck8
def D4232x12 := expandRows Wide15x1.dims (snapshot% (compressRows Wide15x1.dims (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires D4232x8))))))
theorem D4232ck12 : checkChunk Wide15x1.dims Wide15x1.wires D4232x12 4 D4232x8 = true := by decide +kernel
theorem D4232v12 : Verified Wide15x1.dims Wide15x1.wires D4232seed1_0 12 D4232x12 := chunk_verified (n:=4) Wide15x1.good Wide15x1.perm D4232v8 D4232ck12
def D4232x16 := expandRows Wide15x1.dims (snapshot% (compressRows Wide15x1.dims (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires D4232x12))))))
theorem D4232ck16 : checkChunk Wide15x1.dims Wide15x1.wires D4232x16 4 D4232x12 = true := by decide +kernel
theorem D4232v16 : Verified Wide15x1.dims Wide15x1.wires D4232seed1_0 16 D4232x16 := chunk_verified (n:=4) Wide15x1.good Wide15x1.perm D4232v12 D4232ck16
theorem D4232ck19 : checkChunk Wide15x1.dims Wide15x1.wires (validMask Wide15x1.dims) 3 D4232x16 = true := by decide +kernel
theorem D4232v19 : Verified Wide15x1.dims Wide15x1.wires D4232seed1_0 19 (validMask Wide15x1.dims) := chunk_verified (n:=3) Wide15x1.good Wide15x1.perm D4232v16 D4232ck19
theorem D4232split1_0 : Full gs net Bench.D4232.init 19 ∧ Full gs net Bench.D5957.init 19 :=
  split_batch (n:=22) routing.layout Wide15x1.good Wide15x1.mapped rfl D4232v19
theorem Bench.D4232.result : Certified Bench.D4232.D4232.patch 19 :=
  DFlat.Cache.certify LocalDB.valid Bench.D4232.program_ok routing D4232split1_0.1
#print axioms Bench.D4232.result
theorem Bench.D5957.result : Certified Bench.D5957.D5957.patch 19 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5957.program_ok routing D4232split1_0.2
#print axioms Bench.D5957.result
