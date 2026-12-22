import Wide15x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires15 Routes15
namespace Bench.D4228
namespace D4228
noncomputable def patch : Patch := ⟨15, 10, [(0, 1), (0, 14), (0, 20), (0, 21), (1, 2), (1, 21), (2, 3), (2, 19), (2, 21), (3, 4), (3, 16), (3, 19), (4, 5), (4, 16), (4, 24), (5, 6), (5, 18), (5, 24), (6, 7), (6, 18), (7, 8), (7, 15), (7, 18), (8, 9), (8, 15), (8, 23), (9, 10), (9, 23), (10, 11), (10, 22), (10, 23), (11, 12), (11, 17), (11, 22), (12, 13), (12, 17), (13, 14), (13, 17), (13, 20), (14, 20), (15, 16), (15, 18), (15, 22), (15, 23), (15, 24), (16, 17), (16, 19), (16, 22), (16, 24), (17, 19), (17, 20), (17, 22), (18, 24), (19, 20), (19, 21), (20, 21), (22, 23)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [28, 29, 33], [[28, 29, 33]]⟩,
  ⟨[(1, 2)], 1, [30, 56], [[29, 30, 56]]⟩,
  ⟨[(1, 3)], 1, [32, 51], [[32, 33, 51]]⟩,
  ⟨[], 1, [45, 47], [[45, 47, 51]]⟩,
  ⟨[(1, 4)], 2, [40, 43], [[42, 43, 56], [40, 42, 47]]⟩,
  ⟨[(1, 5)], 1, [46, 49], [[45, 46, 49]]⟩,
  ⟨[(5, 6)], 1, [10, 11], [[10, 11, 46]]⟩,
  ⟨[(6, 7)], 1, [9, 13], [[9, 10, 13]]⟩,
  ⟨[(4, 7)], 2, [14, 44], [[13, 14, 48], [40, 44, 48]]⟩,
  ⟨[(7, 8)], 1, [12, 17], [[12, 14, 17]]⟩,
  ⟨[(7, 8)], 2, [16, 41], [[41, 44, 52], [16, 17, 52]]⟩,
  ⟨[(5, 9)], 1, [50, 53], [[49, 50, 53]]⟩,
  ⟨[], 1, [54, 55], [[53, 54, 55]]⟩,
  ⟨[], 1, [2, 3], [[2, 3, 55]]⟩,
  ⟨[(11, 12)], 1, [39], [[1, 2, 39]]⟩,
  ⟨[(9, 11)], 2, [36, 37], [[36, 38, 39], [37, 38, 50]]⟩,
  ⟨[(10, 12)], 1, [7, 8], [[7, 8, 54]]⟩,
  ⟨[(9, 12)], 2, [0, 4], [[4, 5, 8], [0, 3, 5]]⟩,
  ⟨[(6, 12), (9, 13)], 2, [6], [[6, 7, 11]]⟩,
  ⟨[(3, 11), (10, 12)], 2, [31, 34], [[34, 35, 37], [31, 32, 35]]⟩,
  ⟨[(5, 12)], 1, [21, 22], [[21, 22, 41]]⟩,
  ⟨[(8, 12)], 2, [15, 18], [[18, 19, 22], [15, 16, 19]]⟩,
  ⟨[(1, 12), (8, 13)], 2, [20, 25], [[20, 21, 24], [24, 25, 43]]⟩,
  ⟨[(2, 12)], 2, [23, 26], [[26, 27, 30], [23, 25, 27]]⟩,
  ⟨[(0, 6), (1, 9), (2, 10), (3, 4), (4, 7), (5, 9), (6, 8), (7, 10), (8, 12), (9, 13), (10, 12), (12, 13)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2396753, 1105, 4640248401, 70225, 145, 4, 8, 613716561, 34902609, 16977],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32], [], [], [], [11], [], [], [10, 11], [], [], [9], [], [24], [], [], [], [21], [], [5], [], [], [4, 5], [], [2], [], [], [1], [], [], [0, 1], [], [], [32], [], [8], [], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32], [4, 5, 6, 19, 20, 21, 22, 23, 24], [4, 5, 6], [0, 1, 2, 3, 27, 31], [2, 3], [4, 5, 6, 19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 19, 20, 21, 22, 23, 24, 27, 28, 29, 30, 31, 32], [9, 25], [0, 1, 2, 3, 4, 5, 6, 19, 20, 21, 22, 23, 24, 27, 28, 31], [22, 24], [0, 1, 2, 3, 4, 5, 6, 9, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32], [30, 32], [20, 21], [10, 11, 12, 16, 17], [10, 11, 12], [16], [0, 1, 31]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4228


open D4228
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D4228
namespace Bench.D4229
namespace D4229
noncomputable def patch : Patch := ⟨15, 10, [(0, 1), (0, 14), (0, 16), (1, 2), (1, 15), (1, 16), (2, 3), (2, 15), (3, 4), (3, 15), (3, 21), (4, 5), (4, 21), (5, 6), (5, 21), (5, 22), (6, 7), (6, 22), (7, 8), (7, 22), (7, 23), (8, 9), (8, 23), (9, 10), (9, 18), (9, 23), (10, 11), (10, 18), (11, 12), (11, 17), (11, 18), (11, 19), (12, 13), (12, 19), (12, 24), (13, 14), (13, 24), (14, 16), (14, 20), (14, 24), (15, 16), (15, 20), (15, 21), (16, 20), (17, 18), (17, 19), (17, 20), (17, 21), (17, 22), (17, 23), (18, 23), (19, 20), (19, 24), (20, 21), (20, 24), (21, 22), (22, 23)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 37], [[1, 2, 37]]⟩,
  ⟨[], 1, [38, 43], [[37, 38, 43]]⟩,
  ⟨[], 1, [40, 41], [[40, 41, 43]]⟩,
  ⟨[(0, 3)], 2, [0, 4], [[0, 2, 5], [4, 5, 40]]⟩,
  ⟨[(1, 3)], 1, [39, 54], [[38, 39, 54]]⟩,
  ⟨[], 1, [51, 52], [[51, 52, 54]]⟩,
  ⟨[(0, 5)], 1, [42, 53], [[41, 42, 53]]⟩,
  ⟨[(4, 5)], 2, [45, 47], [[45, 46, 51], [46, 47, 53]]⟩,
  ⟨[(3, 6)], 1, [35, 36], [[35, 36, 39]]⟩,
  ⟨[(0, 6)], 2, [32, 33], [[32, 34, 36], [33, 34, 52]]⟩,
  ⟨[(5, 7)], 1, [29, 31], [[29, 31, 45]]⟩,
  ⟨[(3, 8)], 1, [48, 55], [[47, 48, 55]]⟩,
  ⟨[(7, 9)], 1, [30, 44], [[29, 30, 44]]⟩,
  ⟨[(8, 9)], 2, [50, 56], [[44, 49, 50], [48, 49, 56]]⟩,
  ⟨[(3, 9), (5, 10)], 2, [28], [[28, 31, 33]]⟩,
  ⟨[(4, 9)], 1, [9, 10], [[9, 10, 42]]⟩,
  ⟨[(1, 10)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(5, 10)], 1, [19, 20], [[19, 20, 56]]⟩,
  ⟨[], 1, [18, 22], [[18, 20, 22]]⟩,
  ⟨[(3, 11)], 2, [21, 24], [[21, 22, 25], [24, 25, 50]]⟩,
  ⟨[(8, 11)], 2, [23, 26], [[23, 24, 27], [26, 27, 30]]⟩,
  ⟨[(1, 12)], 1, [8, 12], [[8, 10, 12]]⟩,
  ⟨[(7, 12)], 2, [11, 15], [[11, 12, 14], [14, 15, 55]]⟩,
  ⟨[(10, 12)], 2, [13, 16], [[16, 17, 19], [13, 15, 17]]⟩,
  ⟨[(0, 2), (1, 9), (2, 5), (3, 7), (4, 10), (5, 12), (6, 13), (9, 11), (10, 11), (12, 13)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 4, 614803785, 19212617, 2225416521, 313878980937, 1097, 35145, 1124681, 17526237513],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32], [], [], [], [28], [], [12], [], [11, 12], [], [], [4], [], [2, 4], [], [], [1], [], [0, 1], [], [], [9], [], [], [7, 9], [], [5], [], [], [5, 6], [], [], [14], [], [], [20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [], [20, 22], [28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [11, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30], [5, 6, 17], [19], [14, 19, 20, 21, 22, 23, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17, 18], [0, 1, 5, 6, 7, 8, 9, 10, 15, 16, 17], [5, 6, 7, 8, 9, 15, 17], [7, 8, 9], [14, 20, 21, 22, 26, 27], [14, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27], [20, 22, 27], [2, 3, 4], [0, 1, 10]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4229


open D4229
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D4229
noncomputable def D4228seed1_0 := weave 22 Bench.D4228.init Bench.D4229.init
theorem D4228v0 : Verified Wide15x1.dims Wide15x1.wires D4228seed1_0 0 D4228seed1_0 := start _ _ _
def D4228x4 := expandRows Wide15x1.dims (snapshot% (compressRows Wide15x1.dims (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (weave 22 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [28, 29, 33], [[28, 29, 33]]⟩,
  ⟨[(1, 2)], 1, [30, 56], [[29, 30, 56]]⟩,
  ⟨[(1, 3)], 1, [32, 51], [[32, 33, 51]]⟩,
  ⟨[], 1, [45, 47], [[45, 47, 51]]⟩,
  ⟨[(1, 4)], 2, [40, 43], [[42, 43, 56], [40, 42, 47]]⟩,
  ⟨[(1, 5)], 1, [46, 49], [[45, 46, 49]]⟩,
  ⟨[(5, 6)], 1, [10, 11], [[10, 11, 46]]⟩,
  ⟨[(6, 7)], 1, [9, 13], [[9, 10, 13]]⟩,
  ⟨[(4, 7)], 2, [14, 44], [[13, 14, 48], [40, 44, 48]]⟩,
  ⟨[(7, 8)], 1, [12, 17], [[12, 14, 17]]⟩,
  ⟨[(7, 8)], 2, [16, 41], [[41, 44, 52], [16, 17, 52]]⟩,
  ⟨[(5, 9)], 1, [50, 53], [[49, 50, 53]]⟩,
  ⟨[], 1, [54, 55], [[53, 54, 55]]⟩,
  ⟨[], 1, [2, 3], [[2, 3, 55]]⟩,
  ⟨[(11, 12)], 1, [39], [[1, 2, 39]]⟩,
  ⟨[(9, 11)], 2, [36, 37], [[36, 38, 39], [37, 38, 50]]⟩,
  ⟨[(10, 12)], 1, [7, 8], [[7, 8, 54]]⟩,
  ⟨[(9, 12)], 2, [0, 4], [[4, 5, 8], [0, 3, 5]]⟩,
  ⟨[(6, 12), (9, 13)], 2, [6], [[6, 7, 11]]⟩,
  ⟨[(3, 11), (10, 12)], 2, [31, 34], [[34, 35, 37], [31, 32, 35]]⟩,
  ⟨[(5, 12)], 1, [21, 22], [[21, 22, 41]]⟩,
  ⟨[(8, 12)], 2, [15, 18], [[18, 19, 22], [15, 16, 19]]⟩,
  ⟨[(1, 12), (8, 13)], 2, [20, 25], [[20, 21, 24], [24, 25, 43]]⟩,
  ⟨[(2, 12)], 2, [23, 26], [[26, 27, 30], [23, 25, 27]]⟩,
  ⟨[(0, 6), (1, 9), (2, 10), (3, 4), (4, 7), (5, 9), (6, 8), (7, 10), (8, 12), (9, 13), (10, 12), (12, 13)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [2, 37], [[1, 2, 37]]⟩,
  ⟨[], 1, [38, 43], [[37, 38, 43]]⟩,
  ⟨[], 1, [40, 41], [[40, 41, 43]]⟩,
  ⟨[(0, 3)], 2, [0, 4], [[0, 2, 5], [4, 5, 40]]⟩,
  ⟨[(1, 3)], 1, [39, 54], [[38, 39, 54]]⟩,
  ⟨[], 1, [51, 52], [[51, 52, 54]]⟩,
  ⟨[(0, 5)], 1, [42, 53], [[41, 42, 53]]⟩,
  ⟨[(4, 5)], 2, [45, 47], [[45, 46, 51], [46, 47, 53]]⟩,
  ⟨[(3, 6)], 1, [35, 36], [[35, 36, 39]]⟩,
  ⟨[(0, 6)], 2, [32, 33], [[32, 34, 36], [33, 34, 52]]⟩,
  ⟨[(5, 7)], 1, [29, 31], [[29, 31, 45]]⟩,
  ⟨[(3, 8)], 1, [48, 55], [[47, 48, 55]]⟩,
  ⟨[(7, 9)], 1, [30, 44], [[29, 30, 44]]⟩,
  ⟨[(8, 9)], 2, [50, 56], [[44, 49, 50], [48, 49, 56]]⟩,
  ⟨[(3, 9), (5, 10)], 2, [28], [[28, 31, 33]]⟩,
  ⟨[(4, 9)], 1, [9, 10], [[9, 10, 42]]⟩,
  ⟨[(1, 10)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(5, 10)], 1, [19, 20], [[19, 20, 56]]⟩,
  ⟨[], 1, [18, 22], [[18, 20, 22]]⟩,
  ⟨[(3, 11)], 2, [21, 24], [[21, 22, 25], [24, 25, 50]]⟩,
  ⟨[(8, 11)], 2, [23, 26], [[23, 24, 27], [26, 27, 30]]⟩,
  ⟨[(1, 12)], 1, [8, 12], [[8, 10, 12]]⟩,
  ⟨[(7, 12)], 2, [11, 15], [[11, 12, 14], [14, 15, 55]]⟩,
  ⟨[(10, 12)], 2, [13, 16], [[16, 17, 19], [13, 15, 17]]⟩,
  ⟨[(0, 2), (1, 9), (2, 5), (3, 7), (4, 10), (5, 12), (6, 13), (9, 11), (10, 11), (12, 13)], 0, [], []⟩] cnv))))))))
theorem D4228ck4 : checkChunk Wide15x1.dims Wide15x1.wires D4228x4 4 D4228seed1_0 = true := by decide +kernel
theorem D4228v4 : Verified Wide15x1.dims Wide15x1.wires D4228seed1_0 4 D4228x4 := chunk_verified (n:=4) Wide15x1.good Wide15x1.perm D4228v0 D4228ck4
def D4228x8 := expandRows Wide15x1.dims (snapshot% (compressRows Wide15x1.dims (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires D4228x4))))))
theorem D4228ck8 : checkChunk Wide15x1.dims Wide15x1.wires D4228x8 4 D4228x4 = true := by decide +kernel
theorem D4228v8 : Verified Wide15x1.dims Wide15x1.wires D4228seed1_0 8 D4228x8 := chunk_verified (n:=4) Wide15x1.good Wide15x1.perm D4228v4 D4228ck8
def D4228x12 := expandRows Wide15x1.dims (snapshot% (compressRows Wide15x1.dims (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires D4228x8))))))
theorem D4228ck12 : checkChunk Wide15x1.dims Wide15x1.wires D4228x12 4 D4228x8 = true := by decide +kernel
theorem D4228v12 : Verified Wide15x1.dims Wide15x1.wires D4228seed1_0 12 D4228x12 := chunk_verified (n:=4) Wide15x1.good Wide15x1.perm D4228v8 D4228ck12
def D4228x16 := expandRows Wide15x1.dims (snapshot% (compressRows Wide15x1.dims (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires D4228x12))))))
theorem D4228ck16 : checkChunk Wide15x1.dims Wide15x1.wires D4228x16 4 D4228x12 = true := by decide +kernel
theorem D4228v16 : Verified Wide15x1.dims Wide15x1.wires D4228seed1_0 16 D4228x16 := chunk_verified (n:=4) Wide15x1.good Wide15x1.perm D4228v12 D4228ck16
theorem D4228ck20 : checkChunk Wide15x1.dims Wide15x1.wires (validMask Wide15x1.dims) 4 D4228x16 = true := by decide +kernel
theorem D4228v20 : Verified Wide15x1.dims Wide15x1.wires D4228seed1_0 20 (validMask Wide15x1.dims) := chunk_verified (n:=4) Wide15x1.good Wide15x1.perm D4228v16 D4228ck20
theorem D4228split1_0 : Full gs net Bench.D4228.init 20 ∧ Full gs net Bench.D4229.init 20 :=
  split_batch (n:=22) routing.layout Wide15x1.good Wide15x1.mapped rfl D4228v20
theorem Bench.D4228.result : Certified Bench.D4228.D4228.patch 20 :=
  DFlat.Cache.certify LocalDB.valid Bench.D4228.program_ok routing D4228split1_0.1
#print axioms Bench.D4228.result
theorem Bench.D4229.result : Certified Bench.D4229.D4229.patch 20 :=
  DFlat.Cache.certify LocalDB.valid Bench.D4229.program_ok routing D4228split1_0.2
#print axioms Bench.D4229.result
