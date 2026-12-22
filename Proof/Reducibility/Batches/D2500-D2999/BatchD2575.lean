import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D2575
namespace D2575
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 23), (1, 2), (1, 23), (1, 25), (2, 3), (2, 24), (2, 25), (3, 4), (3, 24), (4, 5), (4, 17), (4, 24), (5, 6), (5, 17), (6, 7), (6, 17), (6, 19), (7, 8), (7, 19), (7, 20), (8, 9), (8, 20), (9, 10), (9, 20), (9, 22), (10, 11), (10, 16), (10, 22), (11, 12), (11, 16), (12, 13), (12, 16), (12, 26), (13, 14), (13, 26), (14, 15), (14, 18), (14, 21), (14, 26), (15, 18), (15, 23), (16, 19), (16, 21), (16, 22), (16, 26), (17, 18), (17, 19), (17, 24), (17, 25), (18, 19), (18, 21), (18, 23), (18, 25), (19, 20), (19, 21), (19, 22), (20, 22), (21, 26), (23, 25), (24, 25)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [55, 57, 58], [[55, 57, 58]]⟩,
  ⟨[(1, 2)], 1, [43, 45], [[43, 45, 57]]⟩,
  ⟨[], 1, [28, 29], [[28, 29, 45]]⟩,
  ⟨[(1, 3)], 2, [24, 25], [[25, 26, 58], [24, 26, 29]]⟩,
  ⟨[], 0, [2, 42], [[1, 2, 42]]⟩,
  ⟨[(5, 6)], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[], 1, [5, 60], [[4, 5, 60]]⟩,
  ⟨[(5, 7)], 2, [41, 54], [[41, 42, 53], [53, 54, 60]]⟩,
  ⟨[(2, 8)], 1, [44, 56], [[43, 44, 56]]⟩,
  ⟨[], 1, [51, 52], [[51, 52, 56]]⟩,
  ⟨[(2, 10)], 2, [48, 50], [[47, 50, 54], [47, 48, 51]]⟩,
  ⟨[(2, 9), (7, 10)], 2, [37, 39], [[37, 38, 41], [38, 39, 52]]⟩,
  ⟨[(8, 9)], 2, [40, 46], [[44, 46, 59], [39, 40, 59]]⟩,
  ⟨[(4, 10)], 1, [22, 23], [[22, 23, 25]]⟩,
  ⟨[(0, 10)], 2, [19, 20], [[19, 21, 23], [20, 21, 55]]⟩,
  ⟨[(4, 11)], 1, [33, 34], [[33, 34, 46]]⟩,
  ⟨[(1, 12)], 2, [27, 30], [[30, 31, 33], [27, 28, 31]]⟩,
  ⟨[(1, 11), (9, 12)], 2, [32, 35], [[32, 34, 36], [35, 36, 40]]⟩,
  ⟨[(2, 11), (4, 12)], 2, [16, 17], [[17, 18, 48], [16, 18, 20]]⟩,
  ⟨[(7, 12)], 1, [49, 61], [[49, 50, 61]]⟩,
  ⟨[(5, 12)], 2, [3, 7], [[7, 8, 61], [3, 5, 8]]⟩,
  ⟨[(5, 13)], 1, [12, 13], [[12, 13, 49]]⟩,
  ⟨[(5, 13)], 2, [6, 9], [[9, 10, 13], [6, 7, 10]]⟩,
  ⟨[(5, 13), (7, 14)], 2, [11, 14], [[14, 15, 17], [11, 12, 15]]⟩,
  ⟨[(0, 6), (1, 12), (2, 5), (3, 7), (4, 13), (5, 14), (6, 11), (7, 10), (8, 11), (9, 10), (10, 12), (11, 12), (12, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[290015817, 4681, 314762152521, 281161, 2181705, 589640059465, 71912009, 4, 137, 33, 18409409097],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [29], [], [], [], [6], [], [3], [], [], [2, 3], [], [1], [], [0, 1], [], [], [9], [], [], [15], [], [15, 17], [], [], [], [32], [], [13], [], [12, 13], [], [], [10], [], [], [], [10, 11], [20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35], [9, 15, 16, 17, 31, 32, 33, 34, 35], [10, 11, 12, 13, 14, 18, 19], [32, 33], [12, 13, 14], [0, 1, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 25, 31, 32, 33, 34, 35], [0, 1, 8], [2, 3, 4], [2, 3, 4, 5, 6, 7], [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 24, 25, 31, 32, 33, 34, 35], [21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 27, 28, 29, 31, 32, 33, 34, 35], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 31, 32, 33, 34, 35], [9, 16], [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 25, 31, 32, 33, 34, 35], [9, 15, 16, 17, 31, 35], [15, 17, 31], [10, 11, 19], [28, 29], [5, 6]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2575


open D2575
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2575
namespace Bench.D3083
namespace D3083
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 23), (1, 2), (1, 19), (1, 23), (2, 3), (2, 16), (2, 17), (2, 18), (2, 19), (3, 4), (3, 16), (4, 5), (4, 16), (4, 20), (5, 6), (5, 20), (6, 7), (6, 20), (6, 24), (7, 8), (7, 24), (8, 9), (8, 24), (8, 25), (9, 10), (9, 21), (9, 25), (10, 11), (10, 21), (11, 12), (11, 18), (11, 21), (11, 22), (12, 13), (12, 22), (13, 14), (13, 22), (13, 26), (14, 15), (14, 26), (15, 23), (15, 26), (16, 17), (16, 20), (17, 18), (17, 20), (17, 21), (17, 24), (17, 25), (18, 19), (18, 21), (18, 22), (19, 22), (19, 23), (19, 26), (20, 24), (21, 25), (22, 26), (23, 26), (24, 25)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [54, 56, 59], [[54, 56, 59]]⟩,
  ⟨[(1, 2)], 1, [55, 60], [[55, 56, 60]]⟩,
  ⟨[(2, 3)], 1, [4, 5], [[4, 5, 55]]⟩,
  ⟨[(3, 4)], 1, [3, 10], [[3, 4, 10]]⟩,
  ⟨[(0, 4)], 2, [9, 53], [[9, 10, 51], [51, 53, 54]]⟩,
  ⟨[(3, 5)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [42], [[1, 2, 42]]⟩,
  ⟨[(2, 5)], 2, [43], [[42, 43, 60]]⟩,
  ⟨[(4, 5)], 1, [8, 46], [[8, 9, 46]]⟩,
  ⟨[], 1, [48, 52], [[46, 48, 52]]⟩,
  ⟨[(3, 6)], 2, [33, 34], [[32, 33, 52], [32, 34, 53]]⟩,
  ⟨[(1, 7)], 1, [38, 39], [[38, 39, 59]]⟩,
  ⟨[(1, 8)], 2, [31, 35], [[35, 36, 38], [31, 34, 36]]⟩,
  ⟨[(3, 8)], 1, [50, 58], [[48, 50, 58]]⟩,
  ⟨[], 1, [27, 28], [[27, 28, 58]]⟩,
  ⟨[(8, 10)], 1, [49, 61], [[49, 50, 61]]⟩,
  ⟨[(8, 10)], 2, [23, 24], [[23, 25, 28], [24, 25, 61]]⟩,
  ⟨[(6, 10), (9, 11)], 2, [26, 29], [[26, 27, 30], [29, 30, 33]]⟩,
  ⟨[(8, 11)], 1, [47, 57], [[47, 49, 57]]⟩,
  ⟨[(5, 12)], 2, [7, 45], [[44, 45, 47], [7, 8, 44]]⟩,
  ⟨[(1, 11), (4, 12)], 2, [37, 40], [[40, 41, 43], [37, 39, 41]]⟩,
  ⟨[(4, 12)], 1, [14, 15], [[14, 15, 45]]⟩,
  ⟨[(1, 13)], 2, [6, 11], [[6, 7, 12], [11, 12, 14]]⟩,
  ⟨[(5, 13)], 1, [19, 20], [[19, 20, 57]]⟩,
  ⟨[(9, 13)], 2, [18, 21], [[18, 20, 22], [21, 22, 24]]⟩,
  ⟨[(1, 13), (9, 14)], 2, [13, 16], [[16, 17, 19], [13, 15, 17]]⟩,
  ⟨[(0, 2), (1, 2), (2, 12), (3, 5), (4, 13), (5, 14), (6, 12), (7, 9), (8, 12), (9, 10), (10, 12), (11, 12), (12, 14), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 265, 521, 17, 34889, 145041481, 17794672713, 4, 1124425, 35989577, 586877839433],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [29], [], [], [], [], [32], [], [5], [], [5, 6], [], [], [1], [], [0, 1], [], [], [2], [], [2, 3], [], [], [], [15], [], [13], [], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 25, 26], [13, 14], [], [], [21], [], [20, 21], [], [], [9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35], [8, 9], [11], [5, 6, 7], [26], [5, 6, 7, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 15, 16, 17, 18, 19], [0, 1, 4, 5, 6, 7, 10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 16, 17], [30, 32], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 15, 16, 17, 18, 19, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 24, 25, 26, 30, 31, 32], [29, 33], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 30, 31, 32, 35], [0, 1, 4], [15, 18], [20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30, 31, 32, 33, 34, 35], [2, 3, 16]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3083


open D3083
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3083
noncomputable def D2575seed1_0 := weave 24 Bench.D2575.init Bench.D3083.init
theorem D2575v0 : Verified Wide16x1.dims Wide16x1.wires D2575seed1_0 0 D2575seed1_0 := start _ _ _
def D2575x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [55, 57, 58], [[55, 57, 58]]⟩,
  ⟨[(1, 2)], 1, [43, 45], [[43, 45, 57]]⟩,
  ⟨[], 1, [28, 29], [[28, 29, 45]]⟩,
  ⟨[(1, 3)], 2, [24, 25], [[25, 26, 58], [24, 26, 29]]⟩,
  ⟨[], 0, [2, 42], [[1, 2, 42]]⟩,
  ⟨[(5, 6)], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[], 1, [5, 60], [[4, 5, 60]]⟩,
  ⟨[(5, 7)], 2, [41, 54], [[41, 42, 53], [53, 54, 60]]⟩,
  ⟨[(2, 8)], 1, [44, 56], [[43, 44, 56]]⟩,
  ⟨[], 1, [51, 52], [[51, 52, 56]]⟩,
  ⟨[(2, 10)], 2, [48, 50], [[47, 50, 54], [47, 48, 51]]⟩,
  ⟨[(2, 9), (7, 10)], 2, [37, 39], [[37, 38, 41], [38, 39, 52]]⟩,
  ⟨[(8, 9)], 2, [40, 46], [[44, 46, 59], [39, 40, 59]]⟩,
  ⟨[(4, 10)], 1, [22, 23], [[22, 23, 25]]⟩,
  ⟨[(0, 10)], 2, [19, 20], [[19, 21, 23], [20, 21, 55]]⟩,
  ⟨[(4, 11)], 1, [33, 34], [[33, 34, 46]]⟩,
  ⟨[(1, 12)], 2, [27, 30], [[30, 31, 33], [27, 28, 31]]⟩,
  ⟨[(1, 11), (9, 12)], 2, [32, 35], [[32, 34, 36], [35, 36, 40]]⟩,
  ⟨[(2, 11), (4, 12)], 2, [16, 17], [[17, 18, 48], [16, 18, 20]]⟩,
  ⟨[(7, 12)], 1, [49, 61], [[49, 50, 61]]⟩,
  ⟨[(5, 12)], 2, [3, 7], [[7, 8, 61], [3, 5, 8]]⟩,
  ⟨[(5, 13)], 1, [12, 13], [[12, 13, 49]]⟩,
  ⟨[(5, 13)], 2, [6, 9], [[9, 10, 13], [6, 7, 10]]⟩,
  ⟨[(5, 13), (7, 14)], 2, [11, 14], [[14, 15, 17], [11, 12, 15]]⟩,
  ⟨[(0, 6), (1, 12), (2, 5), (3, 7), (4, 13), (5, 14), (6, 11), (7, 10), (8, 11), (9, 10), (10, 12), (11, 12), (12, 14)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [54, 56, 59], [[54, 56, 59]]⟩,
  ⟨[(1, 2)], 1, [55, 60], [[55, 56, 60]]⟩,
  ⟨[(2, 3)], 1, [4, 5], [[4, 5, 55]]⟩,
  ⟨[(3, 4)], 1, [3, 10], [[3, 4, 10]]⟩,
  ⟨[(0, 4)], 2, [9, 53], [[9, 10, 51], [51, 53, 54]]⟩,
  ⟨[(3, 5)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [42], [[1, 2, 42]]⟩,
  ⟨[(2, 5)], 2, [43], [[42, 43, 60]]⟩,
  ⟨[(4, 5)], 1, [8, 46], [[8, 9, 46]]⟩,
  ⟨[], 1, [48, 52], [[46, 48, 52]]⟩,
  ⟨[(3, 6)], 2, [33, 34], [[32, 33, 52], [32, 34, 53]]⟩,
  ⟨[(1, 7)], 1, [38, 39], [[38, 39, 59]]⟩,
  ⟨[(1, 8)], 2, [31, 35], [[35, 36, 38], [31, 34, 36]]⟩,
  ⟨[(3, 8)], 1, [50, 58], [[48, 50, 58]]⟩,
  ⟨[], 1, [27, 28], [[27, 28, 58]]⟩,
  ⟨[(8, 10)], 1, [49, 61], [[49, 50, 61]]⟩,
  ⟨[(8, 10)], 2, [23, 24], [[23, 25, 28], [24, 25, 61]]⟩,
  ⟨[(6, 10), (9, 11)], 2, [26, 29], [[26, 27, 30], [29, 30, 33]]⟩,
  ⟨[(8, 11)], 1, [47, 57], [[47, 49, 57]]⟩,
  ⟨[(5, 12)], 2, [7, 45], [[44, 45, 47], [7, 8, 44]]⟩,
  ⟨[(1, 11), (4, 12)], 2, [37, 40], [[40, 41, 43], [37, 39, 41]]⟩,
  ⟨[(4, 12)], 1, [14, 15], [[14, 15, 45]]⟩,
  ⟨[(1, 13)], 2, [6, 11], [[6, 7, 12], [11, 12, 14]]⟩,
  ⟨[(5, 13)], 1, [19, 20], [[19, 20, 57]]⟩,
  ⟨[(9, 13)], 2, [18, 21], [[18, 20, 22], [21, 22, 24]]⟩,
  ⟨[(1, 13), (9, 14)], 2, [13, 16], [[16, 17, 19], [13, 15, 17]]⟩,
  ⟨[(0, 2), (1, 2), (2, 12), (3, 5), (4, 13), (5, 14), (6, 12), (7, 9), (8, 12), (9, 10), (10, 12), (11, 12), (12, 14), (13, 14)], 0, [], []⟩] cnv)))))))
theorem D2575ck3 : checkChunk Wide16x1.dims Wide16x1.wires D2575x3 3 D2575seed1_0 = true := by decide +kernel
theorem D2575v3 : Verified Wide16x1.dims Wide16x1.wires D2575seed1_0 3 D2575x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D2575v0 D2575ck3
def D2575x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D2575x3)))))
theorem D2575ck6 : checkChunk Wide16x1.dims Wide16x1.wires D2575x6 3 D2575x3 = true := by decide +kernel
theorem D2575v6 : Verified Wide16x1.dims Wide16x1.wires D2575seed1_0 6 D2575x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D2575v3 D2575ck6
def D2575x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D2575x6)))))
theorem D2575ck9 : checkChunk Wide16x1.dims Wide16x1.wires D2575x9 3 D2575x6 = true := by decide +kernel
theorem D2575v9 : Verified Wide16x1.dims Wide16x1.wires D2575seed1_0 9 D2575x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D2575v6 D2575ck9
def D2575x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D2575x9)))))
theorem D2575ck12 : checkChunk Wide16x1.dims Wide16x1.wires D2575x12 3 D2575x9 = true := by decide +kernel
theorem D2575v12 : Verified Wide16x1.dims Wide16x1.wires D2575seed1_0 12 D2575x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D2575v9 D2575ck12
def D2575x15 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D2575x12)))))
theorem D2575ck15 : checkChunk Wide16x1.dims Wide16x1.wires D2575x15 3 D2575x12 = true := by decide +kernel
theorem D2575v15 : Verified Wide16x1.dims Wide16x1.wires D2575seed1_0 15 D2575x15 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D2575v12 D2575ck15
def D2575x18 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D2575x15)))))
theorem D2575ck18 : checkChunk Wide16x1.dims Wide16x1.wires D2575x18 3 D2575x15 = true := by decide +kernel
theorem D2575v18 : Verified Wide16x1.dims Wide16x1.wires D2575seed1_0 18 D2575x18 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D2575v15 D2575ck18
theorem D2575ck19 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 1 D2575x18 = true := by decide +kernel
theorem D2575v19 : Verified Wide16x1.dims Wide16x1.wires D2575seed1_0 19 (validMask Wide16x1.dims) := chunk_verified (n:=1) Wide16x1.good Wide16x1.perm D2575v18 D2575ck19
theorem D2575split1_0 : Full gs net Bench.D2575.init 19 ∧ Full gs net Bench.D3083.init 19 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D2575v19
theorem Bench.D2575.result : Certified Bench.D2575.D2575.patch 19 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2575.program_ok routing D2575split1_0.1
#print axioms Bench.D2575.result
theorem Bench.D3083.result : Certified Bench.D3083.D3083.patch 19 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3083.program_ok routing D2575split1_0.2
#print axioms Bench.D3083.result
