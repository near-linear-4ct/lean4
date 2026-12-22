import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D2555
namespace D2555
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 26), (1, 2), (1, 16), (1, 26), (2, 3), (2, 16), (3, 4), (3, 16), (3, 24), (4, 5), (4, 24), (5, 6), (5, 22), (5, 24), (6, 7), (6, 22), (7, 8), (7, 20), (7, 21), (7, 22), (8, 9), (8, 20), (9, 10), (9, 19), (9, 20), (10, 11), (10, 19), (11, 12), (11, 18), (11, 19), (12, 13), (12, 18), (12, 23), (13, 14), (13, 23), (13, 25), (14, 15), (14, 25), (15, 25), (15, 26), (16, 17), (16, 20), (16, 21), (16, 24), (16, 26), (17, 18), (17, 19), (17, 20), (17, 23), (17, 25), (17, 26), (18, 19), (18, 23), (19, 20), (20, 21), (21, 22), (21, 24), (22, 24), (23, 25), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [57, 58, 59], [[57, 58, 59]]⟩,
  ⟨[(1, 2)], 1, [44, 45], [[44, 45, 58]]⟩,
  ⟨[(2, 3)], 1, [43, 56], [[43, 44, 56]]⟩,
  ⟨[(0, 3)], 2, [19, 21], [[19, 20, 56], [20, 21, 57]]⟩,
  ⟨[(0, 4)], 1, [42, 49], [[42, 43, 49]]⟩,
  ⟨[(4, 5)], 1, [46, 52], [[42, 46, 52]]⟩,
  ⟨[], 1, [51, 61], [[51, 52, 61]]⟩,
  ⟨[(6, 7)], 1, [50, 60], [[50, 51, 60]]⟩,
  ⟨[], 1, [36, 37], [[36, 37, 60]]⟩,
  ⟨[], 1, [35, 39], [[35, 37, 39]]⟩,
  ⟨[(6, 9)], 2, [38, 41], [[38, 39, 40], [40, 41, 61]]⟩,
  ⟨[(8, 10)], 1, [32, 34], [[32, 34, 36]]⟩,
  ⟨[(7, 10)], 2, [33, 47], [[33, 34, 54], [47, 50, 54]]⟩,
  ⟨[(8, 11)], 1, [2], [[1, 2, 41]]⟩,
  ⟨[(5, 10)], 2, [0, 4], [[0, 2, 5], [4, 5, 46]]⟩,
  ⟨[(8, 11)], 1, [48, 53], [[47, 48, 53]]⟩,
  ⟨[(5, 11)], 2, [29, 31], [[30, 31, 53], [29, 30, 33]]⟩,
  ⟨[(4, 11), (5, 12)], 2, [55], [[48, 49, 55]]⟩,
  ⟨[], 1, [25, 26], [[25, 26, 55]]⟩,
  ⟨[(5, 12)], 2, [24, 27], [[24, 25, 28], [27, 28, 31]]⟩,
  ⟨[(3, 11), (5, 12)], 2, [18, 22], [[18, 19, 23], [22, 23, 26]]⟩,
  ⟨[(0, 12)], 1, [16, 17], [[16, 17, 21]]⟩,
  ⟨[(1, 12)], 2, [13, 15], [[13, 14, 17], [14, 15, 59]]⟩,
  ⟨[(2, 13)], 1, [9, 10], [[9, 10, 45]]⟩,
  ⟨[(8, 14)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(2, 13), (8, 14)], 2, [8, 11], [[8, 10, 12], [11, 12, 15]]⟩,
  ⟨[(0, 10), (1, 2), (2, 8), (3, 13), (4, 14), (5, 12), (6, 8), (7, 11), (8, 10), (9, 13), (10, 12), (11, 14), (12, 14), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 4398046511121, 1229269321, 38086985, 600393, 1124681, 18761, 17872267593, 1097, 142426319177, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [17], [], [3], [], [2, 3], [], [], [0], [], [], [0, 1], [], [5], [], [], [], [5, 7], [], [8], [], [], [8, 9], [], [10], [], [], [10, 11], [], [15], [], [], [22], [], [], [25], [23, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [0, 1, 2, 3, 4, 5, 6, 7, 31, 32, 33, 34, 35], [0, 1, 2, 3, 4, 5, 6, 7, 32, 34, 35], [2, 3, 4], [17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 30, 31, 32, 33, 34, 35], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 30, 31, 32, 33, 34, 35], [0, 1, 2, 3, 4, 5, 6, 7, 30, 31, 32, 33, 34, 35], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 30, 31, 32, 33, 34, 35], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 26, 27, 30, 31, 32, 33, 34, 35], [17, 18, 29], [10, 11, 14], [15, 20], [8, 9, 12], [31], [5, 7, 32], [0, 1, 5, 6, 7, 32, 35], [0, 1, 6], [22, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2555


open D2555
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2555
namespace Bench.D3836
namespace D3836
noncomputable def patch : Patch := ⟨16, 12, [(0, 1), (0, 15), (0, 25), (1, 2), (1, 24), (1, 25), (2, 3), (2, 20), (2, 24), (3, 4), (3, 20), (4, 5), (4, 17), (4, 20), (5, 6), (5, 16), (5, 17), (5, 18), (5, 19), (6, 7), (6, 16), (7, 8), (7, 16), (7, 23), (8, 9), (8, 23), (9, 10), (9, 23), (9, 27), (10, 11), (10, 27), (11, 12), (11, 26), (11, 27), (12, 13), (12, 22), (12, 26), (13, 14), (13, 22), (14, 15), (14, 18), (14, 21), (14, 22), (15, 21), (15, 25), (16, 19), (16, 23), (17, 18), (17, 20), (17, 21), (17, 24), (17, 25), (18, 19), (18, 21), (18, 22), (19, 22), (19, 23), (19, 26), (19, 27), (20, 24), (21, 25), (22, 26), (23, 27), (24, 25), (26, 27)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 4, 8], [[3, 4, 8]]⟩,
  ⟨[], 1, [7, 59], [[7, 8, 59]]⟩,
  ⟨[(1, 3)], 1, [5, 63], [[4, 5, 63]]⟩,
  ⟨[(1, 3)], 2, [48, 51], [[48, 50, 59], [50, 51, 63]]⟩,
  ⟨[], 1, [49, 60], [[49, 51, 60]]⟩,
  ⟨[(4, 5)], 1, [47, 53], [[47, 49, 53]]⟩,
  ⟨[], 1, [40, 41], [[40, 41, 53]]⟩,
  ⟨[(6, 7)], 1, [42, 54], [[40, 42, 54]]⟩,
  ⟨[(5, 8)], 1, [16, 17], [[16, 17, 47]]⟩,
  ⟨[(5, 8)], 2, [18, 55], [[17, 18, 52], [52, 54, 55]]⟩,
  ⟨[(3, 8), (5, 9)], 2, [11, 13], [[11, 12, 16], [12, 13, 48]]⟩,
  ⟨[(1, 9)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [44], [[1, 2, 44]]⟩,
  ⟨[(4, 9)], 2, [43], [[43, 44, 60]]⟩,
  ⟨[(6, 8)], 2, [39], [[39, 41, 43]]⟩,
  ⟨[(3, 8)], 1, [15, 45], [[15, 18, 45]]⟩,
  ⟨[], 1, [46, 56], [[45, 46, 56]]⟩,
  ⟨[], 1, [58, 62], [[56, 58, 62]]⟩,
  ⟨[(5, 11)], 2, [61, 64], [[55, 57, 61], [57, 58, 64]]⟩,
  ⟨[], 1, [32, 33], [[32, 33, 64]]⟩,
  ⟨[(10, 12)], 2, [31, 35], [[35, 36, 61], [31, 32, 36]]⟩,
  ⟨[(9, 12)], 1, [22, 23], [[22, 23, 46]]⟩,
  ⟨[(8, 13)], 2, [14, 19], [[19, 20, 22], [14, 15, 20]]⟩,
  ⟨[(1, 12), (2, 13)], 2, [6, 9], [[6, 7, 10], [9, 10, 13]]⟩,
  ⟨[(7, 12), (9, 13)], 2, [34, 37], [[34, 35, 38], [37, 38, 42]]⟩,
  ⟨[(8, 13)], 1, [21, 25], [[21, 23, 25]]⟩,
  ⟨[(5, 13)], 2, [24, 28], [[27, 28, 62], [24, 25, 27]]⟩,
  ⟨[(10, 13)], 2, [26, 29], [[26, 28, 30], [29, 30, 33]]⟩,
  ⟨[(0, 4), (1, 4), (2, 7), (3, 9), (4, 6), (5, 6), (6, 7), (8, 10), (9, 13), (10, 14), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[35401, 4681, 133705, 264777, 137, 2356412959305, 37130619465, 8931913, 17, 4, 4918364745, 287853129],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37], [], [], [], [23], [], [], [37], [], [7], [], [], [7, 8], [], [], [24], [], [], [], [10], [], [9, 10], [], [], [4], [], [3, 4], [], [], [0], [], [], [0, 1], [], [], [13], [], [5], [], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 26, 27, 29], [], [5, 6], [20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37], [19], [9, 10, 11], [24, 28], [7, 8, 25], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 24, 26, 27, 28, 29, 30, 31], [7, 8, 25, 33, 36, 37], [7, 8, 23, 25, 33, 34, 35, 36, 37], [26], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 26, 27, 29, 30], [0, 1, 2, 3, 4, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 26, 27], [0, 1, 2, 3, 4, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [9, 10, 11, 18, 19], [0, 1, 2, 3, 4, 9, 10, 11, 14, 16, 17, 18, 19], [2, 3, 4, 9, 10, 11, 17, 18, 19], [36, 37], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37], [12, 13], [2, 3, 4], [23, 35], [0, 1, 14]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3836


open D3836
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3836
noncomputable def D2555seed1_0 := weave 24 Bench.D2555.init Bench.D3836.init
theorem D2555v0 : Verified Wide16x1.dims Wide16x1.wires D2555seed1_0 0 D2555seed1_0 := start _ _ _
def D2555x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [57, 58, 59], [[57, 58, 59]]⟩,
  ⟨[(1, 2)], 1, [44, 45], [[44, 45, 58]]⟩,
  ⟨[(2, 3)], 1, [43, 56], [[43, 44, 56]]⟩,
  ⟨[(0, 3)], 2, [19, 21], [[19, 20, 56], [20, 21, 57]]⟩,
  ⟨[(0, 4)], 1, [42, 49], [[42, 43, 49]]⟩,
  ⟨[(4, 5)], 1, [46, 52], [[42, 46, 52]]⟩,
  ⟨[], 1, [51, 61], [[51, 52, 61]]⟩,
  ⟨[(6, 7)], 1, [50, 60], [[50, 51, 60]]⟩,
  ⟨[], 1, [36, 37], [[36, 37, 60]]⟩,
  ⟨[], 1, [35, 39], [[35, 37, 39]]⟩,
  ⟨[(6, 9)], 2, [38, 41], [[38, 39, 40], [40, 41, 61]]⟩,
  ⟨[(8, 10)], 1, [32, 34], [[32, 34, 36]]⟩,
  ⟨[(7, 10)], 2, [33, 47], [[33, 34, 54], [47, 50, 54]]⟩,
  ⟨[(8, 11)], 1, [2], [[1, 2, 41]]⟩,
  ⟨[(5, 10)], 2, [0, 4], [[0, 2, 5], [4, 5, 46]]⟩,
  ⟨[(8, 11)], 1, [48, 53], [[47, 48, 53]]⟩,
  ⟨[(5, 11)], 2, [29, 31], [[30, 31, 53], [29, 30, 33]]⟩,
  ⟨[(4, 11), (5, 12)], 2, [55], [[48, 49, 55]]⟩,
  ⟨[], 1, [25, 26], [[25, 26, 55]]⟩,
  ⟨[(5, 12)], 2, [24, 27], [[24, 25, 28], [27, 28, 31]]⟩,
  ⟨[(3, 11), (5, 12)], 2, [18, 22], [[18, 19, 23], [22, 23, 26]]⟩,
  ⟨[(0, 12)], 1, [16, 17], [[16, 17, 21]]⟩,
  ⟨[(1, 12)], 2, [13, 15], [[13, 14, 17], [14, 15, 59]]⟩,
  ⟨[(2, 13)], 1, [9, 10], [[9, 10, 45]]⟩,
  ⟨[(8, 14)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(2, 13), (8, 14)], 2, [8, 11], [[8, 10, 12], [11, 12, 15]]⟩,
  ⟨[(0, 10), (1, 2), (2, 8), (3, 13), (4, 14), (5, 12), (6, 8), (7, 11), (8, 10), (9, 13), (10, 12), (11, 14), (12, 14), (13, 14)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [3, 4, 8], [[3, 4, 8]]⟩,
  ⟨[], 1, [7, 59], [[7, 8, 59]]⟩,
  ⟨[(1, 3)], 1, [5, 63], [[4, 5, 63]]⟩,
  ⟨[(1, 3)], 2, [48, 51], [[48, 50, 59], [50, 51, 63]]⟩,
  ⟨[], 1, [49, 60], [[49, 51, 60]]⟩,
  ⟨[(4, 5)], 1, [47, 53], [[47, 49, 53]]⟩,
  ⟨[], 1, [40, 41], [[40, 41, 53]]⟩,
  ⟨[(6, 7)], 1, [42, 54], [[40, 42, 54]]⟩,
  ⟨[(5, 8)], 1, [16, 17], [[16, 17, 47]]⟩,
  ⟨[(5, 8)], 2, [18, 55], [[17, 18, 52], [52, 54, 55]]⟩,
  ⟨[(3, 8), (5, 9)], 2, [11, 13], [[11, 12, 16], [12, 13, 48]]⟩,
  ⟨[(1, 9)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [44], [[1, 2, 44]]⟩,
  ⟨[(4, 9)], 2, [43], [[43, 44, 60]]⟩,
  ⟨[(6, 8)], 2, [39], [[39, 41, 43]]⟩,
  ⟨[(3, 8)], 1, [15, 45], [[15, 18, 45]]⟩,
  ⟨[], 1, [46, 56], [[45, 46, 56]]⟩,
  ⟨[], 1, [58, 62], [[56, 58, 62]]⟩,
  ⟨[(5, 11)], 2, [61, 64], [[55, 57, 61], [57, 58, 64]]⟩,
  ⟨[], 1, [32, 33], [[32, 33, 64]]⟩,
  ⟨[(10, 12)], 2, [31, 35], [[35, 36, 61], [31, 32, 36]]⟩,
  ⟨[(9, 12)], 1, [22, 23], [[22, 23, 46]]⟩,
  ⟨[(8, 13)], 2, [14, 19], [[19, 20, 22], [14, 15, 20]]⟩,
  ⟨[(1, 12), (2, 13)], 2, [6, 9], [[6, 7, 10], [9, 10, 13]]⟩,
  ⟨[(7, 12), (9, 13)], 2, [34, 37], [[34, 35, 38], [37, 38, 42]]⟩,
  ⟨[(8, 13)], 1, [21, 25], [[21, 23, 25]]⟩,
  ⟨[(5, 13)], 2, [24, 28], [[27, 28, 62], [24, 25, 27]]⟩,
  ⟨[(10, 13)], 2, [26, 29], [[26, 28, 30], [29, 30, 33]]⟩,
  ⟨[(0, 4), (1, 4), (2, 7), (3, 9), (4, 6), (5, 6), (6, 7), (8, 10), (9, 13), (10, 14), (13, 14)], 0, [], []⟩] cnv)))))))
theorem D2555ck3 : checkChunk Wide16x1.dims Wide16x1.wires D2555x3 3 D2555seed1_0 = true := by decide +kernel
theorem D2555v3 : Verified Wide16x1.dims Wide16x1.wires D2555seed1_0 3 D2555x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D2555v0 D2555ck3
def D2555x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D2555x3)))))
theorem D2555ck6 : checkChunk Wide16x1.dims Wide16x1.wires D2555x6 3 D2555x3 = true := by decide +kernel
theorem D2555v6 : Verified Wide16x1.dims Wide16x1.wires D2555seed1_0 6 D2555x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D2555v3 D2555ck6
def D2555x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D2555x6)))))
theorem D2555ck9 : checkChunk Wide16x1.dims Wide16x1.wires D2555x9 3 D2555x6 = true := by decide +kernel
theorem D2555v9 : Verified Wide16x1.dims Wide16x1.wires D2555seed1_0 9 D2555x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D2555v6 D2555ck9
def D2555x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D2555x9)))))
theorem D2555ck12 : checkChunk Wide16x1.dims Wide16x1.wires D2555x12 3 D2555x9 = true := by decide +kernel
theorem D2555v12 : Verified Wide16x1.dims Wide16x1.wires D2555seed1_0 12 D2555x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D2555v9 D2555ck12
def D2555x15 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D2555x12)))))
theorem D2555ck15 : checkChunk Wide16x1.dims Wide16x1.wires D2555x15 3 D2555x12 = true := by decide +kernel
theorem D2555v15 : Verified Wide16x1.dims Wide16x1.wires D2555seed1_0 15 D2555x15 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D2555v12 D2555ck15
theorem D2555ck16 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 1 D2555x15 = true := by decide +kernel
theorem D2555v16 : Verified Wide16x1.dims Wide16x1.wires D2555seed1_0 16 (validMask Wide16x1.dims) := chunk_verified (n:=1) Wide16x1.good Wide16x1.perm D2555v15 D2555ck16
theorem D2555split1_0 : Full gs net Bench.D2555.init 16 ∧ Full gs net Bench.D3836.init 16 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D2555v16
theorem Bench.D2555.result : Certified Bench.D2555.D2555.patch 16 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2555.program_ok routing D2555split1_0.1
#print axioms Bench.D2555.result
theorem Bench.D3836.result : Certified Bench.D3836.D3836.patch 16 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3836.program_ok routing D2555split1_0.2
#print axioms Bench.D3836.result
