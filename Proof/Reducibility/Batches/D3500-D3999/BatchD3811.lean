import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D3811
namespace D3811
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 25), (1, 2), (1, 23), (1, 25), (2, 3), (2, 20), (2, 23), (3, 4), (3, 20), (4, 5), (4, 16), (4, 19), (4, 20), (5, 6), (5, 19), (6, 7), (6, 19), (6, 22), (7, 8), (7, 22), (8, 9), (8, 22), (8, 24), (9, 10), (9, 24), (10, 11), (10, 18), (10, 24), (11, 12), (11, 16), (11, 17), (11, 18), (12, 13), (12, 17), (13, 14), (13, 17), (13, 21), (13, 26), (14, 15), (14, 26), (15, 25), (15, 26), (16, 17), (16, 18), (16, 19), (16, 20), (16, 21), (17, 21), (18, 19), (18, 22), (18, 24), (19, 22), (20, 21), (20, 23), (21, 23), (21, 25), (21, 26), (22, 24), (23, 25), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [47, 48, 54], [[47, 48, 54]]⟩,
  ⟨[(1, 2)], 1, [44, 49], [[44, 48, 49]]⟩,
  ⟨[(1, 3)], 1, [55, 56], [[54, 55, 56]]⟩,
  ⟨[], 1, [57, 60], [[56, 57, 60]]⟩,
  ⟨[(1, 5)], 1, [37, 38], [[37, 38, 49]]⟩,
  ⟨[(4, 5)], 2, [39, 61], [[57, 58, 61], [38, 39, 58]]⟩,
  ⟨[(0, 6)], 1, [12, 14], [[12, 14, 47]]⟩,
  ⟨[(6, 7)], 1, [13, 46], [[12, 13, 46]]⟩,
  ⟨[], 1, [45, 50], [[45, 46, 50]]⟩,
  ⟨[(2, 9)], 2, [32, 33], [[31, 33, 45], [31, 32, 44]]⟩,
  ⟨[(3, 9)], 1, [7, 8], [[7, 8, 55]]⟩,
  ⟨[(1, 9)], 2, [3, 5], [[4, 5, 60], [3, 4, 8]]⟩,
  ⟨[(4, 9), (8, 10)], 2, [30, 34], [[34, 35, 37], [30, 32, 35]]⟩,
  ⟨[(3, 10)], 1, [27, 28], [[27, 28, 33]]⟩,
  ⟨[], 1, [29, 52], [[28, 29, 52]]⟩,
  ⟨[(2, 11)], 2, [53, 59], [[51, 52, 59], [50, 51, 53]]⟩,
  ⟨[(0, 12)], 1, [42, 43], [[42, 43, 61]]⟩,
  ⟨[(12, 13)], 1, [2], [[1, 2, 42]]⟩,
  ⟨[(8, 12)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(5, 11), (8, 12)], 2, [36, 40], [[36, 39, 41], [40, 41, 43]]⟩,
  ⟨[(1, 11), (6, 12)], 2, [6, 9], [[9, 10, 14], [6, 7, 10]]⟩,
  ⟨[(5, 12)], 1, [18, 19], [[18, 19, 53]]⟩,
  ⟨[(7, 13)], 2, [11, 15], [[11, 13, 16], [15, 16, 18]]⟩,
  ⟨[(2, 13)], 1, [25, 26], [[25, 26, 29]]⟩,
  ⟨[(0, 13)], 2, [22, 23], [[23, 24, 59], [22, 24, 26]]⟩,
  ⟨[(7, 13)], 2, [17, 20], [[17, 19, 21], [20, 21, 23]]⟩,
  ⟨[(0, 8), (1, 4), (2, 11), (3, 5), (4, 12), (5, 11), (6, 13), (7, 14), (8, 14), (9, 14), (11, 14), (12, 14), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4681, 4468148809, 307399241, 8777, 137, 293304699465, 559689, 17, 17992265, 4, 568182606409],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [12], [], [], [22], [], [9], [], [], [], [8, 9], [], [5], [], [5, 6], [], [], [0], [], [0, 1], [], [], [3], [], [], [3, 4], [], [0, 1, 2, 3, 4, 5, 6, 7, 15, 16, 17, 18, 24, 26, 27], [], [18], [], [20], [], [19, 20], [], [], [], [10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 15, 16, 17, 18, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 15, 16, 17, 26, 27], [27], [8, 9, 28], [0, 1, 2, 3, 4, 5, 6, 7, 15, 16, 17, 18, 19, 20, 24, 25, 26, 27, 31, 34], [19, 20, 31], [0, 1, 2, 3, 4, 5, 6, 7, 15, 16, 17], [0, 1, 2, 3, 4, 15, 17], [3, 4, 17], [5, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 18, 19, 20, 24, 25, 26, 27, 28, 31, 34, 35], [22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 31, 33, 34, 35], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 33, 34, 35], [30], [0, 1, 2], [12, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3811


open D3811
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3811
namespace Bench.D4400
namespace D4400
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 24), (0, 25), (1, 2), (1, 25), (1, 26), (2, 3), (2, 26), (3, 4), (3, 22), (3, 26), (4, 5), (4, 22), (4, 23), (5, 6), (5, 23), (6, 7), (6, 16), (6, 17), (6, 23), (7, 8), (7, 17), (7, 21), (8, 9), (8, 21), (9, 10), (9, 20), (9, 21), (10, 11), (10, 19), (10, 20), (11, 12), (11, 19), (12, 13), (12, 18), (12, 19), (13, 14), (13, 18), (14, 15), (14, 16), (14, 18), (14, 24), (15, 24), (16, 17), (16, 18), (16, 22), (16, 23), (16, 24), (17, 18), (17, 19), (17, 20), (17, 21), (18, 19), (19, 20), (20, 21), (22, 23), (22, 24), (22, 25), (22, 26), (24, 25), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [18, 20, 47], [[18, 20, 47]]⟩,
  ⟨[], 1, [46, 56], [[46, 47, 56]]⟩,
  ⟨[(0, 3)], 1, [19, 44], [[18, 19, 44]]⟩,
  ⟨[(2, 4)], 1, [48, 57], [[46, 48, 57]]⟩,
  ⟨[(4, 5)], 1, [40, 42], [[40, 42, 48]]⟩,
  ⟨[(2, 6)], 2, [41, 49], [[44, 45, 49], [40, 41, 45]]⟩,
  ⟨[(5, 6)], 1, [37, 38], [[37, 38, 41]]⟩,
  ⟨[], 1, [34, 35], [[34, 35, 38]]⟩,
  ⟨[(5, 7)], 2, [36, 50], [[35, 36, 53], [49, 50, 53]]⟩,
  ⟨[(4, 8)], 1, [58, 60], [[57, 58, 60]]⟩,
  ⟨[(8, 9)], 1, [59, 61], [[58, 59, 61]]⟩,
  ⟨[(9, 10)], 1, [10, 11], [[10, 11, 59]]⟩,
  ⟨[(0, 11)], 2, [9, 14], [[13, 14, 56], [9, 10, 13]]⟩,
  ⟨[(1, 10)], 2, [12, 15], [[15, 16, 20], [12, 14, 16]]⟩,
  ⟨[(9, 11)], 1, [5, 6], [[5, 6, 61]]⟩,
  ⟨[(0, 11)], 2, [4, 7], [[4, 6, 8], [7, 8, 11]]⟩,
  ⟨[(8, 12)], 1, [2, 3], [[2, 3, 60]]⟩,
  ⟨[(12, 13)], 1, [43], [[1, 2, 43]]⟩,
  ⟨[(2, 12)], 2, [39], [[39, 42, 43]]⟩,
  ⟨[(7, 12)], 1, [32, 33], [[32, 33, 36]]⟩,
  ⟨[], 1, [29, 30], [[29, 30, 33]]⟩,
  ⟨[(4, 13)], 2, [31, 51], [[30, 31, 54], [50, 51, 54]]⟩,
  ⟨[(0, 13), (2, 14)], 2, [0], [[0, 3, 5]]⟩,
  ⟨[(2, 13)], 1, [52, 55], [[51, 52, 55]]⟩,
  ⟨[(3, 14)], 2, [17, 23], [[22, 23, 52], [17, 19, 22]]⟩,
  ⟨[(0, 13), (3, 14)], 2, [26, 28], [[26, 27, 31], [27, 28, 55]]⟩,
  ⟨[(3, 13)], 2, [21, 24], [[21, 23, 25], [24, 25, 28]]⟩,
  ⟨[(0, 2), (1, 11), (2, 8), (3, 11), (4, 10), (5, 9), (6, 8), (7, 13), (8, 14), (9, 11), (11, 12), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[299665, 561809, 39277728401, 1159893649, 153260689, 8557201, 1169, 17041, 4, 8, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [7], [], [], [15], [], [], [15, 16], [], [21], [], [], [19], [], [], [], [18, 19], [], [5], [], [], [0], [], [], [0, 1], [], [], [2], [], [10], [], [], [10, 11], [], [27], [], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 25, 26, 27, 28, 29, 30, 33], [27, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [33], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 25, 26, 29, 33], [18, 19, 20, 21, 34, 35], [18, 19, 35], [7, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 32, 34, 35], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 25, 26], [0, 1, 2, 3, 4, 5, 6, 8, 9], [0, 1, 3, 4, 5, 6], [4, 5], [10, 11, 25], [2, 8], [0, 1, 3], [20, 21], [7, 14, 15, 16, 17, 22, 23, 24], [7, 15, 16, 17, 22, 23], [15, 16, 22], [14], [7, 17]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4400


open D4400
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D4400
noncomputable def D3811seed1_0 := weave 24 Bench.D3811.init Bench.D4400.init
theorem D3811v0 : Verified Wide16x1.dims Wide16x1.wires D3811seed1_0 0 D3811seed1_0 := start _ _ _
def D3811x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [47, 48, 54], [[47, 48, 54]]⟩,
  ⟨[(1, 2)], 1, [44, 49], [[44, 48, 49]]⟩,
  ⟨[(1, 3)], 1, [55, 56], [[54, 55, 56]]⟩,
  ⟨[], 1, [57, 60], [[56, 57, 60]]⟩,
  ⟨[(1, 5)], 1, [37, 38], [[37, 38, 49]]⟩,
  ⟨[(4, 5)], 2, [39, 61], [[57, 58, 61], [38, 39, 58]]⟩,
  ⟨[(0, 6)], 1, [12, 14], [[12, 14, 47]]⟩,
  ⟨[(6, 7)], 1, [13, 46], [[12, 13, 46]]⟩,
  ⟨[], 1, [45, 50], [[45, 46, 50]]⟩,
  ⟨[(2, 9)], 2, [32, 33], [[31, 33, 45], [31, 32, 44]]⟩,
  ⟨[(3, 9)], 1, [7, 8], [[7, 8, 55]]⟩,
  ⟨[(1, 9)], 2, [3, 5], [[4, 5, 60], [3, 4, 8]]⟩,
  ⟨[(4, 9), (8, 10)], 2, [30, 34], [[34, 35, 37], [30, 32, 35]]⟩,
  ⟨[(3, 10)], 1, [27, 28], [[27, 28, 33]]⟩,
  ⟨[], 1, [29, 52], [[28, 29, 52]]⟩,
  ⟨[(2, 11)], 2, [53, 59], [[51, 52, 59], [50, 51, 53]]⟩,
  ⟨[(0, 12)], 1, [42, 43], [[42, 43, 61]]⟩,
  ⟨[(12, 13)], 1, [2], [[1, 2, 42]]⟩,
  ⟨[(8, 12)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(5, 11), (8, 12)], 2, [36, 40], [[36, 39, 41], [40, 41, 43]]⟩,
  ⟨[(1, 11), (6, 12)], 2, [6, 9], [[9, 10, 14], [6, 7, 10]]⟩,
  ⟨[(5, 12)], 1, [18, 19], [[18, 19, 53]]⟩,
  ⟨[(7, 13)], 2, [11, 15], [[11, 13, 16], [15, 16, 18]]⟩,
  ⟨[(2, 13)], 1, [25, 26], [[25, 26, 29]]⟩,
  ⟨[(0, 13)], 2, [22, 23], [[23, 24, 59], [22, 24, 26]]⟩,
  ⟨[(7, 13)], 2, [17, 20], [[17, 19, 21], [20, 21, 23]]⟩,
  ⟨[(0, 8), (1, 4), (2, 11), (3, 5), (4, 12), (5, 11), (6, 13), (7, 14), (8, 14), (9, 14), (11, 14), (12, 14), (13, 14)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [18, 20, 47], [[18, 20, 47]]⟩,
  ⟨[], 1, [46, 56], [[46, 47, 56]]⟩,
  ⟨[(0, 3)], 1, [19, 44], [[18, 19, 44]]⟩,
  ⟨[(2, 4)], 1, [48, 57], [[46, 48, 57]]⟩,
  ⟨[(4, 5)], 1, [40, 42], [[40, 42, 48]]⟩,
  ⟨[(2, 6)], 2, [41, 49], [[44, 45, 49], [40, 41, 45]]⟩,
  ⟨[(5, 6)], 1, [37, 38], [[37, 38, 41]]⟩,
  ⟨[], 1, [34, 35], [[34, 35, 38]]⟩,
  ⟨[(5, 7)], 2, [36, 50], [[35, 36, 53], [49, 50, 53]]⟩,
  ⟨[(4, 8)], 1, [58, 60], [[57, 58, 60]]⟩,
  ⟨[(8, 9)], 1, [59, 61], [[58, 59, 61]]⟩,
  ⟨[(9, 10)], 1, [10, 11], [[10, 11, 59]]⟩,
  ⟨[(0, 11)], 2, [9, 14], [[13, 14, 56], [9, 10, 13]]⟩,
  ⟨[(1, 10)], 2, [12, 15], [[15, 16, 20], [12, 14, 16]]⟩,
  ⟨[(9, 11)], 1, [5, 6], [[5, 6, 61]]⟩,
  ⟨[(0, 11)], 2, [4, 7], [[4, 6, 8], [7, 8, 11]]⟩,
  ⟨[(8, 12)], 1, [2, 3], [[2, 3, 60]]⟩,
  ⟨[(12, 13)], 1, [43], [[1, 2, 43]]⟩,
  ⟨[(2, 12)], 2, [39], [[39, 42, 43]]⟩,
  ⟨[(7, 12)], 1, [32, 33], [[32, 33, 36]]⟩,
  ⟨[], 1, [29, 30], [[29, 30, 33]]⟩,
  ⟨[(4, 13)], 2, [31, 51], [[30, 31, 54], [50, 51, 54]]⟩,
  ⟨[(0, 13), (2, 14)], 2, [0], [[0, 3, 5]]⟩,
  ⟨[(2, 13)], 1, [52, 55], [[51, 52, 55]]⟩,
  ⟨[(3, 14)], 2, [17, 23], [[22, 23, 52], [17, 19, 22]]⟩,
  ⟨[(0, 13), (3, 14)], 2, [26, 28], [[26, 27, 31], [27, 28, 55]]⟩,
  ⟨[(3, 13)], 2, [21, 24], [[21, 23, 25], [24, 25, 28]]⟩,
  ⟨[(0, 2), (1, 11), (2, 8), (3, 11), (4, 10), (5, 9), (6, 8), (7, 13), (8, 14), (9, 11), (11, 12), (13, 14)], 0, [], []⟩] cnv)))))))
theorem D3811ck3 : checkChunk Wide16x1.dims Wide16x1.wires D3811x3 3 D3811seed1_0 = true := by decide +kernel
theorem D3811v3 : Verified Wide16x1.dims Wide16x1.wires D3811seed1_0 3 D3811x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D3811v0 D3811ck3
def D3811x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D3811x3)))))
theorem D3811ck6 : checkChunk Wide16x1.dims Wide16x1.wires D3811x6 3 D3811x3 = true := by decide +kernel
theorem D3811v6 : Verified Wide16x1.dims Wide16x1.wires D3811seed1_0 6 D3811x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D3811v3 D3811ck6
def D3811x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D3811x6)))))
theorem D3811ck9 : checkChunk Wide16x1.dims Wide16x1.wires D3811x9 3 D3811x6 = true := by decide +kernel
theorem D3811v9 : Verified Wide16x1.dims Wide16x1.wires D3811seed1_0 9 D3811x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D3811v6 D3811ck9
def D3811x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D3811x9)))))
theorem D3811ck12 : checkChunk Wide16x1.dims Wide16x1.wires D3811x12 3 D3811x9 = true := by decide +kernel
theorem D3811v12 : Verified Wide16x1.dims Wide16x1.wires D3811seed1_0 12 D3811x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D3811v9 D3811ck12
def D3811x15 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D3811x12)))))
theorem D3811ck15 : checkChunk Wide16x1.dims Wide16x1.wires D3811x15 3 D3811x12 = true := by decide +kernel
theorem D3811v15 : Verified Wide16x1.dims Wide16x1.wires D3811seed1_0 15 D3811x15 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D3811v12 D3811ck15
theorem D3811ck18 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 3 D3811x15 = true := by decide +kernel
theorem D3811v18 : Verified Wide16x1.dims Wide16x1.wires D3811seed1_0 18 (validMask Wide16x1.dims) := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D3811v15 D3811ck18
theorem D3811split1_0 : Full gs net Bench.D3811.init 18 ∧ Full gs net Bench.D4400.init 18 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D3811v18
theorem Bench.D3811.result : Certified Bench.D3811.D3811.patch 18 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3811.program_ok routing D3811split1_0.1
#print axioms Bench.D3811.result
theorem Bench.D4400.result : Certified Bench.D4400.D4400.patch 18 :=
  DFlat.Cache.certify LocalDB.valid Bench.D4400.program_ok routing D3811split1_0.2
#print axioms Bench.D4400.result
