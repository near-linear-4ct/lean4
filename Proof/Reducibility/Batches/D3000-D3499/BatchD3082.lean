import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D3082
namespace D3082
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 25), (1, 2), (1, 21), (1, 25), (2, 3), (2, 21), (3, 4), (3, 16), (3, 17), (3, 21), (4, 5), (4, 17), (5, 6), (5, 17), (5, 22), (6, 7), (6, 22), (7, 8), (7, 18), (7, 22), (7, 23), (8, 9), (8, 23), (9, 10), (9, 19), (9, 23), (10, 11), (10, 19), (11, 12), (11, 16), (11, 19), (11, 20), (11, 24), (12, 13), (12, 24), (13, 14), (13, 24), (13, 26), (14, 15), (14, 26), (15, 25), (15, 26), (16, 17), (16, 18), (16, 19), (16, 20), (16, 21), (17, 18), (17, 22), (18, 19), (18, 22), (18, 23), (19, 23), (20, 21), (20, 24), (20, 25), (20, 26), (21, 25), (24, 26), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [26, 27, 54], [[26, 27, 54]]⟩,
  ⟨[], 1, [51, 53], [[51, 53, 54]]⟩,
  ⟨[(2, 3)], 1, [45, 46], [[45, 46, 51]]⟩,
  ⟨[(0, 4)], 1, [25, 29], [[25, 26, 29]]⟩,
  ⟨[(0, 4)], 2, [28, 31], [[31, 32, 46], [28, 29, 32]]⟩,
  ⟨[], 1, [33, 47], [[31, 33, 47]]⟩,
  ⟨[], 1, [48, 55], [[47, 48, 55]]⟩,
  ⟨[(6, 7)], 1, [9, 11], [[9, 11, 48]]⟩,
  ⟨[(3, 8)], 2, [10, 49], [[44, 45, 49], [9, 10, 44]]⟩,
  ⟨[], 1, [50, 52], [[49, 50, 52]]⟩,
  ⟨[(2, 8)], 2, [21, 22], [[20, 21, 52], [20, 22, 53]]⟩,
  ⟨[(5, 9)], 1, [34, 56], [[33, 34, 56]]⟩,
  ⟨[], 1, [58, 60], [[56, 58, 60]]⟩,
  ⟨[(6, 11)], 2, [59, 61], [[57, 58, 61], [55, 57, 59]]⟩,
  ⟨[(3, 11)], 1, [6, 7], [[6, 7, 11]]⟩,
  ⟨[(10, 11)], 2, [3, 5], [[3, 4, 7], [4, 5, 59]]⟩,
  ⟨[(3, 12)], 1, [42, 43], [[42, 43, 61]]⟩,
  ⟨[(12, 13)], 1, [2], [[1, 2, 42]]⟩,
  ⟨[(3, 12)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(1, 11), (5, 12)], 2, [19, 23], [[19, 22, 24], [23, 24, 27]]⟩,
  ⟨[(9, 12)], 1, [30, 36], [[30, 34, 36]]⟩,
  ⟨[(6, 12)], 2, [35, 39], [[35, 36, 38], [38, 39, 60]]⟩,
  ⟨[(2, 13)], 1, [15, 16], [[15, 16, 50]]⟩,
  ⟨[(7, 14)], 2, [8, 12], [[12, 13, 15], [8, 10, 13]]⟩,
  ⟨[(2, 13), (3, 14)], 2, [37, 40], [[40, 41, 43], [37, 39, 41]]⟩,
  ⟨[(7, 13), (8, 14)], 2, [14, 17], [[14, 16, 18], [17, 18, 21]]⟩,
  ⟨[(0, 5), (2, 10), (3, 10), (4, 10), (5, 13), (6, 14), (7, 11), (8, 9), (9, 13), (11, 14), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 1097, 1200457, 76173641, 8900989257, 17, 69961, 4346185, 17490923849, 4, 585500348745],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [12], [], [15], [], [], [], [15, 17], [], [5], [], [4, 5], [], [], [0], [], [], [0, 1], [], [], [10], [], [], [10, 11], [], [32], [], [0, 1, 4, 5, 6, 10, 11, 22, 23, 24, 25, 26, 30, 31, 32, 33, 34, 35], [31, 32], [], [], [], [9], [], [7, 9], [], [], [3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [2, 3], [26], [0, 1, 4, 5, 6, 22, 24, 25, 26], [0, 1, 4, 5, 6, 10, 11, 22, 23, 24, 25, 26, 33, 34, 35], [0, 1, 4, 5, 6, 10, 11, 22, 23, 24, 25, 26, 29, 30, 31, 32, 33, 34, 35], [15, 17, 27], [0, 1, 4, 5, 6, 22, 24], [4, 5, 6], [10, 11, 23, 34, 35], [0, 1, 22], [23], [10, 11, 35], [0, 1, 4, 5, 6, 10, 11, 15, 17, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [21], [0, 1, 4, 5, 6, 10, 11, 12, 15, 16, 17, 19, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [7, 8, 9, 20, 21], [12, 16], [7, 8, 9], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3082


open D3082
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3082
namespace Bench.D3084
namespace D3084
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 25), (1, 2), (1, 22), (1, 25), (2, 3), (2, 22), (3, 4), (3, 19), (3, 22), (4, 5), (4, 19), (5, 6), (5, 16), (5, 19), (5, 20), (6, 7), (6, 20), (7, 8), (7, 20), (7, 23), (8, 9), (8, 23), (9, 10), (9, 23), (9, 26), (10, 11), (10, 26), (11, 12), (11, 24), (11, 26), (12, 13), (12, 24), (13, 14), (13, 16), (13, 17), (13, 21), (13, 24), (14, 15), (14, 17), (15, 17), (15, 18), (15, 25), (16, 17), (16, 18), (16, 19), (16, 20), (16, 21), (17, 18), (18, 19), (18, 22), (18, 25), (19, 22), (20, 21), (20, 23), (21, 23), (21, 24), (21, 26), (22, 25), (23, 26), (24, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [50, 51, 53], [[50, 51, 53]]⟩,
  ⟨[(1, 2)], 1, [52, 59], [[51, 52, 59]]⟩,
  ⟨[(2, 3)], 1, [42, 43], [[42, 43, 52]]⟩,
  ⟨[(0, 4)], 1, [45, 46], [[45, 46, 50]]⟩,
  ⟨[(3, 5)], 2, [41, 44], [[44, 45, 49], [41, 42, 49]]⟩,
  ⟨[(4, 5)], 1, [39, 40], [[39, 40, 41]]⟩,
  ⟨[(4, 5)], 2, [34, 35], [[34, 36, 40], [35, 36, 44]]⟩,
  ⟨[(3, 6)], 1, [14, 15], [[14, 15, 46]]⟩,
  ⟨[(3, 7)], 1, [37, 48], [[35, 37, 48]]⟩,
  ⟨[(6, 7)], 2, [16, 54], [[47, 48, 54], [14, 16, 47]]⟩,
  ⟨[], 1, [55, 56], [[54, 55, 56]]⟩,
  ⟨[], 1, [58, 60], [[56, 58, 60]]⟩,
  ⟨[(6, 10)], 2, [38, 61], [[57, 58, 61], [37, 38, 57]]⟩,
  ⟨[(3, 10)], 1, [11, 12], [[11, 12, 15]]⟩,
  ⟨[(1, 10)], 2, [8, 10], [[8, 9, 12], [9, 10, 53]]⟩,
  ⟨[(0, 11)], 1, [2], [[1, 2, 43]]⟩,
  ⟨[(2, 10)], 2, [0, 4], [[0, 2, 5], [4, 5, 59]]⟩,
  ⟨[(0, 10)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(7, 11)], 1, [13, 18], [[13, 16, 18]]⟩,
  ⟨[(8, 11)], 2, [17, 21], [[17, 18, 20], [20, 21, 55]]⟩,
  ⟨[], 1, [19, 23], [[19, 21, 23]]⟩,
  ⟨[(6, 12)], 2, [22, 26], [[25, 26, 60], [22, 23, 25]]⟩,
  ⟨[(9, 13)], 1, [32, 33], [[32, 33, 38]]⟩,
  ⟨[(3, 13)], 2, [29, 31], [[29, 30, 33], [30, 31, 61]]⟩,
  ⟨[(9, 13)], 2, [24, 27], [[27, 28, 31], [24, 26, 28]]⟩,
  ⟨[(1, 10), (2, 7), (3, 7), (4, 10), (5, 8), (6, 11), (7, 11), (8, 12), (9, 13), (10, 14), (11, 13), (12, 13)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18761, 73707170121, 4969969887561, 585, 67913, 142426646857, 17, 2238793, 1229597001, 4, 71969097],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [13], [], [12], [], [], [11, 12], [], [16], [], [], [16, 18], [], [], [10], [], [8, 10], [], [], [7], [], [6, 7], [], [], [1], [], [], [0, 1], [], [2], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 19, 20, 21, 22, 23, 24, 25], [], [], [2, 4], [], [27], [27, 29], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 19, 20, 21, 22, 23, 24, 25, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31], [16, 18, 26], [24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 19, 20, 21, 22, 23, 24], [27, 29, 31], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 35], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35], [11, 12, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 19, 20, 21, 22], [8, 9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 19, 20, 21], [2, 4, 20], [0, 1, 2, 3, 4, 19, 20], [13, 14], [5, 6, 7], [0, 1, 3]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3084


open D3084
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3084
noncomputable def D3082seed1_0 := weave 24 Bench.D3082.init Bench.D3084.init
theorem D3082v0 : Verified Wide16x1.dims Wide16x1.wires D3082seed1_0 0 D3082seed1_0 := start _ _ _
def D3082x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [26, 27, 54], [[26, 27, 54]]⟩,
  ⟨[], 1, [51, 53], [[51, 53, 54]]⟩,
  ⟨[(2, 3)], 1, [45, 46], [[45, 46, 51]]⟩,
  ⟨[(0, 4)], 1, [25, 29], [[25, 26, 29]]⟩,
  ⟨[(0, 4)], 2, [28, 31], [[31, 32, 46], [28, 29, 32]]⟩,
  ⟨[], 1, [33, 47], [[31, 33, 47]]⟩,
  ⟨[], 1, [48, 55], [[47, 48, 55]]⟩,
  ⟨[(6, 7)], 1, [9, 11], [[9, 11, 48]]⟩,
  ⟨[(3, 8)], 2, [10, 49], [[44, 45, 49], [9, 10, 44]]⟩,
  ⟨[], 1, [50, 52], [[49, 50, 52]]⟩,
  ⟨[(2, 8)], 2, [21, 22], [[20, 21, 52], [20, 22, 53]]⟩,
  ⟨[(5, 9)], 1, [34, 56], [[33, 34, 56]]⟩,
  ⟨[], 1, [58, 60], [[56, 58, 60]]⟩,
  ⟨[(6, 11)], 2, [59, 61], [[57, 58, 61], [55, 57, 59]]⟩,
  ⟨[(3, 11)], 1, [6, 7], [[6, 7, 11]]⟩,
  ⟨[(10, 11)], 2, [3, 5], [[3, 4, 7], [4, 5, 59]]⟩,
  ⟨[(3, 12)], 1, [42, 43], [[42, 43, 61]]⟩,
  ⟨[(12, 13)], 1, [2], [[1, 2, 42]]⟩,
  ⟨[(3, 12)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(1, 11), (5, 12)], 2, [19, 23], [[19, 22, 24], [23, 24, 27]]⟩,
  ⟨[(9, 12)], 1, [30, 36], [[30, 34, 36]]⟩,
  ⟨[(6, 12)], 2, [35, 39], [[35, 36, 38], [38, 39, 60]]⟩,
  ⟨[(2, 13)], 1, [15, 16], [[15, 16, 50]]⟩,
  ⟨[(7, 14)], 2, [8, 12], [[12, 13, 15], [8, 10, 13]]⟩,
  ⟨[(2, 13), (3, 14)], 2, [37, 40], [[40, 41, 43], [37, 39, 41]]⟩,
  ⟨[(7, 13), (8, 14)], 2, [14, 17], [[14, 16, 18], [17, 18, 21]]⟩,
  ⟨[(0, 5), (2, 10), (3, 10), (4, 10), (5, 13), (6, 14), (7, 11), (8, 9), (9, 13), (11, 14), (13, 14)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [50, 51, 53], [[50, 51, 53]]⟩,
  ⟨[(1, 2)], 1, [52, 59], [[51, 52, 59]]⟩,
  ⟨[(2, 3)], 1, [42, 43], [[42, 43, 52]]⟩,
  ⟨[(0, 4)], 1, [45, 46], [[45, 46, 50]]⟩,
  ⟨[(3, 5)], 2, [41, 44], [[44, 45, 49], [41, 42, 49]]⟩,
  ⟨[(4, 5)], 1, [39, 40], [[39, 40, 41]]⟩,
  ⟨[(4, 5)], 2, [34, 35], [[34, 36, 40], [35, 36, 44]]⟩,
  ⟨[(3, 6)], 1, [14, 15], [[14, 15, 46]]⟩,
  ⟨[(3, 7)], 1, [37, 48], [[35, 37, 48]]⟩,
  ⟨[(6, 7)], 2, [16, 54], [[47, 48, 54], [14, 16, 47]]⟩,
  ⟨[], 1, [55, 56], [[54, 55, 56]]⟩,
  ⟨[], 1, [58, 60], [[56, 58, 60]]⟩,
  ⟨[(6, 10)], 2, [38, 61], [[57, 58, 61], [37, 38, 57]]⟩,
  ⟨[(3, 10)], 1, [11, 12], [[11, 12, 15]]⟩,
  ⟨[(1, 10)], 2, [8, 10], [[8, 9, 12], [9, 10, 53]]⟩,
  ⟨[(0, 11)], 1, [2], [[1, 2, 43]]⟩,
  ⟨[(2, 10)], 2, [0, 4], [[0, 2, 5], [4, 5, 59]]⟩,
  ⟨[(0, 10)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(7, 11)], 1, [13, 18], [[13, 16, 18]]⟩,
  ⟨[(8, 11)], 2, [17, 21], [[17, 18, 20], [20, 21, 55]]⟩,
  ⟨[], 1, [19, 23], [[19, 21, 23]]⟩,
  ⟨[(6, 12)], 2, [22, 26], [[25, 26, 60], [22, 23, 25]]⟩,
  ⟨[(9, 13)], 1, [32, 33], [[32, 33, 38]]⟩,
  ⟨[(3, 13)], 2, [29, 31], [[29, 30, 33], [30, 31, 61]]⟩,
  ⟨[(9, 13)], 2, [24, 27], [[27, 28, 31], [24, 26, 28]]⟩,
  ⟨[(1, 10), (2, 7), (3, 7), (4, 10), (5, 8), (6, 11), (7, 11), (8, 12), (9, 13), (10, 14), (11, 13), (12, 13)], 0, [], []⟩] cnv)))))))
theorem D3082ck3 : checkChunk Wide16x1.dims Wide16x1.wires D3082x3 3 D3082seed1_0 = true := by decide +kernel
theorem D3082v3 : Verified Wide16x1.dims Wide16x1.wires D3082seed1_0 3 D3082x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D3082v0 D3082ck3
def D3082x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D3082x3)))))
theorem D3082ck6 : checkChunk Wide16x1.dims Wide16x1.wires D3082x6 3 D3082x3 = true := by decide +kernel
theorem D3082v6 : Verified Wide16x1.dims Wide16x1.wires D3082seed1_0 6 D3082x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D3082v3 D3082ck6
def D3082x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D3082x6)))))
theorem D3082ck9 : checkChunk Wide16x1.dims Wide16x1.wires D3082x9 3 D3082x6 = true := by decide +kernel
theorem D3082v9 : Verified Wide16x1.dims Wide16x1.wires D3082seed1_0 9 D3082x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D3082v6 D3082ck9
def D3082x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D3082x9)))))
theorem D3082ck12 : checkChunk Wide16x1.dims Wide16x1.wires D3082x12 3 D3082x9 = true := by decide +kernel
theorem D3082v12 : Verified Wide16x1.dims Wide16x1.wires D3082seed1_0 12 D3082x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D3082v9 D3082ck12
def D3082x15 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D3082x12)))))
theorem D3082ck15 : checkChunk Wide16x1.dims Wide16x1.wires D3082x15 3 D3082x12 = true := by decide +kernel
theorem D3082v15 : Verified Wide16x1.dims Wide16x1.wires D3082seed1_0 15 D3082x15 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D3082v12 D3082ck15
theorem D3082ck17 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 2 D3082x15 = true := by decide +kernel
theorem D3082v17 : Verified Wide16x1.dims Wide16x1.wires D3082seed1_0 17 (validMask Wide16x1.dims) := chunk_verified (n:=2) Wide16x1.good Wide16x1.perm D3082v15 D3082ck17
theorem D3082split1_0 : Full gs net Bench.D3082.init 17 ∧ Full gs net Bench.D3084.init 17 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D3082v17
theorem Bench.D3082.result : Certified Bench.D3082.D3082.patch 17 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3082.program_ok routing D3082split1_0.1
#print axioms Bench.D3082.result
theorem Bench.D3084.result : Certified Bench.D3084.D3084.patch 17 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3084.program_ok routing D3082split1_0.2
#print axioms Bench.D3084.result
