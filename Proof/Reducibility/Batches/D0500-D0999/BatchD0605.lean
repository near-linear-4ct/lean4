import Wide14x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires14 Routes14
namespace Bench.D0605
namespace D0605
noncomputable def patch : Patch := ⟨14, 9, [(0, 1), (0, 13), (0, 22), (1, 2), (1, 20), (1, 22), (2, 3), (2, 17), (2, 20), (3, 4), (3, 17), (4, 5), (4, 16), (4, 17), (5, 6), (5, 16), (5, 19), (6, 7), (6, 19), (7, 8), (7, 14), (7, 18), (7, 19), (8, 9), (8, 14), (9, 10), (9, 14), (9, 21), (10, 11), (10, 21), (11, 12), (11, 15), (11, 21), (12, 13), (12, 15), (13, 15), (13, 22), (14, 18), (14, 21), (15, 18), (15, 21), (15, 22), (16, 17), (16, 19), (16, 20), (17, 20), (18, 19), (18, 20), (18, 21), (18, 22), (19, 20), (20, 22)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [7, 8, 45], [[7, 8, 45]]⟩,
  ⟨[], 1, [42, 44], [[42, 44, 45]]⟩,
  ⟨[(0, 3)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(2, 3)], 2, [9, 12], [[12, 13, 42], [9, 10, 13]]⟩,
  ⟨[(0, 4)], 1, [43, 50], [[43, 44, 50]]⟩,
  ⟨[(0, 5)], 2, [11, 16], [[15, 16, 43], [11, 12, 15]]⟩,
  ⟨[(0, 5)], 1, [46, 47], [[46, 47, 50]]⟩,
  ⟨[], 1, [49, 51], [[47, 49, 51]]⟩,
  ⟨[(6, 7)], 1, [39, 41], [[39, 41, 49]]⟩,
  ⟨[], 1, [35, 36], [[35, 36, 41]]⟩,
  ⟨[], 1, [2], [[1, 2, 36]]⟩,
  ⟨[(6, 8)], 2, [0, 4], [[0, 2, 5], [4, 5, 51]]⟩,
  ⟨[(1, 8)], 2, [3], [[3, 4, 8]]⟩,
  ⟨[(5, 8)], 1, [21, 22], [[21, 22, 46]]⟩,
  ⟨[(8, 9)], 1, [20, 37], [[20, 21, 37]]⟩,
  ⟨[(7, 9)], 2, [38, 40], [[37, 38, 48], [39, 40, 48]]⟩,
  ⟨[(7, 10)], 1, [19, 24], [[19, 20, 24]]⟩,
  ⟨[(9, 10)], 2, [23, 27], [[23, 24, 26], [26, 27, 38]]⟩,
  ⟨[(0, 10), (8, 11)], 2, [14, 17], [[14, 16, 18], [17, 18, 22]]⟩,
  ⟨[(8, 11)], 1, [25, 29], [[25, 27, 29]]⟩,
  ⟨[(7, 11)], 2, [28, 31], [[28, 29, 32], [31, 32, 40]]⟩,
  ⟨[(6, 11)], 2, [30, 33], [[30, 31, 34], [33, 34, 35]]⟩,
  ⟨[(0, 1), (1, 5), (5, 10), (6, 8), (7, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1198665, 2458536521, 4681, 137, 2247241, 68169, 17, 143280713, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [15], [], [], [14], [], [27], [], [], [26, 27], [], [23], [], [], [5], [], [], [], [5, 6], [], [9], [], [7, 9], [], [], [4], [], [], [2, 4], [], [0], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [12], [7, 8, 9], [2, 3, 4, 7, 8, 9, 10, 11, 12], [2, 3, 4], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [25, 26, 27], [22, 23], [14, 25, 26, 27, 28, 29], [14, 29], [5, 6, 13], [5, 6, 13, 14, 21, 22, 23, 24, 25, 26, 27, 28, 29], [7, 8, 9, 10, 12], [5, 6, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [14, 22, 23, 24, 25, 26, 27, 28, 29], [15, 16]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0605


open D0605
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0605
namespace Bench.D2040
namespace D2040
noncomputable def patch : Patch := ⟨14, 9, [(0, 1), (0, 13), (0, 22), (1, 2), (1, 19), (1, 22), (2, 3), (2, 14), (2, 19), (3, 4), (3, 14), (3, 15), (3, 16), (4, 5), (4, 15), (5, 6), (5, 15), (5, 18), (6, 7), (6, 18), (7, 8), (7, 17), (7, 18), (8, 9), (8, 17), (9, 10), (9, 17), (9, 20), (10, 11), (10, 20), (11, 12), (11, 20), (11, 21), (12, 13), (12, 21), (13, 21), (13, 22), (14, 16), (14, 19), (14, 21), (15, 16), (15, 18), (16, 17), (16, 18), (16, 20), (16, 21), (17, 18), (17, 20), (19, 21), (19, 22), (20, 21), (21, 22)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [48, 49, 51], [[48, 49, 51]]⟩,
  ⟨[(0, 2)], 1, [38, 39], [[38, 39, 48]]⟩,
  ⟨[(2, 3)], 1, [7, 8], [[7, 8, 38]]⟩,
  ⟨[(1, 3)], 2, [3, 5], [[4, 5, 49], [3, 4, 8]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [36], [[1, 2, 36]]⟩,
  ⟨[(0, 4)], 2, [35], [[35, 36, 51]]⟩,
  ⟨[(1, 4)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(2, 4)], 2, [12, 45], [[37, 39, 45], [10, 12, 37]]⟩,
  ⟨[], 1, [44, 50], [[44, 45, 50]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 50]]⟩,
  ⟨[(6, 7)], 1, [28, 29], [[28, 29, 31]]⟩,
  ⟨[], 1, [25, 27], [[25, 27, 29]]⟩,
  ⟨[(5, 8)], 2, [26, 42], [[26, 27, 47], [42, 44, 47]]⟩,
  ⟨[(8, 9)], 1, [23, 24], [[23, 24, 26]]⟩,
  ⟨[], 1, [20, 21], [[20, 21, 24]]⟩,
  ⟨[(8, 10)], 2, [22, 43], [[21, 22, 46], [42, 43, 46]]⟩,
  ⟨[(1, 10), (6, 11)], 2, [30, 33], [[33, 34, 35], [30, 32, 34]]⟩,
  ⟨[(4, 10), (6, 11)], 2, [11, 41], [[11, 12, 40], [40, 41, 43]]⟩,
  ⟨[], 1, [16, 17], [[16, 17, 41]]⟩,
  ⟨[(1, 11)], 2, [15, 18], [[18, 19, 22], [15, 17, 19]]⟩,
  ⟨[(1, 11), (10, 12)], 2, [9, 13], [[13, 14, 16], [9, 11, 14]]⟩,
  ⟨[(1, 3), (3, 11), (4, 12), (5, 11), (6, 10), (7, 8), (8, 9), (9, 11), (10, 11), (11, 12)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 2121, 4169, 2400841, 139849, 17, 143958601, 4606698057, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [24], [], [], [26], [], [21], [], [], [], [1], [], [0, 1], [], [], [3], [], [], [2, 3], [], [11], [], [11, 12], [], [], [15], [], [15, 16], [], [], [8], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29], [20, 21], [26, 27], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [5], [0, 1, 4], [0, 1, 2, 3, 4, 5, 6, 9, 10], [0, 1, 4, 5, 6], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [2, 3, 9], [11, 12, 13], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 26, 27, 28], [24, 25], [15, 16, 17], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2040


open D2040
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2040
noncomputable def D0605seed1_0 := weave 21 Bench.D0605.init Bench.D2040.init
theorem D0605v0 : Verified Wide14x1.dims Wide14x1.wires D0605seed1_0 0 D0605seed1_0 := start _ _ _
def D0605x6 := expandRows Wide14x1.dims (snapshot% (compressRows Wide14x1.dims (Probe.Feasible.step Wide14x1.dims Wide14x1.wires (Probe.Feasible.step Wide14x1.dims Wide14x1.wires (Probe.Feasible.step Wide14x1.dims Wide14x1.wires (Probe.Feasible.step Wide14x1.dims Wide14x1.wires (Probe.Feasible.step Wide14x1.dims Wide14x1.wires (Probe.Feasible.step Wide14x1.dims Wide14x1.wires (weave 21 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [7, 8, 45], [[7, 8, 45]]⟩,
  ⟨[], 1, [42, 44], [[42, 44, 45]]⟩,
  ⟨[(0, 3)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(2, 3)], 2, [9, 12], [[12, 13, 42], [9, 10, 13]]⟩,
  ⟨[(0, 4)], 1, [43, 50], [[43, 44, 50]]⟩,
  ⟨[(0, 5)], 2, [11, 16], [[15, 16, 43], [11, 12, 15]]⟩,
  ⟨[(0, 5)], 1, [46, 47], [[46, 47, 50]]⟩,
  ⟨[], 1, [49, 51], [[47, 49, 51]]⟩,
  ⟨[(6, 7)], 1, [39, 41], [[39, 41, 49]]⟩,
  ⟨[], 1, [35, 36], [[35, 36, 41]]⟩,
  ⟨[], 1, [2], [[1, 2, 36]]⟩,
  ⟨[(6, 8)], 2, [0, 4], [[0, 2, 5], [4, 5, 51]]⟩,
  ⟨[(1, 8)], 2, [3], [[3, 4, 8]]⟩,
  ⟨[(5, 8)], 1, [21, 22], [[21, 22, 46]]⟩,
  ⟨[(8, 9)], 1, [20, 37], [[20, 21, 37]]⟩,
  ⟨[(7, 9)], 2, [38, 40], [[37, 38, 48], [39, 40, 48]]⟩,
  ⟨[(7, 10)], 1, [19, 24], [[19, 20, 24]]⟩,
  ⟨[(9, 10)], 2, [23, 27], [[23, 24, 26], [26, 27, 38]]⟩,
  ⟨[(0, 10), (8, 11)], 2, [14, 17], [[14, 16, 18], [17, 18, 22]]⟩,
  ⟨[(8, 11)], 1, [25, 29], [[25, 27, 29]]⟩,
  ⟨[(7, 11)], 2, [28, 31], [[28, 29, 32], [31, 32, 40]]⟩,
  ⟨[(6, 11)], 2, [30, 33], [[30, 31, 34], [33, 34, 35]]⟩,
  ⟨[(0, 1), (1, 5), (5, 10), (6, 8), (7, 9), (8, 10)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [48, 49, 51], [[48, 49, 51]]⟩,
  ⟨[(0, 2)], 1, [38, 39], [[38, 39, 48]]⟩,
  ⟨[(2, 3)], 1, [7, 8], [[7, 8, 38]]⟩,
  ⟨[(1, 3)], 2, [3, 5], [[4, 5, 49], [3, 4, 8]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [36], [[1, 2, 36]]⟩,
  ⟨[(0, 4)], 2, [35], [[35, 36, 51]]⟩,
  ⟨[(1, 4)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(2, 4)], 2, [12, 45], [[37, 39, 45], [10, 12, 37]]⟩,
  ⟨[], 1, [44, 50], [[44, 45, 50]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 50]]⟩,
  ⟨[(6, 7)], 1, [28, 29], [[28, 29, 31]]⟩,
  ⟨[], 1, [25, 27], [[25, 27, 29]]⟩,
  ⟨[(5, 8)], 2, [26, 42], [[26, 27, 47], [42, 44, 47]]⟩,
  ⟨[(8, 9)], 1, [23, 24], [[23, 24, 26]]⟩,
  ⟨[], 1, [20, 21], [[20, 21, 24]]⟩,
  ⟨[(8, 10)], 2, [22, 43], [[21, 22, 46], [42, 43, 46]]⟩,
  ⟨[(1, 10), (6, 11)], 2, [30, 33], [[33, 34, 35], [30, 32, 34]]⟩,
  ⟨[(4, 10), (6, 11)], 2, [11, 41], [[11, 12, 40], [40, 41, 43]]⟩,
  ⟨[], 1, [16, 17], [[16, 17, 41]]⟩,
  ⟨[(1, 11)], 2, [15, 18], [[18, 19, 22], [15, 17, 19]]⟩,
  ⟨[(1, 11), (10, 12)], 2, [9, 13], [[13, 14, 16], [9, 11, 14]]⟩,
  ⟨[(1, 3), (3, 11), (4, 12), (5, 11), (6, 10), (7, 8), (8, 9), (9, 11), (10, 11), (11, 12)], 0, [], []⟩] cnv))))))))))
theorem D0605ck6 : checkChunk Wide14x1.dims Wide14x1.wires D0605x6 6 D0605seed1_0 = true := by decide +kernel
theorem D0605v6 : Verified Wide14x1.dims Wide14x1.wires D0605seed1_0 6 D0605x6 := chunk_verified (n:=6) Wide14x1.good Wide14x1.perm D0605v0 D0605ck6
def D0605x12 := expandRows Wide14x1.dims (snapshot% (compressRows Wide14x1.dims (Probe.Feasible.step Wide14x1.dims Wide14x1.wires (Probe.Feasible.step Wide14x1.dims Wide14x1.wires (Probe.Feasible.step Wide14x1.dims Wide14x1.wires (Probe.Feasible.step Wide14x1.dims Wide14x1.wires (Probe.Feasible.step Wide14x1.dims Wide14x1.wires (Probe.Feasible.step Wide14x1.dims Wide14x1.wires D0605x6))))))))
theorem D0605ck12 : checkChunk Wide14x1.dims Wide14x1.wires D0605x12 6 D0605x6 = true := by decide +kernel
theorem D0605v12 : Verified Wide14x1.dims Wide14x1.wires D0605seed1_0 12 D0605x12 := chunk_verified (n:=6) Wide14x1.good Wide14x1.perm D0605v6 D0605ck12
theorem D0605ck17 : checkChunk Wide14x1.dims Wide14x1.wires (validMask Wide14x1.dims) 5 D0605x12 = true := by decide +kernel
theorem D0605v17 : Verified Wide14x1.dims Wide14x1.wires D0605seed1_0 17 (validMask Wide14x1.dims) := chunk_verified (n:=5) Wide14x1.good Wide14x1.perm D0605v12 D0605ck17
theorem D0605split1_0 : Full gs net Bench.D0605.init 17 ∧ Full gs net Bench.D2040.init 17 :=
  split_batch (n:=21) routing.layout Wide14x1.good Wide14x1.mapped rfl D0605v17
theorem Bench.D0605.result : Certified Bench.D0605.D0605.patch 17 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0605.program_ok routing D0605split1_0.1
#print axioms Bench.D0605.result
theorem Bench.D2040.result : Certified Bench.D2040.D2040.patch 17 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2040.program_ok routing D0605split1_0.2
#print axioms Bench.D2040.result
