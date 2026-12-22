import Wide12x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D7580
namespace D7580
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 13), (1, 2), (1, 12), (1, 13), (2, 3), (2, 12), (2, 19), (3, 4), (3, 19), (4, 5), (4, 18), (4, 19), (5, 6), (5, 18), (6, 7), (6, 18), (6, 21), (7, 8), (7, 21), (8, 9), (8, 20), (8, 21), (9, 10), (9, 15), (9, 16), (9, 20), (10, 11), (10, 14), (10, 15), (11, 13), (11, 14), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (13, 14), (14, 15), (15, 16), (16, 17), (16, 20), (17, 18), (17, 20), (17, 21), (18, 19), (18, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [35, 36, 42], [[35, 36, 42]]⟩,
  ⟨[(0, 2)], 1, [34, 41], [[34, 35, 41]]⟩,
  ⟨[], 1, [29, 30], [[29, 30, 41]]⟩,
  ⟨[(0, 3)], 2, [24, 26], [[25, 26, 42], [24, 25, 30]]⟩,
  ⟨[(2, 4)], 1, [33, 40], [[33, 34, 40]]⟩,
  ⟨[(0, 4)], 2, [28, 31], [[31, 32, 40], [28, 29, 32]]⟩,
  ⟨[(1, 5)], 1, [37, 43], [[36, 37, 43]]⟩,
  ⟨[(5, 6)], 1, [38, 45], [[37, 38, 45]]⟩,
  ⟨[], 1, [47, 49], [[45, 47, 49]]⟩,
  ⟨[(5, 8)], 2, [44, 50], [[43, 44, 46], [46, 47, 50]]⟩,
  ⟨[(1, 8)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(0, 7)], 2, [0, 4], [[4, 5, 33], [0, 2, 5]]⟩,
  ⟨[(0, 7), (2, 8)], 2, [27], [[26, 27, 44]]⟩,
  ⟨[(1, 7)], 1, [22, 23], [[22, 23, 50]]⟩,
  ⟨[(5, 8)], 1, [17, 18], [[17, 18, 49]]⟩,
  ⟨[(5, 8)], 2, [16, 19], [[19, 20, 23], [16, 18, 20]]⟩,
  ⟨[(6, 9)], 1, [39, 48], [[38, 39, 48]]⟩,
  ⟨[(2, 10)], 2, [3, 8], [[3, 4, 7], [7, 8, 39]]⟩,
  ⟨[(1, 9), (7, 10)], 2, [21], [[21, 22, 27]]⟩,
  ⟨[(5, 9)], 1, [14, 15], [[14, 15, 17]]⟩,
  ⟨[(2, 9)], 2, [11, 13], [[11, 12, 15], [12, 13, 48]]⟩,
  ⟨[(7, 9)], 2, [6, 9], [[9, 10, 13], [6, 8, 10]]⟩,
  ⟨[(2, 9), (3, 10), (4, 7), (5, 9), (6, 8), (7, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 4, 556354121, 36260425, 69814857, 137438953489, 4681, 265, 4803145, 281161],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [15], [], [6], [], [], [1], [], [], [0, 1], [], [2], [], [2, 4], [], [], [10], [], [], [9, 10], [], [], [], [5], [], [], [26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [23], [14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 25, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21], [], [0, 1, 3, 6, 7, 8], [6, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29], [26, 27], [25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20], [5, 13], [0, 1, 3, 6, 7, 8, 20], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 18, 19, 20], [0, 1, 2, 3, 4, 6, 7, 8, 11, 19, 20], [0, 1, 3], [2, 4, 11], [9, 10, 12]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7580


open D7580
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7580
namespace Bench.D8039
namespace D8039
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 14), (0, 18), (1, 2), (1, 15), (1, 18), (1, 21), (2, 3), (2, 20), (2, 21), (3, 4), (3, 20), (4, 5), (4, 19), (4, 20), (5, 6), (5, 17), (5, 19), (6, 7), (6, 17), (7, 8), (7, 12), (7, 17), (8, 9), (8, 12), (9, 10), (9, 12), (9, 13), (10, 11), (10, 13), (11, 13), (11, 14), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (13, 14), (14, 18), (15, 16), (15, 18), (15, 21), (16, 19), (16, 20), (16, 21), (17, 19), (19, 20), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [35, 36, 42], [[35, 36, 42]]⟩,
  ⟨[(0, 2)], 1, [38, 43], [[35, 38, 43]]⟩,
  ⟨[], 1, [5, 6], [[5, 6, 43]]⟩,
  ⟨[(0, 4)], 2, [7, 47], [[42, 44, 47], [5, 7, 44]]⟩,
  ⟨[], 1, [46, 50], [[46, 47, 50]]⟩,
  ⟨[(1, 5)], 2, [39, 49], [[45, 46, 49], [36, 39, 45]]⟩,
  ⟨[(2, 5)], 1, [34, 41], [[34, 38, 41]]⟩,
  ⟨[(0, 5)], 2, [0, 2], [[2, 3, 41], [0, 3, 6]]⟩,
  ⟨[], 1, [32], [[1, 2, 32]]⟩,
  ⟨[(0, 5)], 2, [31, 33], [[33, 34, 40], [31, 32, 40]]⟩,
  ⟨[], 1, [27, 28], [[27, 28, 33]]⟩,
  ⟨[(5, 6)], 2, [26, 29], [[26, 28, 30], [29, 30, 31]]⟩,
  ⟨[(1, 6), (3, 7)], 2, [4, 9], [[4, 7, 10], [9, 10, 50]]⟩,
  ⟨[(2, 7)], 1, [14, 15], [[14, 15, 49]]⟩,
  ⟨[(2, 7)], 2, [8, 11], [[8, 9, 12], [11, 12, 15]]⟩,
  ⟨[(4, 8)], 1, [37, 48], [[37, 39, 48]]⟩,
  ⟨[(2, 8)], 2, [13, 17], [[13, 14, 18], [17, 18, 48]]⟩,
  ⟨[(2, 9)], 1, [22, 23], [[22, 23, 37]]⟩,
  ⟨[(5, 10)], 2, [21, 24], [[21, 22, 25], [24, 25, 27]]⟩,
  ⟨[(2, 9), (5, 10)], 2, [16, 19], [[19, 20, 23], [16, 17, 20]]⟩,
  ⟨[(1, 6), (2, 7), (3, 4), (4, 8), (5, 9), (6, 10), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4794641, 287910161, 4, 33, 68724271377, 141585, 8, 18705, 529, 129],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [20], [], [], [], [11], [], [8], [], [], [8, 9], [], [], [5], [], [1], [], [], [0, 1], [], [2], [], [2, 3], [], [], [13], [13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [2, 3, 15], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 22, 23, 24, 25, 26, 29], [], [0, 1, 4], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 20, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 4, 5, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [19], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 22, 23, 24, 25, 26], [20, 27], [26], [0, 1, 4, 5, 6, 7, 23], [0, 1, 4, 5, 6, 7, 8, 9, 10, 22, 23], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 22, 23, 24], [5, 6], [8, 9, 10], [11, 12]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D8039


open D8039
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D8039
noncomputable def D7580seed1_0 := weave 18 Bench.D7580.init Bench.D8039.init
theorem D7580v0 : Verified Wide12x1.dims Wide12x1.wires D7580seed1_0 0 D7580seed1_0 := start _ _ _
theorem D7580ck6 : checkChunk Wide12x1.dims Wide12x1.wires (validMask Wide12x1.dims) 6 D7580seed1_0 = true := by decide +kernel
theorem D7580v6 : Verified Wide12x1.dims Wide12x1.wires D7580seed1_0 6 (validMask Wide12x1.dims) := chunk_verified (n:=6) Wide12x1.good Wide12x1.perm D7580v0 D7580ck6
theorem D7580split1_0 : Full gs net Bench.D7580.init 6 ∧ Full gs net Bench.D8039.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D7580v6
theorem Bench.D7580.result : Certified Bench.D7580.D7580.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7580.program_ok routing D7580split1_0.1
#print axioms Bench.D7580.result
theorem Bench.D8039.result : Certified Bench.D8039.D8039.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D8039.program_ok routing D7580split1_0.2
#print axioms Bench.D8039.result
