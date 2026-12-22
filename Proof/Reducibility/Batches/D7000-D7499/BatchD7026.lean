import Wide12x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D7026
namespace D7026
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 12), (0, 17), (1, 2), (1, 12), (2, 3), (2, 12), (2, 13), (3, 4), (3, 13), (4, 5), (4, 13), (4, 14), (5, 6), (5, 14), (5, 15), (6, 7), (6, 15), (7, 8), (7, 15), (7, 20), (8, 9), (8, 20), (9, 10), (9, 18), (9, 19), (9, 20), (10, 11), (10, 17), (10, 19), (11, 17), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (14, 15), (15, 16), (15, 18), (15, 20), (16, 17), (16, 18), (16, 19), (17, 19), (18, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [25, 27, 47], [[25, 27, 47]]⟩,
  ⟨[], 1, [40, 41], [[40, 41, 47]]⟩,
  ⟨[(2, 3)], 1, [39, 43], [[39, 40, 43]]⟩,
  ⟨[(0, 3)], 2, [26, 44], [[25, 26, 46], [43, 44, 46]]⟩,
  ⟨[(0, 4)], 1, [34, 35], [[34, 35, 39]]⟩,
  ⟨[(0, 4)], 2, [36, 45], [[42, 44, 45], [35, 36, 42]]⟩,
  ⟨[(0, 5)], 1, [33, 38], [[33, 34, 38]]⟩,
  ⟨[(5, 6)], 1, [32, 37], [[32, 33, 37]]⟩,
  ⟨[], 1, [12, 13], [[12, 13, 37]]⟩,
  ⟨[(5, 7)], 2, [11, 16], [[11, 13, 15], [15, 16, 38]]⟩,
  ⟨[(2, 8)], 1, [20, 21], [[20, 21, 41]]⟩,
  ⟨[(2, 9)], 2, [14, 17], [[17, 18, 20], [14, 16, 18]]⟩,
  ⟨[(0, 8), (3, 9)], 2, [24, 29], [[24, 26, 30], [29, 30, 45]]⟩,
  ⟨[(1, 8), (2, 9)], 2, [19, 22], [[22, 23, 27], [19, 21, 23]]⟩,
  ⟨[(2, 9)], 1, [28, 31], [[28, 29, 31]]⟩,
  ⟨[], 1, [3], [[1, 3, 31]]⟩,
  ⟨[(4, 9)], 2, [2], [[2, 3, 36]]⟩,
  ⟨[(6, 9)], 1, [7, 8], [[7, 8, 32]]⟩,
  ⟨[(6, 10)], 2, [0, 4], [[0, 2, 5], [4, 5, 7]]⟩,
  ⟨[(5, 9), (6, 10)], 2, [6, 9], [[6, 8, 10], [9, 10, 12]]⟩,
  ⟨[(0, 5), (1, 6), (2, 9), (3, 10), (4, 7), (6, 10), (7, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 273, 8785, 68177, 34359738372, 8, 38423121, 71977553, 2247249],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [2], [], [2, 3], [], [], [0], [], [0, 1], [], [], [15], [], [], [13], [], [12, 13], [], [], [9], [], [], [], [8, 9], [], [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [10], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 4], [0, 1, 2, 3, 4, 17, 18], [0, 1, 2, 3, 4, 15, 16, 17, 18, 19], [], [5], [0, 1, 17], [15, 16], [0, 1, 2, 3, 4, 15, 16, 17, 18, 19, 22], [8, 9, 12, 13, 14, 26, 27], [12, 13, 14], [5, 21], [0, 1, 2, 3, 4, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 22, 25, 26, 27], [0, 1, 2, 3, 4, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [23], [8, 9, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7026


open D7026
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7026
namespace Bench.D7243
namespace D7243
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 17), (0, 18), (1, 2), (1, 18), (1, 21), (2, 3), (2, 21), (3, 4), (3, 19), (3, 20), (3, 21), (4, 5), (4, 20), (5, 6), (5, 12), (5, 14), (5, 20), (6, 7), (6, 14), (6, 15), (7, 8), (7, 15), (8, 9), (8, 13), (8, 15), (9, 10), (9, 12), (9, 13), (9, 16), (10, 11), (10, 16), (11, 16), (11, 17), (12, 13), (12, 14), (12, 16), (12, 17), (12, 18), (12, 19), (12, 20), (13, 14), (13, 15), (14, 15), (16, 17), (17, 18), (18, 19), (18, 21), (19, 20), (19, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [25, 26, 43], [[25, 26, 43]]⟩,
  ⟨[(0, 2)], 1, [24, 29], [[24, 25, 29]]⟩,
  ⟨[], 1, [28, 35], [[28, 29, 35]]⟩,
  ⟨[(0, 3)], 2, [36, 44], [[42, 43, 44], [35, 36, 42]]⟩,
  ⟨[], 1, [20, 21], [[20, 21, 44]]⟩,
  ⟨[(3, 5)], 2, [15, 16], [[15, 17, 20], [16, 17, 36]]⟩,
  ⟨[], 1, [18, 41], [[16, 18, 41]]⟩,
  ⟨[], 1, [40, 49], [[40, 41, 49]]⟩,
  ⟨[(0, 7)], 1, [30, 37], [[28, 30, 37]]⟩,
  ⟨[], 1, [38, 45], [[37, 38, 45]]⟩,
  ⟨[(6, 9)], 2, [46, 47], [[38, 39, 46], [39, 40, 47]]⟩,
  ⟨[(6, 9)], 1, [33, 34], [[33, 34, 45]]⟩,
  ⟨[], 1, [2], [[1, 2, 34]]⟩,
  ⟨[(8, 9)], 2, [3], [[2, 3, 46]]⟩,
  ⟨[(1, 8), (3, 9)], 2, [19, 22], [[22, 23, 26], [19, 21, 23]]⟩,
  ⟨[(1, 8), (7, 9)], 2, [27, 31], [[31, 32, 33], [27, 30, 32]]⟩,
  ⟨[(0, 9)], 1, [10, 11], [[10, 11, 49]]⟩,
  ⟨[(6, 10)], 2, [12, 48], [[10, 12, 50], [47, 48, 50]]⟩,
  ⟨[(3, 9)], 2, [0, 6], [[0, 3, 5], [5, 6, 48]]⟩,
  ⟨[(5, 9), (6, 10)], 2, [9, 13], [[9, 11, 14], [13, 14, 18]]⟩,
  ⟨[(3, 9), (6, 10)], 2, [4, 7], [[7, 8, 12], [4, 6, 8]]⟩,
  ⟨[(0, 5), (1, 9), (2, 10), (4, 6), (5, 6), (6, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[74385, 38314641, 139921, 2138769, 1095279249, 4, 8, 1169, 2193, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [4], [], [], [1], [], [], [], [0, 1], [], [2], [], [], [], [2, 3], [], [22], [], [], [12], [], [], [11, 12], [], [11, 12, 22, 23, 24, 25, 26, 27, 28, 29], [28], [], [], [10], [9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [11, 12, 22, 23, 24, 25, 26, 29], [23], [11, 12, 19, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 16, 17, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 17, 20, 21], [2, 3, 8, 20, 21], [2, 3, 21], [11, 12, 22, 24, 25, 29], [11, 12, 29], [22, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [13], [0, 1, 4, 5, 6, 7], [4, 5], [8], [0, 1, 6]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7243


open D7243
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7243
noncomputable def D7026seed1_0 := weave 18 Bench.D7026.init Bench.D7243.init
theorem D7026v0 : Verified Wide12x1.dims Wide12x1.wires D7026seed1_0 0 D7026seed1_0 := start _ _ _
theorem D7026ck10 : checkChunk Wide12x1.dims Wide12x1.wires (validMask Wide12x1.dims) 10 D7026seed1_0 = true := by decide +kernel
theorem D7026v10 : Verified Wide12x1.dims Wide12x1.wires D7026seed1_0 10 (validMask Wide12x1.dims) := chunk_verified (n:=10) Wide12x1.good Wide12x1.perm D7026v0 D7026ck10
theorem D7026split1_0 : Full gs net Bench.D7026.init 10 ∧ Full gs net Bench.D7243.init 10 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D7026v10
theorem Bench.D7026.result : Certified Bench.D7026.D7026.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7026.program_ok routing D7026split1_0.1
#print axioms Bench.D7026.result
theorem Bench.D7243.result : Certified Bench.D7243.D7243.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7243.program_ok routing D7026split1_0.2
#print axioms Bench.D7243.result
