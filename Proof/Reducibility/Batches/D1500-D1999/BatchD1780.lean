import Wide12x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D1780
namespace D1780
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 14), (1, 20), (2, 3), (2, 12), (2, 14), (2, 19), (3, 4), (3, 16), (3, 19), (4, 5), (4, 16), (5, 6), (5, 15), (5, 16), (6, 7), (6, 12), (6, 13), (6, 15), (7, 8), (7, 13), (8, 9), (8, 13), (8, 18), (9, 10), (9, 17), (9, 18), (10, 11), (10, 17), (11, 17), (11, 20), (12, 13), (12, 14), (12, 15), (12, 17), (12, 18), (12, 19), (13, 18), (14, 17), (14, 20), (15, 16), (15, 19), (16, 19), (17, 18), (17, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [10, 11, 14], [[10, 11, 14]]⟩,
  ⟨[], 1, [13, 17], [[13, 14, 17]]⟩,
  ⟨[(1, 3)], 1, [12, 45], [[11, 12, 45]]⟩,
  ⟨[(1, 3)], 2, [16, 44], [[43, 44, 45], [16, 17, 43]]⟩,
  ⟨[], 1, [36, 39], [[36, 39, 44]]⟩,
  ⟨[(3, 5)], 2, [15, 19], [[19, 21, 36], [15, 16, 21]]⟩,
  ⟨[], 1, [20, 34], [[19, 20, 34]]⟩,
  ⟨[], 1, [38, 40], [[34, 38, 40]]⟩,
  ⟨[], 1, [25, 26], [[25, 26, 40]]⟩,
  ⟨[(5, 8)], 2, [18, 22], [[22, 23, 25], [18, 20, 23]]⟩,
  ⟨[(1, 7), (3, 8)], 2, [6, 7], [[7, 9, 39], [6, 9, 12]]⟩,
  ⟨[(6, 8)], 1, [37, 46], [[37, 38, 46]]⟩,
  ⟨[(5, 8)], 2, [24, 28], [[24, 26, 29], [28, 29, 46]]⟩,
  ⟨[(5, 8), (6, 9)], 2, [8, 41], [[7, 8, 35], [35, 37, 41]]⟩,
  ⟨[(8, 9)], 1, [3, 4], [[3, 4, 8]]⟩,
  ⟨[(8, 9)], 2, [5, 47], [[4, 5, 42], [41, 42, 47]]⟩,
  ⟨[(9, 10)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [33], [[1, 2, 33]]⟩,
  ⟨[(9, 10)], 2, [32], [[32, 33, 47]]⟩,
  ⟨[(6, 9)], 2, [27, 30], [[27, 28, 31], [30, 31, 32]]⟩,
  ⟨[(0, 6), (1, 8), (2, 7), (3, 6), (4, 7), (5, 7), (6, 8), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 1090633, 17, 74825, 2121, 289711177, 71607369, 521, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [4], [], [], [7], [], [], [], [14], [], [27], [], [], [26, 27], [], [13, 14, 20, 21, 22, 23, 24, 25, 26, 27], [], [21], [], [16], [], [15, 16], [], [], [], [10], [], [0], [0, 1], [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [13, 14, 19, 20, 21, 22, 23, 24, 25, 26, 27], [7, 8], [13, 14, 22, 23, 24, 25, 26, 27], [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [13], [15, 16, 17], [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [4, 5], [24, 26, 27], [14, 23, 24, 25, 26, 27], [14, 25], [10, 11], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1780


open D1780
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1780
namespace Bench.D2687
namespace D2687
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 13), (1, 19), (2, 3), (2, 13), (3, 4), (3, 13), (3, 17), (4, 5), (4, 17), (5, 6), (5, 15), (5, 16), (5, 17), (6, 7), (6, 15), (7, 8), (7, 12), (7, 15), (8, 9), (8, 12), (9, 10), (9, 12), (9, 14), (10, 11), (10, 14), (10, 18), (11, 18), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (13, 14), (13, 16), (13, 17), (13, 18), (13, 19), (14, 18), (15, 16), (16, 17), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[], 1, [30, 44], [[30, 31, 44]]⟩,
  ⟨[], 1, [39, 40], [[39, 40, 44]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[4, 5, 40], [0, 2, 5]]⟩,
  ⟨[], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[], 1, [6, 9], [[6, 7, 9]]⟩,
  ⟨[], 1, [10, 38], [[9, 10, 38]]⟩,
  ⟨[(0, 6)], 1, [36, 41], [[36, 39, 41]]⟩,
  ⟨[(6, 7)], 1, [32, 33], [[32, 33, 36]]⟩,
  ⟨[(0, 8)], 2, [35, 43], [[37, 38, 43], [32, 35, 37]]⟩,
  ⟨[(1, 7), (6, 8)], 2, [27, 28], [[27, 29, 30], [28, 29, 41]]⟩,
  ⟨[(1, 8)], 1, [34, 42], [[34, 35, 42]]⟩,
  ⟨[(6, 8)], 2, [14, 16], [[14, 15, 42], [15, 16, 43]]⟩,
  ⟨[(0, 8), (1, 9)], 2, [24, 25], [[24, 26, 28], [25, 26, 33]]⟩,
  ⟨[(1, 8), (5, 9)], 2, [8, 11], [[11, 12, 16], [8, 10, 12]]⟩,
  ⟨[(6, 9)], 1, [20, 21], [[20, 21, 34]]⟩,
  ⟨[(5, 10)], 2, [19, 22], [[22, 23, 25], [19, 20, 23]]⟩,
  ⟨[(0, 9), (5, 10)], 2, [13, 17], [[17, 18, 21], [13, 14, 18]]⟩,
  ⟨[(0, 2), (1, 3), (2, 4), (3, 8), (4, 6), (5, 9), (6, 10), (7, 10), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1190217, 17, 71969097, 18761, 35145, 1097, 558508361, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [22], [], [20], [], [19, 20], [], [], [6], [], [], [], [5, 6], [], [1], [], [], [0, 1], [], [3], [], [2, 3], [], [], [7], [], [12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 4, 5, 6, 9, 10, 11, 14, 15, 18, 19, 20], [2, 3, 8], [0, 1, 4], [0, 1, 4, 9, 11], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 14, 15, 16, 18, 19, 20], [5, 6, 10, 14, 18, 19, 20], [18, 19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20], [21, 22], [7, 13], [9], [5, 6, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2687


open D2687
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2687
noncomputable def D1780seed1_0 := weave 18 Bench.D1780.init Bench.D2687.init
theorem D1780v0 : Verified Wide12x1.dims Wide12x1.wires D1780seed1_0 0 D1780seed1_0 := start _ _ _
theorem D1780ck14 : checkChunk Wide12x1.dims Wide12x1.wires (validMask Wide12x1.dims) 14 D1780seed1_0 = true := by decide +kernel
theorem D1780v14 : Verified Wide12x1.dims Wide12x1.wires D1780seed1_0 14 (validMask Wide12x1.dims) := chunk_verified (n:=14) Wide12x1.good Wide12x1.perm D1780v0 D1780ck14
theorem D1780split1_0 : Full gs net Bench.D1780.init 14 ∧ Full gs net Bench.D2687.init 14 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1780v14
theorem Bench.D1780.result : Certified Bench.D1780.D1780.patch 14 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1780.program_ok routing D1780split1_0.1
#print axioms Bench.D1780.result
theorem Bench.D2687.result : Certified Bench.D2687.D2687.patch 14 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2687.program_ok routing D1780split1_0.2
#print axioms Bench.D2687.result
