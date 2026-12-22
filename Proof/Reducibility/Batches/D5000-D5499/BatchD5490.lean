import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D5490
namespace D5490
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 15), (0, 19), (0, 20), (1, 2), (1, 19), (2, 3), (2, 13), (2, 19), (3, 4), (3, 13), (4, 5), (4, 13), (4, 14), (5, 6), (5, 14), (6, 7), (6, 12), (6, 14), (6, 18), (7, 8), (7, 18), (8, 9), (8, 17), (8, 18), (9, 10), (9, 16), (9, 17), (10, 11), (10, 16), (10, 20), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 20), (13, 14), (13, 15), (13, 19), (15, 19), (15, 20), (16, 17), (16, 20), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [27, 28, 45], [[27, 28, 45]]⟩,
  ⟨[(0, 2)], 1, [26, 30], [[26, 27, 30]]⟩,
  ⟨[(0, 3)], 1, [36, 37], [[36, 37, 45]]⟩,
  ⟨[(0, 4)], 2, [31, 39], [[30, 31, 46], [36, 39, 46]]⟩,
  ⟨[(1, 4)], 1, [23, 24], [[23, 24, 28]]⟩,
  ⟨[(0, 4)], 2, [25, 38], [[24, 25, 47], [37, 38, 47]]⟩,
  ⟨[(3, 5)], 1, [29, 32], [[29, 31, 32]]⟩,
  ⟨[], 1, [4], [[1, 4, 32]]⟩,
  ⟨[(1, 5)], 2, [2, 35], [[35, 39, 44], [2, 4, 44]]⟩,
  ⟨[(5, 6)], 1, [3, 43], [[2, 3, 43]]⟩,
  ⟨[(5, 6)], 2, [33, 42], [[41, 42, 43], [33, 35, 41]]⟩,
  ⟨[(3, 7)], 1, [18, 20], [[18, 20, 38]]⟩,
  ⟨[(4, 7)], 2, [17, 21], [[17, 20, 22], [21, 22, 25]]⟩,
  ⟨[(4, 7), (6, 8)], 2, [19, 40], [[18, 19, 34], [33, 34, 40]]⟩,
  ⟨[], 1, [13, 14], [[13, 14, 40]]⟩,
  ⟨[(7, 8)], 2, [12, 15], [[12, 14, 16], [15, 16, 19]]⟩,
  ⟨[(5, 9)], 1, [0, 6], [[0, 3, 6]]⟩,
  ⟨[(3, 9)], 2, [5, 8], [[8, 9, 42], [5, 6, 9]]⟩,
  ⟨[(7, 9)], 2, [7, 10], [[10, 11, 13], [7, 8, 11]]⟩,
  ⟨[(0, 3), (1, 7), (2, 9), (3, 10), (4, 8), (6, 8), (7, 8), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[300193, 289, 17569, 4, 144872609, 19043489, 1086625, 8, 16],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [4], [], [], [3, 4], [], [1], [], [0, 1], [], [], [5], [], [], [5, 6], [], [], [10], [], [], [10, 11], [], [], [22], [], [26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 5, 6, 7, 8, 9], [5, 6, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15], [10, 11, 12, 20, 21, 22, 25, 27], [10, 11, 12, 20, 21], [12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17], [0, 1, 7], [2, 3, 4, 13, 15], [2, 3, 4], [15], [17], [22, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 24, 25, 27], [10, 11, 20]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5490


open D5490
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5490
namespace Bench.D5492
namespace D5492
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 19), (0, 21), (1, 2), (1, 13), (1, 15), (1, 19), (2, 3), (2, 15), (2, 17), (3, 4), (3, 17), (4, 5), (4, 12), (4, 17), (5, 6), (5, 12), (6, 7), (6, 12), (6, 16), (7, 8), (7, 16), (8, 9), (8, 14), (8, 16), (9, 10), (9, 14), (9, 18), (10, 11), (10, 18), (10, 20), (10, 21), (11, 21), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 15), (13, 18), (13, 19), (13, 20), (14, 16), (14, 18), (15, 17), (18, 20), (19, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [5, 7, 42], [[5, 7, 42]]⟩,
  ⟨[(1, 2)], 1, [0, 2], [[0, 2, 7]]⟩,
  ⟨[], 1, [3, 49], [[2, 3, 49]]⟩,
  ⟨[(1, 3)], 2, [43, 50], [[48, 49, 50], [42, 43, 48]]⟩,
  ⟨[(1, 4)], 1, [33], [[1, 3, 33]]⟩,
  ⟨[(1, 3)], 2, [29, 31], [[29, 32, 33], [31, 32, 50]]⟩,
  ⟨[(1, 3)], 2, [30, 41], [[41, 43, 47], [30, 31, 47]]⟩,
  ⟨[(3, 4)], 1, [26, 28], [[26, 28, 30]]⟩,
  ⟨[(3, 4)], 2, [27, 39], [[27, 28, 45], [39, 41, 45]]⟩,
  ⟨[], 1, [34, 35], [[34, 35, 39]]⟩,
  ⟨[(0, 6)], 2, [6, 36], [[34, 36, 40], [5, 6, 40]]⟩,
  ⟨[(4, 6)], 1, [23, 24], [[23, 24, 27]]⟩,
  ⟨[(0, 6)], 2, [25, 37], [[24, 25, 44], [35, 37, 44]]⟩,
  ⟨[], 1, [19, 20], [[19, 20, 37]]⟩,
  ⟨[(6, 7)], 2, [18, 21], [[18, 20, 22], [21, 22, 25]]⟩,
  ⟨[(5, 8)], 1, [4, 9], [[4, 6, 9]]⟩,
  ⟨[(4, 8)], 2, [10, 38], [[9, 10, 46], [36, 38, 46]]⟩,
  ⟨[], 1, [14, 15], [[14, 15, 38]]⟩,
  ⟨[(6, 10)], 2, [13, 16], [[13, 14, 17], [16, 17, 19]]⟩,
  ⟨[(6, 9), (8, 10)], 2, [8, 11], [[11, 12, 15], [8, 10, 12]]⟩,
  ⟨[(0, 2), (1, 4), (2, 9), (3, 10), (4, 6), (5, 8), (6, 7), (7, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18705, 33, 19212561, 65, 1124625, 1041, 279259409, 4, 2225416465, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [], [28], [], [7], [], [], [1], [], [], [0, 1], [], [2], [], [2, 3], [], [], [8], [], [], [8, 9], [], [13], [], [], [19], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29], [0, 1, 4, 5, 6, 7, 14, 15], [2, 3, 8, 9, 10, 11, 12], [0, 1, 4, 5, 6, 7], [2, 3, 10], [0, 1, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16], [15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [8, 9, 11], [13, 17], [5, 7], [19, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 26, 28, 29], [27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 26, 27, 28, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5492


open D5492
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5492
namespace Bench.D5512
namespace D5512
noncomputable def patch : Patch := ⟨12, 11, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 14), (1, 19), (2, 3), (2, 12), (2, 14), (2, 15), (3, 4), (3, 15), (4, 5), (4, 15), (4, 16), (5, 6), (5, 16), (5, 22), (6, 7), (6, 22), (7, 8), (7, 20), (7, 21), (7, 22), (8, 9), (8, 18), (8, 21), (9, 10), (9, 18), (10, 11), (10, 12), (10, 13), (10, 18), (11, 13), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 19), (14, 19), (15, 16), (16, 17), (16, 20), (16, 22), (17, 18), (17, 20), (17, 21), (18, 21), (20, 21), (20, 22)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [48, 50, 51], [[48, 50, 51]]⟩,
  ⟨[(0, 2)], 1, [39, 40], [[39, 40, 48]]⟩,
  ⟨[(2, 3)], 1, [38, 45], [[38, 39, 45]]⟩,
  ⟨[(1, 3)], 2, [46, 52], [[49, 50, 52], [45, 46, 49]]⟩,
  ⟨[], 1, [21, 22], [[21, 22, 52]]⟩,
  ⟨[(3, 5)], 2, [23, 47], [[21, 23, 53], [46, 47, 53]]⟩,
  ⟨[(2, 5)], 1, [30, 32], [[30, 32, 40]]⟩,
  ⟨[(5, 6)], 1, [31, 35], [[30, 31, 35]]⟩,
  ⟨[], 1, [36, 41], [[35, 36, 41]]⟩,
  ⟨[], 1, [42, 43], [[41, 42, 43]]⟩,
  ⟨[(6, 9)], 2, [29, 34], [[29, 31, 33], [33, 34, 42]]⟩,
  ⟨[], 1, [2], [[1, 2, 34]]⟩,
  ⟨[(6, 8)], 2, [0, 4], [[0, 2, 5], [4, 5, 43]]⟩,
  ⟨[(0, 8), (3, 9)], 2, [20, 25], [[25, 26, 51], [20, 22, 26]]⟩,
  ⟨[(3, 8), (7, 9)], 2, [3, 7], [[3, 4, 8], [7, 8, 36]]⟩,
  ⟨[(1, 8)], 2, [9, 44], [[37, 38, 44], [7, 9, 37]]⟩,
  ⟨[(2, 9)], 1, [16, 17], [[16, 17, 47]]⟩,
  ⟨[(2, 10)], 2, [12, 13], [[12, 14, 16], [13, 14, 44]]⟩,
  ⟨[(8, 9)], 2, [6, 10], [[10, 11, 13], [6, 9, 11]]⟩,
  ⟨[(5, 9), (7, 10)], 2, [24, 27], [[24, 25, 28], [27, 28, 32]]⟩,
  ⟨[(2, 9), (4, 10)], 2, [15, 18], [[15, 17, 19], [18, 19, 23]]⟩,
  ⟨[(2, 5), (3, 7), (4, 8), (5, 9), (6, 10), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 2299827273, 17, 521, 17481, 549755814025, 34903113, 4, 2397257, 4494409, 136265],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [], [], [], [15], [], [], [11], [], [], [5], [], [4, 5], [], [], [6], [], [], [0], [], [], [], [0, 1], [], [], [14], [], [2], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 23, 24, 25, 26, 27, 28, 29, 30, 31], [], [2, 3], [18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [11, 12], [10], [4, 5, 7, 9, 10], [], [0, 1, 4, 5, 6, 7, 8, 9, 10, 13, 14, 24, 25, 26, 27, 28, 29, 30, 31], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [15, 16], [4, 5, 7], [4, 5, 7, 9, 10, 29], [0, 1, 6, 8, 24, 25], [6, 8], [0, 1, 4, 5, 6, 7, 8, 9, 10, 13, 14, 24, 25, 26, 27, 28, 29, 31], [0, 1, 4, 5, 6, 7, 8, 9, 10, 24, 25, 28, 29], [0, 1, 4, 5, 6, 7, 8, 9, 10, 24, 25, 26, 27, 28, 29], [13, 14], [26], [0, 1, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5512


open D5512
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5512
namespace Bench.D5530
namespace D5530
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 13), (0, 20), (1, 2), (1, 13), (2, 3), (2, 13), (2, 14), (3, 4), (3, 14), (4, 5), (4, 12), (4, 14), (5, 6), (5, 12), (5, 18), (6, 7), (6, 18), (7, 8), (7, 17), (7, 18), (8, 9), (8, 16), (8, 17), (8, 19), (9, 10), (9, 19), (10, 11), (10, 19), (10, 20), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 15), (13, 20), (15, 16), (15, 19), (15, 20), (16, 17), (16, 19), (17, 18), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [23, 24, 44], [[23, 24, 44]]⟩,
  ⟨[(1, 2)], 1, [19, 20], [[19, 20, 24]]⟩,
  ⟨[], 1, [21, 46], [[20, 21, 46]]⟩,
  ⟨[(1, 3)], 2, [35, 37], [[36, 37, 46], [35, 36, 44]]⟩,
  ⟨[(0, 4)], 1, [25, 45], [[23, 25, 45]]⟩,
  ⟨[(3, 4)], 2, [34, 42], [[41, 42, 45], [34, 35, 41]]⟩,
  ⟨[(4, 5)], 1, [32, 39], [[32, 34, 39]]⟩,
  ⟨[(4, 5)], 2, [40, 47], [[39, 40, 43], [42, 43, 47]]⟩,
  ⟨[(3, 6)], 1, [22, 27], [[22, 25, 27]]⟩,
  ⟨[(3, 6)], 2, [26, 30], [[26, 27, 29], [29, 30, 47]]⟩,
  ⟨[(0, 7)], 1, [15, 16], [[15, 16, 37]]⟩,
  ⟨[(1, 7)], 2, [14, 17], [[14, 16, 18], [17, 18, 21]]⟩,
  ⟨[(5, 8)], 1, [2, 3], [[2, 3, 40]]⟩,
  ⟨[], 1, [31], [[1, 3, 31]]⟩,
  ⟨[(0, 8)], 2, [28], [[28, 30, 31]]⟩,
  ⟨[(1, 8)], 1, [11, 12], [[11, 12, 15]]⟩,
  ⟨[(4, 8)], 2, [13, 38], [[12, 13, 33], [32, 33, 38]]⟩,
  ⟨[], 1, [7, 8], [[7, 8, 38]]⟩,
  ⟨[(0, 10)], 2, [0, 4], [[4, 5, 7], [0, 2, 5]]⟩,
  ⟨[(0, 9), (8, 10)], 2, [6, 9], [[6, 8, 10], [9, 10, 13]]⟩,
  ⟨[(1, 8), (2, 9), (3, 10), (5, 7), (6, 7), (7, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4689, 4, 273, 17179873873, 9062993, 1198673, 68177, 34228817, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [3], [], [2, 3], [], [], [0], [], [], [0, 1], [], [7], [], [], [11], [], [], [11, 12], [], [], [26], [], [], [16], [], [14, 16], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6], [0, 1, 5], [], [7, 11, 12, 13, 23, 24, 25, 26, 27], [7, 11, 12, 13, 23, 25], [7, 13], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 19], [10], [7, 11, 12, 13, 21, 23, 24, 25, 26, 27], [7, 11, 12, 13, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 10, 17, 19], [26, 27], [22], [11, 12, 25], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5530


open D5530
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5530
namespace Bench.D5533
namespace D5533
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 15), (1, 19), (2, 3), (2, 14), (2, 15), (3, 4), (3, 13), (3, 14), (4, 5), (4, 13), (5, 6), (5, 12), (5, 13), (6, 7), (6, 12), (6, 18), (7, 8), (7, 18), (8, 9), (8, 17), (8, 18), (9, 10), (9, 17), (10, 11), (10, 17), (10, 20), (11, 19), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (14, 15), (15, 16), (15, 19), (16, 17), (16, 19), (16, 20), (17, 18), (17, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [32, 33, 38], [[32, 33, 38]]⟩,
  ⟨[(0, 2)], 1, [15, 16], [[15, 16, 32]]⟩,
  ⟨[(0, 3)], 1, [10, 11], [[10, 11, 38]]⟩,
  ⟨[(0, 4)], 2, [9, 12], [[12, 13, 16], [9, 10, 13]]⟩,
  ⟨[(1, 4)], 1, [34, 39], [[33, 34, 39]]⟩,
  ⟨[(4, 5)], 1, [35, 40], [[34, 35, 40]]⟩,
  ⟨[], 1, [41, 43], [[40, 41, 43]]⟩,
  ⟨[(5, 7)], 1, [36, 42], [[35, 36, 42]]⟩,
  ⟨[(5, 7)], 2, [46, 47], [[42, 44, 46], [43, 44, 47]]⟩,
  ⟨[(6, 8)], 1, [4, 5], [[4, 5, 41]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [30], [[1, 2, 30]]⟩,
  ⟨[(6, 9)], 2, [31], [[30, 31, 47]]⟩,
  ⟨[(4, 9)], 2, [3, 7], [[3, 4, 8], [7, 8, 39]]⟩,
  ⟨[(4, 8), (7, 9)], 2, [27, 28], [[28, 29, 46], [27, 29, 31]]⟩,
  ⟨[(0, 8), (7, 9)], 2, [6], [[6, 7, 11]]⟩,
  ⟨[(5, 8)], 1, [37, 45], [[36, 37, 45]]⟩,
  ⟨[(2, 9)], 2, [14, 19], [[18, 19, 37], [14, 15, 18]]⟩,
  ⟨[(7, 9)], 1, [25, 26], [[25, 26, 28]]⟩,
  ⟨[(2, 9)], 2, [22, 24], [[22, 23, 26], [23, 24, 45]]⟩,
  ⟨[(7, 9)], 2, [17, 20], [[20, 21, 24], [17, 19, 21]]⟩,
  ⟨[(0, 6), (1, 4), (2, 5), (5, 8), (6, 9), (7, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[37449, 1097, 137, 17, 34359775817, 9589321, 545353, 4, 575820361],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [15], [], [], [11], [], [], [8], [], [24], [], [], [23, 24], [], [6], [], [], [1], [], [], [0, 1], [], [2], [], [2, 4], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [10], [23, 24, 26], [8, 23, 24, 25, 26, 27], [8, 11, 12, 22, 23, 24, 25, 26, 27], [], [0, 1, 3, 5, 6, 7], [5, 6], [8, 25], [11, 12], [8, 11, 12, 21, 22, 23, 24, 25, 26, 27], [15, 16], [0, 1, 3, 5, 6, 7, 19], [8, 11, 12, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 9, 17, 19], [0, 1, 3], [2, 4, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5533


open D5533
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5533
namespace Bench.D5570
namespace D5570
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 13), (0, 18), (1, 2), (1, 18), (2, 3), (2, 12), (2, 18), (3, 4), (3, 12), (3, 21), (4, 5), (4, 21), (5, 6), (5, 20), (5, 21), (6, 7), (6, 19), (6, 20), (7, 8), (7, 14), (7, 15), (7, 19), (8, 9), (8, 15), (8, 16), (9, 10), (9, 16), (10, 11), (10, 13), (10, 16), (11, 13), (12, 13), (12, 14), (12, 17), (12, 18), (12, 21), (13, 14), (13, 15), (13, 16), (13, 18), (14, 15), (14, 17), (14, 19), (15, 16), (17, 19), (17, 20), (17, 21), (19, 20), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 34, 38], [[33, 34, 38]]⟩,
  ⟨[(1, 2)], 1, [35, 43], [[34, 35, 43]]⟩,
  ⟨[(1, 3)], 1, [39, 42], [[38, 39, 42]]⟩,
  ⟨[(1, 4)], 1, [44, 46], [[43, 44, 46]]⟩,
  ⟨[(1, 5)], 2, [22, 23], [[21, 22, 42], [21, 23, 44]]⟩,
  ⟨[(1, 5)], 1, [47, 49], [[46, 47, 49]]⟩,
  ⟨[(1, 5)], 2, [17, 19], [[18, 19, 49], [17, 18, 23]]⟩,
  ⟨[(3, 6)], 1, [40, 45], [[39, 40, 45]]⟩,
  ⟨[(4, 6)], 2, [20, 26], [[20, 22, 25], [25, 26, 45]]⟩,
  ⟨[(1, 6), (2, 7)], 2, [37, 50], [[47, 48, 50], [35, 37, 48]]⟩,
  ⟨[(4, 7)], 1, [30, 31], [[30, 31, 40]]⟩,
  ⟨[(7, 8)], 1, [29, 32], [[29, 30, 32]]⟩,
  ⟨[], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(0, 8)], 2, [3, 36], [[33, 36, 41], [2, 3, 41]]⟩,
  ⟨[(3, 8), (4, 9)], 2, [14, 16], [[14, 15, 19], [15, 16, 50]]⟩,
  ⟨[(2, 8), (7, 9)], 2, [24, 27], [[27, 28, 31], [24, 26, 28]]⟩,
  ⟨[(4, 9)], 1, [7, 8], [[7, 8, 36]]⟩,
  ⟨[(6, 10)], 2, [6, 11], [[6, 7, 10], [10, 11, 37]]⟩,
  ⟨[(3, 9), (6, 10)], 2, [0, 4], [[4, 5, 8], [0, 3, 5]]⟩,
  ⟨[(6, 9), (7, 10)], 2, [9, 12], [[12, 13, 16], [9, 11, 13]]⟩,
  ⟨[(0, 6), (1, 7), (2, 3), (3, 9), (4, 10), (5, 9), (6, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[145, 4, 2249297, 4346449, 68309585, 34359738513, 8, 283217, 37457, 2129],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [3], [], [], [2, 3], [], [4], [], [], [1], [], [], [0, 1], [], [], [9], [], [], [], [22], [], [18], [], [], [8], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [2, 3, 6, 11, 12], [0, 1, 4, 5, 9, 10, 16, 17, 21, 22, 23, 25, 26, 28], [], [2, 3, 6], [4, 5], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 16, 17, 21, 22, 23, 25, 26, 28, 29], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [12], [24], [0, 1, 4, 5, 9, 10, 16, 17, 21, 22, 23, 25, 26], [22, 25], [18, 19], [0, 1, 4, 5, 9, 10, 16, 17, 21, 23], [0, 1, 4, 5, 10, 16, 17], [4, 5, 17], [9, 21], [0, 1, 10]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5570


open D5570
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5570
namespace Bench.D5571
namespace D5571
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 19), (0, 21), (1, 2), (1, 18), (1, 19), (2, 3), (2, 14), (2, 15), (2, 18), (3, 4), (3, 15), (4, 5), (4, 12), (4, 15), (5, 6), (5, 12), (6, 7), (6, 12), (6, 16), (7, 8), (7, 16), (8, 9), (8, 16), (8, 20), (9, 10), (9, 13), (9, 20), (10, 11), (10, 13), (10, 21), (11, 21), (12, 13), (12, 14), (12, 15), (12, 16), (12, 20), (13, 14), (13, 17), (13, 20), (13, 21), (14, 15), (14, 17), (14, 18), (16, 20), (17, 18), (17, 19), (17, 21), (18, 19), (19, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [46, 47, 49], [[46, 47, 49]]⟩,
  ⟨[(1, 2)], 1, [48, 50], [[47, 48, 50]]⟩,
  ⟨[], 1, [2, 3], [[2, 3, 50]]⟩,
  ⟨[(1, 4)], 2, [0, 5], [[5, 6, 49], [0, 2, 6]]⟩,
  ⟨[(2, 4)], 1, [39, 41], [[39, 41, 48]]⟩,
  ⟨[(0, 5)], 2, [38, 44], [[43, 44, 46], [38, 39, 43]]⟩,
  ⟨[(1, 5)], 1, [32], [[1, 3, 32]]⟩,
  ⟨[(0, 4)], 2, [29, 30], [[29, 31, 32], [30, 31, 41]]⟩,
  ⟨[], 1, [26, 27], [[26, 27, 30]]⟩,
  ⟨[], 1, [28, 40], [[27, 28, 40]]⟩,
  ⟨[(0, 6)], 2, [34, 37], [[33, 37, 40], [33, 34, 38]]⟩,
  ⟨[(1, 6), (2, 7)], 2, [4, 8], [[4, 5, 10], [8, 10, 44]]⟩,
  ⟨[(0, 7)], 1, [23, 25], [[23, 25, 28]]⟩,
  ⟨[(2, 7)], 2, [24, 36], [[36, 37, 45], [24, 25, 45]]⟩,
  ⟨[(0, 7), (1, 8)], 2, [9, 35], [[34, 35, 42], [8, 9, 42]]⟩,
  ⟨[(7, 8)], 1, [7, 12], [[7, 9, 12]]⟩,
  ⟨[(7, 8)], 2, [11, 14], [[11, 12, 15], [14, 15, 35]]⟩,
  ⟨[], 1, [13, 17], [[13, 14, 17]]⟩,
  ⟨[(1, 9)], 2, [16, 20], [[16, 17, 19], [19, 20, 36]]⟩,
  ⟨[(0, 9)], 2, [18, 21], [[21, 22, 24], [18, 20, 22]]⟩,
  ⟨[(0, 3), (1, 6), (2, 7), (3, 8), (4, 6), (5, 8), (6, 9), (7, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18577, 145041553, 273, 529, 1124497, 549900855441, 33, 4, 35989649, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [26], [], [], [], [13], [], [7], [], [], [5, 7], [], [4], [], [2, 4], [], [], [1], [], [0, 1], [], [], [], [12], [], [18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 10, 11, 12, 15, 17], [5, 6, 7, 8, 9], [5, 6, 7], [2, 3, 4], [0, 1, 2, 3, 4, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17], [], [12, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 23, 24, 25, 26, 27, 28, 29], [9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 23], [13, 14], [0, 1, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 23, 25, 26, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 23, 25, 26, 27, 28, 29], [25, 26], [27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5571


open D5571
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5571
namespace Bench.D5572
namespace D5572
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 17), (1, 18), (2, 3), (2, 18), (3, 4), (3, 12), (3, 18), (4, 5), (4, 12), (4, 13), (5, 6), (5, 13), (5, 19), (6, 7), (6, 19), (6, 20), (7, 8), (7, 20), (8, 9), (8, 15), (8, 20), (9, 10), (9, 15), (9, 16), (9, 21), (10, 11), (10, 21), (11, 17), (11, 21), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 19), (14, 15), (14, 19), (14, 20), (15, 16), (15, 20), (16, 17), (16, 21), (17, 18), (17, 21), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [18, 19, 50], [[18, 19, 50]]⟩,
  ⟨[(0, 2)], 1, [14, 16], [[14, 16, 18]]⟩,
  ⟨[], 1, [15, 40], [[15, 16, 40]]⟩,
  ⟨[(0, 3)], 2, [39, 43], [[42, 43, 50], [39, 40, 42]]⟩,
  ⟨[(1, 4)], 1, [17, 21], [[17, 19, 21]]⟩,
  ⟨[(1, 5)], 1, [41, 45], [[41, 43, 45]]⟩,
  ⟨[(1, 5)], 2, [20, 23], [[23, 24, 45], [20, 21, 24]]⟩,
  ⟨[(1, 5), (3, 6)], 2, [33, 35], [[34, 35, 41], [33, 34, 39]]⟩,
  ⟨[], 1, [36, 44], [[35, 36, 44]]⟩,
  ⟨[(3, 6)], 2, [22, 27], [[22, 23, 26], [26, 27, 44]]⟩,
  ⟨[(0, 6), (5, 7)], 2, [11, 12], [[12, 13, 33], [11, 13, 15]]⟩,
  ⟨[(5, 7)], 1, [28, 47], [[27, 28, 47]]⟩,
  ⟨[(3, 7)], 2, [37, 49], [[46, 47, 49], [36, 37, 46]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 49]]⟩,
  ⟨[(8, 9)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(7, 9)], 1, [38, 48], [[37, 38, 48]]⟩,
  ⟨[(7, 9)], 2, [0, 5], [[0, 2, 4], [4, 5, 48]]⟩,
  ⟨[(5, 9), (7, 10)], 2, [8, 10], [[8, 9, 12], [9, 10, 38]]⟩,
  ⟨[(3, 9), (8, 10)], 2, [25, 29], [[29, 30, 32], [25, 28, 30]]⟩,
  ⟨[(7, 9), (8, 10)], 2, [3, 6], [[3, 5, 7], [6, 7, 10]]⟩,
  ⟨[(0, 5), (1, 9), (2, 10), (4, 6), (5, 10), (7, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 8521, 17179869769, 9587017, 139610441, 4, 33, 67913, 543049, 273828169],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [6], [], [], [0], [], [], [0, 1], [], [4], [], [], [15], [], [], [28], [], [], [24], [], [], [22, 24], [], [16], [], [], [], [3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [2, 3], [4, 14], [], [4, 14, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [4, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 5, 6, 7, 8], [0, 1, 5], [4, 14, 20], [15, 27], [4, 14, 15, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [4, 14, 15, 20, 26, 27], [4, 14, 15, 20, 25, 26, 27, 28, 29], [16, 17], [21, 22, 24], [0, 1, 4, 5, 6, 7, 8, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [13], [6, 7], [0, 1, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [28, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5572


open D5572
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5572
noncomputable def D5490seed1_0 := weave 18 Bench.D5490.init Bench.D5492.init
noncomputable def D5490seed1_1 := weave 18 Bench.D5512.init Bench.D5530.init
noncomputable def D5490seed1_2 := weave 18 Bench.D5533.init Bench.D5570.init
noncomputable def D5490seed1_3 := weave 18 Bench.D5571.init Bench.D5572.init
noncomputable def D5490seed2_0 := weave 19 D5490seed1_0 D5490seed1_1
noncomputable def D5490seed2_1 := weave 19 D5490seed1_2 D5490seed1_3
noncomputable def D5490seed3_0 := weave 20 D5490seed2_0 D5490seed2_1
theorem D5490v0 : Verified Wide12x3.dims Wide12x3.wires D5490seed3_0 0 D5490seed3_0 := start _ _ _
theorem D5490ck7 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 7 D5490seed3_0 = true := by decide +kernel
theorem D5490v7 : Verified Wide12x3.dims Wide12x3.wires D5490seed3_0 7 (validMask Wide12x3.dims) := chunk_verified (n:=7) Wide12x3.good Wide12x3.perm D5490v0 D5490ck7
theorem D5490split3_0 : Full Wide12x2.dims Wide12x2.wires D5490seed2_0 7 ∧ Full Wide12x2.dims Wide12x2.wires D5490seed2_1 7 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D5490v7
theorem D5490split2_0 : Full Wide12x1.dims Wide12x1.wires D5490seed1_0 7 ∧ Full Wide12x1.dims Wide12x1.wires D5490seed1_1 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D5490split3_0.1
theorem D5490split2_1 : Full Wide12x1.dims Wide12x1.wires D5490seed1_2 7 ∧ Full Wide12x1.dims Wide12x1.wires D5490seed1_3 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D5490split3_0.2
theorem D5490split1_0 : Full gs net Bench.D5490.init 7 ∧ Full gs net Bench.D5492.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5490split2_0.1
theorem D5490split1_1 : Full gs net Bench.D5512.init 7 ∧ Full gs net Bench.D5530.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5490split2_0.2
theorem D5490split1_2 : Full gs net Bench.D5533.init 7 ∧ Full gs net Bench.D5570.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5490split2_1.1
theorem D5490split1_3 : Full gs net Bench.D5571.init 7 ∧ Full gs net Bench.D5572.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5490split2_1.2
theorem Bench.D5490.result : Certified Bench.D5490.D5490.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5490.program_ok routing D5490split1_0.1
#print axioms Bench.D5490.result
theorem Bench.D5492.result : Certified Bench.D5492.D5492.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5492.program_ok routing D5490split1_0.2
#print axioms Bench.D5492.result
theorem Bench.D5512.result : Certified Bench.D5512.D5512.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5512.program_ok routing D5490split1_1.1
#print axioms Bench.D5512.result
theorem Bench.D5530.result : Certified Bench.D5530.D5530.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5530.program_ok routing D5490split1_1.2
#print axioms Bench.D5530.result
theorem Bench.D5533.result : Certified Bench.D5533.D5533.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5533.program_ok routing D5490split1_2.1
#print axioms Bench.D5533.result
theorem Bench.D5570.result : Certified Bench.D5570.D5570.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5570.program_ok routing D5490split1_2.2
#print axioms Bench.D5570.result
theorem Bench.D5571.result : Certified Bench.D5571.D5571.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5571.program_ok routing D5490split1_3.1
#print axioms Bench.D5571.result
theorem Bench.D5572.result : Certified Bench.D5572.D5572.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5572.program_ok routing D5490split1_3.2
#print axioms Bench.D5572.result
