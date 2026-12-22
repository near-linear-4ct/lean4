import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D0252
namespace D0252
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 18), (1, 20), (2, 3), (2, 18), (3, 4), (3, 15), (3, 18), (4, 5), (4, 15), (5, 6), (5, 13), (5, 15), (6, 7), (6, 13), (7, 8), (7, 13), (7, 17), (8, 9), (8, 12), (8, 17), (9, 10), (9, 12), (9, 19), (10, 11), (10, 19), (11, 19), (11, 20), (12, 14), (12, 16), (12, 17), (12, 19), (13, 15), (13, 16), (13, 17), (14, 15), (14, 16), (14, 18), (14, 19), (14, 20), (15, 16), (15, 18), (16, 17), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [40, 42, 46], [[40, 42, 46]]⟩,
  ⟨[(1, 2)], 1, [41, 47], [[41, 42, 47]]⟩,
  ⟨[(2, 3)], 1, [31, 34], [[31, 34, 41]]⟩,
  ⟨[(3, 4)], 1, [32, 39], [[31, 32, 39]]⟩,
  ⟨[(0, 4)], 2, [43, 44], [[38, 40, 44], [38, 39, 43]]⟩,
  ⟨[(4, 5)], 1, [35, 36], [[35, 36, 43]]⟩,
  ⟨[(0, 5)], 2, [33, 37], [[32, 33, 45], [36, 37, 45]]⟩,
  ⟨[(5, 6)], 1, [22, 23], [[22, 23, 33]]⟩,
  ⟨[(3, 7)], 2, [21, 26], [[21, 22, 25], [25, 26, 34]]⟩,
  ⟨[], 1, [24, 28], [[24, 26, 28]]⟩,
  ⟨[(2, 7)], 2, [27, 30], [[29, 30, 47], [27, 28, 29]]⟩,
  ⟨[(3, 7), (5, 8)], 2, [18, 19], [[18, 20, 23], [19, 20, 37]]⟩,
  ⟨[(5, 8)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(1, 7)], 2, [0, 4], [[4, 5, 46], [0, 2, 5]]⟩,
  ⟨[(4, 8)], 1, [9, 10], [[9, 10, 44]]⟩,
  ⟨[(0, 9)], 1, [14, 15], [[14, 15, 35]]⟩,
  ⟨[(8, 9)], 2, [8, 11], [[11, 12, 15], [8, 9, 12]]⟩,
  ⟨[(0, 9), (4, 10)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(5, 9), (8, 10)], 2, [13, 16], [[13, 14, 17], [16, 17, 19]]⟩,
  ⟨[(0, 7), (1, 5), (2, 8), (3, 7), (5, 9), (6, 10), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4532553, 18761, 2152016201, 585, 4299499849, 1124681, 17, 69544265, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [9], [], [2], [], [], [2, 3], [], [5], [], [], [4, 5], [], [0], [], [0, 1], [], [], [], [11], [], [16], [], [], [15], [14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [11, 18], [16, 17], [4, 5, 6], [0, 1, 11, 12, 18, 19, 20], [0, 1, 12], [0, 1, 4, 5, 6, 11, 12, 18, 19, 20, 21, 23, 24], [24], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 18, 19, 20, 21, 22, 23, 24], [16, 17, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 18, 19, 20, 21, 22, 23, 24, 27], [0, 1, 4, 5, 6, 11, 12, 18, 19, 20, 21], [2, 3, 7], [11, 18, 19], [8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0252


open D0252
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0252
namespace Bench.D0253
namespace D0253
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 18), (1, 20), (2, 3), (2, 18), (3, 4), (3, 15), (3, 18), (4, 5), (4, 15), (5, 6), (5, 15), (5, 17), (6, 7), (6, 17), (7, 8), (7, 16), (7, 17), (8, 9), (8, 12), (8, 16), (9, 10), (9, 12), (9, 14), (10, 11), (10, 14), (11, 14), (11, 20), (12, 13), (12, 14), (12, 16), (12, 19), (13, 15), (13, 16), (13, 17), (13, 18), (13, 19), (14, 19), (14, 20), (15, 17), (15, 18), (16, 17), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [32, 34, 40], [[32, 34, 40]]⟩,
  ⟨[], 1, [41, 47], [[40, 41, 47]]⟩,
  ⟨[], 1, [45, 46], [[45, 46, 47]]⟩,
  ⟨[(1, 4)], 2, [31, 38], [[31, 34, 39], [38, 39, 45]]⟩,
  ⟨[(2, 4)], 1, [29, 30], [[29, 30, 41]]⟩,
  ⟨[], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(1, 4)], 2, [0, 4], [[0, 2, 5], [4, 5, 46]]⟩,
  ⟨[(1, 5)], 1, [27, 28], [[27, 28, 29]]⟩,
  ⟨[(0, 5)], 2, [24, 25], [[24, 26, 28], [25, 26, 32]]⟩,
  ⟨[(3, 6)], 1, [33, 36], [[31, 33, 36]]⟩,
  ⟨[(3, 7)], 2, [21, 23], [[22, 23, 33], [21, 22, 25]]⟩,
  ⟨[(3, 7)], 1, [37, 44], [[36, 37, 44]]⟩,
  ⟨[(2, 8)], 2, [42, 43], [[35, 38, 43], [35, 37, 42]]⟩,
  ⟨[(2, 7), (3, 8)], 2, [18, 20], [[18, 19, 23], [19, 20, 44]]⟩,
  ⟨[(1, 8)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(3, 8)], 2, [6, 9], [[6, 7, 10], [9, 10, 43]]⟩,
  ⟨[], 1, [8, 12], [[8, 9, 12]]⟩,
  ⟨[(2, 9)], 2, [11, 15], [[11, 12, 14], [14, 15, 42]]⟩,
  ⟨[(1, 9)], 2, [13, 16], [[13, 15, 17], [16, 17, 20]]⟩,
  ⟨[(0, 4), (1, 3), (2, 8), (3, 8), (4, 8), (5, 9), (6, 10), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4532553, 2152016201, 69544265, 585, 600393, 35145, 17, 17184401737, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [19], [], [7], [], [], [5, 7], [], [4], [], [2, 4], [], [], [0], [], [], [0, 1], [], [], [8], [], [14], [], [], [16], [16, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27], [], [14, 17], [8, 13], [], [0, 1, 2, 3, 4, 8, 9, 11, 12, 13, 15], [8, 13, 15], [0, 1, 8, 9, 12, 13, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15], [23], [14, 17, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 23, 24, 25, 26, 27], [2, 3, 4], [5, 6, 7], [0, 1, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 23, 24], [19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 19, 20, 23, 24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0253


open D0253
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0253
namespace Bench.D0406
namespace D0406
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 16), (1, 2), (1, 12), (1, 16), (1, 19), (2, 3), (2, 19), (3, 4), (3, 17), (3, 19), (4, 5), (4, 17), (5, 6), (5, 17), (5, 18), (6, 7), (6, 18), (6, 20), (7, 8), (7, 12), (7, 15), (7, 20), (8, 9), (8, 15), (9, 10), (9, 13), (9, 15), (10, 11), (10, 13), (10, 21), (11, 16), (11, 21), (12, 14), (12, 15), (12, 16), (12, 19), (12, 20), (13, 14), (13, 15), (13, 21), (14, 15), (14, 16), (14, 21), (16, 21), (17, 18), (17, 19), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [37, 38, 50], [[37, 38, 50]]⟩,
  ⟨[(0, 2)], 1, [4, 6], [[4, 6, 37]]⟩,
  ⟨[(2, 3)], 1, [5, 36], [[4, 5, 36]]⟩,
  ⟨[], 1, [34, 43], [[34, 36, 43]]⟩,
  ⟨[(4, 5)], 1, [35, 42], [[34, 35, 42]]⟩,
  ⟨[(1, 6)], 2, [22, 23], [[21, 23, 38], [21, 22, 35]]⟩,
  ⟨[(4, 6)], 1, [44, 45], [[43, 44, 45]]⟩,
  ⟨[], 1, [32, 33], [[32, 33, 45]]⟩,
  ⟨[(7, 8)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(3, 7)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(1, 7)], 2, [40, 41], [[39, 40, 42], [39, 41, 44]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 41]]⟩,
  ⟨[(6, 8)], 2, [26, 28], [[26, 27, 30], [27, 28, 40]]⟩,
  ⟨[(5, 7)], 2, [20, 24], [[20, 22, 25], [24, 25, 28]]⟩,
  ⟨[(3, 7), (6, 8)], 2, [29], [[29, 31, 33]]⟩,
  ⟨[(0, 7)], 1, [48, 49], [[48, 49, 50]]⟩,
  ⟨[(4, 7)], 2, [17, 18], [[18, 19, 49], [17, 19, 23]]⟩,
  ⟨[], 1, [14, 16], [[14, 16, 18]]⟩,
  ⟨[(4, 8)], 2, [15, 47], [[46, 47, 48], [15, 16, 46]]⟩,
  ⟨[(2, 9)], 1, [3, 8], [[3, 6, 8]]⟩,
  ⟨[(2, 9)], 2, [7, 10], [[7, 8, 11], [10, 11, 47]]⟩,
  ⟨[(8, 9)], 2, [9, 12], [[12, 13, 15], [9, 10, 13]]⟩,
  ⟨[(0, 1), (1, 2), (2, 8), (3, 9), (4, 10), (5, 10), (6, 7), (7, 9), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 152195721, 17179869201, 4346505, 4, 1161, 70281, 65, 545417, 2232570505],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [19], [], [], [4], [], [], [2, 4], [], [1], [], [0, 1], [], [], [7], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 23, 28, 29], [], [9], [], [12], [], [], [12, 13], [], [14], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29], [11], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 23, 24, 28, 29], [19, 27], [28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 17, 23, 24, 25, 28, 29], [12, 13, 15], [14, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 23, 24, 25, 28, 29], [19, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 23, 24, 25, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 6], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0406


open D0406
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0406
namespace Bench.D0437
namespace D0437
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 13), (1, 20), (2, 3), (2, 13), (2, 17), (3, 4), (3, 15), (3, 17), (4, 5), (4, 15), (4, 16), (5, 6), (5, 16), (5, 18), (6, 7), (6, 18), (7, 8), (7, 18), (7, 19), (8, 9), (8, 19), (9, 10), (9, 12), (9, 19), (10, 11), (10, 12), (11, 12), (11, 20), (12, 13), (12, 14), (12, 19), (12, 20), (13, 14), (13, 17), (13, 20), (14, 15), (14, 16), (14, 17), (14, 18), (14, 19), (15, 16), (15, 17), (16, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [6, 8, 11], [[6, 8, 11]]⟩,
  ⟨[], 1, [10, 45], [[10, 11, 45]]⟩,
  ⟨[(1, 3)], 1, [7, 37], [[7, 8, 37]]⟩,
  ⟨[(1, 3)], 2, [36, 39], [[36, 37, 41], [39, 41, 45]]⟩,
  ⟨[(3, 4)], 1, [32, 33], [[32, 33, 36]]⟩,
  ⟨[(4, 5)], 1, [35, 38], [[32, 35, 38]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 38]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(5, 7)], 2, [30], [[30, 31, 35]]⟩,
  ⟨[(3, 7)], 1, [40, 44], [[39, 40, 44]]⟩,
  ⟨[(2, 7)], 2, [9, 14], [[13, 14, 44], [9, 10, 13]]⟩,
  ⟨[(1, 7), (6, 8)], 2, [3], [[3, 4, 7]]⟩,
  ⟨[(2, 7)], 1, [42, 46], [[40, 42, 46]]⟩,
  ⟨[(6, 7)], 2, [12, 17], [[16, 17, 46], [12, 14, 16]]⟩,
  ⟨[(4, 7), (6, 8)], 2, [34, 47], [[42, 43, 47], [33, 34, 43]]⟩,
  ⟨[(7, 8)], 1, [26, 27], [[26, 27, 34]]⟩,
  ⟨[(7, 9)], 1, [21, 22], [[21, 22, 47]]⟩,
  ⟨[(7, 9)], 2, [20, 23], [[20, 22, 24], [23, 24, 27]]⟩,
  ⟨[(6, 9), (7, 10)], 2, [15, 18], [[15, 17, 19], [18, 19, 21]]⟩,
  ⟨[(3, 9), (8, 10)], 2, [25, 28], [[25, 26, 29], [28, 29, 30]]⟩,
  ⟨[(0, 5), (1, 2), (2, 5), (3, 5), (6, 8), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[76845641, 17, 8666780233, 1097, 16969, 265, 135753, 4493897, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [19], [], [13], [], [], [], [27], [], [15], [], [], [11], [], [], [2], [], [2, 3], [], [], [4], [], [], [4, 5], [], [0], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24, 25, 26, 27], [], [4, 5, 7], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 23, 24, 25, 26, 27], [13, 25], [19, 20], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 24, 26, 27], [2, 3, 4, 5, 6, 7, 8, 9], [4, 5, 7, 9], [14, 15], [26, 27], [10, 11], [2, 3, 6]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0437


open D0437
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0437
namespace Bench.D0438
namespace D0438
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 16), (1, 20), (2, 3), (2, 15), (2, 16), (3, 4), (3, 13), (3, 15), (4, 5), (4, 13), (4, 14), (5, 6), (5, 14), (6, 7), (6, 14), (6, 19), (7, 8), (7, 18), (7, 19), (8, 9), (8, 18), (9, 10), (9, 17), (9, 18), (10, 11), (10, 17), (11, 17), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (13, 14), (13, 15), (14, 19), (15, 16), (16, 17), (16, 20), (17, 18), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [4, 5, 44], [[4, 5, 44]]⟩,
  ⟨[(0, 2)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[], 1, [7, 42], [[7, 8, 42]]⟩,
  ⟨[], 1, [34, 35], [[34, 35, 42]]⟩,
  ⟨[(0, 4)], 2, [36, 46], [[43, 44, 46], [35, 36, 43]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 46]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(1, 5)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(0, 5)], 1, [32, 40], [[32, 34, 40]]⟩,
  ⟨[(3, 5)], 2, [6, 10], [[10, 11, 40], [6, 7, 11]]⟩,
  ⟨[(3, 6)], 1, [33, 39], [[32, 33, 39]]⟩,
  ⟨[(3, 6)], 2, [9, 14], [[13, 14, 39], [9, 10, 13]]⟩,
  ⟨[(4, 7)], 1, [37, 45], [[36, 37, 45]]⟩,
  ⟨[(3, 8)], 2, [41, 47], [[37, 38, 47], [33, 38, 41]]⟩,
  ⟨[(7, 8)], 1, [18, 19], [[18, 19, 41]]⟩,
  ⟨[(4, 9)], 2, [12, 15], [[15, 16, 18], [12, 14, 16]]⟩,
  ⟨[(3, 9)], 1, [26, 27], [[26, 27, 45]]⟩,
  ⟨[(1, 10)], 2, [25, 28], [[25, 26, 29], [28, 29, 30]]⟩,
  ⟨[(1, 10)], 1, [23, 24], [[23, 24, 27]]⟩,
  ⟨[(7, 10)], 2, [20, 22], [[20, 21, 24], [21, 22, 47]]⟩,
  ⟨[(4, 10)], 2, [17], [[17, 19, 22]]⟩,
  ⟨[(1, 2), (2, 5), (3, 6), (4, 8), (5, 6), (6, 10), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4294968393, 1097, 16969, 137, 17, 76714569, 2265673, 561737, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [19], [], [], [26], [], [], [17], [], [14], [], [], [8], [], [7, 8], [], [], [], [0], [], [1], [], [], [1, 3], [], [4], [4, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27], [], [13, 14, 15], [16, 17, 18], [16, 17, 18, 24, 25, 26], [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 2, 7, 8, 9, 10, 11, 13, 14, 15], [7, 8, 9, 11, 13, 14, 15], [13, 14], [16, 17], [7, 8, 9], [25, 26], [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 23, 24, 25, 26], [19, 27], [1, 3, 6], [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27], [0, 2]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0438


open D0438
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0438
namespace Bench.D0439
namespace D0439
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 14), (1, 20), (2, 3), (2, 14), (2, 16), (3, 4), (3, 16), (4, 5), (4, 16), (4, 18), (5, 6), (5, 18), (6, 7), (6, 15), (6, 18), (7, 8), (7, 15), (7, 17), (8, 9), (8, 17), (9, 10), (9, 12), (9, 17), (9, 19), (10, 11), (10, 19), (11, 19), (11, 20), (12, 13), (12, 14), (12, 17), (12, 19), (13, 14), (13, 15), (13, 16), (13, 17), (14, 16), (14, 19), (14, 20), (15, 16), (15, 17), (15, 18), (16, 18), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 35, 41], [[33, 35, 41]]⟩,
  ⟨[(0, 2)], 1, [32, 36], [[32, 33, 36]]⟩,
  ⟨[(1, 3)], 1, [25, 27], [[25, 27, 35]]⟩,
  ⟨[(2, 4)], 2, [26, 39], [[25, 26, 34], [32, 34, 39]]⟩,
  ⟨[(0, 4)], 1, [42, 47], [[41, 42, 47]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 47]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(4, 5)], 2, [0, 4], [[4, 5, 42], [0, 2, 5]]⟩,
  ⟨[], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(1, 6)], 2, [8, 38], [[7, 8, 40], [36, 38, 40]]⟩,
  ⟨[(0, 6)], 2, [43, 44], [[37, 38, 43], [37, 39, 44]]⟩,
  ⟨[(2, 6), (4, 7)], 2, [24, 28], [[24, 27, 29], [28, 29, 30]]⟩,
  ⟨[(4, 7)], 1, [20, 21], [[20, 21, 44]]⟩,
  ⟨[(7, 8)], 1, [16, 17], [[16, 17, 20]]⟩,
  ⟨[(2, 8)], 2, [18, 46], [[43, 45, 46], [17, 18, 45]]⟩,
  ⟨[(3, 8), (7, 9)], 2, [19, 22], [[22, 23, 26], [19, 21, 23]]⟩,
  ⟨[(0, 9)], 1, [6, 10], [[6, 8, 10]]⟩,
  ⟨[(7, 9)], 2, [9, 13], [[12, 13, 46], [9, 10, 12]]⟩,
  ⟨[(3, 9)], 2, [11, 14], [[11, 13, 15], [14, 15, 18]]⟩,
  ⟨[(0, 5), (2, 7), (4, 9), (5, 10), (6, 7), (7, 8), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[38357577, 4333324873, 17, 150089, 265, 2181705, 8777, 139020873, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [19], [], [17], [], [], [4], [], [3, 4], [], [], [0], [], [], [0, 1], [], [9], [], [], [6], [], [], [5, 6], [], [], [11], [11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 23, 24, 26], [5, 6, 23], [25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 23, 24], [5, 6, 9, 10, 14, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 23, 24], [5, 6, 23, 24], [15, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 23, 24, 25, 26, 27], [18, 19], [0, 1, 2, 3, 4, 7, 8], [9, 10], [0, 1, 8], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0439


open D0439
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0439
namespace Bench.D0441
namespace D0441
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 18), (1, 20), (2, 3), (2, 17), (2, 18), (3, 4), (3, 17), (4, 5), (4, 12), (4, 17), (5, 6), (5, 12), (5, 15), (6, 7), (6, 13), (6, 15), (7, 8), (7, 13), (7, 16), (8, 9), (8, 16), (9, 10), (9, 16), (9, 19), (10, 11), (10, 19), (11, 19), (11, 20), (12, 14), (12, 15), (12, 17), (13, 14), (13, 15), (13, 16), (14, 15), (14, 16), (14, 17), (14, 18), (14, 19), (16, 19), (17, 18), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [15, 16, 33], [[15, 16, 33]]⟩,
  ⟨[(0, 2)], 1, [11, 12], [[11, 12, 15]]⟩,
  ⟨[], 1, [13, 34], [[12, 13, 34]]⟩,
  ⟨[(0, 3)], 2, [38, 40], [[32, 34, 40], [32, 33, 38]]⟩,
  ⟨[(3, 4)], 1, [35, 36], [[35, 36, 38]]⟩,
  ⟨[(4, 5)], 1, [37, 39], [[35, 37, 39]]⟩,
  ⟨[], 1, [42, 43], [[39, 42, 43]]⟩,
  ⟨[(3, 7)], 2, [44, 45], [[41, 42, 45], [40, 41, 44]]⟩,
  ⟨[(4, 7)], 1, [18, 19], [[18, 19, 36]]⟩,
  ⟨[(5, 8)], 2, [17, 22], [[21, 22, 37], [17, 18, 21]]⟩,
  ⟨[(4, 8)], 1, [46, 47], [[45, 46, 47]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 47]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(8, 9)], 2, [0, 4], [[0, 2, 5], [4, 5, 46]]⟩,
  ⟨[(1, 9), (5, 10)], 2, [14], [[14, 16, 19]]⟩,
  ⟨[(5, 8), (6, 9)], 2, [3, 7], [[3, 4, 8], [7, 8, 44]]⟩,
  ⟨[(0, 8)], 2, [6, 9], [[9, 10, 13], [6, 7, 10]]⟩,
  ⟨[(5, 9)], 1, [28, 29], [[28, 29, 30]]⟩,
  ⟨[(3, 9)], 2, [25, 26], [[26, 27, 43], [25, 27, 29]]⟩,
  ⟨[(4, 9)], 2, [20, 23], [[20, 22, 24], [23, 24, 26]]⟩,
  ⟨[(0, 1), (2, 8), (3, 5), (4, 8), (5, 6), (6, 7), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4681, 281161, 4294971977, 68169, 4344393, 137, 17, 143805001, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [10], [], [], [7], [], [6], [], [], [5, 6], [], [26], [], [], [], [9], [], [16], [], [], [0], [], [0, 1], [], [], [3], [3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [26, 27], [5, 6, 25], [9, 17, 22, 24, 26, 27], [9, 17], [15, 16], [24, 26, 27], [9, 15, 16, 17, 21, 22, 24, 26, 27], [5, 6, 23, 25], [5, 6, 7, 8, 19, 23, 25], [0, 1, 2, 9, 15, 16, 17, 20, 21, 22, 24, 26, 27], [0, 1, 2], [7, 8], [0, 1, 2, 5, 6, 7, 8, 9, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [10, 11], [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0441


open D0441
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0441
namespace Bench.D0442
namespace D0442
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 15), (1, 20), (2, 3), (2, 15), (2, 16), (3, 4), (3, 13), (3, 16), (4, 5), (4, 13), (5, 6), (5, 12), (5, 13), (6, 7), (6, 12), (6, 17), (7, 8), (7, 17), (8, 9), (8, 17), (8, 18), (9, 10), (9, 18), (10, 11), (10, 18), (10, 19), (11, 19), (11, 20), (12, 13), (12, 14), (12, 17), (13, 14), (13, 16), (14, 15), (14, 16), (14, 17), (14, 19), (14, 20), (15, 16), (15, 20), (17, 18), (17, 19), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [7, 8, 42], [[7, 8, 42]]⟩,
  ⟨[(0, 2)], 1, [3, 4], [[3, 4, 7]]⟩,
  ⟨[], 1, [5, 43], [[4, 5, 43]]⟩,
  ⟨[(0, 3)], 2, [38, 41], [[37, 41, 43], [37, 38, 42]]⟩,
  ⟨[(3, 4)], 1, [35, 36], [[35, 36, 38]]⟩,
  ⟨[(4, 5)], 1, [32, 33], [[32, 33, 35]]⟩,
  ⟨[], 1, [34, 39], [[33, 34, 39]]⟩,
  ⟨[(3, 6)], 2, [45, 47], [[39, 40, 45], [40, 41, 47]]⟩,
  ⟨[(0, 7)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(0, 7)], 2, [30], [[30, 31, 47]]⟩,
  ⟨[], 1, [27, 29], [[27, 29, 30]]⟩,
  ⟨[(6, 7)], 2, [28, 44], [[44, 45, 46], [28, 29, 46]]⟩,
  ⟨[(1, 7), (4, 8)], 2, [6, 10], [[10, 11, 36], [6, 8, 11]]⟩,
  ⟨[(3, 8)], 1, [18, 19], [[18, 19, 34]]⟩,
  ⟨[(5, 9)], 2, [14, 16], [[14, 15, 18], [15, 16, 32]]⟩,
  ⟨[(5, 9)], 1, [17, 21], [[17, 19, 21]]⟩,
  ⟨[(4, 9)], 2, [20, 24], [[20, 21, 23], [23, 24, 44]]⟩,
  ⟨[(3, 9), (5, 10)], 2, [9, 12], [[9, 10, 13], [12, 13, 16]]⟩,
  ⟨[(1, 9), (5, 10)], 2, [22, 25], [[22, 24, 26], [25, 26, 28]]⟩,
  ⟨[(1, 2), (2, 7), (3, 7), (4, 5), (5, 8), (6, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[37449, 1097, 8589972041, 17, 265, 545353, 17977929, 575820361, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [17], [], [26], [], [], [], [11], [], [2], [], [], [2, 3], [], [7], [], [], [6], [], [4, 6], [], [], [0], [], [0, 1], [], [14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 8], [], [7, 9], [2, 3, 8, 21], [10, 11], [2, 3, 8, 10, 11, 21, 22, 24, 26, 27], [2, 3, 8, 10, 11, 21, 22], [7, 9, 20], [0, 1, 4, 5, 6, 7, 9, 12, 13, 18, 20], [2, 3, 8, 10, 11, 17, 21, 22, 23, 24, 25, 26, 27], [26, 27], [17, 25], [4, 5, 6], [0, 1, 4, 5, 6, 12, 13], [0, 1, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0442


open D0442
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0442
noncomputable def D0252seed1_0 := weave 18 Bench.D0252.init Bench.D0253.init
noncomputable def D0252seed1_1 := weave 18 Bench.D0406.init Bench.D0437.init
noncomputable def D0252seed1_2 := weave 18 Bench.D0438.init Bench.D0439.init
noncomputable def D0252seed1_3 := weave 18 Bench.D0441.init Bench.D0442.init
noncomputable def D0252seed2_0 := weave 19 D0252seed1_0 D0252seed1_1
noncomputable def D0252seed2_1 := weave 19 D0252seed1_2 D0252seed1_3
noncomputable def D0252seed3_0 := weave 20 D0252seed2_0 D0252seed2_1
theorem D0252v0 : Verified Wide12x3.dims Wide12x3.wires D0252seed3_0 0 D0252seed3_0 := start _ _ _
theorem D0252ck6 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 6 D0252seed3_0 = true := by decide +kernel
theorem D0252v6 : Verified Wide12x3.dims Wide12x3.wires D0252seed3_0 6 (validMask Wide12x3.dims) := chunk_verified (n:=6) Wide12x3.good Wide12x3.perm D0252v0 D0252ck6
theorem D0252split3_0 : Full Wide12x2.dims Wide12x2.wires D0252seed2_0 6 ∧ Full Wide12x2.dims Wide12x2.wires D0252seed2_1 6 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D0252v6
theorem D0252split2_0 : Full Wide12x1.dims Wide12x1.wires D0252seed1_0 6 ∧ Full Wide12x1.dims Wide12x1.wires D0252seed1_1 6 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0252split3_0.1
theorem D0252split2_1 : Full Wide12x1.dims Wide12x1.wires D0252seed1_2 6 ∧ Full Wide12x1.dims Wide12x1.wires D0252seed1_3 6 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0252split3_0.2
theorem D0252split1_0 : Full gs net Bench.D0252.init 6 ∧ Full gs net Bench.D0253.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0252split2_0.1
theorem D0252split1_1 : Full gs net Bench.D0406.init 6 ∧ Full gs net Bench.D0437.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0252split2_0.2
theorem D0252split1_2 : Full gs net Bench.D0438.init 6 ∧ Full gs net Bench.D0439.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0252split2_1.1
theorem D0252split1_3 : Full gs net Bench.D0441.init 6 ∧ Full gs net Bench.D0442.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0252split2_1.2
theorem Bench.D0252.result : Certified Bench.D0252.D0252.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0252.program_ok routing D0252split1_0.1
#print axioms Bench.D0252.result
theorem Bench.D0253.result : Certified Bench.D0253.D0253.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0253.program_ok routing D0252split1_0.2
#print axioms Bench.D0253.result
theorem Bench.D0406.result : Certified Bench.D0406.D0406.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0406.program_ok routing D0252split1_1.1
#print axioms Bench.D0406.result
theorem Bench.D0437.result : Certified Bench.D0437.D0437.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0437.program_ok routing D0252split1_1.2
#print axioms Bench.D0437.result
theorem Bench.D0438.result : Certified Bench.D0438.D0438.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0438.program_ok routing D0252split1_2.1
#print axioms Bench.D0438.result
theorem Bench.D0439.result : Certified Bench.D0439.D0439.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0439.program_ok routing D0252split1_2.2
#print axioms Bench.D0439.result
theorem Bench.D0441.result : Certified Bench.D0441.D0441.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0441.program_ok routing D0252split1_3.1
#print axioms Bench.D0441.result
theorem Bench.D0442.result : Certified Bench.D0442.D0442.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0442.program_ok routing D0252split1_3.2
#print axioms Bench.D0442.result
