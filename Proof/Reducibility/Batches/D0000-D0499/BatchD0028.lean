import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D0028
namespace D0028
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 19), (1, 20), (2, 3), (2, 19), (3, 4), (3, 13), (3, 16), (3, 19), (4, 5), (4, 16), (4, 18), (5, 6), (5, 18), (6, 7), (6, 17), (6, 18), (7, 8), (7, 12), (7, 13), (7, 15), (7, 17), (8, 9), (8, 15), (9, 10), (9, 14), (9, 15), (10, 11), (10, 14), (11, 14), (11, 20), (12, 13), (12, 14), (12, 15), (12, 19), (12, 20), (13, 16), (13, 17), (13, 19), (14, 15), (14, 20), (16, 17), (16, 18), (17, 18), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [9, 10, 39], [[9, 10, 39]]⟩,
  ⟨[], 1, [40, 44], [[39, 40, 44]]⟩,
  ⟨[(2, 3)], 1, [22, 24], [[22, 24, 40]]⟩,
  ⟨[(3, 4)], 1, [21, 34], [[21, 22, 34]]⟩,
  ⟨[(0, 4)], 2, [11, 37], [[9, 11, 41], [34, 37, 41]]⟩,
  ⟨[(2, 5)], 1, [45, 46], [[44, 45, 46]]⟩,
  ⟨[(1, 6)], 2, [8, 14], [[13, 14, 45], [8, 10, 13]]⟩,
  ⟨[(2, 6)], 1, [38, 47], [[37, 38, 47]]⟩,
  ⟨[(0, 7)], 1, [23, 36], [[21, 23, 36]]⟩,
  ⟨[(6, 7)], 2, [42, 43], [[35, 38, 43], [35, 36, 42]]⟩,
  ⟨[(0, 8)], 1, [4, 5], [[4, 5, 47]]⟩,
  ⟨[(4, 9)], 2, [3, 6], [[3, 4, 7], [6, 7, 11]]⟩,
  ⟨[(1, 8), (3, 9)], 2, [17, 19], [[18, 19, 46], [17, 18, 24]]⟩,
  ⟨[(4, 9)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [33], [[1, 2, 33]]⟩,
  ⟨[(0, 9)], 2, [32], [[32, 33, 43]]⟩,
  ⟨[(2, 8), (4, 9)], 2, [12, 15], [[12, 14, 16], [15, 16, 19]]⟩,
  ⟨[(7, 9)], 1, [28, 29], [[28, 29, 42]]⟩,
  ⟨[(6, 9)], 2, [20, 25], [[20, 23, 26], [25, 26, 29]]⟩,
  ⟨[(4, 9), (6, 10)], 2, [27, 30], [[30, 31, 32], [27, 28, 31]]⟩,
  ⟨[(2, 3), (3, 5), (4, 8), (5, 7), (6, 7), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2265417, 585, 303206729, 8556873, 1097, 299337, 16713, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [9], [], [12], [], [], [], [12, 13], [], [20], [], [], [5], [], [], [5, 6], [], [], [5, 6, 10, 11, 19, 20, 21, 25, 26, 27], [], [11], [], [2], [], [], [2, 3], [], [1], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [5, 6, 10, 11, 19, 20, 21, 24, 25, 26, 27], [2, 3, 4, 16, 17], [17], [5, 6, 10, 11, 12, 13, 19, 20, 21, 22, 23, 24, 25, 26, 27], [5, 6, 9, 10, 11, 12, 13, 14, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [27], [5, 6, 10, 19, 20, 21, 26, 27], [12, 13, 22], [2, 3, 4], [2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [5, 6, 10, 19, 20, 21], [19, 20], [5, 6, 10], [9, 14]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0028


open D0028
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0028
namespace Bench.D0132
namespace D0132
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 18), (1, 19), (2, 3), (2, 19), (3, 4), (3, 17), (3, 19), (4, 5), (4, 12), (4, 15), (4, 17), (5, 6), (5, 13), (5, 15), (6, 7), (6, 13), (7, 8), (7, 13), (7, 16), (8, 9), (8, 12), (8, 14), (8, 16), (9, 10), (9, 14), (10, 11), (10, 14), (10, 20), (11, 18), (11, 20), (12, 14), (12, 15), (12, 16), (12, 17), (12, 20), (13, 15), (13, 16), (14, 20), (15, 16), (17, 18), (17, 19), (17, 20), (18, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [34, 38, 41], [[34, 38, 41]]⟩,
  ⟨[(1, 2)], 1, [37, 45], [[37, 38, 45]]⟩,
  ⟨[(2, 3)], 1, [12, 14], [[12, 14, 37]]⟩,
  ⟨[(0, 4)], 1, [24, 25], [[24, 25, 34]]⟩,
  ⟨[(3, 5)], 1, [13, 35], [[12, 13, 35]]⟩,
  ⟨[(4, 5)], 2, [26, 42], [[35, 36, 42], [24, 26, 36]]⟩,
  ⟨[], 1, [39, 40], [[39, 40, 42]]⟩,
  ⟨[(6, 7)], 1, [16, 17], [[16, 17, 39]]⟩,
  ⟨[(7, 8)], 1, [15, 19], [[15, 16, 19]]⟩,
  ⟨[(6, 8)], 2, [18, 22], [[21, 22, 40], [18, 19, 21]]⟩,
  ⟨[(4, 8), (7, 9)], 2, [11], [[11, 13, 17]]⟩,
  ⟨[(5, 8)], 2, [20], [[20, 22, 26]]⟩,
  ⟨[(2, 7)], 1, [43, 47], [[43, 45, 47]]⟩,
  ⟨[], 1, [32, 33], [[32, 33, 47]]⟩,
  ⟨[(1, 8)], 2, [29, 30], [[29, 31, 33], [30, 31, 41]]⟩,
  ⟨[(0, 9)], 1, [8, 9], [[8, 9, 14]]⟩,
  ⟨[(7, 9)], 2, [10, 46], [[9, 10, 44], [43, 44, 46]]⟩,
  ⟨[(0, 9), (3, 10)], 2, [23, 27], [[23, 25, 28], [27, 28, 30]]⟩,
  ⟨[(1, 10)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(3, 9)], 2, [0, 5], [[4, 5, 46], [0, 2, 4]]⟩,
  ⟨[(0, 9)], 2, [3, 6], [[3, 5, 7], [6, 7, 10]]⟩,
  ⟨[(1, 9), (2, 10), (3, 7), (4, 5), (5, 6), (7, 10), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4425, 67913, 34900297, 8521, 4491593, 585, 4, 33, 2291435849],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [3], [], [], [0], [], [], [0, 1], [], [], [], [9], [], [], [15], [], [18], [], [17, 18], [], [], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [], [14], [], [5], [], [5, 6], [], [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [10], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [23], [15, 16, 17, 18, 19, 20, 21, 23], [9, 25], [5, 6, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27], [15, 19], [16, 17, 18], [5, 6, 11], [15, 16, 17, 18, 19, 20], [0, 1, 2, 3, 7, 8], [0, 1, 7], [5, 6, 9, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3], [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0132


open D0132
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0132
namespace Bench.D0133
namespace D0133
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 13), (1, 15), (1, 18), (2, 3), (2, 13), (2, 20), (3, 4), (3, 20), (4, 5), (4, 12), (4, 20), (5, 6), (5, 12), (5, 14), (5, 15), (6, 7), (6, 14), (7, 8), (7, 14), (7, 16), (7, 17), (8, 9), (8, 16), (9, 10), (9, 16), (9, 19), (10, 11), (10, 19), (11, 18), (11, 19), (12, 13), (12, 15), (12, 20), (13, 15), (13, 20), (14, 15), (14, 17), (15, 17), (15, 18), (16, 17), (16, 19), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [34, 35, 37], [[34, 35, 37]]⟩,
  ⟨[(0, 2)], 1, [36, 38], [[34, 36, 38]]⟩,
  ⟨[], 1, [8, 9], [[8, 9, 38]]⟩,
  ⟨[(0, 4)], 2, [3, 5], [[3, 4, 8], [4, 5, 37]]⟩,
  ⟨[(2, 4)], 1, [13, 14], [[13, 14, 36]]⟩,
  ⟨[(1, 5)], 2, [12, 18], [[16, 18, 35], [12, 13, 16]]⟩,
  ⟨[(0, 4), (1, 5)], 2, [7, 10], [[7, 9, 11], [10, 11, 14]]⟩,
  ⟨[(2, 5)], 1, [6, 42], [[5, 6, 42]]⟩,
  ⟨[(5, 6)], 1, [0, 2], [[0, 2, 6]]⟩,
  ⟨[], 1, [32], [[1, 2, 32]]⟩,
  ⟨[], 1, [33, 47], [[32, 33, 47]]⟩,
  ⟨[(5, 7)], 2, [41, 46], [[45, 46, 47], [41, 42, 45]]⟩,
  ⟨[(1, 8)], 2, [17, 40], [[17, 18, 39], [39, 40, 41]]⟩,
  ⟨[], 1, [22, 24], [[22, 24, 40]]⟩,
  ⟨[(1, 8)], 2, [23, 44], [[23, 24, 43], [43, 44, 46]]⟩,
  ⟨[(8, 9)], 1, [21, 26], [[21, 23, 26]]⟩,
  ⟨[(8, 9)], 2, [25, 29], [[25, 26, 28], [28, 29, 44]]⟩,
  ⟨[(5, 9)], 2, [27, 30], [[27, 29, 31], [30, 31, 33]]⟩,
  ⟨[(1, 9), (7, 10)], 2, [15, 19], [[15, 17, 20], [19, 20, 22]]⟩,
  ⟨[(0, 6), (1, 3), (2, 4), (3, 4), (4, 6), (5, 9), (6, 10), (7, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9353, 17, 136329, 33, 8950921, 17339529, 4, 573084809, 521],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [16], [], [23], [], [], [18], [], [], [18, 19], [], [21], [], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [0], [], [0, 1], [], [], [], [6], [], [4, 6], [], [], [2], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3], [18, 19, 22, 23, 25, 26], [18, 19, 22, 23, 24, 25, 26, 27], [18, 19, 22], [24], [23, 25], [10, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 9], [0, 1, 9, 10, 11, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [16, 17], [7], [4, 5, 6], [0, 1, 9, 10, 11, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [4, 5, 6, 7, 8], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0133


open D0133
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0133
namespace Bench.D0134
namespace D0134
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 16), (1, 20), (2, 3), (2, 16), (3, 4), (3, 12), (3, 13), (3, 16), (4, 5), (4, 12), (5, 6), (5, 12), (5, 17), (6, 7), (6, 17), (7, 8), (7, 14), (7, 15), (7, 17), (8, 9), (8, 14), (8, 19), (9, 10), (9, 19), (10, 11), (10, 18), (10, 19), (11, 15), (11, 18), (11, 20), (12, 13), (12, 17), (13, 15), (13, 16), (13, 17), (13, 20), (14, 15), (14, 18), (14, 19), (15, 17), (15, 18), (15, 20), (16, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [10, 11, 37], [[10, 11, 37]]⟩,
  ⟨[(1, 2)], 1, [6, 7], [[6, 7, 11]]⟩,
  ⟨[], 1, [3, 4], [[3, 4, 7]]⟩,
  ⟨[(1, 3)], 2, [5, 39], [[37, 39, 46], [4, 5, 46]]⟩,
  ⟨[(3, 4)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [33], [[1, 2, 33]]⟩,
  ⟨[(3, 4)], 2, [31, 36], [[31, 33, 45], [36, 39, 45]]⟩,
  ⟨[(4, 5)], 1, [32, 44], [[31, 32, 44]]⟩,
  ⟨[], 1, [40, 41], [[40, 41, 44]]⟩,
  ⟨[], 1, [42, 47], [[41, 42, 47]]⟩,
  ⟨[(5, 7)], 2, [28, 30], [[29, 30, 47], [28, 29, 32]]⟩,
  ⟨[(4, 8)], 1, [38, 43], [[36, 38, 43]]⟩,
  ⟨[(6, 8)], 2, [20, 22], [[21, 22, 43], [20, 21, 40]]⟩,
  ⟨[(5, 9)], 2, [19, 25], [[24, 25, 42], [19, 20, 24]]⟩,
  ⟨[(0, 8), (6, 9)], 2, [9, 35], [[34, 35, 38], [9, 10, 34]]⟩,
  ⟨[(4, 8), (6, 9)], 2, [23, 26], [[26, 27, 30], [23, 25, 27]]⟩,
  ⟨[(6, 9)], 1, [15, 16], [[15, 16, 35]]⟩,
  ⟨[(5, 9)], 2, [14, 17], [[14, 16, 18], [17, 18, 22]]⟩,
  ⟨[(4, 9), (5, 10)], 2, [8, 12], [[12, 13, 15], [8, 9, 13]]⟩,
  ⟨[(0, 3), (3, 9), (4, 10), (5, 10), (6, 10), (7, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 1097, 1200457, 2249033, 17, 69961, 613044553, 34230601, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [22], [], [25], [], [], [], [25, 26], [], [1], [], [0, 1], [], [], [2], [], [], [], [2, 3], [], [10], [], [], [6], [], [], [5, 6], [5, 6, 9, 10, 12, 14, 15, 16, 17, 18], [15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27], [8], [0, 1, 4], [0, 1, 2, 3, 4, 7, 8, 11, 13], [25, 26, 27], [0, 1, 4, 7, 8], [22, 23, 24, 25, 26, 27], [12], [5, 6, 9, 10, 14, 16], [9, 10], [2, 3, 11], [5, 6, 9, 10, 12, 14, 16, 17], [0, 1, 2, 3, 4, 7, 8, 11, 13, 20, 22, 23, 24, 25, 26, 27], [22, 24], [5, 6, 14]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0134


open D0134
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0134
namespace Bench.D0155
namespace D0155
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 18), (1, 19), (2, 3), (2, 18), (3, 4), (3, 16), (3, 18), (4, 5), (4, 16), (5, 6), (5, 16), (5, 17), (6, 7), (6, 17), (7, 8), (7, 12), (7, 14), (7, 15), (7, 17), (8, 9), (8, 14), (9, 10), (9, 13), (9, 14), (10, 11), (10, 13), (11, 13), (11, 19), (12, 13), (12, 14), (12, 15), (12, 18), (12, 19), (13, 14), (13, 19), (15, 16), (15, 17), (15, 18), (16, 17), (16, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [18, 20, 24], [[18, 20, 24]]⟩,
  ⟨[(1, 2)], 1, [19, 33], [[19, 20, 33]]⟩,
  ⟨[], 1, [32, 37], [[32, 33, 37]]⟩,
  ⟨[(1, 3)], 2, [23, 26], [[26, 27, 37], [23, 24, 27]]⟩,
  ⟨[], 1, [25, 29], [[25, 26, 29]]⟩,
  ⟨[], 1, [28, 30], [[28, 29, 30]]⟩,
  ⟨[(1, 5)], 2, [31, 36], [[32, 36, 38], [30, 31, 38]]⟩,
  ⟨[], 1, [35, 44], [[35, 36, 44]]⟩,
  ⟨[(2, 7)], 2, [21, 41], [[19, 21, 34], [34, 35, 41]]⟩,
  ⟨[], 1, [39, 43], [[39, 41, 43]]⟩,
  ⟨[(6, 8)], 2, [22, 42], [[21, 22, 40], [39, 40, 42]]⟩,
  ⟨[(5, 8)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(2, 7)], 2, [0, 4], [[4, 5, 44], [0, 2, 5]]⟩,
  ⟨[(6, 8)], 1, [9, 10], [[9, 10, 43]]⟩,
  ⟨[(6, 8)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(6, 9)], 1, [8, 12], [[8, 9, 12]]⟩,
  ⟨[(5, 9)], 2, [11, 15], [[11, 12, 14], [14, 15, 42]]⟩,
  ⟨[(2, 9)], 2, [13, 16], [[16, 17, 22], [13, 15, 17]]⟩,
  ⟨[(0, 7), (1, 8), (2, 6), (3, 5), (4, 6), (5, 9), (6, 10), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[600393, 75835721, 1124681, 2173257, 585, 35145, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [9], [], [6], [], [], [5, 6], [], [4], [], [2, 4], [], [], [1], [], [], [], [], [0, 1], [], [25], [], [], [22, 25], [], [20], [19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [21, 22, 23, 24, 25], [24], [14], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16], [21, 22, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 11, 12], [0, 1, 11], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13], [2, 3, 4], [5, 6, 7], [8, 9]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0155


open D0155
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0155
namespace Bench.D0159
namespace D0159
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 18), (1, 19), (2, 3), (2, 15), (2, 18), (3, 4), (3, 15), (3, 16), (4, 5), (4, 16), (5, 6), (5, 16), (5, 17), (6, 7), (6, 12), (6, 17), (7, 8), (7, 12), (7, 13), (8, 9), (8, 13), (9, 10), (9, 13), (9, 14), (10, 11), (10, 14), (11, 14), (11, 19), (12, 13), (12, 15), (12, 17), (12, 18), (13, 14), (13, 18), (14, 18), (14, 19), (15, 16), (15, 17), (15, 18), (16, 17), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [7, 8, 42], [[7, 8, 42]]⟩,
  ⟨[], 1, [33, 35], [[33, 35, 42]]⟩,
  ⟨[(0, 3)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[], 1, [11, 40], [[10, 11, 40]]⟩,
  ⟨[(2, 4)], 2, [34, 43], [[33, 34, 41], [40, 41, 43]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 43]]⟩,
  ⟨[(4, 5)], 2, [14, 18], [[14, 16, 19], [18, 19, 34]]⟩,
  ⟨[(2, 5), (4, 6)], 2, [9, 12], [[12, 13, 15], [9, 11, 13]]⟩,
  ⟨[(1, 6)], 1, [3, 4], [[3, 4, 8]]⟩,
  ⟨[], 1, [5, 44], [[4, 5, 44]]⟩,
  ⟨[(7, 8)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(7, 8)], 2, [30, 38], [[38, 39, 44], [30, 31, 39]]⟩,
  ⟨[(0, 8)], 2, [32, 36], [[36, 37, 38], [32, 35, 37]]⟩,
  ⟨[(4, 9)], 2, [17, 22], [[17, 18, 21], [21, 22, 32]]⟩,
  ⟨[], 1, [20, 24], [[20, 22, 24]]⟩,
  ⟨[(4, 9)], 2, [23, 27], [[26, 27, 36], [23, 24, 26]]⟩,
  ⟨[(0, 9)], 2, [25, 28], [[25, 27, 29], [28, 29, 30]]⟩,
  ⟨[(0, 7), (1, 6), (2, 3), (3, 5), (4, 6), (6, 8), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[283209, 4346441, 143807049, 137, 2121, 70217, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [12], [], [], [14], [], [23], [], [], [16], [], [15, 16], [], [], [], [17], [], [5], [], [], [4], [], [3, 4], [], [], [0], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [5, 6], [15, 16, 17, 18, 19, 20, 21, 22, 23], [17, 18], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [2, 3, 4], [5, 6, 8, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [2, 3, 4, 5, 6, 7, 8, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [22, 23], [15, 16, 19, 21, 22, 23], [14, 25], [15, 16, 19], [12, 13]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0159


open D0159
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0159
namespace Bench.D0305
namespace D0305
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 13), (1, 2), (1, 12), (1, 13), (2, 3), (2, 12), (2, 16), (2, 17), (3, 4), (3, 17), (3, 20), (4, 5), (4, 20), (5, 6), (5, 14), (5, 20), (6, 7), (6, 14), (6, 18), (7, 8), (7, 18), (8, 9), (8, 15), (8, 18), (9, 10), (9, 15), (9, 16), (9, 19), (10, 11), (10, 19), (11, 13), (11, 19), (12, 13), (12, 16), (12, 19), (13, 19), (14, 15), (14, 16), (14, 17), (14, 18), (14, 20), (15, 16), (15, 18), (16, 17), (16, 19), (17, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [38, 41, 44], [[38, 41, 44]]⟩,
  ⟨[(0, 2)], 1, [39, 43], [[38, 39, 43]]⟩,
  ⟨[(0, 3)], 1, [24, 25], [[24, 25, 44]]⟩,
  ⟨[(0, 4)], 2, [23, 28], [[27, 28, 43], [23, 24, 27]]⟩,
  ⟨[], 1, [29, 46], [[28, 29, 46]]⟩,
  ⟨[], 1, [35, 36], [[35, 36, 46]]⟩,
  ⟨[], 1, [34, 37], [[34, 36, 37]]⟩,
  ⟨[(6, 7)], 1, [4, 5], [[4, 5, 34]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [32], [[1, 2, 32]]⟩,
  ⟨[(6, 8)], 2, [33], [[32, 33, 37]]⟩,
  ⟨[(5, 8)], 2, [3, 8], [[3, 4, 7], [7, 8, 35]]⟩,
  ⟨[(4, 7), (5, 8)], 2, [26, 30], [[26, 29, 31], [30, 31, 33]]⟩,
  ⟨[(2, 7), (5, 8)], 2, [9, 40], [[8, 9, 45], [39, 40, 45]]⟩,
  ⟨[(1, 8)], 1, [19, 20], [[19, 20, 41]]⟩,
  ⟨[(8, 9)], 1, [15, 16], [[15, 16, 19]]⟩,
  ⟨[(1, 9)], 2, [17, 47], [[16, 17, 42], [40, 42, 47]]⟩,
  ⟨[(0, 9), (8, 10)], 2, [18, 21], [[21, 22, 25], [18, 20, 22]]⟩,
  ⟨[(7, 9), (8, 10)], 2, [6, 12], [[11, 12, 47], [6, 9, 11]]⟩,
  ⟨[(0, 9)], 2, [10, 13], [[13, 14, 17], [10, 12, 14]]⟩,
  ⟨[(0, 6), (1, 4), (2, 6), (3, 9), (4, 10), (5, 10), (6, 7), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 4, 74825, 19178569, 265, 521, 1090633, 547660873, 4169],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [18], [], [14], [], [], [], [3], [], [], [1], [], [], [0, 1], [], [8], [], [], [5], [], [], [4, 5], [], [24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 23, 24, 25, 26, 27], [], [], [12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [12, 13], [18, 19], [14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [4, 5, 8, 9, 25, 27], [0, 1, 2, 3, 6, 7, 10, 11], [0, 1, 2, 3, 6, 7], [8, 9], [0, 1, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 25, 26, 27], [4, 5, 25], [10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 22, 23, 24, 25, 26, 27], [2, 3]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0305


open D0305
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0305
namespace Bench.D0317
namespace D0317
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 16), (1, 17), (1, 19), (2, 3), (2, 13), (2, 17), (3, 4), (3, 13), (4, 5), (4, 13), (4, 14), (5, 6), (5, 14), (6, 7), (6, 12), (6, 14), (7, 8), (7, 12), (8, 9), (8, 12), (8, 18), (9, 10), (9, 15), (9, 18), (10, 11), (10, 15), (11, 15), (11, 19), (12, 14), (12, 18), (13, 14), (13, 17), (14, 17), (14, 18), (15, 16), (15, 18), (15, 19), (16, 17), (16, 18), (16, 19), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [4, 5, 41], [[4, 5, 41]]⟩,
  ⟨[], 1, [42, 44], [[41, 42, 44]]⟩,
  ⟨[(0, 3)], 1, [6, 43], [[4, 6, 43]]⟩,
  ⟨[(2, 3)], 2, [39, 40], [[38, 39, 42], [38, 40, 43]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 40]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(2, 4)], 2, [0], [[0, 2, 6]]⟩,
  ⟨[(0, 4)], 1, [36, 37], [[36, 37, 44]]⟩,
  ⟨[(4, 5)], 1, [34, 35], [[34, 35, 36]]⟩,
  ⟨[(1, 5)], 2, [3, 8], [[8, 9, 35], [3, 5, 9]]⟩,
  ⟨[(3, 6)], 1, [26, 27], [[26, 27, 39]]⟩,
  ⟨[(2, 7)], 2, [25, 28], [[25, 26, 29], [28, 29, 30]]⟩,
  ⟨[(4, 7)], 1, [32, 33], [[32, 33, 37]]⟩,
  ⟨[(2, 7)], 2, [22, 23], [[22, 24, 27], [23, 24, 33]]⟩,
  ⟨[(1, 8)], 1, [13, 14], [[13, 14, 34]]⟩,
  ⟨[(3, 9)], 2, [7, 10], [[10, 11, 13], [7, 8, 11]]⟩,
  ⟨[(2, 9)], 1, [18, 19], [[18, 19, 32]]⟩,
  ⟨[(1, 10)], 2, [17, 20], [[17, 18, 21], [20, 21, 23]]⟩,
  ⟨[(1, 9), (3, 10)], 2, [12, 15], [[15, 16, 19], [12, 14, 16]]⟩,
  ⟨[(1, 5), (2, 8), (3, 8), (4, 9), (5, 10), (6, 10), (7, 8), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[300169, 265, 17545, 72520841, 17, 33, 17994889, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [], [18], [], [], [15], [], [6], [], [5, 6], [], [], [1], [], [], [0, 1], [], [2], [], [2, 3], [], [], [], [8], [], [11], [11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25], [0, 1, 4], [2, 3, 9], [5, 6, 7], [14, 15], [5, 6, 7, 14, 15, 16], [0, 1, 2, 3, 4, 9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 21, 24, 25], [8, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25], [25], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 14, 15, 16, 17, 24, 25], [18, 23], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 14, 15, 16, 17]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0317


open D0317
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0317
noncomputable def D0028seed1_0 := weave 18 Bench.D0028.init Bench.D0132.init
noncomputable def D0028seed1_1 := weave 18 Bench.D0133.init Bench.D0134.init
noncomputable def D0028seed1_2 := weave 18 Bench.D0155.init Bench.D0159.init
noncomputable def D0028seed1_3 := weave 18 Bench.D0305.init Bench.D0317.init
noncomputable def D0028seed2_0 := weave 19 D0028seed1_0 D0028seed1_1
noncomputable def D0028seed2_1 := weave 19 D0028seed1_2 D0028seed1_3
noncomputable def D0028seed3_0 := weave 20 D0028seed2_0 D0028seed2_1
theorem D0028v0 : Verified Wide12x3.dims Wide12x3.wires D0028seed3_0 0 D0028seed3_0 := start _ _ _
theorem D0028ck11 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 11 D0028seed3_0 = true := by decide +kernel
theorem D0028v11 : Verified Wide12x3.dims Wide12x3.wires D0028seed3_0 11 (validMask Wide12x3.dims) := chunk_verified (n:=11) Wide12x3.good Wide12x3.perm D0028v0 D0028ck11
theorem D0028split3_0 : Full Wide12x2.dims Wide12x2.wires D0028seed2_0 11 ∧ Full Wide12x2.dims Wide12x2.wires D0028seed2_1 11 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D0028v11
theorem D0028split2_0 : Full Wide12x1.dims Wide12x1.wires D0028seed1_0 11 ∧ Full Wide12x1.dims Wide12x1.wires D0028seed1_1 11 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0028split3_0.1
theorem D0028split2_1 : Full Wide12x1.dims Wide12x1.wires D0028seed1_2 11 ∧ Full Wide12x1.dims Wide12x1.wires D0028seed1_3 11 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0028split3_0.2
theorem D0028split1_0 : Full gs net Bench.D0028.init 11 ∧ Full gs net Bench.D0132.init 11 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0028split2_0.1
theorem D0028split1_1 : Full gs net Bench.D0133.init 11 ∧ Full gs net Bench.D0134.init 11 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0028split2_0.2
theorem D0028split1_2 : Full gs net Bench.D0155.init 11 ∧ Full gs net Bench.D0159.init 11 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0028split2_1.1
theorem D0028split1_3 : Full gs net Bench.D0305.init 11 ∧ Full gs net Bench.D0317.init 11 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0028split2_1.2
theorem Bench.D0028.result : Certified Bench.D0028.D0028.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0028.program_ok routing D0028split1_0.1
#print axioms Bench.D0028.result
theorem Bench.D0132.result : Certified Bench.D0132.D0132.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0132.program_ok routing D0028split1_0.2
#print axioms Bench.D0132.result
theorem Bench.D0133.result : Certified Bench.D0133.D0133.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0133.program_ok routing D0028split1_1.1
#print axioms Bench.D0133.result
theorem Bench.D0134.result : Certified Bench.D0134.D0134.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0134.program_ok routing D0028split1_1.2
#print axioms Bench.D0134.result
theorem Bench.D0155.result : Certified Bench.D0155.D0155.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0155.program_ok routing D0028split1_2.1
#print axioms Bench.D0155.result
theorem Bench.D0159.result : Certified Bench.D0159.D0159.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0159.program_ok routing D0028split1_2.2
#print axioms Bench.D0159.result
theorem Bench.D0305.result : Certified Bench.D0305.D0305.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0305.program_ok routing D0028split1_3.1
#print axioms Bench.D0305.result
theorem Bench.D0317.result : Certified Bench.D0317.D0317.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0317.program_ok routing D0028split1_3.2
#print axioms Bench.D0317.result
