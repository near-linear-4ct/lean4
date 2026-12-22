import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D2843
namespace D2843
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 13), (0, 15), (1, 2), (1, 15), (2, 3), (2, 12), (2, 15), (2, 17), (3, 4), (3, 17), (3, 18), (4, 5), (4, 18), (5, 6), (5, 16), (5, 18), (6, 7), (6, 16), (7, 8), (7, 12), (7, 14), (7, 16), (8, 9), (8, 14), (9, 10), (9, 14), (9, 19), (10, 11), (10, 19), (11, 13), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 15), (13, 19), (14, 19), (16, 17), (16, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 3, 39], [[2, 3, 39]]⟩,
  ⟨[(1, 2)], 1, [0, 5], [[0, 3, 5]]⟩,
  ⟨[], 1, [4, 8], [[4, 5, 8]]⟩,
  ⟨[(1, 3)], 2, [7, 33], [[7, 8, 35], [33, 35, 39]]⟩,
  ⟨[(0, 4)], 1, [31], [[1, 2, 31]]⟩,
  ⟨[], 1, [32, 40], [[31, 32, 40]]⟩,
  ⟨[(0, 4)], 2, [34, 41], [[38, 40, 41], [33, 34, 38]]⟩,
  ⟨[(4, 5)], 1, [21, 22], [[21, 22, 34]]⟩,
  ⟨[(3, 6)], 1, [9, 37], [[7, 9, 37]]⟩,
  ⟨[(5, 6)], 2, [23, 42], [[21, 23, 36], [36, 37, 42]]⟩,
  ⟨[(0, 7)], 1, [29, 30], [[29, 30, 32]]⟩,
  ⟨[(4, 7)], 2, [26, 27], [[26, 28, 30], [27, 28, 41]]⟩,
  ⟨[(0, 8)], 1, [43, 44], [[42, 43, 44]]⟩,
  ⟨[(5, 8)], 2, [6, 12], [[11, 12, 44], [6, 9, 11]]⟩,
  ⟨[(0, 8), (3, 9)], 2, [20, 24], [[24, 25, 27], [20, 22, 25]]⟩,
  ⟨[(5, 9)], 1, [16, 17], [[16, 17, 43]]⟩,
  ⟨[(3, 9)], 2, [10, 13], [[13, 14, 17], [10, 12, 14]]⟩,
  ⟨[(3, 9), (6, 10)], 2, [15, 18], [[18, 19, 23], [15, 16, 19]]⟩,
  ⟨[(0, 2), (4, 6), (5, 9), (6, 10), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[145, 4, 4498513, 8, 74833, 529, 4177, 286565457],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [24], [], [], [23, 24], [], [], [8], [], [], [3], [], [], [2, 3], [], [1], [], [0, 1, 2, 3, 4, 7, 8, 9, 13, 14, 15], [], [0, 1], [], [6], [], [5, 6], [], [], [10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25], [10, 12], [21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 7, 8, 9, 13, 14, 15, 16], [21, 23, 24], [2, 3, 4, 7, 8, 9, 14, 15], [15], [0, 1, 2, 3, 4, 7, 8, 9, 13, 14, 15, 16, 18, 21, 22, 23, 24, 25], [25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25], [5, 6, 11], [2, 3, 4, 7, 8, 9], [2, 3, 4], [7, 8]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2843


open D2843
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2843
namespace Bench.D2844
namespace D2844
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 13), (0, 17), (1, 2), (1, 13), (2, 3), (2, 12), (2, 13), (2, 15), (3, 4), (3, 15), (4, 5), (4, 15), (4, 16), (5, 6), (5, 16), (6, 7), (6, 14), (6, 16), (7, 8), (7, 12), (7, 14), (7, 18), (8, 9), (8, 18), (9, 10), (9, 18), (9, 19), (10, 11), (10, 19), (11, 17), (11, 19), (12, 13), (12, 14), (12, 15), (12, 17), (12, 18), (13, 17), (14, 15), (14, 16), (15, 16), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [31, 32, 43], [[31, 32, 43]]⟩,
  ⟨[(1, 2)], 1, [29, 30], [[29, 30, 32]]⟩,
  ⟨[(1, 3)], 1, [42, 44], [[42, 43, 44]]⟩,
  ⟨[(1, 3)], 2, [26, 27], [[26, 28, 30], [27, 28, 44]]⟩,
  ⟨[(0, 4)], 1, [3], [[1, 3, 31]]⟩,
  ⟨[(1, 4)], 1, [36, 37], [[36, 37, 42]]⟩,
  ⟨[(1, 5)], 2, [2, 33], [[2, 3, 38], [33, 36, 38]]⟩,
  ⟨[], 1, [7, 8], [[7, 8, 33]]⟩,
  ⟨[(4, 5)], 2, [0, 4], [[4, 5, 8], [0, 2, 5]]⟩,
  ⟨[(4, 6)], 1, [9, 35], [[7, 9, 35]]⟩,
  ⟨[], 1, [34, 39], [[34, 35, 39]]⟩,
  ⟨[(1, 8)], 2, [22, 23], [[21, 22, 34], [21, 23, 37]]⟩,
  ⟨[(0, 7)], 2, [20, 24], [[20, 23, 25], [24, 25, 27]]⟩,
  ⟨[(0, 8)], 1, [17, 18], [[17, 18, 22]]⟩,
  ⟨[(1, 8)], 2, [19, 41], [[18, 19, 40], [39, 40, 41]]⟩,
  ⟨[(8, 9)], 1, [15, 16], [[15, 16, 19]]⟩,
  ⟨[(8, 9)], 2, [12, 13], [[12, 14, 16], [13, 14, 41]]⟩,
  ⟨[(6, 9)], 2, [6, 10], [[10, 11, 13], [6, 9, 11]]⟩,
  ⟨[(0, 5), (1, 4), (2, 9), (3, 10), (4, 6), (5, 8), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[145, 4, 300113, 529, 17489, 8, 8557649, 286430289],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [15], [], [], [14, 15], [], [], [1], [], [0, 1], [], [], [2], [], [], [2, 4], [], [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 13], [7], [], [], [8], [], [8, 9], [], [], [21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25], [21, 24], [14, 15, 16], [0, 1, 2, 3, 4, 5, 6, 12, 13], [13], [14, 15, 16, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13], [17], [0, 1, 2, 3, 4, 5, 6], [2, 4, 5], [0, 1, 3], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23], [8, 9, 22]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2844


open D2844
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2844
namespace Bench.D3099
namespace D3099
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 12), (0, 13), (0, 17), (1, 2), (1, 13), (1, 20), (2, 3), (2, 20), (3, 4), (3, 14), (3, 20), (4, 5), (4, 12), (4, 14), (4, 16), (5, 6), (5, 16), (6, 7), (6, 15), (6, 16), (7, 8), (7, 15), (7, 19), (8, 9), (8, 19), (9, 10), (9, 18), (9, 19), (10, 11), (10, 17), (10, 18), (11, 17), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 20), (14, 20), (15, 16), (15, 17), (15, 18), (15, 19), (17, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [4, 33], [[1, 4, 33]]⟩,
  ⟨[(0, 1)], 1, [2, 38], [[2, 4, 38]]⟩,
  ⟨[(0, 2)], 1, [30, 31], [[30, 31, 33]]⟩,
  ⟨[(0, 3)], 1, [36, 43], [[36, 38, 43]]⟩,
  ⟨[(0, 3)], 2, [32, 44], [[43, 44, 46], [31, 32, 46]]⟩,
  ⟨[], 0, [8, 9, 12], [[8, 9, 12]]⟩,
  ⟨[(6, 7)], 1, [5, 7], [[5, 7, 9]]⟩,
  ⟨[], 1, [6, 40], [[6, 7, 40]]⟩,
  ⟨[(6, 8)], 2, [11, 39], [[39, 40, 41], [11, 12, 41]]⟩,
  ⟨[(1, 8)], 2, [3, 35], [[2, 3, 34], [34, 35, 39]]⟩,
  ⟨[(6, 9)], 2, [0], [[0, 3, 6]]⟩,
  ⟨[(0, 8)], 1, [37, 42], [[36, 37, 42]]⟩,
  ⟨[(6, 9)], 2, [15, 16], [[14, 15, 35], [14, 16, 37]]⟩,
  ⟨[(1, 9)], 2, [10], [[10, 11, 15]]⟩,
  ⟨[(4, 8)], 1, [45, 47], [[44, 45, 47]]⟩,
  ⟨[(3, 8)], 2, [27, 29], [[28, 29, 47], [27, 28, 32]]⟩,
  ⟨[], 1, [25, 26], [[25, 26, 29]]⟩,
  ⟨[(3, 9)], 2, [22, 23], [[22, 24, 26], [23, 24, 45]]⟩,
  ⟨[(6, 9)], 2, [19, 21], [[20, 21, 42], [19, 20, 23]]⟩,
  ⟨[(1, 9)], 2, [13, 17], [[17, 18, 21], [13, 16, 18]]⟩,
  ⟨[(1, 7), (2, 5), (3, 4), (4, 9), (5, 10), (6, 7), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 8, 2337, 1189153, 66849, 16, 306849057, 17442081, 129],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [14], [], [], [20], [], [], [20, 21], [], [10, 11, 14, 15, 16, 17, 18, 19, 20, 21], [10], [], [], [1], [], [], [0, 1], [], [3], [], [], [4], [], [], [4, 6], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26], [8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [15], [14, 15, 16, 17, 18, 19, 20, 21], [0, 1, 2, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21], [26], [14, 17, 18, 19, 20, 21], [14, 19], [18, 20, 21], [0, 1, 2], [0, 1, 2, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 26], [3, 4, 5, 6, 7, 9], [3, 5], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26], [4, 6, 7]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3099


open D3099
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3099
namespace Bench.D3112
namespace D3112
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 12), (1, 2), (1, 12), (1, 14), (2, 3), (2, 14), (3, 4), (3, 13), (3, 14), (4, 5), (4, 13), (4, 16), (5, 6), (5, 16), (6, 7), (6, 16), (6, 17), (7, 8), (7, 17), (7, 19), (8, 9), (8, 19), (9, 10), (9, 18), (9, 19), (10, 11), (10, 15), (10, 18), (11, 12), (11, 15), (12, 13), (12, 14), (12, 15), (12, 16), (13, 14), (13, 16), (15, 16), (15, 17), (15, 18), (16, 17), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [24, 25, 29], [[24, 25, 29]]⟩,
  ⟨[(1, 2)], 1, [26, 44], [[25, 26, 44]]⟩,
  ⟨[(1, 3)], 1, [28, 40], [[28, 29, 40]]⟩,
  ⟨[(1, 3)], 2, [39, 43], [[42, 43, 44], [39, 40, 42]]⟩,
  ⟨[(3, 4)], 1, [38, 41], [[38, 39, 41]]⟩,
  ⟨[], 1, [17, 18], [[17, 18, 41]]⟩,
  ⟨[(3, 5)], 2, [16, 21], [[16, 18, 20], [20, 21, 43]]⟩,
  ⟨[(1, 6)], 1, [27, 31], [[27, 28, 31]]⟩,
  ⟨[(4, 6)], 2, [30, 35], [[30, 31, 34], [34, 35, 38]]⟩,
  ⟨[(1, 6), (2, 7)], 2, [19, 22], [[22, 23, 26], [19, 21, 23]]⟩,
  ⟨[(3, 7)], 1, [14, 15], [[14, 15, 17]]⟩,
  ⟨[(2, 8)], 1, [32, 37], [[32, 35, 37]]⟩,
  ⟨[(2, 8)], 2, [11, 12], [[11, 13, 15], [12, 13, 37]]⟩,
  ⟨[], 1, [8, 9], [[8, 9, 12]]⟩,
  ⟨[(2, 9)], 2, [10, 33], [[9, 10, 36], [32, 33, 36]]⟩,
  ⟨[(1, 10)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(1, 9)], 2, [0, 5], [[4, 5, 33], [0, 2, 4]]⟩,
  ⟨[(1, 9)], 2, [3, 6], [[3, 5, 7], [6, 7, 10]]⟩,
  ⟨[(0, 1), (1, 9), (2, 10), (3, 10), (4, 8), (5, 7), (6, 7), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 585, 33, 290015561, 8521, 280905, 38357321, 2181449],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [3], [], [], [0], [], [], [0, 1], [], [7], [], [], [8], [], [8, 11], [], [], [17], [], [], [13], [], [], [12, 13], [], [], [25], [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [16], [0, 1, 2, 3, 5, 6], [2, 3], [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 5, 6, 7, 9, 10], [0, 1, 5], [7, 9], [8, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25], [12, 13, 17, 18, 21, 22, 23, 24, 25], [23, 25], [8, 11, 19], [12, 13, 17, 18, 21, 24], [17, 18], [12, 13, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3112


open D3112
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3112
namespace Bench.D5469
namespace D5469
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 20), (0, 21), (1, 2), (1, 21), (2, 3), (2, 19), (2, 21), (3, 4), (3, 13), (3, 14), (3, 19), (4, 5), (4, 14), (4, 15), (5, 6), (5, 15), (6, 7), (6, 12), (6, 15), (7, 8), (7, 12), (8, 9), (8, 12), (8, 17), (9, 10), (9, 17), (9, 18), (10, 11), (10, 18), (11, 13), (11, 16), (11, 18), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 16), (13, 19), (13, 20), (14, 15), (16, 17), (16, 18), (17, 18), (19, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 34], [[1, 2, 34]]⟩,
  ⟨[(0, 1)], 1, [3, 50], [[2, 3, 50]]⟩,
  ⟨[], 1, [48, 49], [[48, 49, 50]]⟩,
  ⟨[(0, 3)], 2, [31, 42], [[31, 34, 43], [42, 43, 48]]⟩,
  ⟨[(2, 3)], 1, [32, 41], [[31, 32, 41]]⟩,
  ⟨[(3, 4)], 1, [33, 46], [[32, 33, 46]]⟩,
  ⟨[], 1, [45, 47], [[45, 46, 47]]⟩,
  ⟨[(3, 6)], 2, [35, 39], [[35, 38, 41], [38, 39, 45]]⟩,
  ⟨[(2, 6)], 1, [10, 12], [[10, 12, 42]]⟩,
  ⟨[(0, 6)], 2, [6, 8], [[6, 7, 12], [7, 8, 49]]⟩,
  ⟨[(1, 6)], 2, [0, 4], [[0, 3, 5], [4, 5, 8]]⟩,
  ⟨[(0, 6), (5, 7)], 2, [11, 36], [[10, 11, 40], [35, 36, 40]]⟩,
  ⟨[(3, 7)], 1, [27, 28], [[27, 28, 47]]⟩,
  ⟨[(2, 8)], 2, [23, 24], [[24, 25, 39], [23, 25, 27]]⟩,
  ⟨[(6, 8)], 1, [9, 14], [[9, 11, 14]]⟩,
  ⟨[(3, 8)], 2, [15, 37], [[14, 15, 44], [36, 37, 44]]⟩,
  ⟨[(2, 8), (4, 9)], 2, [26, 29], [[26, 28, 30], [29, 30, 33]]⟩,
  ⟨[(2, 9)], 1, [13, 17], [[13, 15, 17]]⟩,
  ⟨[(4, 9)], 2, [16, 19], [[16, 17, 20], [19, 20, 37]]⟩,
  ⟨[(6, 9)], 2, [18, 21], [[21, 22, 24], [18, 19, 22]]⟩,
  ⟨[(1, 5), (2, 5), (5, 6), (6, 9), (7, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[598609, 1105, 2129, 33361, 4909769297, 35988049, 279257681, 145, 4, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [15], [], [], [15, 16], [], [], [], [17], [], [9], [], [], [4], [], [], [2, 4], [], [1], [], [0, 1], [], [], [11], [], [], [5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 20, 21, 22, 23, 24], [], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [2, 3, 4, 7, 8, 9, 13, 14], [2, 3, 4, 7, 8, 9], [2, 3, 4], [0, 1, 5, 6, 10, 11, 12, 21, 22, 23], [0, 1, 10], [13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 20, 21, 22, 23], [17, 19], [15, 16, 17, 18, 19, 26, 27, 28], [7, 9], [5, 6, 11, 12, 22, 23], [5, 6, 23], [11, 12], [15, 16, 18, 27, 28], [15, 16, 18], [28]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5469


open D5469
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5469
namespace Bench.D5470
namespace D5470
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 12), (0, 17), (1, 2), (1, 12), (2, 3), (2, 12), (2, 13), (3, 4), (3, 13), (4, 5), (4, 13), (4, 14), (5, 6), (5, 14), (5, 15), (6, 7), (6, 15), (6, 18), (7, 8), (7, 18), (8, 9), (8, 16), (8, 18), (9, 10), (9, 16), (9, 19), (10, 11), (10, 19), (11, 17), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (14, 15), (15, 16), (15, 18), (16, 17), (16, 18), (16, 19), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [35, 36, 41], [[35, 36, 41]]⟩,
  ⟨[], 1, [43, 44], [[41, 43, 44]]⟩,
  ⟨[(2, 3)], 1, [26, 27], [[26, 27, 43]]⟩,
  ⟨[(3, 4)], 1, [22, 23], [[22, 23, 26]]⟩,
  ⟨[], 1, [24, 42], [[23, 24, 42]]⟩,
  ⟨[(0, 5)], 2, [34, 40], [[39, 40, 42], [34, 35, 39]]⟩,
  ⟨[(1, 6)], 1, [2, 3], [[2, 3, 36]]⟩,
  ⟨[], 1, [30], [[1, 3, 30]]⟩,
  ⟨[(2, 6)], 2, [31], [[30, 31, 44]]⟩,
  ⟨[(1, 6)], 1, [18, 19], [[18, 19, 40]]⟩,
  ⟨[(6, 7)], 1, [14, 16], [[14, 16, 18]]⟩,
  ⟨[(5, 7)], 2, [15, 33], [[15, 16, 38], [33, 34, 38]]⟩,
  ⟨[(7, 8)], 1, [11, 13], [[11, 13, 15]]⟩,
  ⟨[(7, 8)], 2, [12, 32], [[12, 13, 37], [32, 33, 37]]⟩,
  ⟨[(0, 8), (6, 9)], 2, [17, 20], [[20, 21, 24], [17, 19, 21]]⟩,
  ⟨[(1, 8), (3, 9)], 2, [25, 28], [[25, 27, 29], [28, 29, 31]]⟩,
  ⟨[(6, 9)], 1, [7, 8], [[7, 8, 32]]⟩,
  ⟨[(2, 10)], 2, [0, 4], [[4, 5, 7], [0, 2, 5]]⟩,
  ⟨[(0, 9), (2, 10)], 2, [6, 9], [[6, 8, 10], [9, 10, 12]]⟩,
  ⟨[(1, 2), (2, 9), (3, 10), (4, 7), (6, 9), (7, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 273, 8785, 68177, 9587281, 8, 543313, 139610705],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [3], [], [2, 3], [], [], [0], [], [0, 1], [], [], [11], [], [], [14], [], [], [8], [], [], [7, 8], [], [22], [], [], [5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25], [5, 6], [2, 3, 4], [0, 1, 2, 3, 4, 9, 10], [0, 1, 2, 3, 4, 9, 10, 11, 12, 13], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21], [18], [0, 1, 9], [11, 12], [7, 8, 14, 15, 19, 21], [14, 15], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 25], [7, 8, 21], [22, 23], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5470


open D5470
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5470
namespace Bench.D7245
namespace D7245
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 12), (0, 13), (0, 19), (1, 2), (1, 13), (2, 3), (2, 13), (2, 14), (3, 4), (3, 14), (3, 15), (4, 5), (4, 15), (5, 6), (5, 15), (5, 16), (5, 20), (6, 7), (6, 20), (7, 8), (7, 17), (7, 20), (8, 9), (8, 12), (8, 17), (8, 18), (9, 10), (9, 18), (9, 21), (10, 11), (10, 21), (11, 19), (11, 21), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (13, 14), (14, 15), (15, 16), (16, 17), (16, 20), (17, 20), (18, 19), (18, 21), (19, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [38, 39, 45], [[38, 39, 45]]⟩,
  ⟨[(0, 2)], 1, [37, 44], [[37, 38, 44]]⟩,
  ⟨[(0, 3)], 1, [46, 47], [[45, 46, 47]]⟩,
  ⟨[(0, 4)], 2, [16, 18], [[17, 18, 46], [16, 17, 44]]⟩,
  ⟨[(0, 4)], 1, [22, 23], [[22, 23, 47]]⟩,
  ⟨[(1, 5)], 2, [21, 25], [[21, 22, 26], [25, 26, 39]]⟩,
  ⟨[(0, 4), (1, 5)], 2, [15, 19], [[19, 20, 23], [15, 18, 20]]⟩,
  ⟨[(1, 5)], 1, [27, 40], [[25, 27, 40]]⟩,
  ⟨[], 1, [41, 48], [[40, 41, 48]]⟩,
  ⟨[], 1, [49, 50], [[48, 49, 50]]⟩,
  ⟨[(5, 8)], 2, [24, 30], [[29, 30, 49], [24, 27, 29]]⟩,
  ⟨[(5, 8)], 1, [33, 34], [[33, 34, 50]]⟩,
  ⟨[(8, 9)], 1, [4], [[1, 4, 33]]⟩,
  ⟨[(6, 8)], 2, [2], [[2, 4, 41]]⟩,
  ⟨[], 1, [3, 35], [[2, 3, 35]]⟩,
  ⟨[(2, 8)], 2, [42, 43], [[35, 36, 42], [36, 37, 43]]⟩,
  ⟨[], 1, [11, 12], [[11, 12, 43]]⟩,
  ⟨[(8, 10)], 2, [7, 8], [[8, 9, 42], [7, 9, 11]]⟩,
  ⟨[(2, 9)], 2, [0, 5], [[0, 3, 6], [5, 6, 8]]⟩,
  ⟨[(3, 9), (8, 10)], 2, [10, 13], [[10, 12, 14], [13, 14, 16]]⟩,
  ⟨[(5, 9), (6, 10)], 2, [28, 31], [[28, 30, 32], [31, 32, 34]]⟩,
  ⟨[(0, 3), (1, 8), (3, 5), (4, 6), (5, 6), (6, 8), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 8, 545, 4257, 140449, 4760737, 136881313, 16, 271521, 1093182625],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [4], [], [4, 5], [], [], [7], [], [], [2], [], [2, 3], [], [], [], [21], [], [], [20, 21], [], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [22], [], [], [16], [], [], [0], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1], [11], [4, 5, 6, 9, 11], [4, 5, 6, 7, 8, 9, 10, 11], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 26, 28], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 20, 21, 24, 25, 26, 27, 28, 29], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [12], [4, 5, 6], [7, 8], [2, 3, 26], [20, 21, 24, 25, 27], [25], [20, 21, 24], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [15, 16], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7245


open D7245
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7245
namespace Bench.D7249
namespace D7249
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 12), (0, 19), (1, 2), (1, 12), (1, 13), (2, 3), (2, 13), (3, 4), (3, 13), (3, 14), (4, 5), (4, 14), (4, 15), (5, 6), (5, 15), (6, 7), (6, 15), (6, 16), (7, 8), (7, 16), (7, 17), (8, 9), (8, 17), (9, 10), (9, 17), (9, 18), (10, 11), (10, 18), (10, 19), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (13, 14), (14, 15), (15, 16), (16, 17), (17, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 31], [[1, 3, 31]]⟩,
  ⟨[], 1, [28, 30], [[28, 30, 31]]⟩,
  ⟨[], 1, [29, 44], [[29, 30, 44]]⟩,
  ⟨[(0, 2)], 2, [2, 37], [[37, 38, 44], [2, 3, 38]]⟩,
  ⟨[], 1, [36, 43], [[36, 37, 43]]⟩,
  ⟨[(0, 3)], 2, [25, 26], [[26, 27, 43], [25, 27, 29]]⟩,
  ⟨[(0, 4)], 1, [35, 42], [[35, 36, 42]]⟩,
  ⟨[], 1, [21, 22], [[21, 22, 42]]⟩,
  ⟨[(5, 6)], 1, [17, 19], [[17, 19, 21]]⟩,
  ⟨[(4, 6)], 2, [18, 34], [[34, 35, 41], [18, 19, 41]]⟩,
  ⟨[(2, 7)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(2, 8)], 1, [33, 40], [[33, 34, 40]]⟩,
  ⟨[(2, 9)], 2, [6, 39], [[32, 33, 39], [5, 6, 32]]⟩,
  ⟨[(0, 8), (5, 9)], 2, [20, 23], [[23, 24, 26], [20, 22, 24]]⟩,
  ⟨[(6, 9)], 1, [15, 16], [[15, 16, 18]]⟩,
  ⟨[(2, 9)], 2, [12, 13], [[13, 14, 40], [12, 14, 16]]⟩,
  ⟨[(5, 9)], 2, [9, 10], [[10, 11, 39], [9, 11, 13]]⟩,
  ⟨[(0, 9)], 2, [4, 7], [[7, 8, 10], [4, 6, 8]]⟩,
  ⟨[(0, 7), (1, 9), (2, 10), (3, 7), (4, 5), (5, 10), (6, 10), (7, 8), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 65, 2193, 17041, 561809, 4362897, 143823505, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [12], [], [], [1], [], [0, 1], [], [], [3], [], [], [5], [], [5, 6], [], [], [15], [], [], [8], [], [7, 8], [], [], [19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [10, 12], [0, 1, 2, 9, 10, 12], [0, 1, 2, 3, 4, 9, 10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20], [22], [0, 1, 2], [3, 4], [5, 6, 14], [15, 16], [7, 8, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7249


open D7249
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7249
noncomputable def D2843seed1_0 := weave 18 Bench.D2843.init Bench.D2844.init
noncomputable def D2843seed1_1 := weave 18 Bench.D3099.init Bench.D3112.init
noncomputable def D2843seed1_2 := weave 18 Bench.D5469.init Bench.D5470.init
noncomputable def D2843seed1_3 := weave 18 Bench.D7245.init Bench.D7249.init
noncomputable def D2843seed2_0 := weave 19 D2843seed1_0 D2843seed1_1
noncomputable def D2843seed2_1 := weave 19 D2843seed1_2 D2843seed1_3
noncomputable def D2843seed3_0 := weave 20 D2843seed2_0 D2843seed2_1
theorem D2843v0 : Verified Wide12x3.dims Wide12x3.wires D2843seed3_0 0 D2843seed3_0 := start _ _ _
theorem D2843ck12 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 12 D2843seed3_0 = true := by decide +kernel
theorem D2843v12 : Verified Wide12x3.dims Wide12x3.wires D2843seed3_0 12 (validMask Wide12x3.dims) := chunk_verified (n:=12) Wide12x3.good Wide12x3.perm D2843v0 D2843ck12
theorem D2843split3_0 : Full Wide12x2.dims Wide12x2.wires D2843seed2_0 12 ∧ Full Wide12x2.dims Wide12x2.wires D2843seed2_1 12 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D2843v12
theorem D2843split2_0 : Full Wide12x1.dims Wide12x1.wires D2843seed1_0 12 ∧ Full Wide12x1.dims Wide12x1.wires D2843seed1_1 12 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D2843split3_0.1
theorem D2843split2_1 : Full Wide12x1.dims Wide12x1.wires D2843seed1_2 12 ∧ Full Wide12x1.dims Wide12x1.wires D2843seed1_3 12 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D2843split3_0.2
theorem D2843split1_0 : Full gs net Bench.D2843.init 12 ∧ Full gs net Bench.D2844.init 12 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2843split2_0.1
theorem D2843split1_1 : Full gs net Bench.D3099.init 12 ∧ Full gs net Bench.D3112.init 12 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2843split2_0.2
theorem D2843split1_2 : Full gs net Bench.D5469.init 12 ∧ Full gs net Bench.D5470.init 12 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2843split2_1.1
theorem D2843split1_3 : Full gs net Bench.D7245.init 12 ∧ Full gs net Bench.D7249.init 12 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2843split2_1.2
theorem Bench.D2843.result : Certified Bench.D2843.D2843.patch 12 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2843.program_ok routing D2843split1_0.1
#print axioms Bench.D2843.result
theorem Bench.D2844.result : Certified Bench.D2844.D2844.patch 12 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2844.program_ok routing D2843split1_0.2
#print axioms Bench.D2844.result
theorem Bench.D3099.result : Certified Bench.D3099.D3099.patch 12 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3099.program_ok routing D2843split1_1.1
#print axioms Bench.D3099.result
theorem Bench.D3112.result : Certified Bench.D3112.D3112.patch 12 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3112.program_ok routing D2843split1_1.2
#print axioms Bench.D3112.result
theorem Bench.D5469.result : Certified Bench.D5469.D5469.patch 12 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5469.program_ok routing D2843split1_2.1
#print axioms Bench.D5469.result
theorem Bench.D5470.result : Certified Bench.D5470.D5470.patch 12 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5470.program_ok routing D2843split1_2.2
#print axioms Bench.D5470.result
theorem Bench.D7245.result : Certified Bench.D7245.D7245.patch 12 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7245.program_ok routing D2843split1_3.1
#print axioms Bench.D7245.result
theorem Bench.D7249.result : Certified Bench.D7249.D7249.patch 12 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7249.program_ok routing D2843split1_3.2
#print axioms Bench.D7249.result
