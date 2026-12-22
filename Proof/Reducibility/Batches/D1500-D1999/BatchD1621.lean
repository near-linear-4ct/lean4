import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D1621
namespace D1621
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 17), (1, 18), (1, 20), (2, 3), (2, 17), (3, 4), (3, 12), (3, 17), (4, 5), (4, 12), (5, 6), (5, 12), (5, 16), (6, 7), (6, 14), (6, 16), (6, 18), (7, 8), (7, 13), (7, 14), (8, 9), (8, 13), (9, 10), (9, 13), (9, 15), (10, 11), (10, 15), (10, 19), (11, 19), (11, 20), (12, 16), (12, 17), (13, 14), (13, 15), (14, 15), (14, 18), (15, 18), (15, 19), (16, 17), (16, 18), (17, 18), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [32, 33, 47], [[32, 33, 47]]⟩,
  ⟨[(0, 2)], 1, [29, 31], [[29, 31, 32]]⟩,
  ⟨[], 1, [30, 41], [[30, 31, 41]]⟩,
  ⟨[(0, 3)], 2, [40, 46], [[45, 46, 47], [40, 41, 45]]⟩,
  ⟨[(0, 4)], 1, [26, 28], [[26, 28, 30]]⟩,
  ⟨[], 1, [27, 37], [[27, 28, 37]]⟩,
  ⟨[(3, 5)], 2, [36, 39], [[36, 37, 38], [38, 39, 40]]⟩,
  ⟨[], 1, [18, 20], [[18, 20, 39]]⟩,
  ⟨[], 1, [19, 43], [[19, 20, 43]]⟩,
  ⟨[], 1, [42, 44], [[42, 43, 44]]⟩,
  ⟨[(0, 8)], 2, [4, 6], [[4, 5, 44], [5, 6, 46]]⟩,
  ⟨[(5, 8), (6, 9)], 2, [17, 22], [[22, 23, 36], [17, 18, 23]]⟩,
  ⟨[(3, 8)], 2, [21, 24], [[24, 25, 27], [21, 22, 25]]⟩,
  ⟨[(1, 9)], 1, [2], [[1, 2, 33]]⟩,
  ⟨[(6, 8)], 2, [0], [[0, 2, 6]]⟩,
  ⟨[(7, 8)], 1, [14, 16], [[14, 16, 19]]⟩,
  ⟨[(0, 8)], 2, [15, 35], [[15, 16, 34], [34, 35, 42]]⟩,
  ⟨[(8, 9)], 1, [12, 13], [[12, 13, 15]]⟩,
  ⟨[(8, 9)], 2, [9, 11], [[10, 11, 35], [9, 10, 13]]⟩,
  ⟨[(5, 9)], 2, [3, 7], [[3, 4, 8], [7, 8, 11]]⟩,
  ⟨[(0, 7), (1, 9), (2, 10), (3, 5), (4, 8), (5, 7), (6, 7), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1161, 4346505, 283273, 287462025, 70281, 17, 33, 2233619081, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [8], [], [0], [], [], [0, 1], [], [3], [], [3, 4], [], [], [], [7], [0, 1, 2, 3, 4, 5, 6, 7, 14, 16, 17], [], [], [13], [], [11], [], [10, 11], [], [], [22], [], [26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [3, 4, 5], [0, 1, 2], [12, 13], [10, 11, 21], [10, 11, 12, 13, 19, 21], [0, 1, 2, 3, 4, 5, 6, 7, 14, 16, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21], [22, 25], [0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 5, 6, 14, 16], [14], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 25], [8, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1621


open D1621
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1621
namespace Bench.D1630
namespace D1630
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 17), (1, 19), (2, 3), (2, 17), (3, 4), (3, 16), (3, 17), (4, 5), (4, 16), (5, 6), (5, 13), (5, 16), (6, 7), (6, 13), (7, 8), (7, 13), (7, 14), (8, 9), (8, 14), (9, 10), (9, 12), (9, 14), (9, 15), (10, 11), (10, 15), (10, 18), (11, 18), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (13, 14), (13, 16), (15, 16), (15, 18), (16, 17), (16, 18), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 43], [[4, 5, 43]]⟩,
  ⟨[(0, 2)], 2, [30, 42], [[30, 31, 44], [42, 43, 44]]⟩,
  ⟨[], 1, [40, 41], [[40, 41, 42]]⟩,
  ⟨[], 1, [38, 39], [[38, 39, 41]]⟩,
  ⟨[(2, 4)], 2, [27, 28], [[27, 29, 30], [28, 29, 39]]⟩,
  ⟨[(2, 5)], 1, [34, 35], [[34, 35, 38]]⟩,
  ⟨[(5, 6)], 1, [24, 26], [[24, 26, 34]]⟩,
  ⟨[(6, 7)], 1, [25, 33], [[24, 25, 33]]⟩,
  ⟨[(5, 7)], 2, [36, 37], [[32, 35, 37], [32, 33, 36]]⟩,
  ⟨[(2, 7), (6, 8)], 2, [23], [[23, 26, 28]]⟩,
  ⟨[(6, 7)], 1, [14, 15], [[14, 15, 37]]⟩,
  ⟨[(7, 8)], 1, [13, 17], [[13, 14, 17]]⟩,
  ⟨[(2, 8)], 2, [16, 20], [[16, 17, 19], [19, 20, 36]]⟩,
  ⟨[(5, 8)], 2, [18, 21], [[21, 22, 25], [18, 20, 22]]⟩,
  ⟨[(3, 9)], 1, [9, 10], [[9, 10, 40]]⟩,
  ⟨[(7, 10)], 2, [8, 11], [[8, 9, 12], [11, 12, 15]]⟩,
  ⟨[(0, 9), (7, 10)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(0, 1), (1, 9), (2, 10), (3, 9), (4, 7), (5, 10), (6, 10), (7, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[19212617, 18761, 1124681, 69544265, 585, 17, 547694921, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [24], [], [0], [], [], [0, 1], [], [2], [], [], [2, 3], [], [9], [], [7, 9], [], [], [6], [], [], [5, 6], [], [], [11], [], [17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [5, 6, 7, 8, 9, 13, 14], [5, 6, 14], [15], [2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14], [7, 8, 9], [2, 3, 10], [2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16], [11, 18], [0, 1, 4], [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20], [23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1630


open D1630
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1630
namespace Bench.D1631
namespace D1631
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 17), (1, 18), (2, 3), (2, 18), (3, 4), (3, 16), (3, 18), (4, 5), (4, 12), (4, 16), (5, 6), (5, 12), (6, 7), (6, 12), (6, 19), (7, 8), (7, 19), (8, 9), (8, 13), (8, 14), (8, 19), (9, 10), (9, 14), (9, 15), (10, 11), (10, 15), (11, 15), (11, 17), (12, 13), (12, 16), (12, 19), (13, 14), (13, 16), (13, 19), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (16, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 5, 7], [[3, 5, 7]]⟩,
  ⟨[], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[], 1, [9, 43], [[9, 10, 43]]⟩,
  ⟨[(1, 3)], 2, [4, 42], [[42, 43, 44], [4, 5, 44]]⟩,
  ⟨[], 1, [40, 41], [[40, 41, 42]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 41]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(3, 5)], 2, [0], [[0, 2, 4]]⟩,
  ⟨[(1, 5)], 1, [8, 13], [[8, 9, 13]]⟩,
  ⟨[], 1, [12, 33], [[12, 13, 33]]⟩,
  ⟨[], 1, [32, 36], [[32, 33, 36]]⟩,
  ⟨[(4, 7)], 2, [35, 38], [[35, 36, 39], [38, 39, 40]]⟩,
  ⟨[(7, 8)], 1, [22, 23], [[22, 23, 35]]⟩,
  ⟨[(7, 8)], 2, [21, 27], [[21, 23, 26], [26, 27, 38]]⟩,
  ⟨[(4, 8), (7, 9)], 2, [24, 34], [[22, 24, 37], [32, 34, 37]]⟩,
  ⟨[(3, 8), (7, 9)], 2, [25, 28], [[28, 29, 30], [25, 27, 29]]⟩,
  ⟨[(3, 9)], 1, [19, 20], [[19, 20, 24]]⟩,
  ⟨[(7, 9)], 2, [16, 17], [[17, 18, 34], [16, 18, 20]]⟩,
  ⟨[(6, 9)], 2, [11, 14], [[14, 15, 17], [11, 12, 15]]⟩,
  ⟨[(0, 1), (3, 5), (4, 9), (5, 10), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4425, 4802889, 8997193, 136923465, 585, 4, 33, 280905],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [17], [], [], [25], [], [], [24, 25], [], [], [16], [], [1], [], [0, 1], [], [], [3], [], [], [], [3, 4], [], [9], [], [], [6], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 7, 8], [15, 16], [0, 1, 2], [11], [0, 1, 2, 3, 4, 7, 8, 14, 15, 16], [3, 4, 7], [9, 10], [0, 1, 2, 3, 4, 7, 8, 11, 12, 14, 15, 16], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25], [17, 21, 22, 23, 24, 25], [23, 24, 25], [17, 22]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1631


open D1631
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1631
namespace Bench.D1632
namespace D1632
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 13), (1, 16), (1, 19), (2, 3), (2, 13), (2, 15), (3, 4), (3, 15), (4, 5), (4, 15), (4, 18), (5, 6), (5, 17), (5, 18), (6, 7), (6, 17), (7, 8), (7, 14), (7, 17), (8, 9), (8, 14), (9, 10), (9, 12), (9, 14), (10, 11), (10, 12), (11, 12), (11, 19), (12, 14), (12, 16), (12, 19), (13, 14), (13, 15), (13, 16), (13, 18), (14, 16), (14, 17), (14, 18), (15, 18), (16, 19), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 34, 43], [[33, 34, 43]]⟩,
  ⟨[], 1, [5, 6], [[5, 6, 43]]⟩,
  ⟨[(0, 3)], 1, [32, 39], [[32, 33, 39]]⟩,
  ⟨[(2, 3)], 2, [4, 35], [[4, 5, 37], [35, 37, 39]]⟩,
  ⟨[(1, 4)], 1, [30, 31], [[30, 31, 34]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(0, 4)], 2, [0], [[0, 2, 6]]⟩,
  ⟨[(1, 4)], 1, [38, 41], [[35, 38, 41]]⟩,
  ⟨[(4, 5)], 1, [36, 42], [[36, 38, 42]]⟩,
  ⟨[(3, 6)], 2, [3, 9], [[8, 9, 36], [3, 4, 8]]⟩,
  ⟨[(3, 6)], 1, [13, 14], [[13, 14, 42]]⟩,
  ⟨[(3, 7)], 2, [7, 10], [[10, 11, 13], [7, 9, 11]]⟩,
  ⟨[(0, 7)], 1, [28, 29], [[28, 29, 30]]⟩,
  ⟨[(2, 7)], 2, [25, 27], [[25, 26, 29], [26, 27, 32]]⟩,
  ⟨[(3, 8)], 1, [12, 17], [[12, 14, 17]]⟩,
  ⟨[(4, 8)], 2, [16, 40], [[16, 17, 44], [40, 41, 44]]⟩,
  ⟨[], 1, [21, 22], [[21, 22, 40]]⟩,
  ⟨[(8, 9)], 2, [15, 18], [[15, 16, 19], [18, 19, 22]]⟩,
  ⟨[(3, 9), (8, 10)], 2, [20, 23], [[23, 24, 27], [20, 21, 24]]⟩,
  ⟨[(0, 1), (1, 5), (2, 6), (3, 5), (6, 8), (7, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[76846217, 17, 2397321, 521, 33, 70793, 17545, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [], [18], [], [15], [], [], [12], [], [11, 12], [], [], [], [7], [], [2], [], [], [2, 3], [], [1], [], [], [0, 1], [], [8], [8, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25], [0, 1, 9], [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 21, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25], [2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17], [14, 15], [21], [11, 12, 13, 14, 15, 16], [2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 21, 22], [2, 3, 4], [2, 3, 4, 5, 6, 7], [11, 12, 13], [18, 24], [5, 7]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1632


open D1632
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1632
namespace Bench.D1633
namespace D1633
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 18), (1, 19), (2, 3), (2, 18), (3, 4), (3, 16), (3, 18), (4, 5), (4, 16), (5, 6), (5, 16), (5, 17), (6, 7), (6, 17), (7, 8), (7, 13), (7, 17), (8, 9), (8, 13), (8, 14), (9, 10), (9, 14), (10, 11), (10, 12), (10, 14), (10, 15), (11, 15), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (13, 14), (13, 16), (13, 17), (15, 16), (15, 18), (15, 19), (16, 17), (16, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [39, 40, 43], [[39, 40, 43]]⟩,
  ⟨[(1, 2)], 1, [41, 44], [[40, 41, 44]]⟩,
  ⟨[(0, 3)], 1, [34, 35], [[34, 35, 39]]⟩,
  ⟨[(3, 4)], 1, [27, 29], [[27, 29, 34]]⟩,
  ⟨[(2, 4)], 2, [26, 31], [[26, 29, 30], [30, 31, 41]]⟩,
  ⟨[(3, 5)], 1, [32, 37], [[32, 35, 37]]⟩,
  ⟨[(2, 6)], 2, [28, 36], [[32, 33, 36], [27, 28, 33]]⟩,
  ⟨[(2, 6)], 1, [38, 42], [[37, 38, 42]]⟩,
  ⟨[(6, 7)], 1, [19, 20], [[19, 20, 38]]⟩,
  ⟨[(2, 8)], 2, [18, 23], [[18, 19, 22], [22, 23, 36]]⟩,
  ⟨[(3, 8)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(0, 7)], 2, [0, 4], [[0, 2, 5], [4, 5, 44]]⟩,
  ⟨[(3, 7), (5, 8)], 2, [21, 24], [[24, 25, 28], [21, 23, 25]]⟩,
  ⟨[(6, 8)], 1, [14, 15], [[14, 15, 42]]⟩,
  ⟨[(2, 8)], 2, [13, 16], [[16, 17, 20], [13, 15, 17]]⟩,
  ⟨[(2, 9)], 1, [11, 12], [[11, 12, 14]]⟩,
  ⟨[(1, 9)], 2, [8, 10], [[9, 10, 43], [8, 9, 12]]⟩,
  ⟨[(5, 9)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(0, 3), (1, 9), (2, 10), (3, 5), (4, 9), (5, 8), (6, 10), (7, 8), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[153430345, 600393, 8726857, 556083529, 585, 35145, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [10], [], [1], [], [], [0, 1], [], [3], [], [3, 4], [], [], [6], [], [], [5, 6], [], [13], [], [], [9], [], [], [8, 9], [], [20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [8, 9, 13, 14, 17, 18], [8, 9, 18], [22], [3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 19], [13, 14], [3, 4, 5, 6, 7, 15, 16], [5, 6, 15], [3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 19, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 19, 22, 23, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25], [3, 4, 7], [0, 1, 2], [10, 11]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1633


open D1633
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1633
namespace Bench.D1635
namespace D1635
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 18), (1, 19), (2, 3), (2, 13), (2, 18), (3, 4), (3, 13), (4, 5), (4, 13), (4, 16), (5, 6), (5, 16), (5, 17), (6, 7), (6, 17), (7, 8), (7, 14), (7, 15), (7, 17), (8, 9), (8, 14), (9, 10), (9, 12), (9, 14), (10, 11), (10, 12), (11, 12), (11, 19), (12, 14), (12, 18), (12, 19), (13, 16), (13, 18), (14, 15), (14, 18), (15, 16), (15, 17), (15, 18), (16, 17), (16, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [37, 38, 41], [[37, 38, 41]]⟩,
  ⟨[], 1, [39, 43], [[39, 41, 43]]⟩,
  ⟨[(0, 3)], 1, [20, 21], [[20, 21, 37]]⟩,
  ⟨[(2, 3)], 2, [22, 42], [[39, 40, 42], [21, 22, 40]]⟩,
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[], 1, [30, 34], [[30, 31, 34]]⟩,
  ⟨[], 1, [33, 44], [[33, 34, 44]]⟩,
  ⟨[(5, 7)], 2, [0, 4], [[4, 5, 44], [0, 2, 5]]⟩,
  ⟨[], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(0, 8)], 2, [7, 35], [[7, 8, 36], [35, 36, 43]]⟩,
  ⟨[(1, 8), (5, 9)], 2, [32], [[32, 33, 38]]⟩,
  ⟨[(4, 8)], 1, [15, 16], [[15, 16, 42]]⟩,
  ⟨[(3, 8)], 2, [14, 17], [[17, 18, 22], [14, 16, 18]]⟩,
  ⟨[(3, 8), (5, 9)], 2, [11, 12], [[12, 13, 35], [11, 13, 15]]⟩,
  ⟨[(1, 8)], 2, [6, 9], [[9, 10, 12], [6, 7, 10]]⟩,
  ⟨[(4, 9)], 1, [26, 27], [[26, 27, 32]]⟩,
  ⟨[(2, 9)], 2, [19, 23], [[19, 20, 24], [23, 24, 27]]⟩,
  ⟨[(2, 9), (6, 10)], 2, [25, 28], [[28, 29, 30], [25, 26, 29]]⟩,
  ⟨[(0, 7), (1, 7), (2, 8), (3, 4), (4, 7), (5, 7), (6, 7), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[76171849, 137, 1198665, 2247241, 8777, 68169, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [17], [], [], [15], [], [6], [], [5, 6], [], [], [8], [], [], [10], [], [], [], [9, 10], [], [2], [], [], [2, 3], [], [1], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25], [2, 3, 4], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 21, 22, 23, 24, 25], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25], [5, 6, 7], [13, 15], [23], [5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 21, 22, 23, 24, 25], [8, 9, 10, 11, 21, 22], [9, 10, 22], [5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 21, 22, 24], [8, 11], [5, 6, 7, 13, 14, 15], [16, 17]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1635


open D1635
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1635
namespace Bench.D1638
namespace D1638
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 14), (1, 19), (2, 3), (2, 13), (2, 14), (3, 4), (3, 13), (4, 5), (4, 12), (4, 13), (5, 6), (5, 12), (6, 7), (6, 12), (6, 18), (7, 8), (7, 17), (7, 18), (8, 9), (8, 15), (8, 17), (9, 10), (9, 15), (9, 16), (10, 11), (10, 16), (11, 16), (11, 19), (12, 13), (12, 18), (13, 14), (13, 15), (13, 17), (13, 18), (14, 15), (14, 16), (14, 19), (15, 16), (15, 17), (16, 19), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [38, 39, 41], [[38, 39, 41]]⟩,
  ⟨[(0, 2)], 1, [34, 35], [[34, 35, 38]]⟩,
  ⟨[], 1, [36, 42], [[35, 36, 42]]⟩,
  ⟨[], 1, [23, 24], [[23, 24, 42]]⟩,
  ⟨[(0, 5)], 2, [22, 27], [[22, 23, 26], [26, 27, 41]]⟩,
  ⟨[(0, 5)], 1, [19, 20], [[19, 20, 24]]⟩,
  ⟨[(3, 5)], 2, [21, 37], [[20, 21, 44], [36, 37, 44]]⟩,
  ⟨[], 1, [32, 33], [[32, 33, 37]]⟩,
  ⟨[(5, 6)], 2, [16, 17], [[17, 18, 33], [16, 18, 21]]⟩,
  ⟨[(1, 7)], 1, [40, 43], [[39, 40, 43]]⟩,
  ⟨[(7, 8)], 1, [4, 5], [[4, 5, 40]]⟩,
  ⟨[(2, 9)], 2, [3, 7], [[7, 8, 34], [3, 4, 8]]⟩,
  ⟨[(2, 9)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(7, 9)], 2, [30], [[30, 31, 43]]⟩,
  ⟨[(0, 8)], 2, [25, 28], [[25, 27, 29], [28, 29, 30]]⟩,
  ⟨[(2, 9)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(5, 9)], 2, [9, 12], [[12, 13, 32], [9, 10, 13]]⟩,
  ⟨[(1, 9)], 2, [11, 14], [[11, 12, 15], [14, 15, 17]]⟩,
  ⟨[(0, 7), (1, 7), (2, 5), (3, 7), (4, 9), (5, 10), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4681, 137, 17, 8997449, 139020873, 1133129, 281161, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [9], [], [], [11], [], [4], [], [], [3, 4], [], [0], [], [0, 1], [], [], [], [15], [], [], [19], [], [20], [], [], [5], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [2, 3, 4], [0, 1, 14], [10, 11], [0, 1, 2, 3, 4, 14, 15, 16, 17, 18, 19, 22, 23], [0, 1, 2, 3, 4, 14, 15, 16, 17, 18], [0, 1, 2, 3, 4, 14, 16], [0, 1, 2, 3, 4, 10, 11, 14, 15, 16, 17, 18, 19, 22, 23, 24], [0, 1, 2, 3, 4, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [9, 12], [20, 21], [19, 22], [0, 1, 2, 3, 4, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [15, 17]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1638


open D1638
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1638
namespace Bench.D1639
namespace D1639
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 17), (1, 19), (2, 3), (2, 15), (2, 17), (3, 4), (3, 13), (3, 14), (3, 15), (4, 5), (4, 14), (5, 6), (5, 12), (5, 14), (6, 7), (6, 12), (7, 8), (7, 12), (7, 18), (8, 9), (8, 18), (9, 10), (9, 16), (9, 18), (10, 11), (10, 16), (11, 16), (11, 19), (12, 13), (12, 14), (12, 18), (13, 14), (13, 15), (13, 16), (13, 18), (15, 16), (15, 17), (16, 17), (16, 18), (16, 19), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [10, 12, 36], [[10, 12, 36]]⟩,
  ⟨[(1, 2)], 1, [6, 7], [[6, 7, 12]]⟩,
  ⟨[], 1, [8, 40], [[7, 8, 40]]⟩,
  ⟨[(1, 3)], 2, [37, 41], [[39, 40, 41], [36, 37, 39]]⟩,
  ⟨[], 1, [43, 44], [[41, 43, 44]]⟩,
  ⟨[(4, 5)], 1, [30, 31], [[30, 31, 43]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(4, 5)], 2, [0, 4], [[4, 5, 44], [0, 2, 5]]⟩,
  ⟨[(3, 6)], 1, [38, 42], [[37, 38, 42]]⟩,
  ⟨[(6, 7)], 1, [32, 34], [[32, 34, 38]]⟩,
  ⟨[(0, 8)], 2, [11, 33], [[10, 11, 35], [32, 33, 35]]⟩,
  ⟨[(1, 7), (3, 8)], 2, [3], [[3, 4, 8]]⟩,
  ⟨[(1, 7)], 1, [9, 14], [[9, 11, 14]]⟩,
  ⟨[(3, 7)], 2, [13, 16], [[13, 14, 17], [16, 17, 33]]⟩,
  ⟨[(4, 8)], 1, [28, 29], [[28, 29, 30]]⟩,
  ⟨[(6, 8)], 2, [25, 27], [[26, 27, 42], [25, 26, 29]]⟩,
  ⟨[], 1, [23, 24], [[23, 24, 27]]⟩,
  ⟨[(0, 9)], 2, [20, 21], [[20, 22, 24], [21, 22, 34]]⟩,
  ⟨[(4, 9)], 2, [15, 18], [[18, 19, 21], [15, 16, 19]]⟩,
  ⟨[(0, 5), (4, 7), (5, 9), (6, 10), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[74313, 1097, 2121, 137, 76849737, 17, 4497993, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [17], [], [], [11], [], [], [], [24], [], [10], [], [], [8, 10], [], [1], [], [0, 1], [], [], [2], [], [], [2, 4], [], [6], [6, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25], [8, 9, 10, 12, 13], [8, 9, 10], [0, 1, 3], [12], [24, 25], [0, 1, 2, 3, 4, 5, 8, 9, 10, 12, 13, 14, 15], [0, 1, 3, 8, 9, 10, 12, 13, 14], [0, 1, 2, 3, 4, 5, 8, 9, 10, 12, 13, 14, 15, 22, 24, 25], [11, 23], [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 21, 22, 23, 24, 25], [2, 4, 5], [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25], [16, 17]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1639


open D1639
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1639
noncomputable def D1621seed1_0 := weave 18 Bench.D1621.init Bench.D1630.init
noncomputable def D1621seed1_1 := weave 18 Bench.D1631.init Bench.D1632.init
noncomputable def D1621seed1_2 := weave 18 Bench.D1633.init Bench.D1635.init
noncomputable def D1621seed1_3 := weave 18 Bench.D1638.init Bench.D1639.init
noncomputable def D1621seed2_0 := weave 19 D1621seed1_0 D1621seed1_1
noncomputable def D1621seed2_1 := weave 19 D1621seed1_2 D1621seed1_3
noncomputable def D1621seed3_0 := weave 20 D1621seed2_0 D1621seed2_1
theorem D1621v0 : Verified Wide12x3.dims Wide12x3.wires D1621seed3_0 0 D1621seed3_0 := start _ _ _
theorem D1621ck10 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 10 D1621seed3_0 = true := by decide +kernel
theorem D1621v10 : Verified Wide12x3.dims Wide12x3.wires D1621seed3_0 10 (validMask Wide12x3.dims) := chunk_verified (n:=10) Wide12x3.good Wide12x3.perm D1621v0 D1621ck10
theorem D1621split3_0 : Full Wide12x2.dims Wide12x2.wires D1621seed2_0 10 ∧ Full Wide12x2.dims Wide12x2.wires D1621seed2_1 10 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D1621v10
theorem D1621split2_0 : Full Wide12x1.dims Wide12x1.wires D1621seed1_0 10 ∧ Full Wide12x1.dims Wide12x1.wires D1621seed1_1 10 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D1621split3_0.1
theorem D1621split2_1 : Full Wide12x1.dims Wide12x1.wires D1621seed1_2 10 ∧ Full Wide12x1.dims Wide12x1.wires D1621seed1_3 10 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D1621split3_0.2
theorem D1621split1_0 : Full gs net Bench.D1621.init 10 ∧ Full gs net Bench.D1630.init 10 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1621split2_0.1
theorem D1621split1_1 : Full gs net Bench.D1631.init 10 ∧ Full gs net Bench.D1632.init 10 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1621split2_0.2
theorem D1621split1_2 : Full gs net Bench.D1633.init 10 ∧ Full gs net Bench.D1635.init 10 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1621split2_1.1
theorem D1621split1_3 : Full gs net Bench.D1638.init 10 ∧ Full gs net Bench.D1639.init 10 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1621split2_1.2
theorem Bench.D1621.result : Certified Bench.D1621.D1621.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1621.program_ok routing D1621split1_0.1
#print axioms Bench.D1621.result
theorem Bench.D1630.result : Certified Bench.D1630.D1630.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1630.program_ok routing D1621split1_0.2
#print axioms Bench.D1630.result
theorem Bench.D1631.result : Certified Bench.D1631.D1631.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1631.program_ok routing D1621split1_1.1
#print axioms Bench.D1631.result
theorem Bench.D1632.result : Certified Bench.D1632.D1632.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1632.program_ok routing D1621split1_1.2
#print axioms Bench.D1632.result
theorem Bench.D1633.result : Certified Bench.D1633.D1633.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1633.program_ok routing D1621split1_2.1
#print axioms Bench.D1633.result
theorem Bench.D1635.result : Certified Bench.D1635.D1635.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1635.program_ok routing D1621split1_2.2
#print axioms Bench.D1635.result
theorem Bench.D1638.result : Certified Bench.D1638.D1638.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1638.program_ok routing D1621split1_3.1
#print axioms Bench.D1638.result
theorem Bench.D1639.result : Certified Bench.D1639.D1639.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1639.program_ok routing D1621split1_3.2
#print axioms Bench.D1639.result
