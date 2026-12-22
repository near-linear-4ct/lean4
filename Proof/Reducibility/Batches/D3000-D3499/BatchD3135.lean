import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D3135
namespace D3135
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 14), (0, 17), (1, 2), (1, 14), (2, 3), (2, 12), (2, 14), (2, 19), (3, 4), (3, 19), (4, 5), (4, 19), (4, 20), (5, 6), (5, 20), (6, 7), (6, 13), (6, 20), (7, 8), (7, 13), (7, 15), (8, 9), (8, 15), (9, 10), (9, 15), (9, 16), (9, 18), (10, 11), (10, 18), (11, 17), (11, 18), (12, 13), (12, 14), (12, 16), (12, 17), (12, 18), (12, 19), (13, 15), (13, 16), (13, 19), (13, 20), (14, 17), (15, 16), (16, 18), (17, 18), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 31], [[1, 3, 31]]⟩,
  ⟨[(0, 1)], 1, [2, 43], [[2, 3, 43]]⟩,
  ⟨[], 1, [34, 36], [[34, 36, 43]]⟩,
  ⟨[(0, 2)], 2, [32, 37], [[36, 37, 46], [31, 32, 46]]⟩,
  ⟨[(2, 3)], 1, [29, 30], [[29, 30, 32]]⟩,
  ⟨[(2, 4)], 1, [35, 45], [[35, 37, 45]]⟩,
  ⟨[(2, 4)], 2, [25, 27], [[25, 28, 30], [27, 28, 45]]⟩,
  ⟨[(2, 5)], 1, [33, 40], [[33, 35, 40]]⟩,
  ⟨[(5, 6)], 1, [38, 41], [[33, 38, 41]]⟩,
  ⟨[(0, 7)], 2, [8, 9], [[7, 9, 38], [7, 8, 34]]⟩,
  ⟨[(2, 6), (5, 7)], 2, [26, 39], [[39, 40, 44], [26, 27, 44]]⟩,
  ⟨[(1, 6), (2, 7)], 2, [0, 4], [[4, 5, 8], [0, 2, 5]]⟩,
  ⟨[(0, 7)], 1, [42, 47], [[41, 42, 47]]⟩,
  ⟨[(7, 8)], 1, [18, 19], [[18, 19, 42]]⟩,
  ⟨[(2, 9)], 2, [17, 22], [[17, 18, 21], [21, 22, 39]]⟩,
  ⟨[(5, 9)], 1, [6, 11], [[6, 9, 11]]⟩,
  ⟨[(7, 9)], 2, [10, 14], [[10, 11, 13], [13, 14, 47]]⟩,
  ⟨[(2, 9)], 2, [12, 15], [[12, 14, 16], [15, 16, 19]]⟩,
  ⟨[(1, 9), (5, 10)], 2, [20, 23], [[23, 24, 26], [20, 22, 24]]⟩,
  ⟨[(0, 6), (1, 6), (2, 7), (3, 7), (4, 6), (6, 8), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[145, 300113, 4, 4363345, 143823953, 8, 278041681, 529, 17489],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [12], [], [], [11, 12], [], [], [6], [], [4, 6], [], [], [2], [], [], [2, 3], [], [7], [], [], [1], [], [0, 1], [], [], [], [19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [19, 22], [2, 3, 4, 5, 6, 9, 10, 15, 17], [11, 12, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 17, 18], [11, 12, 16, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 17, 18, 20, 21], [15], [7, 8], [0, 1, 7, 8, 13, 14], [2, 3, 4, 5, 6, 9, 10], [2, 3, 9], [26], [0, 1, 14], [20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 25, 26], [4, 5, 6]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3135


open D3135
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3135
namespace Bench.D3137
namespace D3137
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 13), (0, 20), (1, 2), (1, 13), (1, 15), (2, 3), (2, 15), (2, 16), (3, 4), (3, 16), (4, 5), (4, 14), (4, 16), (5, 6), (5, 12), (5, 14), (6, 7), (6, 12), (6, 19), (7, 8), (7, 19), (8, 9), (8, 18), (8, 19), (9, 10), (9, 18), (10, 11), (10, 17), (10, 18), (10, 20), (11, 20), (12, 13), (12, 14), (12, 17), (12, 18), (12, 19), (13, 14), (13, 15), (13, 17), (13, 20), (14, 15), (14, 16), (15, 16), (17, 18), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [35, 36, 45], [[35, 36, 45]]⟩,
  ⟨[(0, 2)], 1, [33, 40], [[33, 35, 40]]⟩,
  ⟨[(0, 3)], 1, [29, 30], [[29, 30, 45]]⟩,
  ⟨[(0, 4)], 2, [31, 41], [[29, 31, 46], [40, 41, 46]]⟩,
  ⟨[(1, 4)], 1, [37, 47], [[36, 37, 47]]⟩,
  ⟨[], 1, [24, 25], [[24, 25, 47]]⟩,
  ⟨[(0, 6)], 2, [23, 26], [[23, 24, 27], [26, 27, 30]]⟩,
  ⟨[(1, 6)], 1, [2, 3], [[2, 3, 41]]⟩,
  ⟨[], 1, [32], [[1, 3, 32]]⟩,
  ⟨[(3, 6)], 2, [28], [[28, 31, 32]]⟩,
  ⟨[(4, 6)], 1, [19, 20], [[19, 20, 37]]⟩,
  ⟨[(0, 6)], 2, [18, 21], [[18, 20, 22], [21, 22, 25]]⟩,
  ⟨[(2, 7)], 1, [34, 38], [[33, 34, 38]]⟩,
  ⟨[(0, 8)], 2, [15, 17], [[16, 17, 34], [15, 16, 19]]⟩,
  ⟨[(3, 8)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 8)], 2, [6, 42], [[5, 6, 39], [38, 39, 42]]⟩,
  ⟨[(3, 9)], 1, [12, 13], [[12, 13, 17]]⟩,
  ⟨[(3, 9)], 2, [14, 44], [[13, 14, 43], [42, 43, 44]]⟩,
  ⟨[(8, 9)], 2, [4, 9], [[4, 6, 8], [8, 9, 44]]⟩,
  ⟨[(8, 9)], 2, [7, 10], [[10, 11, 14], [7, 9, 11]]⟩,
  ⟨[(1, 8), (2, 9), (3, 10), (4, 10), (5, 7), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[70801, 4, 9361, 65, 529, 614765713, 19174545, 1086609, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [9], [], [], [2], [], [], [1], [], [], [0, 1], [], [], [6], [], [11], [], [], [13], [], [], [13, 14], [], [19], [], [], [19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12], [6, 10], [11, 13, 14, 15, 19, 20, 21, 22, 25, 27], [11, 13, 14, 15, 21, 22], [11, 15], [0, 1, 2, 3, 4, 5, 7, 8, 9], [7, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 25, 26, 27], [18], [0, 1, 2, 3, 4, 5], [0, 1, 4], [2, 3], [19, 20, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 24, 25, 26, 27], [13, 14, 21]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3137


open D3137
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3137
namespace Bench.D3138
namespace D3138
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 15), (0, 20), (1, 2), (1, 14), (1, 15), (1, 17), (2, 3), (2, 17), (3, 4), (3, 13), (3, 17), (4, 5), (4, 13), (4, 18), (5, 6), (5, 18), (6, 7), (6, 18), (6, 19), (7, 8), (7, 19), (8, 9), (8, 12), (8, 19), (9, 10), (9, 12), (9, 16), (10, 11), (10, 16), (10, 20), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 19), (13, 14), (13, 17), (13, 18), (13, 19), (14, 15), (14, 17), (15, 16), (15, 20), (16, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [5, 7, 43], [[5, 7, 43]]⟩,
  ⟨[], 1, [38, 39], [[38, 39, 43]]⟩,
  ⟨[(0, 3)], 1, [6, 42], [[5, 6, 42]]⟩,
  ⟨[(2, 3)], 2, [33, 35], [[33, 34, 38], [34, 35, 42]]⟩,
  ⟨[], 1, [36, 44], [[35, 36, 44]]⟩,
  ⟨[(4, 5)], 1, [27, 28], [[27, 28, 36]]⟩,
  ⟨[(4, 6)], 1, [45, 46], [[44, 45, 46]]⟩,
  ⟨[(4, 6)], 2, [26, 31], [[26, 28, 30], [30, 31, 46]]⟩,
  ⟨[(5, 7)], 1, [23, 24], [[23, 24, 27]]⟩,
  ⟨[(3, 7)], 2, [25, 41], [[24, 25, 37], [33, 37, 41]]⟩,
  ⟨[(2, 7), (4, 8)], 2, [0, 3], [[0, 2, 6], [2, 3, 45]]⟩,
  ⟨[(0, 8)], 1, [11, 12], [[11, 12, 39]]⟩,
  ⟨[(1, 8)], 2, [4, 8], [[8, 9, 12], [4, 7, 9]]⟩,
  ⟨[(0, 9)], 1, [32], [[1, 3, 32]]⟩,
  ⟨[(5, 8)], 2, [29], [[29, 31, 32]]⟩,
  ⟨[(1, 8)], 1, [10, 14], [[10, 11, 14]]⟩,
  ⟨[(4, 8)], 2, [15, 47], [[40, 41, 47], [14, 15, 40]]⟩,
  ⟨[(2, 9)], 1, [21, 22], [[21, 22, 25]]⟩,
  ⟨[(2, 9)], 2, [18, 19], [[19, 20, 47], [18, 20, 22]]⟩,
  ⟨[(8, 9)], 2, [13, 16], [[16, 17, 19], [13, 15, 17]]⟩,
  ⟨[(0, 7), (1, 5), (2, 7), (3, 4), (4, 9), (5, 10), (6, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[19211537, 2321, 33, 4, 279258385, 129, 34065, 1123601, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [13], [], [], [11], [], [], [10, 11], [], [7], [], [], [1], [], [0, 1], [], [], [3], [], [], [3, 4], [], [17], [], [], [18], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 15, 16, 23, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 15, 16, 23, 24, 25, 26, 27], [17, 21], [3, 4, 15], [10, 11, 12, 26, 27], [10, 11, 12], [6, 7], [0, 1, 2, 5, 6, 7], [13, 25], [27], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 15, 16, 17, 21, 22, 23, 24, 25, 26, 27], [14], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3138


open D3138
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3138
namespace Bench.D3139
namespace D3139
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 13), (0, 20), (1, 2), (1, 13), (2, 3), (2, 13), (2, 15), (3, 4), (3, 15), (4, 5), (4, 14), (4, 15), (5, 6), (5, 14), (5, 17), (6, 7), (6, 16), (6, 17), (6, 19), (7, 8), (7, 19), (8, 9), (8, 18), (8, 19), (9, 10), (9, 18), (10, 11), (10, 12), (10, 18), (10, 20), (11, 20), (12, 13), (12, 14), (12, 16), (12, 17), (12, 18), (12, 20), (13, 14), (13, 15), (13, 20), (14, 15), (14, 17), (16, 17), (16, 18), (16, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [18, 19, 44], [[18, 19, 44]]⟩,
  ⟨[(0, 2)], 1, [20, 46], [[18, 20, 46]]⟩,
  ⟨[], 1, [45, 47], [[45, 46, 47]]⟩,
  ⟨[(0, 4)], 2, [36, 37], [[35, 37, 45], [35, 36, 44]]⟩,
  ⟨[(3, 4)], 1, [34, 43], [[34, 36, 43]]⟩,
  ⟨[(1, 4)], 2, [14, 15], [[15, 16, 43], [14, 16, 19]]⟩,
  ⟨[(2, 5)], 1, [17, 22], [[17, 20, 22]]⟩,
  ⟨[(0, 5)], 2, [21, 24], [[21, 22, 25], [24, 25, 47]]⟩,
  ⟨[(3, 6)], 1, [29, 30], [[29, 30, 37]]⟩,
  ⟨[(1, 7)], 1, [33, 39], [[33, 34, 39]]⟩,
  ⟨[(6, 8)], 2, [31, 41], [[33, 38, 41], [29, 31, 38]]⟩,
  ⟨[(7, 8)], 1, [28, 32], [[28, 31, 32]]⟩,
  ⟨[], 1, [3], [[1, 3, 32]]⟩,
  ⟨[(7, 8)], 2, [2], [[2, 3, 41]]⟩,
  ⟨[(1, 7), (3, 8)], 2, [23, 26], [[26, 27, 30], [23, 24, 27]]⟩,
  ⟨[(2, 8)], 1, [11, 12], [[11, 12, 15]]⟩,
  ⟨[(6, 8)], 2, [13, 40], [[12, 13, 42], [39, 40, 42]]⟩,
  ⟨[], 1, [7, 8], [[7, 8, 40]]⟩,
  ⟨[(8, 9)], 2, [6, 9], [[9, 10, 13], [6, 8, 10]]⟩,
  ⟨[(3, 9), (8, 10)], 2, [0, 4], [[4, 5, 7], [0, 2, 5]]⟩,
  ⟨[(0, 9), (1, 10), (2, 3), (3, 8), (4, 6), (5, 6), (6, 9), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[614615633, 4, 4689, 273, 281169, 68177, 19024465, 1067601, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [1], [], [0, 1], [], [], [3], [], [], [2, 3], [], [7], [], [], [], [21], [], [], [19], [], [], [17, 19], [], [9], [], [], [8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [7, 8, 9, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [8, 9, 16, 17, 18, 19, 23, 25, 26], [8, 9, 16, 17, 18, 19, 21, 23, 24, 25, 26, 27], [8, 9, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6], [0, 1, 4], [10], [2, 3, 5], [7, 20], [21, 27], [17, 18, 19, 25, 26], [26], [17, 18, 19]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3139


open D3139
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3139
namespace Bench.D3140
namespace D3140
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 15), (0, 20), (1, 2), (1, 12), (1, 15), (2, 3), (2, 12), (2, 18), (3, 4), (3, 18), (3, 19), (4, 5), (4, 19), (5, 6), (5, 17), (5, 19), (6, 7), (6, 14), (6, 17), (7, 8), (7, 13), (7, 14), (8, 9), (8, 13), (9, 10), (9, 13), (9, 16), (10, 11), (10, 16), (10, 20), (11, 20), (12, 13), (12, 14), (12, 15), (12, 17), (12, 18), (13, 14), (13, 15), (13, 16), (14, 17), (15, 16), (15, 20), (16, 20), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [8, 9, 37], [[8, 9, 37]]⟩,
  ⟨[(0, 2)], 1, [4, 5], [[4, 5, 8]]⟩,
  ⟨[(0, 3)], 1, [36, 45], [[36, 37, 45]]⟩,
  ⟨[(0, 4)], 1, [6, 35], [[5, 6, 35]]⟩,
  ⟨[(3, 5)], 1, [34, 41], [[34, 36, 41]]⟩,
  ⟨[(3, 6)], 2, [38, 39], [[33, 35, 39], [33, 34, 38]]⟩,
  ⟨[], 1, [40, 42], [[39, 40, 42]]⟩,
  ⟨[], 1, [43, 44], [[42, 43, 44]]⟩,
  ⟨[(4, 8)], 2, [0, 3], [[0, 2, 6], [2, 3, 43]]⟩,
  ⟨[], 1, [32], [[1, 3, 32]]⟩,
  ⟨[(4, 7)], 2, [29, 30], [[30, 31, 44], [29, 31, 32]]⟩,
  ⟨[(6, 7)], 2, [26, 27], [[26, 28, 30], [27, 28, 40]]⟩,
  ⟨[], 1, [24, 25], [[24, 25, 27]]⟩,
  ⟨[(5, 8)], 2, [21, 23], [[21, 22, 25], [22, 23, 38]]⟩,
  ⟨[(3, 8)], 2, [18, 20], [[19, 20, 41], [18, 19, 23]]⟩,
  ⟨[(0, 9)], 1, [46, 47], [[45, 46, 47]]⟩,
  ⟨[(1, 9)], 2, [7, 12], [[7, 9, 11], [11, 12, 47]]⟩,
  ⟨[(0, 9), (1, 10)], 2, [15, 17], [[16, 17, 46], [15, 16, 20]]⟩,
  ⟨[(1, 9)], 2, [10, 13], [[13, 14, 17], [10, 12, 14]]⟩,
  ⟨[(0, 4), (1, 2), (2, 4), (3, 9), (4, 10), (5, 10), (6, 8), (7, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[33, 4498577, 566417, 4, 287614097, 74897, 529, 4241, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [17], [], [26], [], [], [4], [], [], [1], [], [], [0, 1], [], [], [3], [], [], [8], [], [9], [], [9, 11], [], [], [12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 22, 23, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 23, 25, 26, 27], [17, 24], [0, 1, 2, 4, 5, 6, 25, 26, 27], [26, 27], [8, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 17, 21, 22, 23, 24, 25, 26, 27], [9, 11, 13], [3, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 17, 20, 21, 22, 23, 24, 25, 26, 27], [18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 4, 5, 6], [0, 1, 2], [4, 5]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3140


open D3140
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3140
namespace Bench.D3142
namespace D3142
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 13), (0, 17), (1, 2), (1, 17), (1, 20), (2, 3), (2, 20), (3, 4), (3, 19), (3, 20), (4, 5), (4, 16), (4, 18), (4, 19), (5, 6), (5, 18), (6, 7), (6, 12), (6, 18), (7, 8), (7, 12), (8, 9), (8, 12), (8, 14), (9, 10), (9, 14), (9, 15), (10, 11), (10, 15), (11, 13), (11, 15), (12, 13), (12, 14), (12, 16), (12, 18), (13, 14), (13, 15), (13, 16), (13, 17), (14, 15), (16, 17), (16, 18), (16, 19), (17, 19), (17, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 35, 39], [[33, 35, 39]]⟩,
  ⟨[], 1, [40, 42], [[39, 40, 42]]⟩,
  ⟨[(1, 3)], 1, [36, 43], [[35, 36, 43]]⟩,
  ⟨[(1, 4)], 1, [44, 45], [[42, 44, 45]]⟩,
  ⟨[(1, 5)], 2, [14, 15], [[13, 15, 44], [13, 14, 43]]⟩,
  ⟨[(2, 5)], 1, [2, 3], [[2, 3, 40]]⟩,
  ⟨[], 1, [0, 5], [[0, 3, 5]]⟩,
  ⟨[(1, 6)], 2, [6, 47], [[5, 6, 46], [45, 46, 47]]⟩,
  ⟨[(2, 6)], 2, [9, 11], [[9, 10, 15], [10, 11, 47]]⟩,
  ⟨[(2, 6)], 2, [4, 7], [[4, 6, 8], [7, 8, 11]]⟩,
  ⟨[(5, 7)], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(0, 7)], 1, [34, 37], [[33, 34, 37]]⟩,
  ⟨[(0, 7)], 2, [32, 41], [[37, 38, 41], [31, 32, 38]]⟩,
  ⟨[(7, 8)], 1, [29, 30], [[29, 30, 32]]⟩,
  ⟨[(7, 8)], 2, [26, 27], [[26, 28, 30], [27, 28, 41]]⟩,
  ⟨[(0, 8)], 2, [23, 24], [[24, 25, 34], [23, 25, 27]]⟩,
  ⟨[(3, 9)], 1, [19, 20], [[19, 20, 36]]⟩,
  ⟨[(3, 10)], 2, [18, 21], [[21, 22, 24], [18, 19, 22]]⟩,
  ⟨[(3, 9), (4, 10)], 2, [12, 16], [[16, 17, 20], [12, 14, 17]]⟩,
  ⟨[(0, 1), (1, 6), (2, 5), (3, 5), (4, 9), (5, 10), (6, 10), (7, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[594577, 4, 35984017, 279253649, 8849, 8, 17041, 1169, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [20], [], [], [14], [], [], [14, 15], [], [], [], [16], [], [1], [], [], [0, 1], [], [3], [], [2, 3], [], [], [6], [], [], [7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [7, 9], [0, 1, 4, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 5], [0, 1, 4, 23, 25], [0, 1, 4], [0, 1, 2, 3, 4, 5, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26], [21], [6, 8], [14, 15, 16, 17, 18, 19, 20, 22, 24], [23], [16, 22], [14, 15, 17, 18, 19, 20], [18, 20], [14, 15, 17]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3142


open D3142
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3142
namespace Bench.D3148
namespace D3148
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 17), (1, 18), (1, 20), (2, 3), (2, 18), (3, 4), (3, 12), (3, 13), (3, 18), (4, 5), (4, 13), (4, 19), (5, 6), (5, 19), (6, 7), (6, 14), (6, 15), (6, 19), (7, 8), (7, 15), (8, 9), (8, 15), (8, 16), (9, 10), (9, 16), (9, 21), (10, 11), (10, 21), (11, 20), (11, 21), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 19), (14, 15), (14, 19), (15, 16), (16, 17), (16, 20), (16, 21), (17, 18), (17, 20), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [9, 11, 14], [[9, 11, 14]]⟩,
  ⟨[(1, 2)], 1, [10, 34], [[10, 11, 34]]⟩,
  ⟨[(1, 3)], 1, [15, 41], [[14, 15, 41]]⟩,
  ⟨[(1, 3)], 2, [35, 43], [[40, 41, 43], [34, 35, 40]]⟩,
  ⟨[(2, 4)], 1, [12, 39], [[10, 12, 39]]⟩,
  ⟨[], 1, [38, 48], [[38, 39, 48]]⟩,
  ⟨[(3, 6)], 1, [36, 42], [[35, 36, 42]]⟩,
  ⟨[(5, 7)], 2, [44, 45], [[36, 37, 44], [37, 38, 45]]⟩,
  ⟨[], 1, [46, 49], [[45, 46, 49]]⟩,
  ⟨[(3, 7)], 2, [5, 6], [[4, 5, 48], [4, 6, 49]]⟩,
  ⟨[(2, 7), (5, 8)], 2, [20, 21], [[19, 21, 43], [19, 20, 42]]⟩,
  ⟨[(7, 8)], 1, [18, 23], [[18, 20, 23]]⟩,
  ⟨[(6, 8)], 2, [22, 26], [[22, 23, 25], [25, 26, 44]]⟩,
  ⟨[(5, 9)], 1, [0, 2], [[0, 2, 6]]⟩,
  ⟨[], 1, [32], [[1, 2, 32]]⟩,
  ⟨[(3, 9)], 2, [33, 47], [[32, 33, 50], [46, 47, 50]]⟩,
  ⟨[(5, 9)], 2, [24, 29], [[28, 29, 47], [24, 26, 28]]⟩,
  ⟨[(2, 9), (4, 10)], 2, [3, 7], [[3, 5, 8], [7, 8, 12]]⟩,
  ⟨[(4, 9), (5, 10)], 2, [27, 30], [[27, 29, 31], [30, 31, 33]]⟩,
  ⟨[(1, 9), (7, 10)], 2, [13, 16], [[13, 15, 17], [16, 17, 21]]⟩,
  ⟨[(0, 3), (1, 4), (2, 5), (4, 9), (5, 10), (7, 8), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1161, 2185, 598665, 1122953, 71639689, 17, 33, 33417, 4, 558178953],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [11], [], [4], [], [], [], [4, 5], [], [29], [], [], [0], [], [], [], [0, 1], [], [14], [], [12, 14], [], [], [7], [], [], [2], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [2, 3], [28], [0, 1, 15, 25, 26, 27, 28, 29], [0, 1, 15, 16, 22, 25, 26, 27, 28, 29], [0, 1, 12, 13, 14, 15, 16, 20, 22, 25, 26, 27, 28, 29], [4, 5, 17, 23, 24], [4, 5, 24], [0, 1, 15, 25, 27, 29], [27, 29], [16], [0, 1, 15], [12, 13, 14], [0, 1, 4, 5, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 4, 5, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [6, 7], [17], [11, 18], [0, 1, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3148


open D3148
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3148
namespace Bench.D3149
namespace D3149
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 16), (1, 19), (2, 3), (2, 16), (3, 4), (3, 12), (3, 16), (3, 17), (4, 5), (4, 17), (5, 6), (5, 17), (5, 21), (6, 7), (6, 21), (7, 8), (7, 20), (7, 21), (8, 9), (8, 18), (8, 20), (9, 10), (9, 14), (9, 18), (10, 11), (10, 12), (10, 14), (10, 15), (11, 15), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 17), (13, 18), (13, 20), (14, 18), (15, 16), (15, 19), (16, 19), (17, 20), (17, 21), (18, 20), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 33], [[1, 2, 33]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 2)], 1, [32, 45], [[32, 33, 45]]⟩,
  ⟨[(0, 2)], 2, [4, 44], [[4, 5, 46], [44, 45, 46]]⟩,
  ⟨[], 1, [36, 37], [[36, 37, 44]]⟩,
  ⟨[(3, 4)], 1, [29, 31], [[29, 31, 36]]⟩,
  ⟨[(4, 5)], 1, [30, 35], [[29, 30, 35]]⟩,
  ⟨[], 1, [34, 39], [[34, 35, 39]]⟩,
  ⟨[], 1, [41, 43], [[39, 41, 43]]⟩,
  ⟨[(5, 7)], 2, [25, 27], [[25, 26, 30], [26, 27, 43]]⟩,
  ⟨[(0, 7), (4, 8)], 2, [28], [[28, 31, 32]]⟩,
  ⟨[(5, 7)], 1, [42, 49], [[41, 42, 49]]⟩,
  ⟨[(4, 7)], 2, [22, 24], [[23, 24, 49], [22, 23, 27]]⟩,
  ⟨[(4, 7), (6, 8)], 2, [38, 47], [[34, 38, 40], [40, 42, 47]]⟩,
  ⟨[(3, 8)], 2, [10, 11], [[9, 11, 38], [9, 10, 37]]⟩,
  ⟨[(2, 8)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(3, 8)], 1, [48, 50], [[47, 48, 50]]⟩,
  ⟨[(6, 8)], 2, [19, 21], [[20, 21, 50], [19, 20, 24]]⟩,
  ⟨[(6, 9)], 1, [15, 16], [[15, 16, 48]]⟩,
  ⟨[(2, 10)], 2, [8, 12], [[12, 13, 15], [8, 11, 13]]⟩,
  ⟨[(2, 9), (6, 10)], 2, [14, 17], [[17, 18, 21], [14, 16, 18]]⟩,
  ⟨[(0, 1), (1, 7), (2, 3), (4, 6), (5, 9), (6, 10), (7, 8), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 17179869769, 71979337, 2185908553, 17, 2121, 9064777, 4, 1200457, 69961],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [28], [], [9], [], [], [8, 9], [], [], [3], [], [2, 3], [], [], [1], [], [], [0, 1], [], [], [6], [], [], [15], [], [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22], [18], [], [17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [], [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 13, 14, 15, 16, 19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23], [8, 9, 11], [10], [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 13, 14, 15, 16, 19, 20], [10, 12], [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 13, 14, 16], [0, 1, 2, 3, 4, 5, 7, 10, 12, 13], [15, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28], [25, 28], [0, 1, 2, 3, 4, 5, 7], [2, 3, 4], [6, 14], [0, 1, 5]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3149


open D3149
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3149
noncomputable def D3135seed1_0 := weave 18 Bench.D3135.init Bench.D3137.init
noncomputable def D3135seed1_1 := weave 18 Bench.D3138.init Bench.D3139.init
noncomputable def D3135seed1_2 := weave 18 Bench.D3140.init Bench.D3142.init
noncomputable def D3135seed1_3 := weave 18 Bench.D3148.init Bench.D3149.init
noncomputable def D3135seed2_0 := weave 19 D3135seed1_0 D3135seed1_1
noncomputable def D3135seed2_1 := weave 19 D3135seed1_2 D3135seed1_3
noncomputable def D3135seed3_0 := weave 20 D3135seed2_0 D3135seed2_1
theorem D3135v0 : Verified Wide12x3.dims Wide12x3.wires D3135seed3_0 0 D3135seed3_0 := start _ _ _
theorem D3135ck8 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 8 D3135seed3_0 = true := by decide +kernel
theorem D3135v8 : Verified Wide12x3.dims Wide12x3.wires D3135seed3_0 8 (validMask Wide12x3.dims) := chunk_verified (n:=8) Wide12x3.good Wide12x3.perm D3135v0 D3135ck8
theorem D3135split3_0 : Full Wide12x2.dims Wide12x2.wires D3135seed2_0 8 ∧ Full Wide12x2.dims Wide12x2.wires D3135seed2_1 8 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D3135v8
theorem D3135split2_0 : Full Wide12x1.dims Wide12x1.wires D3135seed1_0 8 ∧ Full Wide12x1.dims Wide12x1.wires D3135seed1_1 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D3135split3_0.1
theorem D3135split2_1 : Full Wide12x1.dims Wide12x1.wires D3135seed1_2 8 ∧ Full Wide12x1.dims Wide12x1.wires D3135seed1_3 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D3135split3_0.2
theorem D3135split1_0 : Full gs net Bench.D3135.init 8 ∧ Full gs net Bench.D3137.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D3135split2_0.1
theorem D3135split1_1 : Full gs net Bench.D3138.init 8 ∧ Full gs net Bench.D3139.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D3135split2_0.2
theorem D3135split1_2 : Full gs net Bench.D3140.init 8 ∧ Full gs net Bench.D3142.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D3135split2_1.1
theorem D3135split1_3 : Full gs net Bench.D3148.init 8 ∧ Full gs net Bench.D3149.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D3135split2_1.2
theorem Bench.D3135.result : Certified Bench.D3135.D3135.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3135.program_ok routing D3135split1_0.1
#print axioms Bench.D3135.result
theorem Bench.D3137.result : Certified Bench.D3137.D3137.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3137.program_ok routing D3135split1_0.2
#print axioms Bench.D3137.result
theorem Bench.D3138.result : Certified Bench.D3138.D3138.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3138.program_ok routing D3135split1_1.1
#print axioms Bench.D3138.result
theorem Bench.D3139.result : Certified Bench.D3139.D3139.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3139.program_ok routing D3135split1_1.2
#print axioms Bench.D3139.result
theorem Bench.D3140.result : Certified Bench.D3140.D3140.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3140.program_ok routing D3135split1_2.1
#print axioms Bench.D3140.result
theorem Bench.D3142.result : Certified Bench.D3142.D3142.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3142.program_ok routing D3135split1_2.2
#print axioms Bench.D3142.result
theorem Bench.D3148.result : Certified Bench.D3148.D3148.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3148.program_ok routing D3135split1_3.1
#print axioms Bench.D3148.result
theorem Bench.D3149.result : Certified Bench.D3149.D3149.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3149.program_ok routing D3135split1_3.2
#print axioms Bench.D3149.result
