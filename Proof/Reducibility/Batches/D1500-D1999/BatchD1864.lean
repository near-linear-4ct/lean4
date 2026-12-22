import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D1864
namespace D1864
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 17), (1, 19), (2, 3), (2, 14), (2, 19), (3, 4), (3, 14), (4, 5), (4, 14), (4, 20), (5, 6), (5, 18), (5, 20), (6, 7), (6, 18), (7, 8), (7, 12), (7, 16), (7, 18), (8, 9), (8, 12), (9, 10), (9, 12), (9, 13), (10, 11), (10, 13), (11, 13), (11, 17), (12, 13), (12, 14), (12, 15), (12, 16), (13, 15), (13, 17), (14, 15), (14, 16), (14, 19), (14, 20), (15, 17), (15, 19), (16, 18), (16, 20), (17, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [44, 45, 47], [[44, 45, 47]]⟩,
  ⟨[(1, 2)], 1, [39, 41], [[39, 41, 45]]⟩,
  ⟨[(0, 3)], 1, [21, 22], [[21, 22, 44]]⟩,
  ⟨[(2, 4)], 2, [20, 33], [[20, 21, 35], [33, 35, 39]]⟩,
  ⟨[], 1, [34, 38], [[33, 34, 38]]⟩,
  ⟨[], 1, [40, 43], [[38, 40, 43]]⟩,
  ⟨[], 1, [42, 46], [[42, 43, 46]]⟩,
  ⟨[(4, 7)], 2, [32, 37], [[36, 37, 42], [32, 34, 36]]⟩,
  ⟨[(0, 7)], 1, [12, 13], [[12, 13, 41]]⟩,
  ⟨[(1, 7)], 2, [11, 15], [[15, 16, 47], [11, 13, 16]]⟩,
  ⟨[(0, 8)], 1, [30, 31], [[30, 31, 37]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(4, 8)], 2, [0, 5], [[4, 5, 46], [0, 2, 4]]⟩,
  ⟨[(5, 8)], 2, [3, 7], [[3, 5, 8], [7, 8, 40]]⟩,
  ⟨[(0, 8), (2, 9)], 2, [14, 17], [[17, 18, 22], [14, 15, 18]]⟩,
  ⟨[(1, 8), (2, 9)], 2, [6, 9], [[6, 7, 10], [9, 10, 12]]⟩,
  ⟨[(4, 9)], 1, [28, 29], [[28, 29, 30]]⟩,
  ⟨[(6, 9)], 2, [25, 26], [[26, 27, 32], [25, 27, 29]]⟩,
  ⟨[(3, 9)], 2, [19, 23], [[23, 24, 26], [19, 20, 24]]⟩,
  ⟨[(0, 5), (1, 5), (2, 8), (3, 4), (4, 7), (6, 8), (7, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1198665, 143280713, 137, 17181067849, 2247241, 4, 35401, 33, 8777],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [12], [], [], [], [9], [], [5], [], [5, 6], [], [], [], [16], [], [8], [], [], [], [7, 8], [], [1], [], [0, 1], [], [], [3], [3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2], [5, 6, 7, 8, 15, 16, 17, 23, 24, 25, 26, 27], [], [23], [0, 1, 2, 19], [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [5, 6, 7, 8, 15, 16, 17, 22, 23, 24, 25, 26, 27], [5, 6, 7, 8, 15, 16, 17, 25, 26, 27], [9, 10], [5, 6, 17], [5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27], [5, 6, 7, 8, 9, 10, 15, 16, 17, 21, 22, 23, 24, 25, 26, 27], [7, 8, 25], [7, 8, 15, 16, 25, 27], [11, 12], [15, 16]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1864


open D1864
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1864
namespace Bench.D2590
namespace D2590
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 13), (1, 19), (1, 20), (2, 3), (2, 12), (2, 13), (3, 4), (3, 12), (4, 5), (4, 12), (4, 15), (5, 6), (5, 15), (6, 7), (6, 14), (6, 15), (6, 16), (7, 8), (7, 16), (8, 9), (8, 16), (8, 18), (9, 10), (9, 17), (9, 18), (10, 11), (10, 17), (11, 17), (11, 20), (12, 13), (12, 15), (13, 15), (13, 19), (14, 15), (14, 16), (14, 17), (14, 18), (15, 17), (15, 19), (16, 18), (17, 18), (17, 19), (17, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [21, 22, 24], [[21, 22, 24]]⟩,
  ⟨[], 1, [25, 43], [[24, 25, 43]]⟩,
  ⟨[(1, 3)], 1, [17, 20], [[17, 20, 22]]⟩,
  ⟨[(1, 3)], 2, [18, 40], [[38, 40, 43], [18, 20, 38]]⟩,
  ⟨[], 1, [39, 44], [[39, 40, 44]]⟩,
  ⟨[(3, 5)], 2, [19, 41], [[18, 19, 37], [37, 39, 41]]⟩,
  ⟨[], 1, [42, 45], [[41, 42, 45]]⟩,
  ⟨[], 1, [46, 47], [[45, 46, 47]]⟩,
  ⟨[(6, 7)], 1, [31, 32], [[31, 32, 46]]⟩,
  ⟨[], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(6, 7)], 2, [0, 5], [[0, 2, 6], [5, 6, 47]]⟩,
  ⟨[(2, 7), (3, 8)], 2, [23, 27], [[23, 25, 28], [27, 28, 44]]⟩,
  ⟨[(3, 7), (5, 8)], 2, [4, 35], [[4, 5, 36], [35, 36, 42]]⟩,
  ⟨[(7, 8)], 1, [3, 9], [[3, 4, 9]]⟩,
  ⟨[(7, 8)], 2, [8, 34], [[33, 34, 35], [8, 9, 33]]⟩,
  ⟨[(4, 9)], 1, [15, 16], [[15, 16, 19]]⟩,
  ⟨[(4, 9)], 2, [12, 13], [[12, 14, 16], [13, 14, 34]]⟩,
  ⟨[(5, 9), (6, 10)], 2, [26, 29], [[26, 27, 30], [29, 30, 31]]⟩,
  ⟨[(6, 9), (8, 10)], 2, [7, 10], [[10, 11, 13], [7, 8, 11]]⟩,
  ⟨[(0, 2), (1, 7), (2, 9), (3, 10), (4, 5), (6, 7), (7, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[265, 17, 300169, 17545, 1086601, 144872585, 35820681, 33, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [14], [], [], [9], [], [1], [], [0, 1], [], [], [4], [], [], [4, 6], [], [], [25], [], [25, 27], [], [], [], [12], [], [2], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [8, 9], [0, 1, 5], [0, 1, 5, 7, 8, 9], [10], [4, 6, 20], [24], [12, 13, 22, 23, 24, 25, 26, 27], [23, 24, 25, 26, 27], [4, 6, 12, 13, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 5, 7, 8, 9, 10, 11], [25, 26, 27], [12, 13], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [14, 15]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2590


open D2590
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2590
namespace Bench.D2633
namespace D2633
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 14), (1, 2), (1, 14), (1, 18), (2, 3), (2, 18), (3, 4), (3, 17), (3, 18), (4, 5), (4, 17), (5, 6), (5, 16), (5, 17), (6, 7), (6, 16), (6, 19), (7, 8), (7, 19), (8, 9), (8, 12), (8, 13), (8, 19), (9, 10), (9, 12), (10, 11), (10, 12), (10, 15), (11, 14), (11, 15), (12, 13), (12, 15), (12, 18), (13, 16), (13, 18), (13, 19), (14, 15), (14, 18), (15, 18), (16, 17), (16, 18), (16, 19), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [22, 23, 32], [[22, 23, 32]]⟩,
  ⟨[], 1, [34, 36], [[32, 34, 36]]⟩,
  ⟨[(2, 3)], 1, [33, 40], [[33, 34, 40]]⟩,
  ⟨[(3, 4)], 1, [28, 29], [[28, 29, 33]]⟩,
  ⟨[(0, 5)], 2, [21, 25], [[21, 22, 26], [25, 26, 28]]⟩,
  ⟨[(3, 5)], 1, [38, 39], [[38, 39, 40]]⟩,
  ⟨[(5, 6)], 1, [30, 31], [[30, 31, 38]]⟩,
  ⟨[(6, 7)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(5, 6)], 2, [0, 5], [[0, 2, 4], [4, 5, 39]]⟩,
  ⟨[(0, 6), (5, 7)], 2, [27], [[27, 29, 31]]⟩,
  ⟨[(2, 6)], 1, [35, 42], [[35, 36, 42]]⟩,
  ⟨[(1, 7)], 2, [24, 43], [[23, 24, 37], [35, 37, 43]]⟩,
  ⟨[(1, 7)], 1, [41, 44], [[41, 42, 44]]⟩,
  ⟨[(7, 8)], 1, [14, 15], [[14, 15, 41]]⟩,
  ⟨[(1, 9)], 2, [13, 18], [[17, 18, 43], [13, 14, 17]]⟩,
  ⟨[(6, 8)], 2, [16, 19], [[19, 20, 24], [16, 18, 20]]⟩,
  ⟨[(7, 9)], 1, [9, 10], [[9, 10, 44]]⟩,
  ⟨[(5, 9)], 2, [3, 6], [[3, 5, 7], [6, 7, 10]]⟩,
  ⟨[(1, 9), (5, 10)], 2, [8, 11], [[8, 9, 12], [11, 12, 15]]⟩,
  ⟨[(2, 5), (3, 9), (4, 10), (5, 6), (6, 8), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4794697, 8989001, 4, 573122889, 18761, 585, 33, 272713],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [15], [], [], [2], [], [], [2, 3], [], [0], [], [], [0, 1], [], [8], [], [], [6], [], [], [], [5, 6], [], [20], [], [20, 21], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25], [14], [25], [20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 24, 25], [5, 6, 7, 8, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [5, 6, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 19, 20, 21, 22, 23, 24, 25], [15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 20, 21, 22, 23, 24, 25], [0, 1, 9], [0, 1, 2, 3, 4, 9, 10], [7, 8], [2, 3, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2633


open D2633
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2633
namespace Bench.D2635
namespace D2635
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 14), (1, 19), (2, 3), (2, 14), (3, 4), (3, 12), (3, 14), (4, 5), (4, 12), (5, 6), (5, 12), (5, 17), (6, 7), (6, 17), (7, 8), (7, 17), (7, 18), (8, 9), (8, 15), (8, 18), (9, 10), (9, 15), (9, 16), (10, 11), (10, 13), (10, 16), (11, 13), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 16), (13, 19), (14, 19), (15, 16), (15, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [28, 29, 39], [[28, 29, 39]]⟩,
  ⟨[], 1, [32, 35], [[32, 35, 39]]⟩,
  ⟨[(0, 3)], 1, [27, 30], [[27, 28, 30]]⟩,
  ⟨[(2, 4)], 1, [33, 38], [[32, 33, 38]]⟩,
  ⟨[(2, 4)], 2, [31, 41], [[30, 31, 40], [38, 40, 41]]⟩,
  ⟨[(4, 5)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[], 2, [0, 4], [[0, 2, 5], [4, 5, 41]]⟩,
  ⟨[(1, 5)], 1, [24, 26], [[24, 26, 29]]⟩,
  ⟨[(0, 5)], 2, [25, 34], [[25, 26, 42], [34, 35, 42]]⟩,
  ⟨[], 1, [37, 43], [[34, 37, 43]]⟩,
  ⟨[(5, 6)], 2, [21, 23], [[22, 23, 43], [21, 22, 25]]⟩,
  ⟨[(1, 7)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(2, 7)], 2, [6, 9], [[9, 10, 33], [6, 7, 10]]⟩,
  ⟨[(5, 8)], 1, [36, 44], [[36, 37, 44]]⟩,
  ⟨[(1, 8)], 2, [18, 19], [[19, 20, 44], [18, 20, 23]]⟩,
  ⟨[(1, 9)], 1, [14, 15], [[14, 15, 36]]⟩,
  ⟨[(1, 9)], 2, [13, 16], [[13, 15, 17], [16, 17, 19]]⟩,
  ⟨[(1, 9), (5, 10)], 2, [8, 11], [[8, 9, 12], [11, 12, 14]]⟩,
  ⟨[(0, 4), (1, 2), (2, 7), (3, 9), (4, 10), (5, 7), (6, 7), (7, 8), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 287648073, 17, 4532553, 69544265, 35145, 1124681, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [17], [], [10], [], [], [9, 10], [], [0], [], [0, 1], [], [], [2], [], [2, 3], [], [], [], [6], [], [12], [], [], [], [16], [23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 24, 25], [8, 9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 11, 13], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15], [0, 1, 4], [0, 1, 2, 3, 4, 5, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 24, 25], [16, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 24, 25], [17, 18], [12, 14], [6, 11], [2, 3, 5]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2635


open D2635
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2635
namespace Bench.D2636
namespace D2636
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 18), (1, 19), (2, 3), (2, 15), (2, 18), (3, 4), (3, 15), (4, 5), (4, 15), (4, 16), (5, 6), (5, 14), (5, 16), (6, 7), (6, 13), (6, 14), (7, 8), (7, 12), (7, 13), (8, 9), (8, 12), (9, 10), (9, 12), (9, 17), (10, 11), (10, 17), (11, 17), (11, 19), (12, 13), (12, 17), (12, 18), (13, 14), (13, 18), (14, 16), (14, 18), (15, 16), (15, 18), (16, 18), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [35, 36, 38], [[35, 36, 38]]⟩,
  ⟨[], 1, [37, 41], [[37, 38, 41]]⟩,
  ⟨[(0, 3)], 1, [18, 19], [[18, 19, 35]]⟩,
  ⟨[(2, 3)], 2, [14, 16], [[15, 16, 37], [14, 15, 19]]⟩,
  ⟨[(2, 4)], 1, [17, 22], [[17, 18, 22]]⟩,
  ⟨[(1, 4)], 2, [21, 34], [[21, 22, 32], [32, 34, 36]]⟩,
  ⟨[(0, 5)], 1, [39, 40], [[39, 40, 41]]⟩,
  ⟨[(2, 6)], 2, [11, 12], [[12, 13, 39], [11, 13, 16]]⟩,
  ⟨[(0, 6)], 1, [33, 42], [[33, 34, 42]]⟩,
  ⟨[], 1, [43, 44], [[42, 43, 44]]⟩,
  ⟨[(7, 8)], 1, [30, 31], [[30, 31, 43]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(7, 8)], 2, [0, 4], [[0, 2, 5], [4, 5, 44]]⟩,
  ⟨[(2, 8)], 2, [3, 7], [[3, 4, 8], [7, 8, 40]]⟩,
  ⟨[(0, 8)], 2, [6, 9], [[9, 10, 12], [6, 7, 10]]⟩,
  ⟨[(4, 9)], 1, [20, 24], [[20, 21, 24]]⟩,
  ⟨[(6, 9)], 2, [23, 27], [[26, 27, 33], [23, 24, 26]]⟩,
  ⟨[(7, 9)], 2, [25, 28], [[25, 27, 29], [28, 29, 30]]⟩,
  ⟨[(0, 2), (1, 2), (2, 8), (3, 4), (4, 5), (6, 8), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2247241, 281161, 35401, 137, 8777, 143805001, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [9], [], [], [7], [], [6], [], [5, 6], [], [], [], [16], [], [], [22], [], [], [20], [], [4], [], [3, 4], [], [], [0], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [18, 20], [2, 3, 4], [5, 6, 7, 8, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [22, 23], [5, 6, 7, 8, 15, 16, 17, 21, 22, 23, 24, 25], [16, 21], [5, 6, 7, 8, 15, 16, 17, 21, 24], [5, 6, 15], [7, 8], [5, 6, 7, 8, 15, 17], [2, 3, 4, 5, 6, 7, 8, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [9, 10]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2636


open D2636
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2636
namespace Bench.D2856
namespace D2856
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 14), (0, 18), (1, 2), (1, 14), (2, 3), (2, 12), (2, 14), (2, 19), (3, 4), (3, 19), (3, 20), (4, 5), (4, 20), (5, 6), (5, 15), (5, 20), (6, 7), (6, 13), (6, 15), (7, 8), (7, 13), (8, 9), (8, 13), (8, 17), (9, 10), (9, 12), (9, 16), (9, 17), (10, 11), (10, 16), (10, 18), (11, 18), (12, 14), (12, 16), (12, 17), (12, 19), (13, 15), (13, 17), (14, 16), (14, 18), (15, 17), (15, 20), (16, 18), (17, 19), (17, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [27, 28, 35], [[27, 28, 35]]⟩,
  ⟨[], 1, [34, 40], [[34, 35, 40]]⟩,
  ⟨[(1, 3)], 1, [26, 31], [[26, 28, 31]]⟩,
  ⟨[(1, 3)], 2, [32, 41], [[40, 41, 44], [31, 32, 44]]⟩,
  ⟨[(3, 4)], 1, [30, 33], [[30, 32, 33]]⟩,
  ⟨[], 1, [3], [[1, 3, 33]]⟩,
  ⟨[(3, 4)], 2, [2], [[2, 3, 41]]⟩,
  ⟨[], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(2, 4)], 2, [4, 7], [[4, 5, 8], [7, 8, 34]]⟩,
  ⟨[], 1, [9, 37], [[7, 9, 37]]⟩,
  ⟨[(5, 6)], 1, [6, 11], [[6, 9, 11]]⟩,
  ⟨[(5, 7)], 1, [36, 45], [[36, 37, 45]]⟩,
  ⟨[(5, 7)], 2, [12, 46], [[45, 46, 47], [11, 12, 47]]⟩,
  ⟨[(0, 7), (5, 8)], 2, [29], [[27, 29, 36]]⟩,
  ⟨[(5, 7)], 1, [42, 43], [[42, 43, 46]]⟩,
  ⟨[(7, 8)], 1, [38, 39], [[38, 39, 42]]⟩,
  ⟨[(5, 8)], 2, [23, 24], [[24, 25, 39], [23, 25, 29]]⟩,
  ⟨[(0, 9)], 1, [10, 14], [[10, 12, 14]]⟩,
  ⟨[(7, 9)], 2, [13, 16], [[16, 17, 43], [13, 14, 17]]⟩,
  ⟨[(5, 9)], 2, [15, 19], [[15, 16, 20], [19, 20, 38]]⟩,
  ⟨[(0, 9)], 2, [18, 21], [[18, 19, 22], [21, 22, 24]]⟩,
  ⟨[(0, 2), (1, 4), (2, 6), (3, 7), (4, 5), (5, 6), (6, 9), (7, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[145, 566353, 4, 74833, 279225425, 35955793, 8, 529, 4177],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [19], [], [], [17, 19], [], [], [15], [], [], [6], [], [], [5, 6], [], [], [2], [], [0], [], [0, 1], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], [], [8], [], [25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27], [17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 27], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16], [16], [2, 3], [0, 1, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 26, 27], [20], [0, 1, 2, 3, 7, 9], [4, 5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 15], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10], [13, 15]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2856


open D2856
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2856
namespace Bench.D2857
namespace D2857
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 12), (0, 14), (0, 17), (1, 2), (1, 14), (2, 3), (2, 14), (2, 18), (3, 4), (3, 18), (4, 5), (4, 16), (4, 18), (5, 6), (5, 12), (5, 16), (5, 19), (6, 7), (6, 19), (6, 20), (7, 8), (7, 20), (8, 9), (8, 15), (8, 20), (9, 10), (9, 13), (9, 15), (10, 11), (10, 13), (11, 13), (11, 17), (12, 14), (12, 16), (12, 17), (12, 19), (13, 15), (13, 17), (14, 16), (14, 18), (15, 17), (15, 20), (16, 18), (17, 19), (17, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [40, 41, 44], [[40, 41, 44]]⟩,
  ⟨[(1, 2)], 1, [8, 9], [[8, 9, 41]]⟩,
  ⟨[], 1, [7, 11], [[7, 9, 11]]⟩,
  ⟨[(1, 3)], 2, [10, 13], [[10, 11, 14], [13, 14, 44]]⟩,
  ⟨[(0, 4)], 1, [34, 35], [[34, 35, 40]]⟩,
  ⟨[], 1, [16, 17], [[16, 17, 35]]⟩,
  ⟨[(5, 6)], 1, [18, 37], [[16, 18, 37]]⟩,
  ⟨[(6, 7)], 1, [15, 20], [[15, 18, 20]]⟩,
  ⟨[], 1, [21, 47], [[20, 21, 47]]⟩,
  ⟨[(6, 8)], 2, [36, 46], [[36, 37, 45], [45, 46, 47]]⟩,
  ⟨[(0, 8), (5, 9)], 2, [12], [[12, 13, 17]]⟩,
  ⟨[(0, 7), (4, 8)], 2, [3, 4], [[2, 4, 36], [2, 3, 34]]⟩,
  ⟨[(2, 8)], 2, [0, 5], [[0, 3, 6], [5, 6, 8]]⟩,
  ⟨[(2, 8)], 1, [33], [[1, 4, 33]]⟩,
  ⟨[], 1, [32, 39], [[32, 33, 39]]⟩,
  ⟨[(5, 8)], 2, [38, 43], [[38, 39, 42], [42, 43, 46]]⟩,
  ⟨[(5, 9)], 1, [30, 31], [[30, 31, 32]]⟩,
  ⟨[(8, 9)], 2, [27, 29], [[27, 28, 31], [28, 29, 38]]⟩,
  ⟨[(5, 9)], 2, [24, 26], [[24, 25, 29], [25, 26, 43]]⟩,
  ⟨[(6, 9)], 2, [19, 22], [[19, 21, 23], [22, 23, 26]]⟩,
  ⟨[(0, 7), (1, 2), (5, 7), (6, 9), (7, 10), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 289969313, 8, 38311073, 9377, 16, 545, 267425, 2135201],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [11], [], [11, 12], [], [], [25], [], [], [23, 25], [], [11, 12, 14, 15, 21, 22, 23, 24, 25, 26, 27], [15], [], [], [19], [], [], [0], [], [], [0, 1], [], [], [2], [], [4], [4, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [14], [11, 12, 14, 22, 23, 24, 25, 26, 27], [13], [11, 12, 14, 15, 20, 21, 22, 23, 24, 25, 26, 27], [2, 5], [0, 1, 2, 3, 5, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [11, 12, 23, 24, 25, 26, 27], [11, 12, 26], [0, 1, 3, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 3], [23, 24, 25], [11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27], [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [18, 19]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2857


open D2857
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2857
namespace Bench.D2864
namespace D2864
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 12), (1, 2), (1, 12), (1, 13), (2, 3), (2, 13), (3, 4), (3, 13), (3, 14), (4, 5), (4, 14), (5, 6), (5, 14), (5, 15), (5, 16), (6, 7), (6, 16), (7, 8), (7, 16), (7, 17), (8, 9), (8, 17), (9, 10), (9, 17), (9, 18), (9, 19), (10, 11), (10, 19), (11, 12), (11, 19), (12, 13), (12, 18), (12, 19), (13, 14), (13, 18), (14, 15), (14, 18), (15, 16), (15, 17), (15, 18), (16, 17), (17, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [24, 27, 29], [[24, 27, 29]]⟩,
  ⟨[], 1, [28, 31], [[28, 29, 31]]⟩,
  ⟨[], 1, [30, 34], [[30, 31, 34]]⟩,
  ⟨[(1, 3)], 2, [26, 33], [[26, 27, 44], [33, 34, 44]]⟩,
  ⟨[(1, 4)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(1, 4)], 1, [32, 36], [[32, 33, 36]]⟩,
  ⟨[(1, 5)], 2, [0, 5], [[4, 5, 32], [0, 2, 4]]⟩,
  ⟨[(1, 5)], 1, [35, 38], [[35, 36, 38]]⟩,
  ⟨[(3, 6)], 1, [25, 43], [[25, 26, 43]]⟩,
  ⟨[(3, 6)], 2, [37, 40], [[37, 38, 41], [40, 41, 43]]⟩,
  ⟨[(6, 7)], 1, [14, 15], [[14, 15, 37]]⟩,
  ⟨[(6, 7)], 2, [16, 42], [[39, 40, 42], [15, 16, 39]]⟩,
  ⟨[], 1, [20, 21], [[20, 21, 42]]⟩,
  ⟨[(7, 9)], 2, [13, 17], [[17, 18, 20], [13, 16, 18]]⟩,
  ⟨[(5, 9)], 1, [9, 10], [[9, 10, 35]]⟩,
  ⟨[(1, 10)], 2, [3, 6], [[6, 7, 9], [3, 5, 7]]⟩,
  ⟨[(1, 9), (6, 10)], 2, [8, 11], [[11, 12, 14], [8, 10, 12]]⟩,
  ⟨[(3, 9), (7, 10)], 2, [19, 22], [[22, 23, 25], [19, 21, 23]]⟩,
  ⟨[(0, 4), (2, 6), (4, 7), (5, 8), (6, 8), (7, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 33, 1097, 35145, 67913, 2238793, 71969097, 139077961],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [18], [], [], [5], [], [4, 5], [], [], [3], [], [2, 3], [], [], [], [8], [], [7, 8], [], [], [1], [], [0, 1], [], [], [], [25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25], [24, 25], [17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22], [4, 5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], [2, 3, 12], [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15], [11], [7, 8, 9, 10, 11], [0, 1, 7, 8, 9, 10, 11, 14, 15], [7, 8, 9], [0, 1, 15], [21]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2864


open D2864
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2864
noncomputable def D1864seed1_0 := weave 18 Bench.D1864.init Bench.D2590.init
noncomputable def D1864seed1_1 := weave 18 Bench.D2633.init Bench.D2635.init
noncomputable def D1864seed1_2 := weave 18 Bench.D2636.init Bench.D2856.init
noncomputable def D1864seed1_3 := weave 18 Bench.D2857.init Bench.D2864.init
noncomputable def D1864seed2_0 := weave 19 D1864seed1_0 D1864seed1_1
noncomputable def D1864seed2_1 := weave 19 D1864seed1_2 D1864seed1_3
noncomputable def D1864seed3_0 := weave 20 D1864seed2_0 D1864seed2_1
theorem D1864v0 : Verified Wide12x3.dims Wide12x3.wires D1864seed3_0 0 D1864seed3_0 := start _ _ _
theorem D1864ck11 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 11 D1864seed3_0 = true := by decide +kernel
theorem D1864v11 : Verified Wide12x3.dims Wide12x3.wires D1864seed3_0 11 (validMask Wide12x3.dims) := chunk_verified (n:=11) Wide12x3.good Wide12x3.perm D1864v0 D1864ck11
theorem D1864split3_0 : Full Wide12x2.dims Wide12x2.wires D1864seed2_0 11 ∧ Full Wide12x2.dims Wide12x2.wires D1864seed2_1 11 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D1864v11
theorem D1864split2_0 : Full Wide12x1.dims Wide12x1.wires D1864seed1_0 11 ∧ Full Wide12x1.dims Wide12x1.wires D1864seed1_1 11 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D1864split3_0.1
theorem D1864split2_1 : Full Wide12x1.dims Wide12x1.wires D1864seed1_2 11 ∧ Full Wide12x1.dims Wide12x1.wires D1864seed1_3 11 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D1864split3_0.2
theorem D1864split1_0 : Full gs net Bench.D1864.init 11 ∧ Full gs net Bench.D2590.init 11 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1864split2_0.1
theorem D1864split1_1 : Full gs net Bench.D2633.init 11 ∧ Full gs net Bench.D2635.init 11 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1864split2_0.2
theorem D1864split1_2 : Full gs net Bench.D2636.init 11 ∧ Full gs net Bench.D2856.init 11 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1864split2_1.1
theorem D1864split1_3 : Full gs net Bench.D2857.init 11 ∧ Full gs net Bench.D2864.init 11 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1864split2_1.2
theorem Bench.D1864.result : Certified Bench.D1864.D1864.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1864.program_ok routing D1864split1_0.1
#print axioms Bench.D1864.result
theorem Bench.D2590.result : Certified Bench.D2590.D2590.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2590.program_ok routing D1864split1_0.2
#print axioms Bench.D2590.result
theorem Bench.D2633.result : Certified Bench.D2633.D2633.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2633.program_ok routing D1864split1_1.1
#print axioms Bench.D2633.result
theorem Bench.D2635.result : Certified Bench.D2635.D2635.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2635.program_ok routing D1864split1_1.2
#print axioms Bench.D2635.result
theorem Bench.D2636.result : Certified Bench.D2636.D2636.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2636.program_ok routing D1864split1_2.1
#print axioms Bench.D2636.result
theorem Bench.D2856.result : Certified Bench.D2856.D2856.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2856.program_ok routing D1864split1_2.2
#print axioms Bench.D2856.result
theorem Bench.D2857.result : Certified Bench.D2857.D2857.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2857.program_ok routing D1864split1_3.1
#print axioms Bench.D2857.result
theorem Bench.D2864.result : Certified Bench.D2864.D2864.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2864.program_ok routing D1864split1_3.2
#print axioms Bench.D2864.result
