import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D1692
namespace D1692
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 18), (1, 19), (2, 3), (2, 19), (3, 4), (3, 16), (3, 19), (4, 5), (4, 14), (4, 16), (5, 6), (5, 14), (6, 7), (6, 13), (6, 14), (7, 8), (7, 13), (8, 9), (8, 12), (8, 13), (9, 10), (9, 12), (10, 11), (10, 12), (10, 17), (10, 20), (11, 18), (11, 20), (12, 13), (12, 17), (13, 14), (13, 15), (13, 16), (13, 17), (14, 16), (15, 16), (15, 17), (15, 18), (15, 19), (15, 20), (16, 19), (17, 20), (18, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [27, 28, 33], [[27, 28, 33]]⟩,
  ⟨[(1, 2)], 1, [29, 45], [[28, 29, 45]]⟩,
  ⟨[], 1, [40, 43], [[40, 43, 45]]⟩,
  ⟨[(1, 4)], 2, [32, 35], [[32, 33, 37], [35, 37, 40]]⟩,
  ⟨[(1, 4)], 1, [41, 47], [[41, 43, 47]]⟩,
  ⟨[(2, 4)], 2, [26, 30], [[30, 31, 47], [26, 29, 31]]⟩,
  ⟨[(3, 5)], 1, [22, 23], [[22, 23, 32]]⟩,
  ⟨[(0, 6)], 2, [21, 24], [[24, 25, 27], [21, 22, 25]]⟩,
  ⟨[(2, 6)], 1, [42, 46], [[41, 42, 46]]⟩,
  ⟨[(1, 7)], 2, [36, 44], [[35, 36, 39], [39, 42, 44]]⟩,
  ⟨[(3, 7)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(1, 6)], 2, [0, 5], [[4, 5, 46], [0, 2, 4]]⟩,
  ⟨[(3, 7)], 1, [9, 10], [[9, 10, 44]]⟩,
  ⟨[(3, 7)], 2, [3, 6], [[6, 7, 10], [3, 5, 7]]⟩,
  ⟨[(3, 8)], 1, [8, 13], [[8, 9, 13]]⟩,
  ⟨[(1, 8)], 2, [12, 34], [[12, 13, 38], [34, 36, 38]]⟩,
  ⟨[], 1, [17, 18], [[17, 18, 34]]⟩,
  ⟨[(0, 10)], 2, [16, 19], [[16, 17, 20], [19, 20, 23]]⟩,
  ⟨[(0, 9), (8, 10)], 2, [11, 14], [[11, 12, 15], [14, 15, 18]]⟩,
  ⟨[(0, 6), (1, 7), (2, 3), (3, 7), (4, 9), (5, 10), (7, 8), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4802889, 149833, 4425, 34359888201, 585, 287918409, 4, 33, 556353865],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [12], [], [], [9], [], [], [8, 9], [], [], [7], [], [0], [], [], [0, 1], [], [2], [], [], [2, 3], [], [18], [], [17, 18], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [21], [2, 3, 19], [17, 18, 27], [0, 1, 4], [], [0, 1, 4, 5, 6, 7], [2, 3, 17, 18, 19, 23, 27], [5, 7], [0, 1, 4, 5, 6, 7, 14], [2, 3, 17, 18, 19, 23, 24, 27], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16], [0, 1, 4, 5, 6, 7, 8, 9, 10, 14, 15], [2, 3, 17, 18, 19, 23, 24, 25, 26, 27], [8, 9, 10], [26], [11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1692


open D1692
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1692
namespace Bench.D1694
namespace D1694
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 19), (1, 20), (2, 3), (2, 17), (2, 18), (2, 19), (3, 4), (3, 12), (3, 18), (4, 5), (4, 12), (5, 6), (5, 12), (5, 13), (6, 7), (6, 13), (7, 8), (7, 13), (7, 16), (8, 9), (8, 16), (9, 10), (9, 15), (9, 16), (10, 11), (10, 15), (11, 15), (11, 20), (12, 13), (12, 14), (12, 18), (13, 14), (13, 16), (14, 15), (14, 16), (14, 17), (14, 18), (15, 16), (15, 17), (15, 19), (15, 20), (17, 18), (17, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [42, 43, 46], [[42, 43, 46]]⟩,
  ⟨[(0, 2)], 1, [37, 39], [[37, 39, 42]]⟩,
  ⟨[(0, 3)], 1, [7, 9], [[7, 9, 46]]⟩,
  ⟨[(0, 4)], 2, [8, 40], [[39, 40, 45], [7, 8, 45]]⟩,
  ⟨[(1, 4)], 1, [44, 47], [[43, 44, 47]]⟩,
  ⟨[(0, 4)], 2, [3, 5], [[3, 4, 9], [4, 5, 47]]⟩,
  ⟨[(2, 5)], 1, [38, 41], [[37, 38, 41]]⟩,
  ⟨[(5, 6)], 1, [35, 36], [[35, 36, 38]]⟩,
  ⟨[(1, 7)], 2, [32, 34], [[33, 34, 40], [32, 33, 35]]⟩,
  ⟨[(0, 7)], 1, [30, 31], [[30, 31, 44]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(2, 7)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(2, 7)], 1, [28, 29], [[28, 29, 30]]⟩,
  ⟨[(5, 7)], 2, [25, 27], [[25, 26, 29], [26, 27, 41]]⟩,
  ⟨[(0, 7), (3, 8)], 2, [6, 11], [[6, 8, 12], [11, 12, 34]]⟩,
  ⟨[(3, 8)], 1, [23, 24], [[23, 24, 27]]⟩,
  ⟨[(1, 8)], 2, [20, 21], [[21, 22, 36], [20, 22, 24]]⟩,
  ⟨[(3, 9)], 1, [10, 14], [[10, 11, 14]]⟩,
  ⟨[(6, 9)], 2, [13, 17], [[13, 14, 16], [16, 17, 32]]⟩,
  ⟨[(3, 9)], 2, [15, 18], [[18, 19, 21], [15, 17, 19]]⟩,
  ⟨[(0, 2), (1, 4), (2, 7), (3, 6), (4, 6), (5, 9), (6, 10), (7, 8), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2121, 140361, 8589936713, 76850249, 4498505, 137, 265, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [13], [], [], [], [20], [], [], [8], [], [4], [], [2, 4], [], [], [1], [], [0, 1], [], [], [6], [], [], [6, 7], [], [10], [10, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 4], [], [8, 9], [2, 3, 4, 17], [0, 1, 5], [0, 1, 2, 3, 4, 5, 6, 7, 11, 17, 18, 19], [0, 1, 2, 3, 4, 5, 17, 18], [8, 9, 16, 23, 24], [8, 9, 16], [6, 7, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 16, 17, 18, 19, 23, 24, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [24], [20, 25], [13, 21]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1694


open D1694
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1694
namespace Bench.D1700
namespace D1700
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 15), (1, 20), (2, 3), (2, 15), (2, 16), (3, 4), (3, 16), (4, 5), (4, 14), (4, 16), (5, 6), (5, 14), (6, 7), (6, 13), (6, 14), (7, 8), (7, 13), (8, 9), (8, 12), (8, 13), (9, 10), (9, 12), (9, 18), (10, 11), (10, 17), (10, 18), (11, 17), (11, 20), (12, 13), (12, 14), (12, 18), (12, 19), (13, 14), (14, 15), (14, 16), (14, 19), (15, 16), (15, 19), (15, 20), (17, 18), (17, 19), (17, 20), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [41, 42, 47], [[41, 42, 47]]⟩,
  ⟨[(0, 2)], 1, [37, 39], [[37, 39, 41]]⟩,
  ⟨[(1, 3)], 1, [4, 5], [[4, 5, 42]]⟩,
  ⟨[(2, 4)], 1, [38, 40], [[37, 38, 40]]⟩,
  ⟨[(3, 4)], 2, [3, 8], [[3, 4, 7], [7, 8, 40]]⟩,
  ⟨[(0, 5)], 1, [44, 45], [[44, 45, 47]]⟩,
  ⟨[(5, 6)], 1, [43, 46], [[43, 44, 46]]⟩,
  ⟨[(1, 6)], 2, [33, 34], [[33, 35, 39], [34, 35, 46]]⟩,
  ⟨[(1, 7)], 1, [28, 29], [[28, 29, 43]]⟩,
  ⟨[(1, 7)], 2, [24, 25], [[24, 26, 29], [25, 26, 34]]⟩,
  ⟨[(2, 8)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(5, 8)], 2, [30], [[30, 31, 45]]⟩,
  ⟨[(2, 8)], 1, [21, 22], [[21, 22, 25]]⟩,
  ⟨[(6, 8)], 2, [23, 36], [[22, 23, 32], [32, 33, 36]]⟩,
  ⟨[(1, 8), (2, 9)], 2, [27], [[27, 28, 30]]⟩,
  ⟨[(0, 8)], 1, [6, 10], [[6, 8, 10]]⟩,
  ⟨[(3, 8)], 2, [9, 12], [[9, 10, 13], [12, 13, 38]]⟩,
  ⟨[(2, 9)], 1, [17, 18], [[17, 18, 36]]⟩,
  ⟨[(2, 9)], 2, [11, 14], [[11, 12, 15], [14, 15, 18]]⟩,
  ⟨[(1, 9), (2, 10)], 2, [16, 19], [[19, 20, 23], [16, 17, 20]]⟩,
  ⟨[(0, 5), (1, 4), (2, 3), (3, 8), (5, 8), (6, 9), (7, 10), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4803145, 150089, 4681, 17, 265, 287918665, 69814857, 34364541513, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [14], [], [22], [], [], [7], [], [], [5, 7], [], [2], [], [], [2, 3], [], [1], [], [], [0, 1], [], [11], [], [], [], [15], [8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 9], [0, 1, 2, 3, 4, 9, 10], [11, 16], [], [2, 3, 4], [5, 6, 7, 22, 23, 24], [5, 6, 7], [0, 1, 2, 3, 4, 9, 10, 18], [22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 18, 22, 23, 24, 26], [14, 25], [15, 17], [11, 15, 16, 17, 19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [11, 16, 19], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 14, 18, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1700


open D1700
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1700
namespace Bench.D1728
namespace D1728
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 20), (1, 21), (2, 3), (2, 20), (3, 4), (3, 13), (3, 20), (4, 5), (4, 13), (5, 6), (5, 13), (5, 16), (6, 7), (6, 14), (6, 16), (7, 8), (7, 14), (8, 9), (8, 12), (8, 14), (9, 10), (9, 12), (10, 11), (10, 12), (10, 15), (10, 18), (10, 19), (11, 19), (11, 21), (12, 14), (12, 15), (13, 15), (13, 16), (13, 17), (13, 18), (13, 20), (14, 15), (14, 16), (15, 16), (15, 18), (17, 18), (17, 19), (17, 20), (17, 21), (18, 19), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [44, 45, 48], [[44, 45, 48]]⟩,
  ⟨[], 1, [29, 30], [[29, 30, 48]]⟩,
  ⟨[], 1, [26, 31], [[26, 30, 31]]⟩,
  ⟨[(1, 3)], 2, [32, 47], [[31, 32, 49], [45, 47, 49]]⟩,
  ⟨[(0, 4)], 1, [37, 38], [[37, 38, 44]]⟩,
  ⟨[(0, 5)], 2, [39, 50], [[37, 39, 46], [46, 47, 50]]⟩,
  ⟨[(3, 5)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(3, 4)], 2, [0, 4], [[4, 5, 50], [0, 2, 5]]⟩,
  ⟨[(0, 4), (2, 5)], 2, [28, 35], [[28, 29, 43], [35, 38, 43]]⟩,
  ⟨[], 1, [36, 42], [[35, 36, 42]]⟩,
  ⟨[], 1, [40, 41], [[40, 41, 42]]⟩,
  ⟨[(4, 7)], 2, [27, 33], [[33, 34, 40], [27, 28, 34]]⟩,
  ⟨[(5, 7)], 1, [14, 15], [[14, 15, 36]]⟩,
  ⟨[(4, 7)], 2, [13, 17], [[13, 15, 18], [17, 18, 41]]⟩,
  ⟨[(3, 8)], 1, [9, 10], [[9, 10, 39]]⟩,
  ⟨[(4, 9)], 2, [8, 11], [[8, 9, 12], [11, 12, 14]]⟩,
  ⟨[(2, 8), (4, 9)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(5, 9)], 1, [22, 23], [[22, 23, 33]]⟩,
  ⟨[(3, 9)], 2, [16, 19], [[16, 17, 20], [19, 20, 23]]⟩,
  ⟨[(3, 9), (6, 10)], 2, [21, 24], [[21, 22, 25], [24, 25, 27]]⟩,
  ⟨[(1, 8), (2, 5), (3, 5), (5, 7), (6, 7), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4794697, 585, 141641, 287910217, 35145, 137438954057, 556345673, 1093216585, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [20], [], [5], [], [], [5, 6], [], [7], [], [7, 8], [], [], [], [10], [], [2], [], [], [2, 3], [], [0], [], [0, 1], [], [], [], [27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29], [2, 3, 4], [0, 1, 14], [0, 1, 2, 3, 4, 7, 8, 10, 11, 12, 13, 14, 15, 16], [7, 8, 12], [], [0, 1, 2, 3, 4, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18], [5, 6, 9], [0, 1, 2, 3, 4, 13, 14], [10, 11], [0, 1, 2, 3, 4, 10, 11, 13, 14, 15], [17], [0, 1, 2, 3, 4, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 24], [0, 1, 2, 3, 4, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 24, 28, 29], [5, 6, 9, 22], [5, 6, 9, 19, 20, 22, 23], [28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 28, 29], [19, 20]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1728


open D1728
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1728
namespace Bench.D1729
namespace D1729
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 19), (1, 21), (2, 3), (2, 13), (2, 19), (3, 4), (3, 13), (4, 5), (4, 13), (4, 20), (5, 6), (5, 20), (6, 7), (6, 12), (6, 16), (6, 20), (7, 8), (7, 16), (8, 9), (8, 16), (8, 18), (9, 10), (9, 14), (9, 17), (9, 18), (10, 11), (10, 17), (11, 17), (11, 21), (12, 13), (12, 15), (12, 16), (12, 19), (12, 20), (13, 19), (13, 20), (14, 15), (14, 17), (14, 18), (14, 19), (15, 16), (15, 18), (15, 19), (16, 18), (17, 19), (17, 21), (19, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [40, 42, 45], [[40, 42, 45]]⟩,
  ⟨[(1, 2)], 1, [26, 28], [[26, 28, 42]]⟩,
  ⟨[(0, 3)], 1, [43, 46], [[40, 43, 46]]⟩,
  ⟨[(2, 4)], 2, [27, 48], [[41, 43, 48], [26, 27, 41]]⟩,
  ⟨[(1, 4)], 1, [44, 47], [[44, 45, 47]]⟩,
  ⟨[(2, 5)], 2, [35, 36], [[34, 36, 46], [34, 35, 44]]⟩,
  ⟨[(0, 4), (2, 5)], 2, [22, 23], [[22, 24, 28], [23, 24, 47]]⟩,
  ⟨[(0, 5)], 1, [17, 18], [[17, 18, 35]]⟩,
  ⟨[(2, 6)], 1, [33, 38], [[33, 36, 38]]⟩,
  ⟨[(5, 7)], 2, [19, 39], [[33, 37, 39], [17, 19, 37]]⟩,
  ⟨[(1, 7)], 1, [49, 50], [[48, 49, 50]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 50]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [32], [[1, 2, 32]]⟩,
  ⟨[(7, 9)], 2, [31], [[31, 32, 49]]⟩,
  ⟨[(3, 8)], 2, [25, 29], [[29, 30, 31], [25, 27, 30]]⟩,
  ⟨[(3, 8), (5, 9)], 2, [3, 7], [[3, 4, 8], [7, 8, 38]]⟩,
  ⟨[(0, 8), (2, 9)], 2, [16, 20], [[16, 18, 21], [20, 21, 23]]⟩,
  ⟨[(6, 9)], 1, [14, 15], [[14, 15, 19]]⟩,
  ⟨[(1, 9)], 2, [11, 12], [[12, 13, 39], [11, 13, 15]]⟩,
  ⟨[(2, 9)], 2, [6, 9], [[9, 10, 12], [6, 7, 10]]⟩,
  ⟨[(0, 7), (1, 7), (2, 9), (3, 10), (4, 9), (5, 7), (6, 8), (7, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[150089, 137, 72436297, 17180019273, 281161, 139545161, 17910345, 17, 8777, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [13], [], [], [7], [], [1], [], [0, 1], [], [], [3], [], [], [], [3, 4], [], [5], [], [5, 6], [], [], [], [], [20], [], [10], [9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 16, 17], [], [19], [0, 1, 2, 3, 4, 7, 8, 16, 17, 18], [3, 4, 17], [7, 8], [0, 1, 2], [5, 6, 19, 20, 21, 23, 24, 28, 29], [26], [20, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29], [19, 23], [5, 6, 19, 21, 23, 24], [0, 1, 2, 3, 4, 7, 8, 16, 17, 18, 22], [5, 6, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [13, 14]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1729


open D1729
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1729
namespace Bench.D1742
namespace D1742
noncomputable def patch : Patch := ⟨12, 11, [(0, 1), (0, 11), (0, 13), (1, 2), (1, 13), (1, 17), (1, 18), (2, 3), (2, 18), (2, 19), (3, 4), (3, 19), (3, 21), (4, 5), (4, 21), (5, 6), (5, 16), (5, 21), (6, 7), (6, 16), (7, 8), (7, 15), (7, 16), (7, 17), (8, 9), (8, 15), (9, 10), (9, 12), (9, 15), (10, 11), (10, 12), (10, 22), (11, 13), (11, 22), (12, 14), (12, 15), (12, 22), (13, 14), (13, 17), (13, 22), (14, 15), (14, 17), (14, 22), (15, 17), (16, 17), (16, 20), (16, 21), (17, 18), (17, 20), (18, 19), (18, 20), (19, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [27, 28, 35], [[27, 28, 35]]⟩,
  ⟨[(0, 2)], 1, [26, 30], [[26, 27, 30]]⟩,
  ⟨[(0, 3)], 1, [34, 40], [[34, 35, 40]]⟩,
  ⟨[(0, 4)], 2, [31, 42], [[34, 36, 42], [30, 31, 36]]⟩,
  ⟨[(3, 4)], 1, [29, 33], [[29, 31, 33]]⟩,
  ⟨[(3, 4)], 2, [32, 37], [[32, 33, 39], [37, 39, 42]]⟩,
  ⟨[(0, 4)], 2, [38, 43], [[40, 41, 43], [37, 38, 41]]⟩,
  ⟨[], 1, [21, 23], [[21, 23, 43]]⟩,
  ⟨[], 1, [22, 44], [[22, 23, 44]]⟩,
  ⟨[], 1, [45, 48], [[44, 45, 48]]⟩,
  ⟨[], 1, [47, 50], [[47, 48, 50]]⟩,
  ⟨[(4, 9)], 2, [4, 6], [[5, 6, 47], [4, 5, 38]]⟩,
  ⟨[(1, 8), (5, 9)], 2, [20, 24], [[24, 25, 28], [20, 21, 25]]⟩,
  ⟨[(0, 9)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(1, 8)], 2, [0], [[0, 2, 4]]⟩,
  ⟨[(4, 8)], 1, [49, 51], [[49, 50, 51]]⟩,
  ⟨[(5, 9)], 2, [3, 9], [[3, 6, 8], [8, 9, 49]]⟩,
  ⟨[(5, 9)], 1, [52, 53], [[51, 52, 53]]⟩,
  ⟨[(5, 10)], 2, [7, 12], [[11, 12, 52], [7, 9, 11]]⟩,
  ⟨[(5, 9), (7, 10)], 2, [46], [[45, 46, 53]]⟩,
  ⟨[], 1, [16, 17], [[16, 17, 46]]⟩,
  ⟨[(7, 9)], 2, [10, 13], [[13, 14, 17], [10, 12, 14]]⟩,
  ⟨[(6, 9), (7, 10)], 2, [15, 18], [[15, 16, 19], [18, 19, 22]]⟩,
  ⟨[(0, 4), (1, 8), (2, 5), (3, 6), (4, 7), (5, 9), (6, 10), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[152347785, 4, 17332216969, 2401417, 74889, 33, 65, 521, 35184372163721, 4233, 2232722569],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [], [], [12], [], [], [], [9], [], [], [7], [], [], [3], [], [], [2, 3], [], [0], [], [], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 18, 19, 20], [], [15], [], [], [14, 15], [], [30], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [26], [], [14, 15, 31], [28, 30], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 29, 31], [12, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 29, 30, 31], [14, 15, 29, 31], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 18, 19, 20, 21, 22, 29, 31], [27, 28, 30], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 18, 19, 20, 21], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 18, 19], [], [2, 3, 4], [16], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 18], [9, 10], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [2, 3, 4, 5, 6, 7, 8], [6, 7], [2, 3, 4, 5]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1742


open D1742
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1742
namespace Bench.D1942
namespace D1942
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 14), (1, 15), (1, 19), (1, 21), (2, 3), (2, 12), (2, 19), (3, 4), (3, 12), (3, 20), (4, 5), (4, 20), (5, 6), (5, 17), (5, 20), (6, 7), (6, 17), (7, 8), (7, 17), (7, 18), (8, 9), (8, 18), (9, 10), (9, 16), (9, 18), (10, 11), (10, 16), (11, 16), (11, 21), (12, 13), (12, 17), (12, 19), (12, 20), (13, 14), (13, 17), (13, 18), (13, 19), (14, 15), (14, 18), (14, 19), (15, 16), (15, 18), (15, 21), (16, 18), (16, 21), (17, 18), (17, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 6, 10], [[3, 6, 10]]⟩,
  ⟨[(1, 2)], 1, [4, 43], [[4, 6, 43]]⟩,
  ⟨[], 1, [37, 40], [[37, 40, 43]]⟩,
  ⟨[(1, 3)], 2, [9, 33], [[33, 35, 40], [9, 10, 35]]⟩,
  ⟨[(1, 4)], 1, [39, 42], [[37, 39, 42]]⟩,
  ⟨[(1, 5)], 2, [34, 49], [[33, 34, 38], [38, 39, 49]]⟩,
  ⟨[(1, 4), (2, 5)], 2, [5, 45], [[4, 5, 41], [41, 42, 45]]⟩,
  ⟨[(4, 5)], 1, [7, 46], [[5, 7, 46]]⟩,
  ⟨[(5, 6)], 1, [0, 2], [[0, 2, 7]]⟩,
  ⟨[], 1, [32], [[1, 2, 32]]⟩,
  ⟨[(5, 6)], 2, [31, 44], [[31, 32, 48], [44, 46, 48]]⟩,
  ⟨[(4, 6)], 2, [47], [[44, 45, 47]]⟩,
  ⟨[(3, 6)], 1, [8, 12], [[8, 9, 12]]⟩,
  ⟨[(1, 6)], 2, [13, 50], [[12, 13, 36], [34, 36, 50]]⟩,
  ⟨[(4, 7)], 1, [29, 30], [[29, 30, 31]]⟩,
  ⟨[(3, 7)], 2, [26, 28], [[26, 27, 30], [27, 28, 47]]⟩,
  ⟨[(4, 8)], 1, [17, 18], [[17, 18, 50]]⟩,
  ⟨[(6, 8)], 2, [11, 14], [[11, 13, 15], [14, 15, 18]]⟩,
  ⟨[(4, 9)], 1, [24, 25], [[24, 25, 28]]⟩,
  ⟨[(2, 9)], 2, [21, 22], [[21, 23, 25], [22, 23, 49]]⟩,
  ⟨[(6, 9)], 2, [16, 19], [[16, 17, 20], [19, 20, 22]]⟩,
  ⟨[(0, 5), (1, 5), (2, 5), (3, 8), (5, 9), (6, 10), (7, 10), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[521, 8589935113, 17, 33, 153700617, 149769, 8997129, 65, 8457, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [], [18], [], [], [29], [], [13], [], [], [5], [], [], [5, 6], [], [0], [], [0, 1], [], [], [2], [], [], [2, 4], [], [8], [8, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [5, 6, 7, 11, 12, 13], [26, 29], [11, 13], [25, 26, 27, 28, 29], [5, 6, 7, 11, 12, 13, 22], [0, 1, 3, 5, 6, 7, 11, 12, 13, 22, 23], [25, 26, 29], [20], [0, 1, 3, 5, 6, 7, 11, 12, 13, 22, 23, 24, 25, 26, 27, 28, 29], [28], [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 3, 5, 6, 7, 11, 12, 13, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [18, 19], [2, 4, 9], [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 3], [5, 6, 7]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1942


open D1942
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1942
namespace Bench.D1944
namespace D1944
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 15), (1, 20), (2, 3), (2, 15), (3, 4), (3, 15), (3, 17), (4, 5), (4, 17), (5, 6), (5, 16), (5, 17), (6, 7), (6, 16), (6, 18), (7, 8), (7, 18), (8, 9), (8, 18), (8, 21), (9, 10), (9, 21), (10, 11), (10, 12), (10, 13), (10, 19), (10, 21), (11, 19), (11, 20), (12, 13), (12, 16), (12, 18), (12, 21), (13, 14), (13, 16), (13, 19), (14, 15), (14, 16), (14, 19), (14, 20), (15, 16), (15, 17), (15, 20), (16, 17), (16, 18), (18, 21), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [37, 38, 41], [[37, 38, 41]]⟩,
  ⟨[(0, 2)], 1, [39, 42], [[37, 39, 42]]⟩,
  ⟨[(2, 3)], 1, [28, 29], [[28, 29, 39]]⟩,
  ⟨[(1, 4)], 2, [27, 34], [[33, 34, 38], [27, 28, 33]]⟩,
  ⟨[(2, 4)], 1, [43, 50], [[42, 43, 50]]⟩,
  ⟨[(1, 4)], 2, [26, 32], [[31, 32, 50], [26, 29, 31]]⟩,
  ⟨[(2, 5)], 1, [35, 48], [[34, 35, 48]]⟩,
  ⟨[(3, 6)], 2, [30, 49], [[35, 36, 49], [27, 30, 36]]⟩,
  ⟨[(5, 6)], 1, [24, 25], [[24, 25, 30]]⟩,
  ⟨[(5, 6)], 2, [21, 22], [[22, 23, 49], [21, 23, 25]]⟩,
  ⟨[(0, 6), (1, 7)], 2, [44, 46], [[40, 41, 44], [40, 43, 46]]⟩,
  ⟨[(2, 7)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(2, 6)], 2, [0, 4], [[0, 2, 5], [4, 5, 46]]⟩,
  ⟨[(2, 7)], 1, [45, 47], [[44, 45, 47]]⟩,
  ⟨[(3, 8)], 1, [17, 18], [[17, 18, 48]]⟩,
  ⟨[(3, 9)], 2, [13, 15], [[13, 14, 17], [14, 15, 47]]⟩,
  ⟨[(1, 8), (3, 9)], 2, [16, 19], [[16, 18, 20], [19, 20, 22]]⟩,
  ⟨[(7, 9)], 1, [9, 10], [[9, 10, 45]]⟩,
  ⟨[(3, 9)], 2, [8, 11], [[8, 10, 12], [11, 12, 15]]⟩,
  ⟨[(2, 9), (3, 10)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(0, 6), (1, 9), (2, 10), (3, 10), (4, 10), (5, 9), (6, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[153692489, 287910217, 137726863689, 17, 18761, 1097, 272713, 556345673, 4, 8989001],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [11], [], [0], [], [0, 1], [], [], [2], [], [], [2, 3], [], [7], [], [], [5], [], [5, 6], [], [], [17], [], [], [], [], [17, 18], [23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [26], [5, 6, 7, 9, 16, 17, 18, 19, 20, 21], [5, 6, 16, 17, 18, 19, 20], [17, 18, 20], [], [5, 6, 7, 9, 16, 17, 18, 19, 20, 21, 25, 26], [27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 16, 17, 18, 19, 20, 21, 25, 26, 29], [5, 6, 7, 9, 16, 17, 18, 19, 20, 21, 25, 26, 29], [27, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 25, 26, 29], [0, 1, 2, 3, 4, 8, 10], [0, 1, 4], [11, 12], [2, 3, 8], [7, 9], [5, 6, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1944


open D1944
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1944
noncomputable def D1692seed1_0 := weave 18 Bench.D1692.init Bench.D1694.init
noncomputable def D1692seed1_1 := weave 18 Bench.D1700.init Bench.D1728.init
noncomputable def D1692seed1_2 := weave 18 Bench.D1729.init Bench.D1742.init
noncomputable def D1692seed1_3 := weave 18 Bench.D1942.init Bench.D1944.init
noncomputable def D1692seed2_0 := weave 19 D1692seed1_0 D1692seed1_1
noncomputable def D1692seed2_1 := weave 19 D1692seed1_2 D1692seed1_3
noncomputable def D1692seed3_0 := weave 20 D1692seed2_0 D1692seed2_1
theorem D1692v0 : Verified Wide12x3.dims Wide12x3.wires D1692seed3_0 0 D1692seed3_0 := start _ _ _
theorem D1692ck6 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 6 D1692seed3_0 = true := by decide +kernel
theorem D1692v6 : Verified Wide12x3.dims Wide12x3.wires D1692seed3_0 6 (validMask Wide12x3.dims) := chunk_verified (n:=6) Wide12x3.good Wide12x3.perm D1692v0 D1692ck6
theorem D1692split3_0 : Full Wide12x2.dims Wide12x2.wires D1692seed2_0 6 ∧ Full Wide12x2.dims Wide12x2.wires D1692seed2_1 6 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D1692v6
theorem D1692split2_0 : Full Wide12x1.dims Wide12x1.wires D1692seed1_0 6 ∧ Full Wide12x1.dims Wide12x1.wires D1692seed1_1 6 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D1692split3_0.1
theorem D1692split2_1 : Full Wide12x1.dims Wide12x1.wires D1692seed1_2 6 ∧ Full Wide12x1.dims Wide12x1.wires D1692seed1_3 6 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D1692split3_0.2
theorem D1692split1_0 : Full gs net Bench.D1692.init 6 ∧ Full gs net Bench.D1694.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1692split2_0.1
theorem D1692split1_1 : Full gs net Bench.D1700.init 6 ∧ Full gs net Bench.D1728.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1692split2_0.2
theorem D1692split1_2 : Full gs net Bench.D1729.init 6 ∧ Full gs net Bench.D1742.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1692split2_1.1
theorem D1692split1_3 : Full gs net Bench.D1942.init 6 ∧ Full gs net Bench.D1944.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1692split2_1.2
theorem Bench.D1692.result : Certified Bench.D1692.D1692.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1692.program_ok routing D1692split1_0.1
#print axioms Bench.D1692.result
theorem Bench.D1694.result : Certified Bench.D1694.D1694.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1694.program_ok routing D1692split1_0.2
#print axioms Bench.D1694.result
theorem Bench.D1700.result : Certified Bench.D1700.D1700.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1700.program_ok routing D1692split1_1.1
#print axioms Bench.D1700.result
theorem Bench.D1728.result : Certified Bench.D1728.D1728.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1728.program_ok routing D1692split1_1.2
#print axioms Bench.D1728.result
theorem Bench.D1729.result : Certified Bench.D1729.D1729.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1729.program_ok routing D1692split1_2.1
#print axioms Bench.D1729.result
theorem Bench.D1742.result : Certified Bench.D1742.D1742.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1742.program_ok routing D1692split1_2.2
#print axioms Bench.D1742.result
theorem Bench.D1942.result : Certified Bench.D1942.D1942.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1942.program_ok routing D1692split1_3.1
#print axioms Bench.D1942.result
theorem Bench.D1944.result : Certified Bench.D1944.D1944.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1944.program_ok routing D1692split1_3.2
#print axioms Bench.D1944.result
