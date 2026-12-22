import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D1833
namespace D1833
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 13), (1, 2), (1, 13), (1, 16), (2, 3), (2, 16), (3, 4), (3, 16), (3, 17), (4, 5), (4, 14), (4, 17), (5, 6), (5, 14), (6, 7), (6, 14), (6, 15), (7, 8), (7, 15), (7, 20), (8, 9), (8, 20), (9, 10), (9, 18), (9, 20), (10, 11), (10, 18), (10, 19), (11, 12), (11, 13), (11, 19), (12, 13), (12, 15), (12, 17), (12, 19), (13, 16), (13, 17), (14, 15), (14, 17), (15, 17), (15, 18), (15, 19), (15, 20), (16, 17), (18, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [30, 31, 33], [[30, 31, 33]]⟩,
  ⟨[(0, 2)], 1, [32, 36], [[30, 32, 36]]⟩,
  ⟨[(0, 3)], 1, [35, 38], [[33, 35, 38]]⟩,
  ⟨[(0, 4)], 2, [41, 43], [[34, 36, 43], [34, 35, 41]]⟩,
  ⟨[(2, 4)], 1, [27, 29], [[27, 29, 32]]⟩,
  ⟨[(2, 4)], 2, [28, 42], [[28, 29, 46], [42, 43, 46]]⟩,
  ⟨[(1, 5)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(0, 5)], 1, [37, 45], [[37, 38, 45]]⟩,
  ⟨[(0, 6)], 2, [0, 5], [[0, 2, 4], [4, 5, 37]]⟩,
  ⟨[(1, 6)], 1, [44, 47], [[42, 44, 47]]⟩,
  ⟨[(4, 6)], 2, [24, 26], [[25, 26, 47], [24, 25, 28]]⟩,
  ⟨[(0, 7)], 1, [9, 10], [[9, 10, 45]]⟩,
  ⟨[(1, 8)], 2, [3, 6], [[6, 7, 9], [3, 5, 7]]⟩,
  ⟨[(3, 8)], 1, [39, 40], [[39, 40, 41]]⟩,
  ⟨[(1, 8)], 2, [8, 12], [[8, 10, 13], [12, 13, 40]]⟩,
  ⟨[(1, 9)], 1, [17, 18], [[17, 18, 39]]⟩,
  ⟨[(4, 9)], 2, [16, 21], [[16, 18, 20], [20, 21, 44]]⟩,
  ⟨[(0, 9)], 2, [19, 22], [[19, 21, 23], [22, 23, 26]]⟩,
  ⟨[(1, 9), (4, 10)], 2, [11, 14], [[14, 15, 17], [11, 12, 15]]⟩,
  ⟨[(0, 5), (1, 7), (2, 3), (3, 8), (4, 9), (5, 10), (6, 10), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1229539657, 4, 4425, 280905, 33, 1097, 38357321, 558451017, 2181449],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [16], [], [], [11], [], [10, 11], [], [], [], [7], [], [1], [], [0, 1], [], [], [4], [], [], [2], [], [], [2, 3], [], [14], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27], [22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26], [2, 3, 4, 5, 13, 14, 15, 20, 21, 22, 23, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 20, 21, 22, 23, 24, 26], [22, 26], [16, 17], [10, 11, 12, 16, 17, 18], [0, 1, 6], [7, 8], [0, 1, 6, 7, 8, 9], [2, 3, 4, 5, 13, 15], [2, 3, 4, 5, 13, 14, 15, 20, 21], [4, 5], [10, 11, 12], [14, 20], [2, 3, 13]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1833


open D1833
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1833
namespace Bench.D1834
namespace D1834
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 14), (1, 2), (1, 14), (1, 15), (2, 3), (2, 15), (3, 4), (3, 15), (3, 17), (4, 5), (4, 13), (4, 17), (5, 6), (5, 13), (5, 20), (6, 7), (6, 20), (7, 8), (7, 18), (7, 20), (8, 9), (8, 18), (8, 19), (9, 10), (9, 16), (9, 19), (10, 11), (10, 12), (10, 16), (11, 12), (11, 14), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 16), (13, 17), (13, 18), (13, 19), (13, 20), (14, 15), (15, 17), (16, 19), (18, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [19, 20, 23], [[19, 20, 23]]⟩,
  ⟨[(1, 2)], 1, [21, 47], [[20, 21, 47]]⟩,
  ⟨[(1, 3)], 1, [24, 46], [[23, 24, 46]]⟩,
  ⟨[(1, 3)], 2, [41, 42], [[40, 41, 46], [40, 42, 47]]⟩,
  ⟨[(1, 4)], 1, [22, 27], [[22, 24, 27]]⟩,
  ⟨[(3, 4)], 2, [26, 38], [[38, 41, 45], [26, 27, 45]]⟩,
  ⟨[(1, 5)], 1, [15, 16], [[15, 16, 42]]⟩,
  ⟨[(2, 5)], 2, [14, 17], [[14, 16, 18], [17, 18, 21]]⟩,
  ⟨[(1, 6)], 1, [33, 36], [[33, 36, 38]]⟩,
  ⟨[(6, 7)], 1, [37, 39], [[33, 37, 39]]⟩,
  ⟨[(2, 7)], 2, [11, 13], [[12, 13, 39], [11, 12, 15]]⟩,
  ⟨[(4, 7), (6, 8)], 2, [25, 29], [[25, 26, 30], [29, 30, 36]]⟩,
  ⟨[(2, 8)], 1, [35, 44], [[35, 37, 44]]⟩,
  ⟨[(8, 9)], 1, [34, 43], [[34, 35, 43]]⟩,
  ⟨[(2, 10)], 2, [28, 32], [[28, 29, 31], [31, 32, 34]]⟩,
  ⟨[(6, 9), (8, 10)], 2, [8, 9], [[8, 10, 13], [9, 10, 44]]⟩,
  ⟨[(8, 10)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(2, 9)], 2, [0, 5], [[0, 2, 4], [4, 5, 43]]⟩,
  ⟨[(8, 9)], 2, [3, 6], [[6, 7, 9], [3, 5, 7]]⟩,
  ⟨[(0, 8), (1, 9), (2, 10), (3, 10), (6, 9), (7, 8), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[575293769, 4425, 4, 33, 71977289, 1097, 1198409, 17451337, 67913],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [2], [], [], [1], [], [0, 1], [], [], [], [5], [], [14], [], [], [17], [], [], [17, 18], [], [27], [], [], [], [22], [], [], [11], [7], [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [11, 12], [5, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [5, 13], [14, 17, 18, 19, 24, 26], [14, 17, 18, 19, 23, 24, 25, 26, 27], [14, 19], [2, 3], [0, 1, 6], [21, 22], [25, 27], [17, 18, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1834


open D1834
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1834
namespace Bench.D1839
namespace D1839
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 19), (1, 20), (1, 21), (2, 3), (2, 13), (2, 19), (3, 4), (3, 13), (3, 17), (4, 5), (4, 15), (4, 17), (5, 6), (5, 15), (6, 7), (6, 15), (6, 18), (7, 8), (7, 18), (8, 9), (8, 16), (8, 18), (8, 20), (9, 10), (9, 16), (10, 11), (10, 12), (10, 16), (11, 12), (11, 21), (12, 16), (12, 20), (12, 21), (13, 14), (13, 17), (13, 19), (14, 17), (14, 18), (14, 19), (14, 20), (15, 17), (15, 18), (16, 20), (17, 18), (18, 20), (19, 20), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [41, 43, 48], [[41, 43, 48]]⟩,
  ⟨[(1, 2)], 1, [42, 49], [[42, 43, 49]]⟩,
  ⟨[(2, 3)], 1, [37, 39], [[37, 39, 42]]⟩,
  ⟨[(0, 4)], 2, [38, 47], [[37, 38, 40], [40, 41, 47]]⟩,
  ⟨[(2, 4)], 1, [4, 5], [[4, 5, 49]]⟩,
  ⟨[], 1, [6, 50], [[5, 6, 50]]⟩,
  ⟨[(1, 6)], 1, [25, 26], [[25, 26, 48]]⟩,
  ⟨[], 1, [24, 46], [[24, 26, 46]]⟩,
  ⟨[(1, 7)], 2, [34, 36], [[34, 35, 46], [35, 36, 50]]⟩,
  ⟨[(0, 7), (4, 8)], 2, [3, 8], [[8, 9, 39], [3, 4, 9]]⟩,
  ⟨[(5, 8)], 1, [0, 2], [[0, 2, 6]]⟩,
  ⟨[], 1, [33], [[1, 2, 33]]⟩,
  ⟨[(4, 8)], 2, [32], [[32, 33, 36]]⟩,
  ⟨[(3, 7), (5, 8)], 2, [7, 12], [[11, 12, 38], [7, 8, 11]]⟩,
  ⟨[(2, 8)], 1, [44, 45], [[44, 45, 47]]⟩,
  ⟨[], 1, [19, 20], [[19, 20, 45]]⟩,
  ⟨[(6, 9)], 2, [18, 21], [[21, 22, 25], [18, 20, 22]]⟩,
  ⟨[(0, 9), (5, 10)], 2, [29, 31], [[29, 30, 32], [30, 31, 34]]⟩,
  ⟨[(1, 9)], 2, [23, 27], [[23, 24, 28], [27, 28, 31]]⟩,
  ⟨[(2, 9), (8, 10)], 2, [10, 14], [[14, 15, 44], [10, 12, 15]]⟩,
  ⟨[(6, 9)], 2, [13, 16], [[16, 17, 19], [13, 14, 17]]⟩,
  ⟨[(0, 4), (1, 3), (2, 7), (3, 6), (4, 9), (5, 10), (6, 9), (7, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1218782345, 265, 137438953737, 17545, 19211401, 4233, 1123465, 17, 33, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [16], [], [], [18], [], [13], [], [], [], [3], [], [1], [], [0, 1], [], [], [9], [], [], [8, 9], [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 17, 18, 22, 24, 25, 26, 27, 28, 29], [], [4], [], [], [4, 5], [6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [4, 5, 7], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 21, 22, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [12, 13], [17, 18], [12, 13, 25], [0, 1, 2, 3, 10, 11, 12, 13, 25, 26], [17, 18, 27], [17, 18, 24, 27, 28], [2, 3], [0, 1, 10], [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 17, 18, 21, 22, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 10, 11], [0, 1, 2, 3, 10, 11, 12, 13, 17, 18, 24, 25, 26, 27, 28, 29], [24], [16, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1839


open D1839
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1839
namespace Bench.D1861
namespace D1861
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 13), (1, 18), (2, 3), (2, 13), (3, 4), (3, 12), (3, 13), (4, 5), (4, 12), (5, 6), (5, 12), (5, 14), (6, 7), (6, 14), (6, 20), (7, 8), (7, 20), (8, 9), (8, 15), (8, 20), (9, 10), (9, 15), (9, 19), (10, 11), (10, 19), (11, 16), (11, 18), (11, 19), (12, 13), (12, 14), (12, 15), (12, 17), (13, 17), (13, 18), (14, 15), (14, 20), (15, 16), (15, 17), (15, 19), (15, 20), (16, 17), (16, 18), (16, 19), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 30], [[1, 2, 30]]⟩,
  ⟨[], 1, [29, 45], [[29, 30, 45]]⟩,
  ⟨[], 1, [44, 47], [[44, 45, 47]]⟩,
  ⟨[], 1, [36, 37], [[36, 37, 47]]⟩,
  ⟨[(0, 3)], 2, [0, 4], [[4, 5, 37], [0, 2, 5]]⟩,
  ⟨[], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(0, 5)], 1, [32, 35], [[32, 35, 36]]⟩,
  ⟨[(0, 6)], 2, [6, 9], [[6, 7, 10], [9, 10, 32]]⟩,
  ⟨[(2, 6)], 1, [40, 41], [[40, 41, 44]]⟩,
  ⟨[(1, 7)], 2, [31, 42], [[40, 42, 46], [29, 31, 46]]⟩,
  ⟨[(0, 6), (1, 7)], 2, [34], [[34, 35, 41]]⟩,
  ⟨[(0, 6)], 1, [27, 28], [[27, 28, 31]]⟩,
  ⟨[(1, 6)], 2, [24, 25], [[24, 26, 28], [25, 26, 42]]⟩,
  ⟨[], 1, [21, 22], [[21, 22, 25]]⟩,
  ⟨[], 1, [23, 43], [[22, 23, 43]]⟩,
  ⟨[(0, 8)], 2, [33, 39], [[33, 34, 38], [38, 39, 43]]⟩,
  ⟨[], 1, [17, 18], [[17, 18, 39]]⟩,
  ⟨[(0, 9)], 2, [16, 19], [[16, 18, 20], [19, 20, 23]]⟩,
  ⟨[(0, 9), (8, 10)], 2, [13, 14], [[14, 15, 33], [13, 15, 17]]⟩,
  ⟨[(2, 9)], 2, [8, 11], [[8, 9, 12], [11, 12, 14]]⟩,
  ⟨[(0, 3), (1, 4), (2, 5), (3, 9), (4, 10), (6, 9), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 17, 35145, 4794697, 690563401, 34359738953, 4, 69806409, 272713],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [23], [], [21], [], [], [18, 21], [], [0], [], [0, 1], [], [], [3], [], [], [4], [], [], [4, 5], [], [10], [], [], [11], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [11, 13], [18, 19, 21], [0, 1, 2], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [], [18, 19, 20, 21], [22, 23], [3, 4, 5, 6, 8, 9], [3, 6], [10, 11, 12, 13, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14], [10, 12], [4, 5, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [11, 13, 16], [18, 19, 20, 21, 22, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1861


open D1861
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1861
namespace Bench.D1869
namespace D1869
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 19), (1, 20), (2, 3), (2, 13), (2, 20), (3, 4), (3, 13), (3, 17), (4, 5), (4, 17), (5, 6), (5, 17), (5, 18), (6, 7), (6, 15), (6, 18), (7, 8), (7, 15), (7, 16), (8, 9), (8, 16), (9, 10), (9, 14), (9, 16), (10, 11), (10, 14), (11, 14), (11, 19), (12, 13), (12, 14), (12, 16), (12, 19), (12, 20), (13, 15), (13, 16), (13, 17), (13, 18), (13, 20), (14, 16), (14, 19), (15, 16), (15, 18), (17, 18), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [32, 34, 38], [[32, 34, 38]]⟩,
  ⟨[(0, 2)], 1, [36, 41], [[32, 36, 41]]⟩,
  ⟨[(1, 3)], 1, [33, 42], [[33, 34, 42]]⟩,
  ⟨[(2, 4)], 2, [43, 47], [[33, 35, 43], [35, 36, 47]]⟩,
  ⟨[(0, 4)], 1, [37, 44], [[37, 38, 44]]⟩,
  ⟨[], 1, [21, 22], [[21, 22, 44]]⟩,
  ⟨[], 1, [20, 24], [[20, 22, 24]]⟩,
  ⟨[(2, 6)], 2, [23, 26], [[23, 24, 27], [26, 27, 42]]⟩,
  ⟨[(1, 7)], 1, [7, 8], [[7, 8, 41]]⟩,
  ⟨[(0, 7)], 2, [3, 4], [[3, 5, 8], [4, 5, 47]]⟩,
  ⟨[(3, 8)], 1, [30, 31], [[30, 31, 43]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(3, 8)], 2, [0], [[0, 2, 4]]⟩,
  ⟨[(4, 8)], 1, [40, 45], [[37, 40, 45]]⟩,
  ⟨[(0, 9)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(8, 9)], 2, [11, 46], [[39, 40, 46], [10, 11, 39]]⟩,
  ⟨[(0, 9), (5, 10)], 2, [17, 19], [[18, 19, 45], [17, 18, 21]]⟩,
  ⟨[(5, 9)], 2, [14, 15], [[15, 16, 46], [14, 16, 19]]⟩,
  ⟨[(0, 9)], 2, [9, 12], [[9, 11, 13], [12, 13, 15]]⟩,
  ⟨[(1, 9), (3, 10)], 2, [25, 28], [[25, 26, 29], [28, 29, 30]]⟩,
  ⟨[(0, 4), (1, 7), (2, 8), (3, 7), (4, 7), (5, 7), (6, 7), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4294967433, 137, 76698185, 283209, 4346441, 2121, 70217, 4, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [12], [], [], [], [15], [], [10], [], [], [2], [], [2, 3], [], [], [], [5], [], [7], [], [], [20], [], [], [18, 20], [], [0], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 19, 20, 21, 22, 25, 27], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 21, 22, 27], [12, 15, 16, 17, 24, 26], [15, 17, 26], [2, 3, 4, 5, 6, 8, 9, 10, 11], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 21, 22], [9, 10], [2, 3, 4, 8, 9, 10], [15, 17], [18, 19, 20], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [7, 21], [5, 6], [2, 3, 4], [12, 16]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1869


open D1869
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1869
namespace Bench.D1950
namespace D1950
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 19), (1, 21), (2, 3), (2, 20), (2, 21), (3, 4), (3, 18), (3, 20), (4, 5), (4, 18), (5, 6), (5, 16), (5, 18), (6, 7), (6, 15), (6, 16), (7, 8), (7, 12), (7, 15), (8, 9), (8, 12), (9, 10), (9, 12), (9, 13), (9, 14), (10, 11), (10, 14), (11, 14), (11, 19), (12, 13), (12, 15), (13, 14), (13, 15), (13, 16), (14, 16), (14, 17), (14, 18), (14, 19), (15, 16), (16, 18), (17, 18), (17, 19), (17, 20), (17, 21), (18, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[(0, 1)], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[], 1, [5, 49], [[4, 5, 49]]⟩,
  ⟨[], 1, [45, 47], [[45, 47, 49]]⟩,
  ⟨[(0, 4)], 2, [31, 39], [[39, 41, 45], [31, 32, 41]]⟩,
  ⟨[(0, 4)], 1, [46, 50], [[46, 47, 50]]⟩,
  ⟨[(2, 4)], 2, [3, 7], [[7, 8, 50], [3, 5, 8]]⟩,
  ⟨[(2, 5)], 1, [44, 48], [[44, 46, 48]]⟩,
  ⟨[(2, 5)], 2, [6, 10], [[10, 11, 48], [6, 7, 11]]⟩,
  ⟨[(0, 5), (2, 6)], 2, [40], [[39, 40, 44]]⟩,
  ⟨[(3, 5)], 1, [29, 30], [[29, 30, 31]]⟩,
  ⟨[(3, 6)], 1, [38, 43], [[38, 40, 43]]⟩,
  ⟨[(6, 7)], 1, [35, 37], [[35, 37, 38]]⟩,
  ⟨[(3, 8)], 2, [25, 27], [[27, 28, 35], [25, 28, 30]]⟩,
  ⟨[], 1, [26, 33], [[26, 27, 33]]⟩,
  ⟨[(3, 8)], 2, [34, 42], [[33, 34, 36], [36, 37, 42]]⟩,
  ⟨[], 1, [18, 19], [[18, 19, 42]]⟩,
  ⟨[(8, 10)], 2, [17, 21], [[21, 22, 34], [17, 18, 22]]⟩,
  ⟨[(6, 9), (8, 10)], 2, [14, 16], [[15, 16, 43], [14, 15, 19]]⟩,
  ⟨[(3, 9), (8, 10)], 2, [20, 23], [[20, 21, 24], [23, 24, 26]]⟩,
  ⟨[(2, 9), (8, 10)], 2, [9, 12], [[12, 13, 16], [9, 10, 13]]⟩,
  ⟨[(0, 1), (1, 4), (2, 4), (3, 9), (4, 10), (5, 9), (7, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2249289, 143807049, 278024777, 283209, 37449, 550033838665, 1097, 4, 137, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [28], [], [], [], [22], [], [], [19], [], [1], [], [], [0, 1], [], [], [5], [], [], [7], [], [2], [], [2, 3], [], [], [], [13], [13, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [2, 3, 11], [6, 7], [12], [2, 3, 6, 7, 9, 11], [2, 3, 5, 6, 7, 8, 9, 10, 11], [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28], [5, 8], [0, 1, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 22, 23], [18, 19], [27, 28], [21, 22]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1950


open D1950
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1950
namespace Bench.D2591
namespace D2591
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 15), (1, 2), (1, 15), (1, 18), (1, 19), (2, 3), (2, 17), (2, 18), (3, 4), (3, 17), (3, 20), (4, 5), (4, 20), (5, 6), (5, 14), (5, 20), (6, 7), (6, 13), (6, 14), (7, 8), (7, 12), (7, 13), (8, 9), (8, 12), (9, 10), (9, 12), (9, 16), (10, 11), (10, 16), (11, 15), (11, 16), (12, 13), (12, 16), (13, 14), (13, 16), (14, 16), (14, 17), (14, 18), (14, 19), (14, 20), (15, 16), (15, 19), (16, 19), (17, 18), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[], 1, [32, 42], [[31, 32, 42]]⟩,
  ⟨[(0, 2)], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[(0, 2)], 2, [6, 44], [[42, 43, 44], [4, 6, 43]]⟩,
  ⟨[], 0, [11, 12, 46], [[11, 12, 46]]⟩,
  ⟨[(4, 6)], 1, [7, 8], [[7, 8, 11]]⟩,
  ⟨[], 1, [9, 45], [[8, 9, 45]]⟩,
  ⟨[(4, 7)], 2, [39, 41], [[38, 39, 45], [38, 41, 46]]⟩,
  ⟨[(3, 8)], 2, [37, 47], [[37, 40, 44], [39, 40, 47]]⟩,
  ⟨[(2, 7)], 2, [5], [[5, 6, 47]]⟩,
  ⟨[(5, 7)], 1, [10, 14], [[10, 12, 14]]⟩,
  ⟨[(3, 7)], 2, [13, 16], [[13, 14, 17], [16, 17, 41]]⟩,
  ⟨[(4, 7), (5, 8)], 2, [3], [[3, 5, 9]]⟩,
  ⟨[(5, 7)], 1, [15, 20], [[15, 16, 20]]⟩,
  ⟨[(2, 7)], 2, [19, 36], [[19, 20, 35], [35, 36, 37]]⟩,
  ⟨[(7, 8)], 1, [18, 23], [[18, 19, 23]]⟩,
  ⟨[(7, 8)], 2, [22, 34], [[22, 23, 33], [33, 34, 36]]⟩,
  ⟨[(8, 9)], 1, [21, 25], [[21, 22, 25]]⟩,
  ⟨[(8, 9)], 2, [24, 28], [[24, 25, 27], [27, 28, 34]]⟩,
  ⟨[(1, 9)], 2, [26, 29], [[26, 28, 30], [29, 30, 32]]⟩,
  ⟨[(1, 5), (2, 6), (5, 6), (6, 7), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4498569, 566409, 74889, 4, 287614089, 265, 33, 65, 4233],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [25], [], [], [], [], [11], [], [21], [], [], [14], [], [], [12, 14], [], [], [10], [], [], [7], [], [4], [], [2, 4], [], [], [0], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1], [5, 7], [2, 3, 4], [8, 10], [2, 3, 4, 5, 6, 7], [2, 3, 4, 5, 6, 7, 8, 9, 10], [12, 13, 14, 19, 21, 22], [11, 12, 13, 14, 18, 19, 20, 21, 22], [11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22], [12, 13, 14], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [24, 25], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [11, 20], [21, 22], [15]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2591


open D2591
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2591
namespace Bench.D2605
namespace D2605
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 14), (1, 20), (2, 3), (2, 14), (3, 4), (3, 14), (3, 18), (4, 5), (4, 18), (5, 6), (5, 16), (5, 18), (6, 7), (6, 12), (6, 16), (7, 8), (7, 12), (7, 17), (8, 9), (8, 17), (9, 10), (9, 17), (9, 19), (10, 11), (10, 19), (10, 21), (11, 20), (11, 21), (12, 15), (12, 16), (12, 17), (13, 14), (13, 17), (13, 19), (13, 20), (13, 21), (14, 15), (14, 17), (14, 18), (14, 20), (15, 16), (15, 17), (15, 18), (16, 18), (17, 19), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [32, 34, 45], [[32, 34, 45]]⟩,
  ⟨[(0, 2)], 1, [33, 44], [[32, 33, 44]]⟩,
  ⟨[(1, 3)], 1, [20, 21], [[20, 21, 34]]⟩,
  ⟨[(2, 4)], 2, [16, 18], [[16, 17, 20], [17, 18, 33]]⟩,
  ⟨[(0, 4)], 1, [40, 41], [[40, 41, 45]]⟩,
  ⟨[], 1, [35, 36], [[35, 36, 41]]⟩,
  ⟨[], 1, [37, 48], [[36, 37, 48]]⟩,
  ⟨[(6, 7)], 1, [39, 49], [[37, 39, 49]]⟩,
  ⟨[(5, 8)], 2, [43, 50], [[35, 38, 43], [38, 39, 50]]⟩,
  ⟨[(5, 8)], 1, [28, 29], [[28, 29, 49]]⟩,
  ⟨[(6, 9)], 2, [24, 25], [[24, 26, 28], [25, 26, 48]]⟩,
  ⟨[(2, 8)], 2, [19, 22], [[22, 23, 25], [19, 21, 23]]⟩,
  ⟨[(5, 8), (6, 9)], 2, [27, 30], [[27, 29, 31], [30, 31, 50]]⟩,
  ⟨[], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(7, 8)], 2, [0, 4], [[0, 2, 5], [4, 5, 43]]⟩,
  ⟨[(1, 8), (4, 9)], 2, [42, 47], [[40, 42, 46], [44, 46, 47]]⟩,
  ⟨[(0, 8)], 2, [13, 15], [[14, 15, 47], [13, 14, 18]]⟩,
  ⟨[(0, 9)], 1, [9, 10], [[9, 10, 42]]⟩,
  ⟨[(0, 9)], 2, [8, 11], [[8, 10, 12], [11, 12, 15]]⟩,
  ⟨[(0, 9), (4, 10)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(0, 1), (1, 9), (2, 10), (3, 9), (5, 8), (6, 9), (7, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[141641, 34359738385, 17, 4295108937, 18761, 2173257, 1097, 71903561, 4, 558442825],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [9], [], [1], [], [0, 1], [], [], [2], [], [], [2, 3], [], [], [6], [], [25], [], [], [15], [], [14, 15], [], [], [16], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [12], [], [6, 26], [25, 27], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 14, 15, 17, 22, 23, 24, 25, 26, 27, 28, 29], [9, 10, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 26, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 24, 25, 26, 27, 28, 29], [0, 1, 4], [9, 10], [6, 26, 28], [25, 27, 29], [2, 3, 5, 6, 8, 26, 28], [2, 3, 5], [14, 15, 17], [16, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2605


open D2605
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2605
noncomputable def D1833seed1_0 := weave 18 Bench.D1833.init Bench.D1834.init
noncomputable def D1833seed1_1 := weave 18 Bench.D1839.init Bench.D1861.init
noncomputable def D1833seed1_2 := weave 18 Bench.D1869.init Bench.D1950.init
noncomputable def D1833seed1_3 := weave 18 Bench.D2591.init Bench.D2605.init
noncomputable def D1833seed2_0 := weave 19 D1833seed1_0 D1833seed1_1
noncomputable def D1833seed2_1 := weave 19 D1833seed1_2 D1833seed1_3
noncomputable def D1833seed3_0 := weave 20 D1833seed2_0 D1833seed2_1
theorem D1833v0 : Verified Wide12x3.dims Wide12x3.wires D1833seed3_0 0 D1833seed3_0 := start _ _ _
theorem D1833ck8 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 8 D1833seed3_0 = true := by decide +kernel
theorem D1833v8 : Verified Wide12x3.dims Wide12x3.wires D1833seed3_0 8 (validMask Wide12x3.dims) := chunk_verified (n:=8) Wide12x3.good Wide12x3.perm D1833v0 D1833ck8
theorem D1833split3_0 : Full Wide12x2.dims Wide12x2.wires D1833seed2_0 8 ∧ Full Wide12x2.dims Wide12x2.wires D1833seed2_1 8 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D1833v8
theorem D1833split2_0 : Full Wide12x1.dims Wide12x1.wires D1833seed1_0 8 ∧ Full Wide12x1.dims Wide12x1.wires D1833seed1_1 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D1833split3_0.1
theorem D1833split2_1 : Full Wide12x1.dims Wide12x1.wires D1833seed1_2 8 ∧ Full Wide12x1.dims Wide12x1.wires D1833seed1_3 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D1833split3_0.2
theorem D1833split1_0 : Full gs net Bench.D1833.init 8 ∧ Full gs net Bench.D1834.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1833split2_0.1
theorem D1833split1_1 : Full gs net Bench.D1839.init 8 ∧ Full gs net Bench.D1861.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1833split2_0.2
theorem D1833split1_2 : Full gs net Bench.D1869.init 8 ∧ Full gs net Bench.D1950.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1833split2_1.1
theorem D1833split1_3 : Full gs net Bench.D2591.init 8 ∧ Full gs net Bench.D2605.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1833split2_1.2
theorem Bench.D1833.result : Certified Bench.D1833.D1833.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1833.program_ok routing D1833split1_0.1
#print axioms Bench.D1833.result
theorem Bench.D1834.result : Certified Bench.D1834.D1834.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1834.program_ok routing D1833split1_0.2
#print axioms Bench.D1834.result
theorem Bench.D1839.result : Certified Bench.D1839.D1839.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1839.program_ok routing D1833split1_1.1
#print axioms Bench.D1839.result
theorem Bench.D1861.result : Certified Bench.D1861.D1861.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1861.program_ok routing D1833split1_1.2
#print axioms Bench.D1861.result
theorem Bench.D1869.result : Certified Bench.D1869.D1869.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1869.program_ok routing D1833split1_2.1
#print axioms Bench.D1869.result
theorem Bench.D1950.result : Certified Bench.D1950.D1950.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1950.program_ok routing D1833split1_2.2
#print axioms Bench.D1950.result
theorem Bench.D2591.result : Certified Bench.D2591.D2591.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2591.program_ok routing D1833split1_3.1
#print axioms Bench.D2591.result
theorem Bench.D2605.result : Certified Bench.D2605.D2605.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2605.program_ok routing D1833split1_3.2
#print axioms Bench.D2605.result
