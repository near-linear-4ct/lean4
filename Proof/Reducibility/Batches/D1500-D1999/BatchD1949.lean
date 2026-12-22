import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D1949
namespace D1949
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 15), (1, 2), (1, 15), (1, 19), (2, 3), (2, 17), (2, 19), (3, 4), (3, 17), (4, 5), (4, 17), (4, 21), (5, 6), (5, 12), (5, 21), (6, 7), (6, 12), (6, 16), (7, 8), (7, 16), (7, 20), (8, 9), (8, 20), (9, 10), (9, 13), (9, 14), (9, 20), (10, 11), (10, 13), (11, 13), (11, 15), (12, 16), (12, 18), (12, 21), (13, 14), (13, 15), (13, 19), (14, 16), (14, 19), (14, 20), (15, 19), (16, 18), (16, 19), (16, 20), (17, 18), (17, 19), (17, 21), (18, 19), (18, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [43, 44, 49], [[43, 44, 49]]⟩,
  ⟨[], 1, [46, 47], [[46, 47, 49]]⟩,
  ⟨[(0, 3)], 1, [33, 34], [[33, 34, 43]]⟩,
  ⟨[(2, 3)], 2, [35, 48], [[34, 35, 50], [46, 48, 50]]⟩,
  ⟨[(2, 4)], 1, [18, 19], [[18, 19, 33]]⟩,
  ⟨[(3, 5)], 2, [14, 16], [[14, 15, 18], [15, 16, 35]]⟩,
  ⟨[(2, 4)], 2, [11, 12], [[12, 13, 48], [11, 13, 16]]⟩,
  ⟨[(3, 5)], 1, [17, 21], [[17, 19, 21]]⟩,
  ⟨[], 1, [22, 45], [[21, 22, 45]]⟩,
  ⟨[(1, 6)], 2, [40, 41], [[39, 41, 45], [39, 40, 44]]⟩,
  ⟨[(6, 7)], 1, [36, 38], [[36, 38, 40]]⟩,
  ⟨[(6, 8)], 2, [26, 28], [[26, 27, 36], [27, 28, 41]]⟩,
  ⟨[(6, 8)], 1, [37, 42], [[37, 38, 42]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 42]]⟩,
  ⟨[(0, 9)], 2, [3, 7], [[3, 5, 8], [7, 8, 47]]⟩,
  ⟨[(0, 10)], 1, [0, 2], [[0, 2, 4]]⟩,
  ⟨[], 1, [32], [[1, 2, 32]]⟩,
  ⟨[(8, 10)], 2, [31], [[31, 32, 37]]⟩,
  ⟨[(0, 9), (3, 10)], 2, [6, 9], [[9, 10, 12], [6, 7, 10]]⟩,
  ⟨[(3, 9), (7, 10)], 2, [25, 29], [[25, 26, 30], [29, 30, 31]]⟩,
  ⟨[(1, 9), (6, 10)], 2, [20, 23], [[20, 22, 24], [23, 24, 28]]⟩,
  ⟨[(0, 8), (1, 8), (2, 3), (3, 7), (5, 7), (6, 7), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[35401, 76696137, 143805001, 4, 543305, 137, 17179904585, 33, 4344393, 8777],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [8], [], [], [], [9], [], [5], [], [4, 5], [], [], [], [21], [], [22], [], [], [19], [], [], [0], [], [], [], [0, 1], [], [2], [2, 3], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [22, 24], [], [21, 23], [13], [0, 1, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 4, 5, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 14, 16, 18, 19], [0, 1, 4, 5, 9, 10, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 14], [8, 11], [22, 24, 27], [4, 5, 9, 10, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [18, 19], [4, 5, 20, 21, 23, 25, 26], [9, 10], [4, 5, 20], [4, 5, 9, 10, 20, 21, 23, 25, 26, 28], [21, 23, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1949


open D1949
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1949
namespace Bench.D1951
namespace D1951
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 18), (1, 19), (2, 3), (2, 14), (2, 18), (3, 4), (3, 14), (4, 5), (4, 14), (4, 21), (5, 6), (5, 20), (5, 21), (6, 7), (6, 16), (6, 20), (7, 8), (7, 16), (7, 17), (8, 9), (8, 17), (9, 10), (9, 12), (9, 17), (10, 11), (10, 12), (10, 15), (11, 15), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 16), (13, 20), (13, 21), (14, 15), (14, 18), (14, 21), (15, 18), (15, 19), (16, 17), (16, 20), (18, 19), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [12, 13, 44], [[12, 13, 44]]⟩,
  ⟨[(1, 2)], 1, [11, 16], [[11, 13, 16]]⟩,
  ⟨[(1, 3)], 1, [38, 41], [[38, 41, 44]]⟩,
  ⟨[(1, 3)], 2, [15, 40], [[40, 41, 50], [15, 16, 50]]⟩,
  ⟨[(1, 4)], 1, [33, 34], [[33, 34, 38]]⟩,
  ⟨[(1, 5)], 2, [36, 48], [[39, 40, 48], [33, 36, 39]]⟩,
  ⟨[(3, 4)], 2, [14, 18], [[18, 19, 48], [14, 15, 19]]⟩,
  ⟨[(1, 5)], 1, [35, 42], [[34, 35, 42]]⟩,
  ⟨[], 1, [43, 45], [[42, 43, 45]]⟩,
  ⟨[], 1, [46, 49], [[45, 46, 49]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 49]]⟩,
  ⟨[(6, 9)], 2, [3, 7], [[7, 8, 43], [3, 4, 8]]⟩,
  ⟨[(7, 9)], 1, [31, 32], [[31, 32, 46]]⟩,
  ⟨[], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(6, 9)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(5, 8), (6, 9)], 2, [28, 29], [[29, 30, 35], [28, 30, 31]]⟩,
  ⟨[(3, 9)], 1, [37, 47], [[36, 37, 47]]⟩,
  ⟨[(3, 10)], 2, [25, 27], [[25, 26, 29], [26, 27, 37]]⟩,
  ⟨[(1, 9), (3, 10)], 2, [17, 22], [[17, 18, 21], [21, 22, 47]]⟩,
  ⟨[(3, 9)], 2, [20, 23], [[23, 24, 27], [20, 22, 24]]⟩,
  ⟨[(0, 9), (7, 10)], 2, [6, 9], [[9, 10, 12], [6, 7, 10]]⟩,
  ⟨[(0, 6), (1, 5), (2, 9), (3, 10), (4, 9), (5, 9), (6, 10), (7, 10), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[76696137, 8666630729, 137, 1116883529, 281161, 4344393, 17, 4, 35401, 8777],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [11], [], [], [15], [], [1], [], [0, 1], [], [], [], [28], [], [], [21], [], [4], [], [], [3], [], [], [2, 3], [], [6], [], [10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [0, 1, 2, 3, 4, 5, 7, 8, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [6, 9], [2, 3, 4, 5, 7, 8], [2, 3, 7], [0, 1, 2, 3, 4, 5, 7, 8, 20, 21, 22, 23, 25, 26, 27, 28, 29], [2, 3, 4, 5, 7, 8, 23], [2, 3, 4, 5, 7, 8, 20, 21, 22, 23], [2, 3, 4, 5, 7, 8, 20, 21, 22, 23, 25, 26, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [14, 15], [0, 1, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [4, 5], [20, 21], [11, 16], [26, 28]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1951


open D1951
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1951
namespace Bench.D1952
namespace D1952
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 12), (1, 2), (1, 12), (1, 19), (2, 3), (2, 13), (2, 19), (3, 4), (3, 13), (3, 14), (3, 16), (4, 5), (4, 14), (4, 21), (5, 6), (5, 21), (6, 7), (6, 15), (6, 21), (7, 8), (7, 15), (7, 18), (8, 9), (8, 18), (9, 10), (9, 17), (9, 18), (10, 11), (10, 17), (11, 12), (11, 17), (12, 17), (12, 19), (13, 16), (13, 19), (13, 20), (14, 15), (14, 16), (14, 18), (14, 21), (15, 18), (15, 21), (16, 18), (16, 20), (17, 18), (17, 19), (17, 20), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [10, 12, 35], [[10, 12, 35]]⟩,
  ⟨[], 1, [37, 45], [[35, 37, 45]]⟩,
  ⟨[(1, 3)], 1, [11, 39], [[11, 12, 39]]⟩,
  ⟨[(1, 3)], 2, [40, 49], [[39, 40, 44], [44, 45, 49]]⟩,
  ⟨[(0, 4)], 1, [6, 7], [[6, 7, 10]]⟩,
  ⟨[(2, 4)], 2, [8, 50], [[7, 8, 36], [36, 37, 50]]⟩,
  ⟨[(0, 4)], 2, [46, 47], [[47, 48, 50], [46, 48, 49]]⟩,
  ⟨[(3, 5)], 1, [38, 42], [[38, 40, 42]]⟩,
  ⟨[(5, 6)], 1, [41, 43], [[38, 41, 43]]⟩,
  ⟨[(1, 7)], 2, [9, 15], [[14, 15, 41], [9, 11, 14]]⟩,
  ⟨[(3, 7)], 1, [33, 34], [[33, 34, 47]]⟩,
  ⟨[(0, 7)], 2, [3, 4], [[4, 5, 34], [3, 5, 8]]⟩,
  ⟨[(3, 8)], 1, [13, 17], [[13, 15, 17]]⟩,
  ⟨[(1, 8)], 2, [16, 19], [[19, 20, 43], [16, 17, 20]]⟩,
  ⟨[(0, 9)], 1, [31, 32], [[31, 32, 33]]⟩,
  ⟨[(9, 10)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(3, 9)], 2, [0], [[0, 2, 4]]⟩,
  ⟨[(0, 8), (5, 9)], 2, [18, 23], [[22, 23, 42], [18, 19, 22]]⟩,
  ⟨[(3, 9)], 1, [29, 30], [[29, 30, 32]]⟩,
  ⟨[(4, 9)], 2, [26, 28], [[26, 27, 30], [27, 28, 46]]⟩,
  ⟨[(3, 9)], 2, [21, 24], [[21, 23, 25], [24, 25, 28]]⟩,
  ⟨[(0, 5), (1, 7), (3, 6), (4, 7), (6, 8), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 137, 2121, 598601, 4169, 153428553, 8725065, 33, 137438953609, 33353],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [7], [], [], [], [14], [], [24], [], [], [], [17], [], [], [12], [], [], [11, 12], [], [6], [], [], [0], [], [], [0, 1], [], [2], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [2, 4], [0, 1, 3, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [7, 13], [24, 29], [14, 22], [], [10, 11, 12, 16, 17, 18], [27], [5, 6, 10, 11, 12, 16, 17, 18, 19], [16, 17], [5, 6], [10, 11, 12], [5, 6, 10, 11, 12, 16, 17, 18, 19, 25, 27], [24, 28, 29], [0, 1, 3], [0, 1, 3, 5, 6, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 3, 5, 6, 10, 11, 12, 16, 17, 18, 19, 21, 24, 25, 26, 27, 28, 29], [5, 6, 10, 11, 12, 16, 17, 18, 19, 24, 25, 26, 27, 28, 29], [14, 22, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1952


open D1952
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1952
namespace Bench.D1954
namespace D1954
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 20), (1, 21), (2, 3), (2, 20), (3, 4), (3, 15), (3, 20), (4, 5), (4, 15), (5, 6), (5, 13), (5, 15), (6, 7), (6, 13), (7, 8), (7, 13), (7, 14), (8, 9), (8, 14), (9, 10), (9, 12), (9, 14), (10, 11), (10, 12), (10, 16), (10, 18), (10, 19), (11, 19), (11, 21), (12, 13), (12, 14), (12, 16), (13, 14), (13, 15), (13, 16), (15, 16), (15, 17), (15, 18), (15, 20), (16, 18), (17, 18), (17, 19), (17, 20), (17, 21), (18, 19), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [26, 30, 31], [[26, 30, 31]]⟩,
  ⟨[], 1, [32, 49], [[31, 32, 49]]⟩,
  ⟨[(1, 3)], 1, [29, 48], [[29, 30, 48]]⟩,
  ⟨[(1, 3)], 2, [44, 47], [[45, 47, 49], [44, 45, 48]]⟩,
  ⟨[(3, 4)], 1, [40, 41], [[40, 41, 44]]⟩,
  ⟨[(1, 4)], 2, [28, 39], [[39, 41, 43], [28, 29, 43]]⟩,
  ⟨[(1, 4), (3, 5)], 2, [42, 50], [[46, 47, 50], [40, 42, 46]]⟩,
  ⟨[(2, 5)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(2, 4)], 2, [0, 4], [[4, 5, 50], [0, 2, 5]]⟩,
  ⟨[(1, 5)], 1, [27, 35], [[27, 28, 35]]⟩,
  ⟨[(3, 5)], 2, [33, 37], [[33, 35, 38], [37, 38, 39]]⟩,
  ⟨[(5, 6)], 1, [34, 36], [[33, 34, 36]]⟩,
  ⟨[(3, 7)], 2, [23, 25], [[24, 25, 34], [23, 24, 27]]⟩,
  ⟨[(2, 7)], 1, [9, 10], [[9, 10, 42]]⟩,
  ⟨[(1, 7)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(3, 8)], 1, [19, 20], [[19, 20, 36]]⟩,
  ⟨[(2, 8)], 2, [18, 21], [[18, 20, 22], [21, 22, 25]]⟩,
  ⟨[(2, 9)], 1, [16, 17], [[16, 17, 19]]⟩,
  ⟨[(5, 9)], 2, [13, 15], [[13, 14, 17], [14, 15, 37]]⟩,
  ⟨[(1, 9)], 2, [8, 11], [[8, 9, 12], [11, 12, 15]]⟩,
  ⟨[(0, 4), (1, 7), (2, 3), (3, 9), (4, 10), (5, 7), (6, 7), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[19212617, 18761, 1124681, 585, 279259465, 1099511628361, 547694921, 1084565833, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [18], [], [8], [], [], [8, 9], [], [0], [], [], [0, 1], [], [2], [], [2, 4], [], [], [5], [], [], [5, 6], [], [12], [], [], [], [29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [2, 4, 5, 6, 7, 11, 13], [5, 6, 11], [12, 16], [2, 4, 7], [0, 1, 3], [2, 4, 5, 6, 7, 11, 12, 13, 14, 16], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16], [], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 22, 23], [8, 9, 10], [23], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 22, 23, 24, 26, 27], [8, 9, 10, 21], [8, 9, 10, 17, 18, 20, 21], [27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27], [17, 18]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1954


open D1954
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1954
namespace Bench.D1959
namespace D1959
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 18), (1, 20), (2, 3), (2, 18), (3, 4), (3, 16), (3, 18), (4, 5), (4, 12), (4, 16), (5, 6), (5, 12), (6, 7), (6, 12), (6, 17), (7, 8), (7, 17), (8, 9), (8, 14), (8, 17), (9, 10), (9, 14), (9, 21), (10, 11), (10, 19), (10, 21), (11, 13), (11, 19), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 15), (13, 16), (13, 18), (13, 19), (13, 20), (14, 15), (14, 17), (14, 21), (15, 19), (15, 21), (16, 18), (18, 20), (19, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [38, 41, 46], [[38, 41, 46]]⟩,
  ⟨[], 1, [47, 50], [[46, 47, 50]]⟩,
  ⟨[(1, 3)], 1, [30, 31], [[30, 31, 41]]⟩,
  ⟨[(1, 3)], 2, [27, 29], [[28, 29, 50], [27, 28, 31]]⟩,
  ⟨[(0, 4)], 1, [33, 35], [[33, 35, 38]]⟩,
  ⟨[(2, 4)], 2, [34, 45], [[43, 45, 47], [34, 35, 43]]⟩,
  ⟨[(0, 4)], 2, [24, 25], [[25, 26, 45], [24, 26, 29]]⟩,
  ⟨[(2, 5)], 1, [36, 39], [[33, 36, 39]]⟩,
  ⟨[], 1, [40, 48], [[39, 40, 48]]⟩,
  ⟨[(1, 7)], 2, [32, 49], [[40, 42, 49], [30, 32, 42]]⟩,
  ⟨[(2, 7)], 1, [21, 22], [[21, 22, 25]]⟩,
  ⟨[(0, 7)], 2, [23, 37], [[22, 23, 44], [34, 37, 44]]⟩,
  ⟨[(2, 8)], 1, [4, 5], [[4, 5, 49]]⟩,
  ⟨[(8, 9)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(1, 9)], 2, [6, 9], [[6, 7, 10], [9, 10, 48]]⟩,
  ⟨[(6, 10)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(8, 9)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(2, 9)], 1, [17, 18], [[17, 18, 37]]⟩,
  ⟨[(7, 9)], 2, [16, 19], [[19, 20, 23], [16, 18, 20]]⟩,
  ⟨[(5, 9), (6, 10)], 2, [8, 12], [[12, 13, 36], [8, 9, 13]]⟩,
  ⟨[(7, 9)], 2, [11, 14], [[14, 15, 17], [11, 12, 15]]⟩,
  ⟨[(0, 2), (2, 8), (3, 7), (4, 9), (5, 10), (6, 10), (7, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4425, 1227442505, 4802889, 34359742793, 585, 280905, 17, 287918409, 4, 69814601],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [7], [], [11], [], [], [9, 11], [], [], [3], [], [1], [], [0, 1], [], [], [5], [], [], [4, 5], [], [15], [], [], [], [21], [], [26], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 4, 5, 6, 13, 14, 15, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 4, 5, 6, 13, 14], [], [2, 3], [0, 1, 6], [0, 1, 4, 5, 6, 13, 14, 15, 20, 21, 22, 23, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 13, 14, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 4, 5, 6, 13, 14, 23], [4, 5, 13], [15, 20], [0, 1, 4, 5, 6, 13, 14, 15, 20, 21, 22, 23, 25, 28], [0, 1, 4, 5, 6, 13, 14, 15, 20, 22, 23], [9, 10, 11], [7, 12], [21, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1959


open D1959
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1959
namespace Bench.D1960
namespace D1960
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 19), (1, 20), (2, 3), (2, 20), (3, 4), (3, 17), (3, 20), (4, 5), (4, 15), (4, 17), (5, 6), (5, 15), (5, 18), (6, 7), (6, 18), (7, 8), (7, 14), (7, 18), (8, 9), (8, 14), (8, 21), (9, 10), (9, 12), (9, 21), (10, 11), (10, 12), (10, 16), (11, 16), (11, 19), (12, 13), (12, 16), (12, 21), (13, 14), (13, 15), (13, 16), (13, 21), (14, 15), (14, 18), (14, 21), (15, 16), (15, 17), (15, 18), (16, 17), (16, 19), (16, 20), (17, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [25, 26, 29], [[25, 26, 29]]⟩,
  ⟨[], 1, [30, 34], [[29, 30, 34]]⟩,
  ⟨[(1, 3)], 1, [27, 35], [[26, 27, 35]]⟩,
  ⟨[(1, 3)], 2, [38, 39], [[33, 34, 38], [33, 35, 39]]⟩,
  ⟨[], 1, [36, 42], [[36, 39, 42]]⟩,
  ⟨[(1, 4)], 2, [22, 23], [[23, 24, 42], [22, 24, 27]]⟩,
  ⟨[(1, 4), (3, 5)], 2, [40, 43], [[36, 37, 40], [37, 38, 43]]⟩,
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[(6, 7)], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[], 1, [5, 50], [[4, 5, 50]]⟩,
  ⟨[(6, 8)], 2, [31, 48], [[47, 48, 50], [31, 32, 47]]⟩,
  ⟨[(5, 8)], 2, [44, 49], [[43, 44, 46], [46, 48, 49]]⟩,
  ⟨[(2, 8), (5, 9)], 2, [28], [[28, 30, 31]]⟩,
  ⟨[(4, 8)], 1, [41, 45], [[40, 41, 45]]⟩,
  ⟨[(3, 9)], 2, [19, 21], [[19, 20, 23], [20, 21, 41]]⟩,
  ⟨[(2, 9)], 1, [12, 13], [[12, 13, 44]]⟩,
  ⟨[(3, 10)], 2, [11, 16], [[15, 16, 45], [11, 12, 15]]⟩,
  ⟨[(3, 9), (5, 10)], 2, [8, 10], [[8, 9, 13], [9, 10, 49]]⟩,
  ⟨[(6, 9)], 2, [3, 6], [[3, 5, 7], [6, 7, 10]]⟩,
  ⟨[(2, 9), (5, 10)], 2, [14, 17], [[17, 18, 21], [14, 16, 18]]⟩,
  ⟨[(0, 7), (1, 2), (2, 5), (3, 6), (4, 6), (5, 9), (6, 10), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[71977289, 8661911881, 1198409, 4425, 1112164681, 585, 67913, 4, 33, 17451337],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [18], [], [], [2], [], [], [2, 3], [], [], [4], [], [7], [], [], [1], [], [], [0, 1], [], [9], [], [], [], [23], [], [29], [], [12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [28, 29], [23, 27], [9, 22, 23, 24, 26, 27], [0, 1, 6, 7, 9, 10, 11, 20, 22, 23, 24, 26, 27], [25, 28, 29], [23, 26, 27], [0, 1, 6, 7, 10, 11], [0, 1, 10], [9, 22], [0, 1, 6, 7, 9, 10, 11, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [4, 8], [6, 7], [0, 1, 4, 6, 7, 8, 9, 10, 11, 13, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [2, 3, 5], [17, 18]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1960


open D1960
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1960
namespace Bench.D2004
namespace D2004
noncomputable def patch : Patch := ⟨12, 11, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 15), (1, 17), (2, 3), (2, 15), (3, 4), (3, 15), (3, 16), (3, 21), (4, 5), (4, 13), (4, 21), (5, 6), (5, 13), (6, 7), (6, 13), (6, 19), (7, 8), (7, 19), (7, 20), (8, 9), (8, 20), (8, 22), (9, 10), (9, 22), (10, 11), (10, 12), (10, 14), (10, 22), (11, 12), (11, 17), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (13, 18), (13, 19), (13, 21), (14, 19), (14, 20), (14, 22), (15, 16), (15, 17), (16, 18), (16, 21), (18, 19), (18, 21), (19, 20), (20, 22)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [48, 49, 51], [[48, 49, 51]]⟩,
  ⟨[], 1, [40, 42], [[40, 42, 51]]⟩,
  ⟨[(0, 3)], 1, [36, 38], [[36, 38, 48]]⟩,
  ⟨[(2, 3)], 2, [39, 41], [[38, 39, 50], [40, 41, 50]]⟩,
  ⟨[(2, 4)], 1, [35, 46], [[35, 36, 46]]⟩,
  ⟨[(1, 4)], 2, [9, 11], [[9, 10, 46], [10, 11, 49]]⟩,
  ⟨[(0, 4)], 2, [8, 13], [[13, 14, 42], [8, 11, 14]]⟩,
  ⟨[], 1, [12, 16], [[12, 13, 16]]⟩,
  ⟨[(2, 5)], 2, [15, 19], [[18, 19, 41], [15, 16, 18]]⟩,
  ⟨[(3, 6)], 1, [34, 43], [[34, 39, 43]]⟩,
  ⟨[(6, 7)], 1, [29, 30], [[29, 30, 34]]⟩,
  ⟨[(6, 8)], 1, [44, 52], [[43, 44, 52]]⟩,
  ⟨[(6, 9)], 2, [31, 53], [[30, 31, 45], [44, 45, 53]]⟩,
  ⟨[(3, 8), (6, 9)], 2, [17, 22], [[21, 22, 52], [17, 19, 21]]⟩,
  ⟨[(6, 8)], 2, [20, 25], [[20, 22, 24], [24, 25, 53]]⟩,
  ⟨[(3, 8)], 2, [23, 26], [[26, 27, 31], [23, 25, 27]]⟩,
  ⟨[(7, 9)], 1, [28, 32], [[28, 29, 32]]⟩,
  ⟨[(1, 9)], 2, [33, 47], [[32, 33, 37], [35, 37, 47]]⟩,
  ⟨[(9, 10)], 1, [2], [[1, 2, 33]]⟩,
  ⟨[], 2, [0, 4], [[0, 2, 5], [4, 5, 47]]⟩,
  ⟨[(0, 9)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(1, 9), (2, 10), (3, 4), (4, 10), (7, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[613585225, 8521, 1150456137, 17, 1097, 4, 275491492169, 561481, 4362569, 2121, 34771273],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [], [], [], [2], [], [0], [], [0, 1], [], [], [], [], [23], [], [21], [], [20, 21], [], [], [13], [], [], [10], [], [], [9], [], [], [], [8, 9], [7], [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [17], [0, 1, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 29, 30, 31], [0, 1, 2, 3, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 27, 28], [19, 20, 21], [22, 23], [8, 9, 10, 11, 12, 13, 14, 15, 16], [8, 9, 10, 11, 14, 15], [8, 9, 14], [0, 1, 24], [2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 30, 31], [25], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 27], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 30], [12, 13], [10, 11]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2004


open D2004
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2004
namespace Bench.D2641
namespace D2641
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 12), (1, 19), (1, 20), (2, 3), (2, 12), (2, 15), (3, 4), (3, 15), (3, 16), (4, 5), (4, 16), (4, 17), (5, 6), (5, 17), (6, 7), (6, 14), (6, 17), (7, 8), (7, 14), (8, 9), (8, 13), (8, 14), (9, 10), (9, 13), (9, 18), (10, 11), (10, 18), (11, 18), (11, 20), (12, 13), (12, 15), (12, 19), (13, 14), (13, 15), (13, 16), (13, 17), (13, 18), (13, 19), (14, 17), (15, 16), (16, 17), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [4, 5, 35], [[4, 5, 35]]⟩,
  ⟨[(0, 2)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(0, 3)], 1, [33, 41], [[33, 35, 41]]⟩,
  ⟨[(0, 4)], 2, [9, 37], [[8, 9, 34], [33, 34, 37]]⟩,
  ⟨[(0, 4)], 1, [40, 45], [[40, 41, 45]]⟩,
  ⟨[(1, 4)], 2, [6, 46], [[45, 46, 47], [5, 6, 47]]⟩,
  ⟨[(4, 5)], 1, [0, 2], [[0, 2, 6]]⟩,
  ⟨[], 1, [32], [[1, 2, 32]]⟩,
  ⟨[(4, 5)], 2, [31], [[31, 32, 46]]⟩,
  ⟨[], 1, [29, 30], [[29, 30, 31]]⟩,
  ⟨[(1, 5)], 2, [26, 27], [[27, 28, 40], [26, 28, 30]]⟩,
  ⟨[], 1, [23, 24], [[23, 24, 27]]⟩,
  ⟨[(0, 7)], 1, [38, 43], [[37, 38, 43]]⟩,
  ⟨[(7, 8)], 1, [39, 44], [[38, 39, 44]]⟩,
  ⟨[(0, 9)], 2, [25, 42], [[24, 25, 36], [36, 39, 42]]⟩,
  ⟨[(7, 9)], 1, [11, 12], [[11, 12, 43]]⟩,
  ⟨[(0, 9)], 2, [10, 15], [[10, 12, 14], [14, 15, 44]]⟩,
  ⟨[(0, 9), (3, 10)], 2, [7], [[7, 9, 11]]⟩,
  ⟨[(8, 9)], 1, [21, 22], [[21, 22, 25]]⟩,
  ⟨[(7, 9)], 2, [18, 20], [[19, 20, 42], [18, 19, 22]]⟩,
  ⟨[(3, 9)], 2, [13, 16], [[16, 17, 20], [13, 15, 17]]⟩,
  ⟨[(0, 4), (1, 2), (2, 8), (3, 4), (4, 9), (5, 10), (6, 9), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 19211401, 599177, 521, 4233, 33929, 279258249, 33, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [19], [], [26], [], [], [5], [], [], [6], [], [], [1], [], [], [0, 1], [], [3], [], [], [3, 4], [], [13], [], [], [15], [15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 23, 24, 26], [23, 26], [27], [3, 4, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [0, 1, 2, 3, 4, 6, 7, 9, 10, 11], [0, 1, 2, 3, 4, 9, 10], [13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 23, 24, 25, 26, 27], [0, 1, 2], [5, 8], [6, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 20, 21, 22, 23, 24, 25, 26, 27], [19, 21]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2641


open D2641
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2641
noncomputable def D1949seed1_0 := weave 18 Bench.D1949.init Bench.D1951.init
noncomputable def D1949seed1_1 := weave 18 Bench.D1952.init Bench.D1954.init
noncomputable def D1949seed1_2 := weave 18 Bench.D1959.init Bench.D1960.init
noncomputable def D1949seed1_3 := weave 18 Bench.D2004.init Bench.D2641.init
noncomputable def D1949seed2_0 := weave 19 D1949seed1_0 D1949seed1_1
noncomputable def D1949seed2_1 := weave 19 D1949seed1_2 D1949seed1_3
noncomputable def D1949seed3_0 := weave 20 D1949seed2_0 D1949seed2_1
theorem D1949v0 : Verified Wide12x3.dims Wide12x3.wires D1949seed3_0 0 D1949seed3_0 := start _ _ _
theorem D1949ck7 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 7 D1949seed3_0 = true := by decide +kernel
theorem D1949v7 : Verified Wide12x3.dims Wide12x3.wires D1949seed3_0 7 (validMask Wide12x3.dims) := chunk_verified (n:=7) Wide12x3.good Wide12x3.perm D1949v0 D1949ck7
theorem D1949split3_0 : Full Wide12x2.dims Wide12x2.wires D1949seed2_0 7 ∧ Full Wide12x2.dims Wide12x2.wires D1949seed2_1 7 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D1949v7
theorem D1949split2_0 : Full Wide12x1.dims Wide12x1.wires D1949seed1_0 7 ∧ Full Wide12x1.dims Wide12x1.wires D1949seed1_1 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D1949split3_0.1
theorem D1949split2_1 : Full Wide12x1.dims Wide12x1.wires D1949seed1_2 7 ∧ Full Wide12x1.dims Wide12x1.wires D1949seed1_3 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D1949split3_0.2
theorem D1949split1_0 : Full gs net Bench.D1949.init 7 ∧ Full gs net Bench.D1951.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1949split2_0.1
theorem D1949split1_1 : Full gs net Bench.D1952.init 7 ∧ Full gs net Bench.D1954.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1949split2_0.2
theorem D1949split1_2 : Full gs net Bench.D1959.init 7 ∧ Full gs net Bench.D1960.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1949split2_1.1
theorem D1949split1_3 : Full gs net Bench.D2004.init 7 ∧ Full gs net Bench.D2641.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1949split2_1.2
theorem Bench.D1949.result : Certified Bench.D1949.D1949.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1949.program_ok routing D1949split1_0.1
#print axioms Bench.D1949.result
theorem Bench.D1951.result : Certified Bench.D1951.D1951.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1951.program_ok routing D1949split1_0.2
#print axioms Bench.D1951.result
theorem Bench.D1952.result : Certified Bench.D1952.D1952.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1952.program_ok routing D1949split1_1.1
#print axioms Bench.D1952.result
theorem Bench.D1954.result : Certified Bench.D1954.D1954.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1954.program_ok routing D1949split1_1.2
#print axioms Bench.D1954.result
theorem Bench.D1959.result : Certified Bench.D1959.D1959.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1959.program_ok routing D1949split1_2.1
#print axioms Bench.D1959.result
theorem Bench.D1960.result : Certified Bench.D1960.D1960.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1960.program_ok routing D1949split1_2.2
#print axioms Bench.D1960.result
theorem Bench.D2004.result : Certified Bench.D2004.D2004.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2004.program_ok routing D1949split1_3.1
#print axioms Bench.D2004.result
theorem Bench.D2641.result : Certified Bench.D2641.D2641.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2641.program_ok routing D1949split1_3.2
#print axioms Bench.D2641.result
