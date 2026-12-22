import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D0928
namespace D0928
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 15), (1, 2), (1, 12), (1, 15), (2, 3), (2, 12), (3, 4), (3, 12), (3, 13), (4, 5), (4, 13), (5, 6), (5, 13), (5, 16), (6, 7), (6, 16), (6, 17), (6, 20), (7, 8), (7, 14), (7, 17), (8, 9), (8, 14), (9, 10), (9, 14), (9, 18), (10, 11), (10, 18), (11, 15), (11, 18), (12, 13), (12, 15), (12, 16), (12, 21), (13, 16), (14, 17), (14, 18), (15, 18), (15, 19), (15, 21), (16, 20), (16, 21), (17, 18), (17, 19), (17, 20), (18, 19), (19, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [42, 43, 50], [[42, 43, 50]]⟩,
  ⟨[], 1, [48, 49], [[48, 49, 50]]⟩,
  ⟨[(0, 3)], 1, [17, 19], [[17, 19, 42]]⟩,
  ⟨[(2, 3)], 2, [18, 45], [[45, 46, 48], [18, 19, 46]]⟩,
  ⟨[(1, 4)], 1, [34, 35], [[34, 35, 43]]⟩,
  ⟨[(0, 4)], 2, [33, 40], [[40, 41, 49], [33, 35, 41]]⟩,
  ⟨[(1, 5)], 1, [44, 47], [[44, 45, 47]]⟩,
  ⟨[(5, 6)], 1, [37, 38], [[37, 38, 44]]⟩,
  ⟨[(3, 7)], 2, [16, 21], [[21, 22, 37], [16, 18, 22]]⟩,
  ⟨[(1, 6), (5, 7)], 2, [39], [[39, 40, 47]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 39]]⟩,
  ⟨[(6, 7)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(4, 6)], 2, [0, 4], [[0, 2, 5], [4, 5, 33]]⟩,
  ⟨[(3, 7)], 1, [26, 27], [[26, 27, 38]]⟩,
  ⟨[(4, 7)], 2, [25, 28], [[25, 27, 29], [28, 29, 31]]⟩,
  ⟨[(4, 7), (5, 8)], 2, [20, 23], [[20, 21, 24], [23, 24, 26]]⟩,
  ⟨[(0, 8)], 1, [32, 36], [[32, 34, 36]]⟩,
  ⟨[(2, 8)], 2, [13, 14], [[14, 15, 36], [13, 15, 17]]⟩,
  ⟨[], 1, [11, 12], [[11, 12, 14]]⟩,
  ⟨[(2, 9)], 2, [8, 9], [[8, 10, 12], [9, 10, 32]]⟩,
  ⟨[(3, 9)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(0, 6), (1, 9), (2, 10), (4, 10), (5, 8), (6, 9), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 1097, 2173257, 4, 35145, 272713, 143731017, 1099511627780, 534857, 34359738385],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [13], [], [1], [], [0, 1], [], [], [2], [], [2, 4], [], [], [6], [], [], [], [], [19], [], [8], [], [8, 9], [], [], [10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [10, 11], [0, 1, 3], [13, 14], [0, 1, 2, 3, 4, 5, 7], [], [2, 4, 5], [18, 19], [8, 9, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [13, 14, 23], [6, 27], [0, 1, 2, 3, 4, 5, 7, 24], [8, 9, 12, 18, 19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 22, 23, 24, 25, 26, 27, 28, 29], [26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 22, 23, 24, 27, 28, 29], [13, 14, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 24, 27, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0928


open D0928
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0928
namespace Bench.D0929
namespace D0929
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 14), (1, 2), (1, 14), (1, 17), (2, 3), (2, 17), (3, 4), (3, 17), (3, 19), (4, 5), (4, 13), (4, 15), (4, 19), (5, 6), (5, 15), (6, 7), (6, 15), (6, 16), (7, 8), (7, 16), (8, 9), (8, 16), (8, 18), (9, 10), (9, 18), (10, 11), (10, 18), (10, 20), (11, 14), (11, 20), (12, 13), (12, 15), (12, 16), (12, 20), (12, 21), (13, 15), (13, 19), (13, 21), (14, 17), (14, 19), (14, 20), (14, 21), (15, 16), (16, 18), (16, 20), (17, 19), (18, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 30], [[1, 2, 30]]⟩,
  ⟨[], 1, [31, 42], [[30, 31, 42]]⟩,
  ⟨[], 1, [43, 50], [[42, 43, 50]]⟩,
  ⟨[(0, 3)], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[], 1, [5, 40], [[4, 5, 40]]⟩,
  ⟨[(2, 4)], 2, [47, 49], [[41, 43, 49], [40, 41, 47]]⟩,
  ⟨[], 1, [38, 39], [[38, 39, 49]]⟩,
  ⟨[(5, 6)], 1, [12, 14], [[12, 14, 38]]⟩,
  ⟨[(4, 6)], 2, [8, 9], [[8, 10, 14], [9, 10, 47]]⟩,
  ⟨[(0, 6), (5, 7)], 2, [32, 35], [[32, 36, 39], [35, 36, 50]]⟩,
  ⟨[(2, 6), (5, 7)], 2, [3, 6], [[3, 5, 7], [6, 7, 9]]⟩,
  ⟨[(5, 7)], 1, [34, 46], [[34, 35, 46]]⟩,
  ⟨[], 1, [45, 48], [[45, 46, 48]]⟩,
  ⟨[(1, 8)], 2, [27, 28], [[28, 29, 48], [27, 29, 31]]⟩,
  ⟨[(2, 8), (7, 9)], 2, [37, 44], [[32, 33, 37], [33, 34, 44]]⟩,
  ⟨[(4, 9)], 2, [13], [[12, 13, 37]]⟩,
  ⟨[(1, 8)], 1, [23, 24], [[23, 24, 45]]⟩,
  ⟨[(7, 8)], 2, [22, 25], [[25, 26, 28], [22, 24, 26]]⟩,
  ⟨[(7, 9)], 1, [20, 21], [[20, 21, 23]]⟩,
  ⟨[(4, 9)], 2, [17, 18], [[17, 19, 21], [18, 19, 44]]⟩,
  ⟨[(1, 9)], 2, [11, 15], [[15, 16, 18], [11, 13, 16]]⟩,
  ⟨[(0, 3), (1, 6), (2, 5), (4, 9), (5, 10), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4294971721, 4425, 4, 8521, 559433, 33, 17992009, 1097, 575834441, 73014448457],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [26], [], [], [15], [], [15, 16], [], [], [], [], [19], [], [1], [], [0, 1], [], [], [2], [], [2, 4], [], [], [6], [], [5, 6], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [12], [], [8, 9], [0, 1, 3, 8, 9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14], [], [8], [19, 21], [17], [25, 26], [15, 16, 20, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 3], [2, 4, 7], [2, 4, 5, 6, 7, 11, 13], [15, 16, 20], [5, 6, 11], [17, 19, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 18]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0929


open D0929
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0929
namespace Bench.D0930
namespace D0930
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 20), (1, 21), (2, 3), (2, 20), (3, 4), (3, 13), (3, 16), (3, 20), (4, 5), (4, 16), (5, 6), (5, 15), (5, 16), (6, 7), (6, 15), (7, 8), (7, 15), (7, 18), (8, 9), (8, 12), (8, 18), (9, 10), (9, 12), (10, 11), (10, 12), (10, 19), (11, 19), (11, 21), (12, 18), (12, 19), (13, 14), (13, 16), (13, 17), (13, 20), (14, 15), (14, 16), (14, 17), (14, 18), (15, 16), (15, 18), (17, 18), (17, 19), (17, 20), (18, 19), (19, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [44, 45, 47], [[44, 45, 47]]⟩,
  ⟨[(0, 2)], 1, [40, 41], [[40, 41, 44]]⟩,
  ⟨[(1, 3)], 1, [46, 48], [[45, 46, 48]]⟩,
  ⟨[(2, 4)], 2, [34, 37], [[34, 36, 40], [36, 37, 46]]⟩,
  ⟨[(3, 4)], 1, [35, 39], [[34, 35, 39]]⟩,
  ⟨[(3, 5)], 2, [10, 11], [[9, 10, 35], [9, 11, 37]]⟩,
  ⟨[(1, 4), (3, 5)], 2, [42, 43], [[38, 41, 43], [38, 39, 42]]⟩,
  ⟨[(3, 5)], 1, [6, 7], [[6, 7, 11]]⟩,
  ⟨[], 1, [3, 4], [[3, 4, 7]]⟩,
  ⟨[(2, 6)], 2, [5, 49], [[48, 49, 50], [4, 5, 50]]⟩,
  ⟨[(1, 7)], 1, [8, 13], [[8, 10, 13]]⟩,
  ⟨[(4, 7)], 2, [12, 15], [[12, 13, 16], [15, 16, 42]]⟩,
  ⟨[(6, 8)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(1, 8)], 2, [30], [[30, 31, 49]]⟩,
  ⟨[], 1, [27, 29], [[27, 29, 30]]⟩,
  ⟨[(0, 8)], 2, [28, 32], [[28, 29, 33], [32, 33, 47]]⟩,
  ⟨[(6, 9)], 1, [14, 18], [[14, 15, 18]]⟩,
  ⟨[(3, 9)], 2, [17, 21], [[20, 21, 43], [17, 18, 20]]⟩,
  ⟨[(6, 9)], 2, [19, 23], [[19, 21, 24], [23, 24, 32]]⟩,
  ⟨[(8, 9)], 2, [22, 25], [[25, 26, 28], [22, 23, 26]]⟩,
  ⟨[(0, 1), (1, 2), (2, 5), (3, 4), (4, 7), (5, 7), (7, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9064777, 585, 17179869769, 37193, 1097, 68719477321, 2249033, 575295817, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [12], [], [18], [], [], [], [18, 19], [], [15], [], [], [13, 15], [], [6], [], [5, 6], [], [], [], [2], [], [1], [], [0, 1], [], [9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [2, 3], [0, 1, 7], [], [22], [], [18, 19, 23], [13, 14, 15, 21, 22, 24], [22, 24], [25], [4, 5, 6, 13, 14, 15, 20, 21, 22, 24], [13, 14, 15], [4, 5, 6], [4, 5, 6, 13, 14, 15, 20, 21, 22, 24, 25, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 14, 15, 20, 21, 22, 24, 25, 28, 29], [18, 19, 23, 26], [0, 1, 2, 3, 7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [12, 17]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0930


open D0930
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0930
namespace Bench.D0931
namespace D0931
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 16), (1, 18), (2, 3), (2, 16), (3, 4), (3, 14), (3, 16), (3, 19), (4, 5), (4, 14), (5, 6), (5, 14), (5, 17), (6, 7), (6, 17), (7, 8), (7, 13), (7, 17), (8, 9), (8, 13), (9, 10), (9, 12), (9, 13), (9, 15), (10, 11), (10, 12), (11, 12), (11, 18), (12, 15), (12, 18), (12, 20), (13, 15), (13, 17), (13, 21), (14, 17), (14, 19), (15, 20), (15, 21), (16, 18), (16, 19), (17, 19), (17, 21), (18, 19), (18, 20), (19, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [25, 27, 32], [[25, 27, 32]]⟩,
  ⟨[(1, 2)], 1, [26, 35], [[26, 27, 35]]⟩,
  ⟨[], 1, [37, 41], [[35, 37, 41]]⟩,
  ⟨[(1, 3)], 2, [34, 50], [[40, 41, 50], [32, 34, 40]]⟩,
  ⟨[], 1, [48, 49], [[48, 49, 50]]⟩,
  ⟨[(3, 5)], 2, [33, 46], [[46, 47, 48], [33, 34, 47]]⟩,
  ⟨[(3, 5)], 1, [44, 45], [[44, 45, 49]]⟩,
  ⟨[(5, 6)], 1, [38, 39], [[38, 39, 44]]⟩,
  ⟨[], 1, [9, 11], [[9, 11, 39]]⟩,
  ⟨[(3, 7)], 2, [10, 42], [[10, 11, 43], [42, 43, 46]]⟩,
  ⟨[(1, 7), (5, 8)], 2, [36], [[36, 37, 45]]⟩,
  ⟨[(4, 7)], 1, [30, 31], [[30, 31, 33]]⟩,
  ⟨[(0, 8)], 2, [24, 28], [[28, 29, 30], [24, 25, 29]]⟩,
  ⟨[(0, 8)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(5, 7)], 2, [0, 4], [[4, 5, 42], [0, 2, 5]]⟩,
  ⟨[(1, 7)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(2, 8)], 1, [22, 23], [[22, 23, 26]]⟩,
  ⟨[(4, 8)], 2, [19, 21], [[19, 20, 23], [20, 21, 36]]⟩,
  ⟨[(6, 9)], 1, [15, 16], [[15, 16, 38]]⟩,
  ⟨[(3, 10)], 2, [8, 12], [[12, 13, 15], [8, 9, 13]]⟩,
  ⟨[(3, 9), (6, 10)], 2, [14, 17], [[17, 18, 21], [14, 16, 18]]⟩,
  ⟨[(0, 1), (1, 7), (4, 6), (5, 9), (6, 10), (7, 8), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[38424905, 1200457, 585, 139088201, 17, 69961, 4, 2121, 17218294089, 137440153929],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [11], [], [8], [], [], [8, 9], [], [], [3], [], [2, 3], [], [], [1], [], [], [0, 1], [], [5], [], [], [5, 7], [], [], [14], [13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [5, 7, 28], [0, 1, 6], [], [2, 3, 4], [19], [26, 29], [5, 7, 27, 28], [10, 11], [8, 9, 17], [2, 3, 4, 19, 20], [0, 1, 6, 16], [8, 9, 10, 11, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 16, 19, 20, 21, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 6, 16, 19, 20, 21], [5, 7, 25, 26, 27, 28, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0931


open D0931
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0931
namespace Bench.D1668
namespace D1668
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 17), (1, 19), (2, 3), (2, 17), (3, 4), (3, 15), (3, 17), (4, 5), (4, 14), (4, 15), (5, 6), (5, 13), (5, 14), (6, 7), (6, 13), (7, 8), (7, 12), (7, 13), (8, 9), (8, 12), (8, 16), (9, 10), (9, 16), (9, 20), (10, 11), (10, 20), (11, 18), (11, 19), (11, 20), (12, 13), (12, 14), (12, 16), (13, 14), (14, 15), (14, 16), (14, 18), (14, 20), (15, 17), (15, 18), (15, 19), (16, 20), (17, 19), (18, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [22, 24, 26], [[22, 24, 26]]⟩,
  ⟨[(1, 2)], 1, [23, 35], [[23, 24, 35]]⟩,
  ⟨[(1, 3)], 1, [27, 44], [[26, 27, 44]]⟩,
  ⟨[(1, 3)], 2, [34, 40], [[38, 40, 44], [34, 35, 38]]⟩,
  ⟨[(3, 4)], 1, [33, 36], [[33, 34, 36]]⟩,
  ⟨[(2, 5)], 2, [19, 21], [[19, 20, 23], [20, 21, 33]]⟩,
  ⟨[], 1, [17, 18], [[17, 18, 21]]⟩,
  ⟨[(2, 5)], 2, [14, 16], [[15, 16, 36], [14, 15, 18]]⟩,
  ⟨[], 1, [11, 12], [[11, 12, 16]]⟩,
  ⟨[], 1, [13, 37], [[12, 13, 37]]⟩,
  ⟨[(3, 7)], 2, [42, 47], [[37, 39, 42], [39, 40, 47]]⟩,
  ⟨[(7, 8)], 1, [43, 46], [[42, 43, 46]]⟩,
  ⟨[(7, 8)], 2, [31, 32], [[30, 31, 46], [30, 32, 47]]⟩,
  ⟨[(1, 8)], 2, [25, 28], [[28, 29, 32], [25, 27, 29]]⟩,
  ⟨[(1, 9)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(7, 9)], 2, [4, 41], [[41, 43, 45], [4, 5, 45]]⟩,
  ⟨[(3, 9)], 2, [8, 10], [[8, 9, 13], [9, 10, 41]]⟩,
  ⟨[(3, 9)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(0, 7), (1, 9), (2, 10), (4, 6), (6, 10), (7, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1198409, 35145, 4425, 585, 17451337, 17, 1380600137, 4, 139086153],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [6], [], [0], [], [], [0, 1], [], [], [2], [], [], [16], [], [18], [], [], [18, 19], [], [20], [], [], [27], [], [], [9], [], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [8, 9], [18, 19, 21], [16, 17, 18, 19, 21, 22], [20, 26], [16, 17], [2, 15], [16, 17, 18, 19, 20, 21, 22, 24, 26], [8, 9, 11, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 3], [2, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 3, 4, 5, 6], [25, 27], [5, 6], [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [8, 9, 11]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1668


open D1668
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1668
namespace Bench.D1681
namespace D1681
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 20), (1, 21), (2, 3), (2, 18), (2, 20), (3, 4), (3, 18), (4, 5), (4, 18), (4, 19), (5, 6), (5, 13), (5, 15), (5, 19), (6, 7), (6, 12), (6, 15), (7, 8), (7, 12), (7, 17), (8, 9), (8, 17), (9, 10), (9, 14), (9, 17), (10, 11), (10, 14), (11, 13), (11, 14), (11, 21), (12, 15), (12, 16), (12, 17), (13, 14), (13, 15), (13, 16), (13, 19), (13, 20), (13, 21), (14, 16), (14, 17), (15, 16), (16, 17), (18, 19), (18, 20), (19, 20), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [15, 17, 40], [[15, 17, 40]]⟩,
  ⟨[(0, 2)], 1, [16, 38], [[15, 16, 38]]⟩,
  ⟨[(0, 3)], 1, [41, 49], [[40, 41, 49]]⟩,
  ⟨[(0, 4)], 1, [39, 45], [[38, 39, 45]]⟩,
  ⟨[(4, 5)], 1, [37, 43], [[37, 39, 43]]⟩,
  ⟨[(3, 6)], 1, [42, 50], [[41, 42, 50]]⟩,
  ⟨[(5, 7)], 2, [32, 33], [[31, 32, 37], [31, 33, 42]]⟩,
  ⟨[(1, 7)], 1, [11, 13], [[11, 13, 17]]⟩,
  ⟨[(0, 7)], 2, [12, 48], [[12, 13, 47], [47, 48, 49]]⟩,
  ⟨[(4, 8)], 1, [34, 35], [[34, 35, 45]]⟩,
  ⟨[(3, 8)], 2, [36, 44], [[35, 36, 46], [43, 44, 46]]⟩,
  ⟨[(1, 9)], 1, [2], [[1, 2, 33]]⟩,
  ⟨[(5, 8)], 2, [0, 4], [[0, 2, 5], [4, 5, 50]]⟩,
  ⟨[(2, 8), (3, 9)], 2, [14, 19], [[19, 20, 34], [14, 16, 20]]⟩,
  ⟨[(5, 8)], 2, [18, 23], [[22, 23, 36], [18, 19, 22]]⟩,
  ⟨[(3, 8), (4, 9)], 2, [3, 7], [[3, 4, 8], [7, 8, 48]]⟩,
  ⟨[(7, 8)], 2, [6, 9], [[9, 10, 12], [6, 7, 10]]⟩,
  ⟨[(1, 9)], 1, [27, 28], [[27, 28, 44]]⟩,
  ⟨[(6, 10)], 2, [26, 29], [[29, 30, 32], [26, 27, 30]]⟩,
  ⟨[(4, 9), (6, 10)], 2, [21, 24], [[24, 25, 28], [21, 23, 25]]⟩,
  ⟨[(0, 2), (1, 7), (2, 8), (3, 7), (4, 8), (6, 7), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[543305, 35401, 153373257, 68169, 34360281673, 8669769, 137, 8777, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [13], [], [], [7], [], [6], [], [5, 6], [], [], [], [], [21], [], [], [12], [], [10], [], [], [1], [], [], [0, 1], [], [3], [0, 1, 2, 3, 4, 9, 10, 11, 12, 16, 17, 18, 22, 25, 26, 28], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [11, 12], [], [9, 10], [0, 1, 4, 9, 10, 11, 12, 16, 17, 18, 25, 26, 28], [28], [11, 12, 18, 26, 28], [21, 29], [5, 6, 7, 8, 19, 20, 21, 27, 29], [5, 6, 7, 8, 13, 14, 19, 20, 21, 24, 27, 29], [0, 1, 4, 9, 10, 16, 17], [0, 1, 4], [11, 12, 18], [9, 10, 16], [5, 6, 19], [7, 8], [5, 6, 7, 8, 19, 20], [13, 14]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1681


open D1681
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1681
namespace Bench.D1683
namespace D1683
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 19), (1, 21), (2, 3), (2, 20), (2, 21), (3, 4), (3, 18), (3, 20), (4, 5), (4, 18), (5, 6), (5, 12), (5, 16), (5, 18), (6, 7), (6, 12), (7, 8), (7, 12), (7, 15), (8, 9), (8, 13), (8, 15), (9, 10), (9, 13), (10, 11), (10, 13), (10, 14), (11, 14), (11, 16), (11, 19), (12, 15), (12, 16), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (16, 17), (16, 18), (16, 19), (17, 18), (17, 19), (17, 20), (17, 21), (18, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [41, 42, 44], [[41, 42, 44]]⟩,
  ⟨[(0, 2)], 1, [43, 45], [[41, 43, 45]]⟩,
  ⟨[(0, 3)], 1, [46, 48], [[44, 46, 48]]⟩,
  ⟨[(0, 4)], 2, [49, 50], [[46, 47, 50], [45, 47, 49]]⟩,
  ⟨[(2, 4)], 1, [32, 33], [[32, 33, 43]]⟩,
  ⟨[], 1, [2], [[1, 2, 33]]⟩,
  ⟨[(3, 4)], 2, [0, 5], [[0, 2, 4], [4, 5, 49]]⟩,
  ⟨[(1, 5)], 1, [16, 17], [[16, 17, 42]]⟩,
  ⟨[(0, 6)], 1, [10, 11], [[10, 11, 48]]⟩,
  ⟨[(0, 7)], 2, [9, 12], [[9, 10, 13], [12, 13, 17]]⟩,
  ⟨[(0, 6), (2, 7)], 2, [6, 8], [[7, 8, 50], [6, 7, 11]]⟩,
  ⟨[(3, 7)], 1, [31, 39], [[31, 32, 39]]⟩,
  ⟨[(7, 8)], 1, [28, 30], [[28, 30, 31]]⟩,
  ⟨[], 1, [29, 36], [[29, 30, 36]]⟩,
  ⟨[(7, 9)], 2, [37, 40], [[38, 39, 40], [36, 37, 38]]⟩,
  ⟨[(1, 9), (3, 10)], 2, [3], [[3, 5, 8]]⟩,
  ⟨[(7, 9)], 1, [26, 27], [[26, 27, 29]]⟩,
  ⟨[(1, 9)], 2, [23, 25], [[23, 24, 27], [24, 25, 37]]⟩,
  ⟨[(3, 9), (5, 10)], 2, [15, 34], [[15, 16, 35], [34, 35, 40]]⟩,
  ⟨[(9, 10)], 1, [14, 19], [[14, 15, 19]]⟩,
  ⟨[(9, 10)], 2, [18, 22], [[18, 19, 21], [21, 22, 34]]⟩,
  ⟨[(5, 10)], 2, [20], [[20, 22, 25]]⟩,
  ⟨[(0, 4), (1, 7), (2, 6), (3, 4), (4, 6), (5, 9), (6, 9), (7, 10), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[37449, 18109001, 1150571081, 4477513, 70217, 2199023325769, 1097, 4, 137, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [21], [], [], [], [9], [], [], [16], [], [17], [], [], [], [17, 18], [], [3], [], [1, 3], [], [], [], [0], [], [6], [], [6, 8], [], [13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29], [1, 2, 3], [4], [6, 8, 12], [0, 7], [0, 6, 7, 8, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12], [1, 2, 3, 4, 5], [], [17, 18, 20], [9, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 28, 29], [17, 18, 20, 29], [9, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 29], [16, 17, 18, 19, 20, 27, 29], [9, 15, 16, 17, 18, 19, 20, 25, 27, 29], [16, 19], [21, 22], [9, 15]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1683


open D1683
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1683
namespace Bench.D1684
namespace D1684
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 14), (1, 21), (2, 3), (2, 14), (2, 18), (3, 4), (3, 15), (3, 17), (3, 18), (4, 5), (4, 17), (5, 6), (5, 16), (5, 17), (6, 7), (6, 12), (6, 16), (7, 8), (7, 12), (8, 9), (8, 12), (8, 20), (9, 10), (9, 13), (9, 15), (9, 20), (10, 11), (10, 13), (11, 13), (11, 21), (12, 16), (12, 20), (13, 15), (13, 19), (13, 21), (14, 18), (14, 19), (14, 21), (15, 16), (15, 17), (15, 18), (15, 19), (15, 20), (16, 17), (16, 20), (18, 19), (19, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [37, 38, 50], [[37, 38, 50]]⟩,
  ⟨[], 1, [40, 41], [[40, 41, 50]]⟩,
  ⟨[(2, 3)], 1, [39, 49], [[39, 40, 49]]⟩,
  ⟨[(0, 3)], 2, [36, 44], [[36, 37, 45], [44, 45, 49]]⟩,
  ⟨[(2, 4)], 1, [4, 5], [[4, 5, 41]]⟩,
  ⟨[(0, 5)], 2, [3, 8], [[7, 8, 39], [3, 4, 7]]⟩,
  ⟨[(0, 5)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [33], [[1, 2, 33]]⟩,
  ⟨[(1, 5)], 2, [32], [[32, 33, 38]]⟩,
  ⟨[(3, 5)], 1, [27, 28], [[27, 28, 36]]⟩,
  ⟨[], 1, [29, 46], [[28, 29, 46]]⟩,
  ⟨[], 1, [42, 48], [[42, 46, 48]]⟩,
  ⟨[(7, 8)], 1, [43, 47], [[42, 43, 47]]⟩,
  ⟨[(2, 9)], 2, [11, 12], [[10, 11, 43], [10, 12, 44]]⟩,
  ⟨[(8, 9)], 1, [9, 14], [[9, 11, 14]]⟩,
  ⟨[(2, 9)], 2, [13, 16], [[16, 17, 47], [13, 14, 17]]⟩,
  ⟨[(0, 9), (8, 10)], 2, [6], [[6, 8, 12]]⟩,
  ⟨[(6, 9)], 1, [23, 25], [[23, 25, 29]]⟩,
  ⟨[(7, 9)], 2, [24, 34], [[34, 35, 48], [24, 25, 35]]⟩,
  ⟨[(8, 9)], 2, [15, 19], [[15, 16, 20], [19, 20, 34]]⟩,
  ⟨[(3, 9), (5, 10)], 2, [26, 30], [[26, 27, 31], [30, 31, 32]]⟩,
  ⟨[(5, 9), (8, 10)], 2, [18, 21], [[18, 19, 22], [21, 22, 24]]⟩,
  ⟨[(0, 1), (1, 4), (2, 6), (3, 6), (5, 6), (6, 9), (7, 10), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[565833, 145007177, 17, 1097, 74313, 2121, 265, 137583960649, 35955273, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [21], [], [23], [], [], [], [], [9], [], [12], [], [], [11, 12], [], [], [4], [], [0], [], [0, 1], [], [], [], [0, 1, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17], [8], [], [2], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29], [4, 5], [0, 1, 7], [0, 1, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18], [], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29], [22, 23], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 25, 26, 27], [21, 24], [10, 11, 12, 13, 15], [13], [9, 14], [0, 1, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 25], [0, 1, 4, 5, 6, 7, 10, 11, 12, 13, 15, 16], [10, 11, 12], [0, 1, 4, 5, 6, 7], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 25, 26], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1684


open D1684
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1684
noncomputable def D0928seed1_0 := weave 18 Bench.D0928.init Bench.D0929.init
noncomputable def D0928seed1_1 := weave 18 Bench.D0930.init Bench.D0931.init
noncomputable def D0928seed1_2 := weave 18 Bench.D1668.init Bench.D1681.init
noncomputable def D0928seed1_3 := weave 18 Bench.D1683.init Bench.D1684.init
noncomputable def D0928seed2_0 := weave 19 D0928seed1_0 D0928seed1_1
noncomputable def D0928seed2_1 := weave 19 D0928seed1_2 D0928seed1_3
noncomputable def D0928seed3_0 := weave 20 D0928seed2_0 D0928seed2_1
theorem D0928v0 : Verified Wide12x3.dims Wide12x3.wires D0928seed3_0 0 D0928seed3_0 := start _ _ _
theorem D0928ck6 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 6 D0928seed3_0 = true := by decide +kernel
theorem D0928v6 : Verified Wide12x3.dims Wide12x3.wires D0928seed3_0 6 (validMask Wide12x3.dims) := chunk_verified (n:=6) Wide12x3.good Wide12x3.perm D0928v0 D0928ck6
theorem D0928split3_0 : Full Wide12x2.dims Wide12x2.wires D0928seed2_0 6 ∧ Full Wide12x2.dims Wide12x2.wires D0928seed2_1 6 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D0928v6
theorem D0928split2_0 : Full Wide12x1.dims Wide12x1.wires D0928seed1_0 6 ∧ Full Wide12x1.dims Wide12x1.wires D0928seed1_1 6 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0928split3_0.1
theorem D0928split2_1 : Full Wide12x1.dims Wide12x1.wires D0928seed1_2 6 ∧ Full Wide12x1.dims Wide12x1.wires D0928seed1_3 6 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0928split3_0.2
theorem D0928split1_0 : Full gs net Bench.D0928.init 6 ∧ Full gs net Bench.D0929.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0928split2_0.1
theorem D0928split1_1 : Full gs net Bench.D0930.init 6 ∧ Full gs net Bench.D0931.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0928split2_0.2
theorem D0928split1_2 : Full gs net Bench.D1668.init 6 ∧ Full gs net Bench.D1681.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0928split2_1.1
theorem D0928split1_3 : Full gs net Bench.D1683.init 6 ∧ Full gs net Bench.D1684.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0928split2_1.2
theorem Bench.D0928.result : Certified Bench.D0928.D0928.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0928.program_ok routing D0928split1_0.1
#print axioms Bench.D0928.result
theorem Bench.D0929.result : Certified Bench.D0929.D0929.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0929.program_ok routing D0928split1_0.2
#print axioms Bench.D0929.result
theorem Bench.D0930.result : Certified Bench.D0930.D0930.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0930.program_ok routing D0928split1_1.1
#print axioms Bench.D0930.result
theorem Bench.D0931.result : Certified Bench.D0931.D0931.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0931.program_ok routing D0928split1_1.2
#print axioms Bench.D0931.result
theorem Bench.D1668.result : Certified Bench.D1668.D1668.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1668.program_ok routing D0928split1_2.1
#print axioms Bench.D1668.result
theorem Bench.D1681.result : Certified Bench.D1681.D1681.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1681.program_ok routing D0928split1_2.2
#print axioms Bench.D1681.result
theorem Bench.D1683.result : Certified Bench.D1683.D1683.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1683.program_ok routing D0928split1_3.1
#print axioms Bench.D1683.result
theorem Bench.D1684.result : Certified Bench.D1684.D1684.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1684.program_ok routing D0928split1_3.2
#print axioms Bench.D1684.result
