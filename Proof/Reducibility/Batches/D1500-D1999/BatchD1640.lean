import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D1640
namespace D1640
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 17), (1, 19), (2, 3), (2, 17), (3, 4), (3, 13), (3, 17), (4, 5), (4, 12), (4, 13), (5, 6), (5, 12), (6, 7), (6, 12), (6, 14), (7, 8), (7, 14), (7, 15), (8, 9), (8, 15), (8, 16), (9, 10), (9, 16), (10, 11), (10, 16), (10, 18), (11, 18), (11, 19), (12, 13), (12, 14), (13, 14), (13, 15), (13, 16), (13, 17), (13, 18), (14, 15), (15, 16), (16, 18), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[], 1, [30, 44], [[30, 31, 44]]⟩,
  ⟨[], 1, [42, 43], [[42, 43, 44]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[4, 5, 43], [0, 2, 5]]⟩,
  ⟨[(0, 3)], 1, [37, 38], [[37, 38, 42]]⟩,
  ⟨[(0, 4)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(3, 4)], 2, [6, 9], [[6, 7, 10], [9, 10, 37]]⟩,
  ⟨[(1, 5)], 1, [27, 29], [[27, 29, 30]]⟩,
  ⟨[(0, 5)], 2, [28, 36], [[36, 38, 41], [28, 29, 41]]⟩,
  ⟨[(5, 6)], 1, [25, 26], [[25, 26, 28]]⟩,
  ⟨[], 1, [22, 24], [[22, 24, 26]]⟩,
  ⟨[(5, 7)], 2, [23, 35], [[35, 36, 40], [23, 24, 40]]⟩,
  ⟨[], 1, [34, 39], [[34, 35, 39]]⟩,
  ⟨[(7, 8)], 2, [19, 20], [[20, 21, 39], [19, 21, 23]]⟩,
  ⟨[(7, 9)], 1, [32, 33], [[32, 33, 34]]⟩,
  ⟨[(1, 10)], 2, [8, 12], [[12, 13, 32], [8, 9, 13]]⟩,
  ⟨[(1, 9), (7, 10)], 2, [16, 17], [[17, 18, 33], [16, 18, 20]]⟩,
  ⟨[(7, 9)], 2, [11, 14], [[14, 15, 17], [11, 12, 15]]⟩,
  ⟨[(0, 2), (1, 3), (2, 4), (4, 9), (5, 10), (6, 7), (7, 8), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4425, 585, 280905, 2181449, 17385801, 17, 575228233, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [22], [], [19], [], [], [17, 19], [], [], [5], [], [1], [], [0, 1], [], [], [3], [], [], [8], [], [], [12], [], [12, 13], [], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [4, 5], [0, 1, 2], [0, 1, 2, 4, 5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [3, 7], [8, 11], [12, 13, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20], [21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1640


open D1640
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1640
namespace Bench.D1641
namespace D1641
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 16), (1, 19), (2, 3), (2, 16), (3, 4), (3, 16), (3, 18), (4, 5), (4, 18), (5, 6), (5, 12), (5, 13), (5, 18), (6, 7), (6, 13), (7, 8), (7, 13), (7, 17), (8, 9), (8, 14), (8, 17), (9, 10), (9, 14), (9, 15), (10, 11), (10, 15), (11, 15), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (13, 17), (14, 15), (14, 17), (15, 19), (16, 18), (16, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [23, 24, 41], [[23, 24, 41]]⟩,
  ⟨[], 1, [33, 36], [[33, 36, 41]]⟩,
  ⟨[(0, 3)], 1, [22, 26], [[22, 23, 26]]⟩,
  ⟨[(2, 3)], 2, [27, 34], [[33, 34, 40], [26, 27, 40]]⟩,
  ⟨[(0, 4)], 1, [32, 39], [[32, 36, 39]]⟩,
  ⟨[(1, 4)], 2, [19, 20], [[19, 21, 24], [20, 21, 39]]⟩,
  ⟨[(1, 5)], 1, [14, 15], [[14, 15, 32]]⟩,
  ⟨[(1, 5)], 2, [13, 17], [[13, 15, 18], [17, 18, 20]]⟩,
  ⟨[(3, 6)], 1, [25, 29], [[25, 27, 29]]⟩,
  ⟨[], 1, [28, 30], [[28, 29, 30]]⟩,
  ⟨[(0, 7)], 2, [31, 38], [[34, 38, 42], [30, 31, 42]]⟩,
  ⟨[], 1, [35, 44], [[35, 38, 44]]⟩,
  ⟨[(1, 9)], 2, [16, 43], [[35, 37, 43], [14, 16, 37]]⟩,
  ⟨[(7, 9)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(1, 8)], 2, [0, 4], [[4, 5, 44], [0, 2, 5]]⟩,
  ⟨[(1, 9)], 1, [11, 12], [[11, 12, 16]]⟩,
  ⟨[(7, 9)], 2, [8, 9], [[8, 10, 12], [9, 10, 43]]⟩,
  ⟨[(1, 9)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(0, 8), (1, 9), (2, 10), (3, 9), (4, 7), (6, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18761, 35145, 9054537, 139077961, 17, 2238793, 1097, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [6], [], [1], [], [0, 1], [], [], [2], [], [], [], [2, 4], [], [15], [], [15, 16], [], [], [], [18], [], [23], [], [], [14], [13, 14], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [17], [15, 16, 17, 18, 19, 20, 24, 25], [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 8, 9], [15, 16, 17, 19, 20], [2, 4, 9], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10], [15, 16, 19], [22, 23], [18, 25], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 3], [5, 6]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1641


open D1641
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1641
namespace Bench.D1646
namespace D1646
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 17), (1, 19), (2, 3), (2, 17), (3, 4), (3, 16), (3, 17), (4, 5), (4, 13), (4, 16), (5, 6), (5, 13), (6, 7), (6, 13), (6, 14), (7, 8), (7, 14), (7, 15), (8, 9), (8, 15), (9, 10), (9, 12), (9, 15), (10, 11), (10, 12), (10, 18), (11, 18), (11, 19), (12, 15), (12, 16), (12, 18), (13, 14), (13, 16), (14, 15), (14, 16), (15, 16), (16, 17), (16, 18), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[], 1, [30, 44], [[30, 31, 44]]⟩,
  ⟨[(0, 2)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 2)], 2, [4, 42], [[4, 5, 43], [42, 43, 44]]⟩,
  ⟨[(2, 3)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(2, 4)], 1, [40, 41], [[40, 41, 42]]⟩,
  ⟨[(2, 5)], 2, [6, 9], [[6, 7, 10], [9, 10, 40]]⟩,
  ⟨[(2, 5)], 1, [33, 34], [[33, 34, 41]]⟩,
  ⟨[], 1, [28, 29], [[28, 29, 34]]⟩,
  ⟨[(5, 7)], 1, [32, 39], [[32, 33, 39]]⟩,
  ⟨[(6, 8)], 2, [24, 26], [[24, 25, 28], [25, 26, 32]]⟩,
  ⟨[(1, 7), (5, 8)], 2, [27], [[27, 29, 30]]⟩,
  ⟨[(5, 7)], 1, [22, 23], [[22, 23, 26]]⟩,
  ⟨[(6, 8)], 1, [37, 38], [[37, 38, 39]]⟩,
  ⟨[(6, 9)], 2, [19, 20], [[20, 21, 37], [19, 21, 23]]⟩,
  ⟨[], 1, [16, 18], [[16, 18, 20]]⟩,
  ⟨[(6, 9)], 2, [17, 36], [[17, 18, 35], [35, 36, 38]]⟩,
  ⟨[(2, 9)], 2, [8, 12], [[8, 9, 13], [12, 13, 36]]⟩,
  ⟨[(2, 9)], 2, [11, 14], [[11, 12, 15], [14, 15, 17]]⟩,
  ⟨[(1, 3), (2, 4), (3, 4), (4, 9), (5, 10), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[38357321, 4425, 280905, 2181449, 585, 17, 558451017, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [23], [], [20], [], [], [17, 20], [], [], [2], [], [0], [], [0, 1], [], [], [6], [], [], [8], [], [], [8, 10], [], [12], [], [11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [8, 10, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14], [12, 15], [0, 1, 4], [2, 3], [6, 7], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5, 6, 7, 9], [17, 18, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20], [21, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1646


open D1646
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1646
namespace Bench.D1649
namespace D1649
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 12), (1, 2), (1, 12), (1, 18), (1, 19), (2, 3), (2, 19), (3, 4), (3, 14), (3, 19), (4, 5), (4, 14), (5, 6), (5, 13), (5, 14), (6, 7), (6, 13), (6, 17), (7, 8), (7, 15), (7, 17), (8, 9), (8, 15), (9, 10), (9, 15), (9, 16), (10, 11), (10, 16), (11, 12), (11, 16), (12, 16), (12, 18), (13, 14), (13, 17), (13, 18), (14, 18), (14, 19), (15, 16), (15, 17), (15, 18), (16, 18), (17, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 30], [[1, 2, 30]]⟩,
  ⟨[], 1, [31, 32], [[30, 31, 32]]⟩,
  ⟨[(0, 2)], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[(0, 2)], 2, [5, 42], [[4, 5, 33], [32, 33, 42]]⟩,
  ⟨[], 1, [39, 41], [[39, 41, 42]]⟩,
  ⟨[], 1, [40, 43], [[40, 41, 43]]⟩,
  ⟨[], 1, [35, 36], [[35, 36, 43]]⟩,
  ⟨[(5, 6)], 1, [18, 19], [[18, 19, 35]]⟩,
  ⟨[(6, 7)], 1, [14, 15], [[14, 15, 18]]⟩,
  ⟨[(5, 7)], 2, [16, 37], [[15, 16, 34], [34, 36, 37]]⟩,
  ⟨[(2, 7)], 2, [6, 38], [[37, 38, 44], [5, 6, 44]]⟩,
  ⟨[(4, 7), (6, 8)], 2, [17, 21], [[21, 22, 40], [17, 19, 22]]⟩,
  ⟨[(2, 8)], 1, [12, 13], [[12, 13, 16]]⟩,
  ⟨[(6, 8)], 2, [9, 11], [[9, 10, 13], [10, 11, 38]]⟩,
  ⟨[(4, 8)], 2, [3, 7], [[7, 8, 11], [3, 6, 8]]⟩,
  ⟨[(2, 9)], 1, [20, 24], [[20, 21, 24]]⟩,
  ⟨[(3, 9)], 2, [23, 27], [[26, 27, 39], [23, 24, 26]]⟩,
  ⟨[(1, 9)], 2, [25, 28], [[28, 29, 31], [25, 27, 29]]⟩,
  ⟨[(1, 8), (3, 4), (4, 6), (6, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 37513, 1161, 2249353, 143807113, 545417, 33, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [23], [], [], [], [6], [], [], [5, 6], [], [7], [], [], [7, 9], [], [16], [], [], [], [11], [], [4], [], [3, 4], [], [], [1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [21, 23], [7, 9, 14], [16, 17], [5, 6, 7, 8, 9, 12, 13, 14, 15], [5, 6, 8, 12, 13], [5, 6, 8], [2, 3, 4], [10, 11], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18], [13]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1649


open D1649
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1649
namespace Bench.D1662
namespace D1662
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 15), (1, 18), (1, 20), (2, 3), (2, 18), (3, 4), (3, 18), (3, 19), (4, 5), (4, 12), (4, 19), (5, 6), (5, 12), (5, 17), (6, 7), (6, 17), (7, 8), (7, 13), (7, 16), (7, 17), (8, 9), (8, 13), (9, 10), (9, 13), (9, 14), (10, 11), (10, 14), (11, 14), (11, 20), (12, 16), (12, 17), (12, 19), (13, 14), (13, 15), (13, 16), (13, 18), (13, 19), (14, 15), (14, 20), (15, 18), (15, 20), (16, 17), (16, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 34, 45], [[33, 34, 45]]⟩,
  ⟨[], 1, [22, 23], [[22, 23, 45]]⟩,
  ⟨[], 1, [18, 19], [[18, 19, 23]]⟩,
  ⟨[(1, 3)], 2, [15, 16], [[15, 17, 19], [16, 17, 34]]⟩,
  ⟨[(2, 4)], 1, [21, 38], [[21, 22, 38]]⟩,
  ⟨[(0, 4)], 2, [35, 40], [[38, 40, 46], [33, 35, 46]]⟩,
  ⟨[(2, 5)], 2, [12, 14], [[13, 14, 35], [12, 13, 16]]⟩,
  ⟨[(2, 5)], 1, [39, 47], [[39, 40, 47]]⟩,
  ⟨[(2, 5)], 2, [9, 10], [[10, 11, 47], [9, 11, 14]]⟩,
  ⟨[(2, 6)], 1, [37, 43], [[37, 39, 43]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 43]]⟩,
  ⟨[(7, 8)], 1, [6, 44], [[4, 6, 44]]⟩,
  ⟨[(6, 8)], 2, [36, 42], [[41, 42, 44], [36, 37, 41]]⟩,
  ⟨[(6, 9)], 1, [0, 2], [[0, 2, 6]]⟩,
  ⟨[], 1, [32], [[1, 2, 32]]⟩,
  ⟨[(6, 9)], 2, [31], [[31, 32, 42]]⟩,
  ⟨[(2, 8), (7, 9)], 2, [3, 7], [[7, 8, 10], [3, 5, 8]]⟩,
  ⟨[(2, 9)], 1, [27, 28], [[27, 28, 36]]⟩,
  ⟨[(0, 10)], 2, [20, 24], [[20, 21, 25], [24, 25, 27]]⟩,
  ⟨[(0, 9), (7, 10)], 2, [26, 29], [[29, 30, 31], [26, 28, 30]]⟩,
  ⟨[(0, 6), (1, 8), (3, 5), (6, 8), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[8841, 2396809, 286560905, 17, 4493961, 135817, 33, 2185, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [9], [], [6], [], [5, 6], [], [], [], [16], [], [19], [], [], [23], [], [], [], [23, 25], [], [2], [], [2, 3], [], [], [1], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [19, 23, 24, 25, 26, 27], [19, 24], [16, 18], [2, 3, 4], [5, 6, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [22], [5, 6, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 4, 5, 6, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [13], [9, 12], [23, 25, 26], [16, 18, 19, 21, 23, 24, 25, 26, 27], [5, 6, 15]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1662


open D1662
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1662
namespace Bench.D1666
namespace D1666
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 15), (1, 2), (1, 15), (1, 20), (2, 3), (2, 12), (2, 20), (3, 4), (3, 12), (3, 17), (4, 5), (4, 17), (4, 18), (5, 6), (5, 18), (6, 7), (6, 16), (6, 18), (6, 19), (7, 8), (7, 13), (7, 19), (8, 9), (8, 13), (9, 10), (9, 13), (9, 14), (10, 11), (10, 14), (11, 14), (11, 15), (12, 16), (12, 17), (12, 19), (12, 20), (13, 14), (13, 19), (14, 15), (14, 19), (15, 19), (15, 20), (16, 17), (16, 18), (16, 19), (17, 18), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 34, 43], [[33, 34, 43]]⟩,
  ⟨[], 1, [44, 46], [[43, 44, 46]]⟩,
  ⟨[], 1, [13, 14], [[13, 14, 46]]⟩,
  ⟨[(1, 4)], 2, [9, 10], [[10, 11, 34], [9, 11, 13]]⟩,
  ⟨[], 1, [6, 7], [[6, 7, 10]]⟩,
  ⟨[], 1, [8, 36], [[7, 8, 36]]⟩,
  ⟨[], 1, [35, 47], [[35, 36, 47]]⟩,
  ⟨[], 1, [41, 42], [[41, 42, 47]]⟩,
  ⟨[(5, 7)], 2, [3, 4], [[4, 5, 42], [3, 5, 8]]⟩,
  ⟨[(0, 7), (6, 8)], 2, [45], [[33, 35, 45]]⟩,
  ⟨[(6, 7)], 1, [0, 2], [[0, 2, 4]]⟩,
  ⟨[], 1, [32], [[1, 2, 32]]⟩,
  ⟨[(5, 7)], 2, [31, 40], [[39, 40, 41], [31, 32, 39]]⟩,
  ⟨[(2, 7), (6, 8)], 2, [19, 20], [[18, 19, 44], [18, 20, 45]]⟩,
  ⟨[(1, 8)], 2, [12, 15], [[12, 14, 16], [15, 16, 19]]⟩,
  ⟨[(6, 8)], 1, [37, 38], [[37, 38, 40]]⟩,
  ⟨[(1, 8)], 2, [17, 22], [[22, 23, 38], [17, 20, 23]]⟩,
  ⟨[], 1, [21, 25], [[21, 22, 25]]⟩,
  ⟨[(1, 9)], 2, [24, 28], [[24, 25, 27], [27, 28, 37]]⟩,
  ⟨[(2, 9)], 2, [26, 29], [[26, 28, 30], [29, 30, 31]]⟩,
  ⟨[(0, 5), (1, 5), (2, 4), (4, 7), (5, 6), (6, 8), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 4362825, 287478345, 4, 299593, 2121, 16969, 1086025, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [15], [], [], [], [18], [], [22], [], [], [24], [], [], [8], [], [], [8, 9], [], [], [], [6], [], [4], [], [2, 4], [], [], [0], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [8, 9, 10, 22, 23, 24, 25, 26, 27], [22, 23], [8, 9, 10, 11, 16, 22, 23, 24, 25, 26, 27], [18, 21], [2, 3, 4], [5, 6], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 4, 5, 6, 7], [8, 9, 10, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [15, 17], [8, 9, 10, 24, 25, 26], [8, 9, 10], [11], [24, 25], [8, 9, 10, 11, 16, 18, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1666


open D1666
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1666
namespace Bench.D1791
namespace D1791
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 15), (1, 19), (2, 3), (2, 15), (3, 4), (3, 13), (3, 15), (4, 5), (4, 13), (5, 6), (5, 13), (5, 18), (6, 7), (6, 18), (7, 8), (7, 14), (7, 18), (8, 9), (8, 12), (8, 14), (8, 16), (9, 10), (9, 16), (10, 11), (10, 16), (10, 17), (11, 17), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (13, 14), (13, 15), (13, 18), (14, 18), (15, 16), (15, 17), (15, 19), (16, 17), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[], 1, [30, 44], [[30, 31, 44]]⟩,
  ⟨[], 1, [41, 42], [[41, 42, 44]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[0, 2, 5], [4, 5, 42]]⟩,
  ⟨[(0, 3)], 1, [40, 43], [[40, 41, 43]]⟩,
  ⟨[(1, 3)], 2, [27, 28], [[27, 29, 30], [28, 29, 43]]⟩,
  ⟨[(1, 4)], 1, [34, 35], [[34, 35, 40]]⟩,
  ⟨[], 1, [22, 24], [[22, 24, 35]]⟩,
  ⟨[(5, 6)], 1, [23, 33], [[22, 23, 33]]⟩,
  ⟨[(6, 7)], 1, [18, 19], [[18, 19, 23]]⟩,
  ⟨[], 1, [20, 39], [[19, 20, 39]]⟩,
  ⟨[(6, 8)], 2, [32, 38], [[36, 38, 39], [32, 33, 36]]⟩,
  ⟨[(4, 9)], 2, [37], [[32, 34, 37]]⟩,
  ⟨[(1, 7), (5, 8)], 2, [21, 25], [[21, 24, 26], [25, 26, 28]]⟩,
  ⟨[(5, 8)], 1, [9, 10], [[9, 10, 37]]⟩,
  ⟨[(0, 8)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(0, 9)], 1, [8, 12], [[8, 9, 12]]⟩,
  ⟨[(4, 9)], 2, [11, 15], [[11, 12, 14], [14, 15, 38]]⟩,
  ⟨[(6, 9)], 2, [13, 16], [[16, 17, 20], [13, 15, 17]]⟩,
  ⟨[(0, 2), (1, 8), (3, 4), (4, 6), (5, 9), (6, 10), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4532553, 585, 600393, 17, 17115465, 572860745, 35145, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [21], [], [6], [], [], [5, 6], [], [4], [], [2, 4], [], [], [1], [], [], [0, 1], [], [], [14], [], [], [8], [], [8, 9], [], [18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 11, 12, 13, 14, 15], [14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15], [16], [0, 1, 2, 3, 4, 11, 13], [5, 6, 7], [2, 3, 4], [0, 1, 13], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20], [21, 22], [8, 9, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1791


open D1791
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1791
namespace Bench.D1798
namespace D1798
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 18), (1, 19), (2, 3), (2, 18), (3, 4), (3, 15), (3, 18), (4, 5), (4, 15), (5, 6), (5, 14), (5, 15), (6, 7), (6, 12), (6, 14), (7, 8), (7, 12), (8, 9), (8, 12), (8, 13), (9, 10), (9, 13), (9, 16), (10, 11), (10, 16), (10, 17), (11, 17), (11, 19), (12, 13), (12, 14), (13, 14), (13, 16), (14, 15), (14, 16), (14, 17), (14, 18), (15, 18), (16, 17), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [37, 38, 41], [[37, 38, 41]]⟩,
  ⟨[(0, 2)], 1, [34, 35], [[34, 35, 37]]⟩,
  ⟨[], 1, [25, 26], [[25, 26, 35]]⟩,
  ⟨[(0, 3)], 2, [24, 29], [[24, 26, 28], [28, 29, 41]]⟩,
  ⟨[(0, 4)], 1, [21, 23], [[21, 23, 25]]⟩,
  ⟨[(2, 4)], 2, [22, 33], [[22, 23, 32], [32, 33, 34]]⟩,
  ⟨[(1, 5)], 1, [39, 42], [[38, 39, 42]]⟩,
  ⟨[(0, 6)], 1, [27, 30], [[27, 29, 30]]⟩,
  ⟨[(0, 6)], 2, [31, 44], [[30, 31, 43], [42, 43, 44]]⟩,
  ⟨[(6, 7)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[], 2, [0, 4], [[4, 5, 44], [0, 2, 5]]⟩,
  ⟨[(4, 7)], 1, [19, 20], [[19, 20, 22]]⟩,
  ⟨[(1, 7)], 2, [16, 18], [[17, 18, 33], [16, 17, 20]]⟩,
  ⟨[], 1, [13, 14], [[13, 14, 18]]⟩,
  ⟨[(5, 8)], 2, [15, 40], [[14, 15, 36], [36, 39, 40]]⟩,
  ⟨[], 1, [9, 10], [[9, 10, 40]]⟩,
  ⟨[(4, 9)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(4, 9), (8, 10)], 2, [8, 11], [[8, 9, 12], [11, 12, 15]]⟩,
  ⟨[(0, 6), (1, 4), (2, 8), (3, 9), (4, 10), (6, 7), (7, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[141641, 8989001, 18761, 585, 69806409, 556345673, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [12], [], [2], [], [], [2, 3], [], [0], [], [], [0, 1], [], [], [7], [], [9], [], [9, 10], [], [], [20], [], [], [21], [], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [9, 10, 18], [7, 8], [7, 8, 9, 10, 18, 19], [20, 23], [0, 1, 5], [7, 8, 9, 10, 18, 19, 20, 23, 24], [7, 8, 9, 10, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6], [2, 3, 4], [21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25], [11, 12]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1798


open D1798
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1798
noncomputable def D1640seed1_0 := weave 18 Bench.D1640.init Bench.D1641.init
noncomputable def D1640seed1_1 := weave 18 Bench.D1646.init Bench.D1649.init
noncomputable def D1640seed1_2 := weave 18 Bench.D1662.init Bench.D1666.init
noncomputable def D1640seed1_3 := weave 18 Bench.D1791.init Bench.D1798.init
noncomputable def D1640seed2_0 := weave 19 D1640seed1_0 D1640seed1_1
noncomputable def D1640seed2_1 := weave 19 D1640seed1_2 D1640seed1_3
noncomputable def D1640seed3_0 := weave 20 D1640seed2_0 D1640seed2_1
theorem D1640v0 : Verified Wide12x3.dims Wide12x3.wires D1640seed3_0 0 D1640seed3_0 := start _ _ _
theorem D1640ck10 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 10 D1640seed3_0 = true := by decide +kernel
theorem D1640v10 : Verified Wide12x3.dims Wide12x3.wires D1640seed3_0 10 (validMask Wide12x3.dims) := chunk_verified (n:=10) Wide12x3.good Wide12x3.perm D1640v0 D1640ck10
theorem D1640split3_0 : Full Wide12x2.dims Wide12x2.wires D1640seed2_0 10 ∧ Full Wide12x2.dims Wide12x2.wires D1640seed2_1 10 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D1640v10
theorem D1640split2_0 : Full Wide12x1.dims Wide12x1.wires D1640seed1_0 10 ∧ Full Wide12x1.dims Wide12x1.wires D1640seed1_1 10 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D1640split3_0.1
theorem D1640split2_1 : Full Wide12x1.dims Wide12x1.wires D1640seed1_2 10 ∧ Full Wide12x1.dims Wide12x1.wires D1640seed1_3 10 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D1640split3_0.2
theorem D1640split1_0 : Full gs net Bench.D1640.init 10 ∧ Full gs net Bench.D1641.init 10 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1640split2_0.1
theorem D1640split1_1 : Full gs net Bench.D1646.init 10 ∧ Full gs net Bench.D1649.init 10 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1640split2_0.2
theorem D1640split1_2 : Full gs net Bench.D1662.init 10 ∧ Full gs net Bench.D1666.init 10 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1640split2_1.1
theorem D1640split1_3 : Full gs net Bench.D1791.init 10 ∧ Full gs net Bench.D1798.init 10 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1640split2_1.2
theorem Bench.D1640.result : Certified Bench.D1640.D1640.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1640.program_ok routing D1640split1_0.1
#print axioms Bench.D1640.result
theorem Bench.D1641.result : Certified Bench.D1641.D1641.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1641.program_ok routing D1640split1_0.2
#print axioms Bench.D1641.result
theorem Bench.D1646.result : Certified Bench.D1646.D1646.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1646.program_ok routing D1640split1_1.1
#print axioms Bench.D1646.result
theorem Bench.D1649.result : Certified Bench.D1649.D1649.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1649.program_ok routing D1640split1_1.2
#print axioms Bench.D1649.result
theorem Bench.D1662.result : Certified Bench.D1662.D1662.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1662.program_ok routing D1640split1_2.1
#print axioms Bench.D1662.result
theorem Bench.D1666.result : Certified Bench.D1666.D1666.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1666.program_ok routing D1640split1_2.2
#print axioms Bench.D1666.result
theorem Bench.D1791.result : Certified Bench.D1791.D1791.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1791.program_ok routing D1640split1_3.1
#print axioms Bench.D1791.result
theorem Bench.D1798.result : Certified Bench.D1798.D1798.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1798.program_ok routing D1640split1_3.2
#print axioms Bench.D1798.result
