import Wide11x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires11 Routes11
namespace Bench.D0098
namespace D0098
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 11), (1, 2), (1, 11), (1, 15), (1, 18), (2, 3), (2, 15), (3, 4), (3, 12), (3, 15), (4, 5), (4, 12), (4, 13), (5, 6), (5, 13), (5, 14), (6, 7), (6, 14), (7, 8), (7, 14), (7, 17), (8, 9), (8, 17), (9, 10), (9, 16), (9, 17), (10, 11), (10, 16), (11, 16), (11, 18), (12, 13), (12, 15), (12, 16), (12, 18), (13, 14), (13, 16), (13, 17), (14, 17), (15, 18), (16, 17), (16, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [5, 6, 40], [[5, 6, 40]]⟩,
  ⟨[], 1, [33, 35], [[33, 35, 40]]⟩,
  ⟨[], 1, [34, 42], [[34, 35, 42]]⟩,
  ⟨[(1, 3)], 2, [4, 30], [[4, 6, 31], [30, 31, 42]]⟩,
  ⟨[], 1, [28, 29], [[28, 29, 30]]⟩,
  ⟨[(4, 5)], 1, [2], [[1, 2, 28]]⟩,
  ⟨[(3, 4)], 2, [0], [[0, 2, 4]]⟩,
  ⟨[(1, 4)], 1, [32, 37], [[32, 34, 37]]⟩,
  ⟨[(2, 5)], 1, [10, 11], [[10, 11, 33]]⟩,
  ⟨[(4, 6)], 2, [9, 14], [[9, 10, 13], [13, 14, 32]]⟩,
  ⟨[(2, 6)], 1, [38, 41], [[37, 38, 41]]⟩,
  ⟨[(3, 6)], 2, [25, 27], [[26, 27, 41], [25, 26, 29]]⟩,
  ⟨[(0, 6), (4, 7)], 2, [3, 7], [[7, 8, 11], [3, 5, 8]]⟩,
  ⟨[(2, 7)], 1, [12, 16], [[12, 14, 16]]⟩,
  ⟨[(3, 7)], 2, [17, 39], [[16, 17, 36], [36, 38, 39]]⟩,
  ⟨[], 1, [21, 22], [[21, 22, 39]]⟩,
  ⟨[(4, 8)], 2, [20, 23], [[23, 24, 27], [20, 22, 24]]⟩,
  ⟨[(4, 8), (7, 9)], 2, [15, 18], [[18, 19, 21], [15, 17, 19]]⟩,
  ⟨[(0, 1), (1, 6), (3, 5), (4, 5), (5, 8), (6, 9), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 1161, 17033, 135817, 33, 76845705, 4493961, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [17], [], [], [], [9], [], [], [8, 9], [], [13], [], [], [7], [], [], [1], [], [0, 1], [], [], [3], [], [], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24], [11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24], [17, 20], [13, 14], [8, 9, 15], [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 13, 14, 16], [8, 9, 15, 23, 24], [5, 7], [0, 1, 2, 3, 4, 5, 6, 7, 10, 12], [0, 1, 4, 5, 6, 7], [0, 1, 4], [24], [2, 3, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 22, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0098


open D0098
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0098
namespace Bench.D0099
namespace D0099
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 16), (1, 18), (2, 3), (2, 16), (3, 4), (3, 13), (3, 16), (4, 5), (4, 13), (4, 14), (5, 6), (5, 14), (6, 7), (6, 11), (6, 14), (7, 8), (7, 11), (8, 9), (8, 11), (8, 12), (8, 15), (9, 10), (9, 15), (9, 17), (10, 17), (10, 18), (11, 12), (11, 14), (12, 13), (12, 14), (12, 15), (13, 14), (13, 15), (13, 16), (13, 17), (15, 17), (16, 17), (16, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [21, 24, 26], [[21, 24, 26]]⟩,
  ⟨[], 1, [27, 39], [[26, 27, 39]]⟩,
  ⟨[(1, 3)], 1, [23, 34], [[23, 24, 34]]⟩,
  ⟨[(1, 3)], 2, [32, 38], [[32, 34, 36], [36, 38, 39]]⟩,
  ⟨[], 1, [37, 40], [[37, 38, 40]]⟩,
  ⟨[(2, 5)], 1, [25, 28], [[25, 27, 28]]⟩,
  ⟨[(2, 5)], 2, [29, 41], [[40, 41, 42], [28, 29, 42]]⟩,
  ⟨[(5, 6)], 1, [2], [[1, 2, 29]]⟩,
  ⟨[], 2, [0, 4], [[4, 5, 41], [0, 2, 5]]⟩,
  ⟨[(4, 6)], 1, [9, 10], [[9, 10, 37]]⟩,
  ⟨[(3, 7)], 1, [33, 35], [[32, 33, 35]]⟩,
  ⟨[(6, 7)], 2, [8, 13], [[8, 9, 12], [12, 13, 35]]⟩,
  ⟨[(1, 7), (6, 8)], 2, [22, 31], [[22, 23, 30], [30, 31, 33]]⟩,
  ⟨[(3, 7), (4, 8)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(3, 8)], 1, [19, 20], [[19, 20, 22]]⟩,
  ⟨[(4, 8)], 2, [16, 18], [[16, 17, 20], [17, 18, 31]]⟩,
  ⟨[(6, 8)], 2, [11, 14], [[14, 15, 18], [11, 13, 15]]⟩,
  ⟨[(0, 5), (1, 7), (2, 3), (3, 7), (4, 8), (5, 9), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[149833, 8997193, 585, 8521, 17385801, 17, 136923465, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [14], [], [6], [], [], [5, 6], [], [9], [], [], [1], [], [], [0, 1], [], [2], [], [2, 4], [], [], [], [24], [], [18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24], [2, 4, 7], [0, 1, 3], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 7, 8], [22], [9, 10], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 20, 22], [5, 6, 12], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 20, 21, 22, 23, 24], [23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 19, 20, 21, 22, 23, 24], [13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 19, 20, 21, 22, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0099


open D0099
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0099
namespace Bench.D0100
namespace D0100
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 17), (1, 2), (1, 13), (1, 17), (1, 18), (2, 3), (2, 13), (3, 4), (3, 11), (3, 13), (4, 5), (4, 11), (5, 6), (5, 11), (5, 16), (6, 7), (6, 16), (7, 8), (7, 12), (7, 14), (7, 16), (8, 9), (8, 14), (8, 15), (9, 10), (9, 15), (10, 15), (10, 17), (11, 12), (11, 13), (11, 16), (12, 13), (12, 14), (12, 16), (13, 14), (13, 18), (14, 15), (14, 18), (15, 17), (15, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 29], [[1, 2, 29]]⟩,
  ⟨[], 1, [28, 40], [[28, 29, 40]]⟩,
  ⟨[], 1, [41, 42], [[40, 41, 42]]⟩,
  ⟨[(0, 2)], 2, [0, 6], [[5, 6, 42], [0, 2, 5]]⟩,
  ⟨[(0, 3)], 1, [38, 39], [[38, 39, 41]]⟩,
  ⟨[(3, 4)], 1, [24, 25], [[24, 25, 38]]⟩,
  ⟨[(4, 5)], 1, [19, 21], [[19, 21, 24]]⟩,
  ⟨[], 1, [20, 34], [[20, 21, 34]]⟩,
  ⟨[(3, 6)], 2, [33, 37], [[33, 34, 36], [36, 37, 39]]⟩,
  ⟨[(3, 7)], 1, [22, 35], [[20, 22, 35]]⟩,
  ⟨[(6, 7)], 2, [31, 32], [[30, 31, 33], [30, 32, 35]]⟩,
  ⟨[(0, 7), (3, 8)], 2, [4], [[4, 6, 37]]⟩,
  ⟨[(1, 6), (4, 7)], 2, [23, 26], [[23, 25, 27], [26, 27, 28]]⟩,
  ⟨[(1, 7)], 1, [17, 18], [[17, 18, 22]]⟩,
  ⟨[(3, 7)], 2, [14, 15], [[15, 16, 32], [14, 16, 18]]⟩,
  ⟨[(0, 8)], 1, [10, 11], [[10, 11, 31]]⟩,
  ⟨[(0, 9)], 2, [9, 12], [[9, 10, 13], [12, 13, 15]]⟩,
  ⟨[(0, 8), (4, 9)], 2, [3, 7], [[7, 8, 11], [3, 4, 8]]⟩,
  ⟨[(0, 2), (1, 8), (2, 9), (3, 9), (5, 7), (6, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1161, 1200777, 17, 2249353, 34230921, 70281, 4, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [21], [], [], [1], [], [], [0, 1], [], [2], [], [2, 3], [], [], [6], [], [], [], [6, 7], [], [17], [], [], [8], [8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [2, 3, 5, 6, 7, 12, 13], [0, 1, 4], [2, 3, 5], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13], [16], [6, 7, 13], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 16], [10], [17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [20, 21]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0100


open D0100
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0100
namespace Bench.D0102
namespace D0102
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 12), (1, 15), (1, 18), (2, 3), (2, 15), (3, 4), (3, 11), (3, 13), (3, 15), (4, 5), (4, 11), (5, 6), (5, 11), (5, 16), (6, 7), (6, 16), (7, 8), (7, 14), (7, 16), (8, 9), (8, 14), (8, 17), (9, 10), (9, 17), (10, 17), (10, 18), (11, 13), (11, 14), (11, 16), (12, 13), (12, 14), (12, 15), (12, 17), (12, 18), (13, 14), (13, 15), (14, 16), (14, 17), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [4, 5, 35], [[4, 5, 35]]⟩,
  ⟨[(0, 2)], 1, [6, 37], [[4, 6, 37]]⟩,
  ⟨[(0, 3)], 1, [33, 39], [[33, 35, 39]]⟩,
  ⟨[(3, 4)], 1, [34, 38], [[33, 34, 38]]⟩,
  ⟨[(0, 5)], 2, [41, 42], [[34, 36, 41], [36, 37, 42]]⟩,
  ⟨[(0, 5)], 1, [30, 31], [[30, 31, 38]]⟩,
  ⟨[(3, 6)], 2, [10, 12], [[10, 11, 30], [11, 12, 39]]⟩,
  ⟨[(0, 6)], 1, [28, 29], [[28, 29, 42]]⟩,
  ⟨[], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(2, 6)], 2, [0], [[0, 2, 6]]⟩,
  ⟨[(0, 5), (1, 6)], 2, [3, 7], [[3, 5, 8], [7, 8, 12]]⟩,
  ⟨[(4, 6)], 1, [24, 25], [[24, 25, 41]]⟩,
  ⟨[(2, 6)], 2, [23, 26], [[23, 25, 27], [26, 27, 28]]⟩,
  ⟨[(2, 7)], 1, [20, 21], [[20, 21, 24]]⟩,
  ⟨[(3, 7)], 2, [22, 32], [[21, 22, 40], [31, 32, 40]]⟩,
  ⟨[(7, 8)], 1, [18, 19], [[18, 19, 22]]⟩,
  ⟨[(7, 8)], 2, [15, 16], [[15, 17, 19], [16, 17, 32]]⟩,
  ⟨[(0, 8)], 2, [9, 13], [[13, 14, 16], [9, 10, 14]]⟩,
  ⟨[(0, 1), (1, 5), (2, 4), (3, 8), (4, 9), (6, 7), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1161, 17, 2185, 2400905, 33, 139913, 34906761, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [], [13], [], [11], [], [], [], [11, 12], [], [1], [], [0, 1], [], [], [2], [], [], [2, 4], [], [7], [], [], [8], [8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [16], [0, 1, 2, 3, 4, 5, 6], [0, 1, 3], [11, 12, 17, 22, 24], [0, 1, 2, 3, 4, 5, 6, 11, 12, 16, 17, 18, 21, 22, 24], [24], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 16, 17, 18, 19, 21, 22, 24], [13, 23], [0, 1, 2, 3, 4, 5, 6, 16, 18], [11, 12, 17], [2, 4, 5], [7, 10], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0102


open D0102
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0102
namespace Bench.D0107
namespace D0107
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 16), (1, 18), (2, 3), (2, 16), (3, 4), (3, 13), (3, 14), (3, 16), (4, 5), (4, 13), (4, 17), (5, 6), (5, 17), (6, 7), (6, 12), (6, 17), (7, 8), (7, 12), (8, 9), (8, 11), (8, 12), (9, 10), (9, 11), (9, 15), (10, 15), (10, 18), (11, 12), (11, 13), (11, 15), (12, 13), (12, 17), (13, 14), (13, 15), (13, 17), (14, 15), (14, 16), (14, 18), (15, 18), (16, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [23, 24, 30], [[23, 24, 30]]⟩,
  ⟨[], 1, [31, 33], [[30, 31, 33]]⟩,
  ⟨[(0, 3)], 1, [22, 26], [[22, 23, 26]]⟩,
  ⟨[(2, 3)], 2, [27, 36], [[26, 27, 32], [31, 32, 36]]⟩,
  ⟨[(3, 4)], 1, [25, 28], [[25, 27, 28]]⟩,
  ⟨[], 1, [29, 41], [[28, 29, 41]]⟩,
  ⟨[(3, 5)], 2, [35, 40], [[38, 40, 41], [35, 36, 38]]⟩,
  ⟨[], 1, [39, 42], [[39, 40, 42]]⟩,
  ⟨[(5, 7)], 2, [9, 11], [[10, 11, 39], [9, 10, 35]]⟩,
  ⟨[(3, 7)], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(5, 6)], 2, [0, 4], [[4, 5, 42], [0, 2, 5]]⟩,
  ⟨[(5, 7)], 1, [8, 13], [[8, 9, 13]]⟩,
  ⟨[(0, 7)], 2, [14, 34], [[33, 34, 37], [13, 14, 37]]⟩,
  ⟨[(3, 7), (5, 8)], 2, [3, 6], [[3, 4, 7], [6, 7, 11]]⟩,
  ⟨[(3, 8)], 1, [12, 16], [[12, 14, 16]]⟩,
  ⟨[(5, 8)], 2, [15, 18], [[15, 16, 19], [18, 19, 34]]⟩,
  ⟨[(1, 8)], 2, [17, 20], [[17, 18, 21], [20, 21, 24]]⟩,
  ⟨[(0, 6), (1, 7), (2, 3), (3, 6), (4, 5), (5, 7), (6, 8), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9605449, 299337, 585, 1097, 139628873, 17, 16713, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [11], [], [5], [], [], [], [5, 6], [], [9], [], [], [4], [], [], [2, 4], [], [0], [], [], [0, 1], [], [22], [], [19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 24], [0, 1, 2, 3, 4, 7, 8, 9, 23, 24], [20, 22], [2, 3, 4, 7, 8, 9], [2, 3, 4], [14], [0, 1, 2, 3, 4, 7, 8, 9, 20, 21, 22, 23, 24], [8, 9], [0, 1, 2, 3, 4, 7, 8, 9, 14, 17, 20, 21, 22, 23, 24], [5, 6, 13], [5, 6, 10, 11, 13, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24], [10, 11]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0107


open D0107
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0107
namespace Bench.D0111
namespace D0111
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 11), (1, 18), (2, 3), (2, 11), (2, 15), (3, 4), (3, 15), (3, 16), (4, 5), (4, 16), (5, 6), (5, 16), (5, 17), (6, 7), (6, 12), (6, 17), (7, 8), (7, 12), (7, 13), (8, 9), (8, 13), (9, 10), (9, 13), (9, 14), (10, 14), (10, 18), (11, 12), (11, 13), (11, 14), (11, 15), (11, 18), (12, 13), (12, 15), (12, 17), (13, 14), (14, 18), (15, 16), (15, 17), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 29], [[1, 2, 29]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 2)], 1, [28, 39], [[28, 29, 39]]⟩,
  ⟨[(0, 2)], 2, [4, 32], [[4, 5, 34], [32, 34, 39]]⟩,
  ⟨[(2, 3)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[], 1, [8, 33], [[7, 8, 33]]⟩,
  ⟨[], 1, [30, 36], [[30, 33, 36]]⟩,
  ⟨[(2, 6)], 2, [35, 38], [[31, 32, 38], [30, 31, 35]]⟩,
  ⟨[(0, 5)], 2, [25, 26], [[26, 27, 38], [25, 27, 28]]⟩,
  ⟨[(0, 6)], 1, [21, 22], [[21, 22, 35]]⟩,
  ⟨[(0, 6)], 2, [20, 23], [[20, 22, 24], [23, 24, 26]]⟩,
  ⟨[(2, 7)], 1, [37, 41], [[36, 37, 41]]⟩,
  ⟨[(0, 8)], 2, [17, 19], [[17, 18, 21], [18, 19, 37]]⟩,
  ⟨[(0, 8)], 1, [40, 42], [[40, 41, 42]]⟩,
  ⟨[(4, 9)], 2, [6, 11], [[10, 11, 40], [6, 8, 10]]⟩,
  ⟨[(4, 9)], 1, [15, 16], [[15, 16, 42]]⟩,
  ⟨[(4, 10)], 2, [9, 12], [[12, 13, 15], [9, 11, 13]]⟩,
  ⟨[(0, 9), (4, 10)], 2, [14], [[14, 16, 19]]⟩,
  ⟨[(0, 1), (1, 3), (2, 8), (5, 9), (6, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 283209, 4346441, 143807049, 265, 2121, 70217, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [23], [], [19], [], [], [5], [], [], [2], [], [1, 2], [], [], [], [0], [], [7], [], [], [10], [], [10, 11], [], [14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [0, 1, 2, 3, 4, 5, 6, 8, 9, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 16, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19], [18, 19], [20, 23], [7, 12], [0, 1, 2, 3, 4, 5, 6, 8, 9], [0, 8], [10, 11, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 23], [4, 5], [1, 2, 3, 4, 5, 6], [1, 2, 3]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0111


open D0111
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0111
namespace Bench.D0112
namespace D0112
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 12), (1, 18), (2, 3), (2, 12), (3, 4), (3, 11), (3, 12), (4, 5), (4, 11), (4, 15), (5, 6), (5, 15), (6, 7), (6, 15), (6, 17), (7, 8), (7, 13), (7, 16), (7, 17), (8, 9), (8, 13), (9, 10), (9, 13), (9, 14), (10, 14), (10, 18), (11, 12), (11, 15), (11, 16), (11, 17), (12, 14), (12, 16), (12, 18), (13, 14), (13, 16), (14, 16), (14, 18), (15, 17), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [26, 27, 37], [[26, 27, 37]]⟩,
  ⟨[], 1, [38, 39], [[37, 38, 39]]⟩,
  ⟨[(1, 3)], 1, [25, 28], [[25, 27, 28]]⟩,
  ⟨[(1, 4)], 1, [34, 35], [[34, 35, 39]]⟩,
  ⟨[(1, 5)], 2, [29, 36], [[34, 36, 40], [28, 29, 40]]⟩,
  ⟨[(0, 5)], 1, [23, 24], [[23, 24, 26]]⟩,
  ⟨[(2, 5)], 2, [19, 21], [[19, 20, 24], [20, 21, 38]]⟩,
  ⟨[(4, 6)], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(0, 5)], 2, [0, 4], [[0, 2, 5], [4, 5, 36]]⟩,
  ⟨[(4, 6)], 1, [22, 42], [[21, 22, 42]]⟩,
  ⟨[(1, 6)], 2, [30, 33], [[32, 33, 42], [30, 32, 35]]⟩,
  ⟨[(1, 7)], 1, [16, 18], [[16, 18, 22]]⟩,
  ⟨[(1, 7)], 2, [17, 31], [[17, 18, 41], [31, 33, 41]]⟩,
  ⟨[(7, 8)], 1, [14, 15], [[14, 15, 17]]⟩,
  ⟨[(7, 8)], 2, [11, 12], [[11, 13, 15], [12, 13, 31]]⟩,
  ⟨[(6, 8)], 2, [8, 10], [[8, 9, 12], [9, 10, 30]]⟩,
  ⟨[(4, 8)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(0, 5), (1, 8), (2, 9), (3, 4), (4, 6), (5, 7), (6, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 17, 1132873, 143214921, 8521, 2181449, 280905, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [13], [], [0], [], [], [0, 1], [], [2], [], [], [4], [], [4, 6], [], [], [], [], [9], [], [16], [], [16, 18], [], [22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 3], [2, 5], [2, 4, 5, 6, 7, 8, 9, 10, 12], [2, 4, 5, 6, 7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 21, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [13, 14], [16, 18, 24], [17], [16, 17, 18, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 23, 24], [4, 6, 7], [9, 12]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0112


open D0112
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0112
namespace Bench.D0113
namespace D0113
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 16), (1, 2), (1, 16), (1, 17), (2, 3), (2, 17), (3, 4), (3, 12), (3, 17), (4, 5), (4, 12), (5, 6), (5, 11), (5, 12), (6, 7), (6, 11), (7, 8), (7, 11), (7, 13), (7, 15), (8, 9), (8, 15), (9, 10), (9, 15), (9, 18), (10, 14), (10, 16), (10, 18), (11, 12), (11, 13), (12, 13), (12, 14), (12, 17), (13, 14), (13, 15), (13, 18), (14, 16), (14, 17), (14, 18), (15, 18), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [32, 33, 35], [[32, 33, 35]]⟩,
  ⟨[(1, 2)], 1, [34, 39], [[33, 34, 39]]⟩,
  ⟨[], 1, [38, 42], [[38, 39, 42]]⟩,
  ⟨[(1, 4)], 1, [37, 40], [[35, 37, 40]]⟩,
  ⟨[(3, 4)], 2, [28, 29], [[27, 29, 40], [27, 28, 38]]⟩,
  ⟨[(4, 5)], 1, [2], [[1, 2, 28]]⟩,
  ⟨[(1, 4)], 2, [0, 5], [[0, 2, 4], [4, 5, 42]]⟩,
  ⟨[(3, 5)], 1, [36, 41], [[36, 37, 41]]⟩,
  ⟨[(1, 5)], 2, [24, 25], [[25, 26, 41], [24, 26, 29]]⟩,
  ⟨[(1, 6)], 1, [20, 21], [[20, 21, 36]]⟩,
  ⟨[(0, 7)], 2, [19, 30], [[19, 20, 31], [30, 31, 32]]⟩,
  ⟨[(0, 6), (1, 7)], 2, [18, 22], [[22, 23, 25], [18, 21, 23]]⟩,
  ⟨[(3, 7)], 1, [3, 7], [[3, 5, 7]]⟩,
  ⟨[(2, 7)], 2, [6, 9], [[6, 7, 10], [9, 10, 34]]⟩,
  ⟨[], 1, [8, 12], [[8, 9, 12]]⟩,
  ⟨[(1, 8)], 2, [11, 14], [[14, 15, 30], [11, 12, 15]]⟩,
  ⟨[(0, 8)], 2, [13, 16], [[13, 14, 17], [16, 17, 19]]⟩,
  ⟨[(0, 4), (1, 2), (2, 7), (3, 7), (5, 8), (6, 9), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18761, 585, 1124681, 155527497, 2173257, 4, 33, 71641417],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [16], [], [], [7], [], [], [5, 7], [], [4], [], [], [3, 4], [], [0], [], [0, 1], [], [], [], [9], [], [8, 9], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24], [14], [2, 3, 4], [0, 1, 10], [0, 1, 2, 3, 4, 10, 11], [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15, 19, 21, 24], [5, 6, 7], [8, 9, 12, 13, 14, 15, 19, 21], [12], [8, 9, 12, 13, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 21, 23, 24], [14, 19], [8, 9, 13], [16, 17]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0113


open D0113
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0113
noncomputable def D0098seed1_0 := weave 16 Bench.D0098.init Bench.D0099.init
noncomputable def D0098seed1_1 := weave 16 Bench.D0100.init Bench.D0102.init
noncomputable def D0098seed1_2 := weave 16 Bench.D0107.init Bench.D0111.init
noncomputable def D0098seed1_3 := weave 16 Bench.D0112.init Bench.D0113.init
noncomputable def D0098seed2_0 := weave 17 D0098seed1_0 D0098seed1_1
noncomputable def D0098seed2_1 := weave 17 D0098seed1_2 D0098seed1_3
noncomputable def D0098seed3_0 := weave 18 D0098seed2_0 D0098seed2_1
theorem D0098v0 : Verified Wide11x3.dims Wide11x3.wires D0098seed3_0 0 D0098seed3_0 := start _ _ _
theorem D0098ck7 : checkChunk Wide11x3.dims Wide11x3.wires (validMask Wide11x3.dims) 7 D0098seed3_0 = true := by decide +kernel
theorem D0098v7 : Verified Wide11x3.dims Wide11x3.wires D0098seed3_0 7 (validMask Wide11x3.dims) := chunk_verified (n:=7) Wide11x3.good Wide11x3.perm D0098v0 D0098ck7
theorem D0098split3_0 : Full Wide11x2.dims Wide11x2.wires D0098seed2_0 7 ∧ Full Wide11x2.dims Wide11x2.wires D0098seed2_1 7 :=
  split_batch (n:=18) Wide11x2.good Wide11x3.good Wide11x3.mapped rfl D0098v7
theorem D0098split2_0 : Full Wide11x1.dims Wide11x1.wires D0098seed1_0 7 ∧ Full Wide11x1.dims Wide11x1.wires D0098seed1_1 7 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D0098split3_0.1
theorem D0098split2_1 : Full Wide11x1.dims Wide11x1.wires D0098seed1_2 7 ∧ Full Wide11x1.dims Wide11x1.wires D0098seed1_3 7 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D0098split3_0.2
theorem D0098split1_0 : Full gs net Bench.D0098.init 7 ∧ Full gs net Bench.D0099.init 7 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0098split2_0.1
theorem D0098split1_1 : Full gs net Bench.D0100.init 7 ∧ Full gs net Bench.D0102.init 7 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0098split2_0.2
theorem D0098split1_2 : Full gs net Bench.D0107.init 7 ∧ Full gs net Bench.D0111.init 7 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0098split2_1.1
theorem D0098split1_3 : Full gs net Bench.D0112.init 7 ∧ Full gs net Bench.D0113.init 7 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0098split2_1.2
theorem Bench.D0098.result : Certified Bench.D0098.D0098.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0098.program_ok routing D0098split1_0.1
#print axioms Bench.D0098.result
theorem Bench.D0099.result : Certified Bench.D0099.D0099.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0099.program_ok routing D0098split1_0.2
#print axioms Bench.D0099.result
theorem Bench.D0100.result : Certified Bench.D0100.D0100.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0100.program_ok routing D0098split1_1.1
#print axioms Bench.D0100.result
theorem Bench.D0102.result : Certified Bench.D0102.D0102.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0102.program_ok routing D0098split1_1.2
#print axioms Bench.D0102.result
theorem Bench.D0107.result : Certified Bench.D0107.D0107.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0107.program_ok routing D0098split1_2.1
#print axioms Bench.D0107.result
theorem Bench.D0111.result : Certified Bench.D0111.D0111.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0111.program_ok routing D0098split1_2.2
#print axioms Bench.D0111.result
theorem Bench.D0112.result : Certified Bench.D0112.D0112.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0112.program_ok routing D0098split1_3.1
#print axioms Bench.D0112.result
theorem Bench.D0113.result : Certified Bench.D0113.D0113.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0113.program_ok routing D0098split1_3.2
#print axioms Bench.D0113.result
