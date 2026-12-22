import Wide11x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires11 Routes11
namespace Bench.D0018
namespace D0018
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 12), (1, 18), (2, 3), (2, 11), (2, 12), (2, 13), (3, 4), (3, 11), (3, 15), (4, 5), (4, 15), (5, 6), (5, 15), (5, 16), (6, 7), (6, 16), (7, 8), (7, 14), (7, 16), (8, 9), (8, 13), (8, 14), (8, 17), (9, 10), (9, 17), (10, 17), (10, 18), (11, 13), (11, 14), (11, 15), (12, 13), (12, 17), (12, 18), (13, 14), (13, 17), (14, 15), (14, 16), (15, 16), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [24, 25, 37], [[24, 25, 37]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 37]]⟩,
  ⟨[(0, 3)], 1, [26, 38], [[24, 26, 38]]⟩,
  ⟨[], 1, [34, 35], [[34, 35, 38]]⟩,
  ⟨[(2, 5)], 2, [7, 8], [[7, 9, 31], [8, 9, 34]]⟩,
  ⟨[(0, 5)], 1, [33, 39], [[32, 33, 39]]⟩,
  ⟨[(4, 6)], 2, [6, 12], [[11, 12, 33], [6, 7, 11]]⟩,
  ⟨[(1, 6)], 1, [20, 21], [[20, 21, 25]]⟩,
  ⟨[(4, 6)], 2, [22, 41], [[21, 22, 40], [39, 40, 41]]⟩,
  ⟨[(0, 7)], 1, [3, 4], [[3, 4, 8]]⟩,
  ⟨[(2, 7)], 2, [5, 42], [[4, 5, 36], [35, 36, 42]]⟩,
  ⟨[], 1, [29, 30], [[29, 30, 42]]⟩,
  ⟨[], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(7, 8)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(3, 8)], 2, [23, 27], [[27, 28, 29], [23, 26, 28]]⟩,
  ⟨[(0, 8)], 1, [16, 17], [[16, 17, 41]]⟩,
  ⟨[(1, 9)], 2, [10, 13], [[13, 14, 16], [10, 12, 14]]⟩,
  ⟨[(1, 8), (6, 9)], 2, [15, 18], [[15, 17, 19], [18, 19, 22]]⟩,
  ⟨[(0, 3), (1, 2), (2, 5), (3, 5), (4, 6), (5, 8), (6, 9), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 17, 521, 2401353, 4169, 140361, 68461641, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [7], [], [], [12], [], [], [17], [], [], [3], [], [2, 3], [], [], [0], [], [], [0, 1], [], [0, 1, 2, 3, 4, 13, 14, 15, 16, 17, 18, 19, 23, 24], [15], [], [], [6], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [19], [0, 1, 2, 3, 4, 13, 14, 16, 17, 18], [16, 17], [12, 20], [0, 1, 2, 3, 4, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [7, 10], [0, 1, 2, 3, 4, 13, 14, 16, 17, 18, 19, 23], [0, 1, 2, 3, 4, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24], [0, 1, 2, 3, 4, 13, 14], [0, 1, 13], [2, 3, 4], [0, 1, 2, 3, 4, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0018


open D0018
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0018
namespace Bench.D0019
namespace D0019
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 16), (1, 18), (2, 3), (2, 16), (3, 4), (3, 11), (3, 16), (4, 5), (4, 11), (4, 14), (4, 17), (5, 6), (5, 13), (5, 14), (6, 7), (6, 13), (7, 8), (7, 12), (7, 13), (8, 9), (8, 12), (8, 15), (9, 10), (9, 15), (10, 15), (10, 17), (10, 18), (11, 16), (11, 17), (11, 18), (12, 13), (12, 14), (12, 15), (13, 14), (14, 15), (14, 17), (15, 17), (16, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [9, 10, 31], [[9, 10, 31]]⟩,
  ⟨[(0, 2)], 1, [8, 12], [[8, 9, 12]]⟩,
  ⟨[(0, 3)], 1, [33, 41], [[31, 33, 41]]⟩,
  ⟨[(0, 4)], 2, [14, 42], [[32, 33, 42], [12, 14, 32]]⟩,
  ⟨[], 1, [29, 30], [[29, 30, 42]]⟩,
  ⟨[], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(0, 4)], 2, [0, 4], [[0, 2, 5], [4, 5, 41]]⟩,
  ⟨[(1, 4)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(3, 5)], 1, [13, 39], [[13, 14, 39]]⟩,
  ⟨[(0, 5)], 2, [28, 38], [[28, 29, 40], [38, 39, 40]]⟩,
  ⟨[], 1, [35, 36], [[35, 36, 38]]⟩,
  ⟨[(6, 7)], 1, [34, 37], [[34, 35, 37]]⟩,
  ⟨[(7, 8)], 1, [21, 22], [[21, 22, 34]]⟩,
  ⟨[(6, 9)], 2, [20, 25], [[20, 21, 24], [24, 25, 36]]⟩,
  ⟨[(0, 8), (7, 9)], 2, [11, 16], [[11, 13, 17], [16, 17, 37]]⟩,
  ⟨[(6, 8)], 2, [15, 18], [[18, 19, 22], [15, 16, 19]]⟩,
  ⟨[(5, 8), (7, 9)], 2, [23, 26], [[26, 27, 28], [23, 25, 27]]⟩,
  ⟨[(0, 1), (1, 4), (2, 3), (4, 6), (6, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 2394441, 67913, 8521, 34900297, 17, 16713, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [16], [], [14], [], [], [14, 15], [], [23], [], [], [], [], [4], [], [3], [], [], [2, 3], [], [6], [], [], [1], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24], [14, 15, 24], [21, 23], [14, 15, 16, 17, 22, 24], [2, 3, 8], [2, 3, 4, 5, 8, 9], [6, 7], [4, 5], [2, 3, 4, 5, 6, 7, 8, 9, 10], [13], [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13], [16, 17], [14, 15, 16, 17, 20, 21, 22, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0019


open D0019
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0019
namespace Bench.D0020
namespace D0020
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 12), (1, 2), (1, 12), (1, 18), (2, 3), (2, 13), (2, 14), (2, 18), (3, 4), (3, 14), (4, 5), (4, 14), (4, 16), (5, 6), (5, 16), (6, 7), (6, 11), (6, 16), (7, 8), (7, 11), (7, 13), (7, 15), (8, 9), (8, 15), (8, 17), (9, 10), (9, 17), (10, 12), (10, 17), (11, 13), (11, 14), (11, 16), (12, 15), (12, 17), (12, 18), (13, 14), (13, 15), (13, 18), (14, 16), (15, 17), (15, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [22, 23, 38], [[22, 23, 38]]⟩,
  ⟨[], 1, [39, 42], [[38, 39, 42]]⟩,
  ⟨[(1, 3)], 1, [20, 25], [[20, 23, 25]]⟩,
  ⟨[(1, 4)], 1, [34, 36], [[34, 36, 42]]⟩,
  ⟨[(1, 5)], 2, [26, 35], [[34, 35, 41], [25, 26, 41]]⟩,
  ⟨[(1, 5)], 1, [4, 5], [[4, 5, 36]]⟩,
  ⟨[(2, 5)], 2, [3, 7], [[7, 9, 39], [3, 5, 9]]⟩,
  ⟨[(1, 6)], 1, [29, 30], [[29, 30, 35]]⟩,
  ⟨[(6, 7)], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(2, 6)], 2, [0], [[0, 2, 4]]⟩,
  ⟨[(0, 6)], 1, [21, 31], [[21, 22, 31]]⟩,
  ⟨[(1, 6)], 2, [8, 32], [[31, 32, 37], [7, 8, 37]]⟩,
  ⟨[(2, 6), (4, 7)], 2, [24, 27], [[27, 28, 30], [24, 26, 28]]⟩,
  ⟨[(1, 7)], 1, [17, 18], [[17, 18, 21]]⟩,
  ⟨[(4, 7)], 2, [19, 40], [[18, 19, 33], [32, 33, 40]]⟩,
  ⟨[(7, 8)], 1, [15, 16], [[15, 16, 19]]⟩,
  ⟨[(7, 8)], 2, [12, 13], [[13, 14, 40], [12, 14, 16]]⟩,
  ⟨[(2, 8)], 2, [6, 10], [[6, 8, 11], [10, 11, 13]]⟩,
  ⟨[(1, 5), (2, 8), (3, 9), (4, 8), (5, 7), (6, 8), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[300105, 4, 137, 265, 8557641, 17481, 68326473, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [13], [], [], [], [], [17], [], [0], [], [0, 1], [], [], [3], [], [], [3, 4], [], [7], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12], [], [], [22], [], [], [9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [8, 9], [0, 1, 2, 3, 4, 5, 6, 10, 11], [0, 1, 2, 3, 4, 5, 6], [3, 4, 5], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 16, 17, 18, 21, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24], [13, 18], [11], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 24], [16, 17], [0, 1, 2], [20, 22], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 16, 17, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0020


open D0020
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0020
namespace Bench.D0021
namespace D0021
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 11), (1, 18), (2, 3), (2, 11), (2, 14), (2, 17), (3, 4), (3, 14), (4, 5), (4, 13), (4, 14), (5, 6), (5, 13), (5, 16), (6, 7), (6, 16), (7, 8), (7, 12), (7, 16), (8, 9), (8, 12), (8, 15), (8, 17), (9, 10), (9, 15), (10, 15), (10, 18), (11, 15), (11, 17), (11, 18), (12, 13), (12, 14), (12, 16), (12, 17), (13, 14), (13, 16), (14, 17), (15, 17), (15, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [31, 33, 42], [[31, 33, 42]]⟩,
  ⟨[(1, 2)], 1, [4, 5], [[4, 5, 33]]⟩,
  ⟨[(2, 3)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(0, 3)], 2, [9, 41], [[7, 9, 32], [31, 32, 41]]⟩,
  ⟨[(1, 4)], 1, [29, 30], [[29, 30, 42]]⟩,
  ⟨[], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(2, 4)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(3, 4)], 1, [8, 40], [[8, 9, 40]]⟩,
  ⟨[], 1, [35, 37], [[35, 37, 40]]⟩,
  ⟨[(1, 5)], 2, [24, 25], [[24, 26, 37], [25, 26, 41]]⟩,
  ⟨[(2, 5)], 2, [23, 27], [[27, 28, 29], [23, 25, 28]]⟩,
  ⟨[(1, 6)], 1, [34, 38], [[34, 35, 38]]⟩,
  ⟨[], 1, [13, 14], [[13, 14, 38]]⟩,
  ⟨[(7, 8)], 1, [12, 16], [[12, 13, 16]]⟩,
  ⟨[(6, 8)], 2, [17, 36], [[16, 17, 39], [34, 36, 39]]⟩,
  ⟨[(4, 8), (7, 9)], 2, [6, 10], [[10, 11, 14], [6, 8, 11]]⟩,
  ⟨[(7, 9)], 1, [21, 22], [[21, 22, 36]]⟩,
  ⟨[(4, 9)], 2, [15, 18], [[18, 19, 22], [15, 17, 19]]⟩,
  ⟨[(2, 9), (4, 10)], 2, [20], [[20, 21, 24]]⟩,
  ⟨[(0, 3), (1, 3), (2, 8), (3, 7), (4, 6), (5, 8), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 2397257, 9289, 265, 34903113, 136265, 521, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [17], [], [22], [], [], [], [5], [], [], [4, 5], [], [8], [], [], [2], [], [], [1, 2], [], [0], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 15, 16], [], [12], [11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 20, 21, 22], [20, 22], [17, 23], [1, 2, 3, 6, 7, 8], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [1, 2, 3], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16], [4, 5, 9], [6, 8], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0021


open D0021
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0021
namespace Bench.D0024
namespace D0024
noncomputable def patch : Patch := ⟨11, 7, [(0, 1), (0, 10), (0, 17), (1, 2), (1, 16), (1, 17), (2, 3), (2, 16), (3, 4), (3, 14), (3, 16), (4, 5), (4, 11), (4, 14), (5, 6), (5, 11), (6, 7), (6, 11), (6, 13), (7, 8), (7, 13), (8, 9), (8, 12), (8, 13), (9, 10), (9, 12), (9, 15), (10, 15), (10, 17), (11, 12), (11, 13), (11, 14), (12, 13), (12, 14), (12, 15), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [35, 36, 37], [[35, 36, 37]]⟩,
  ⟨[(0, 2)], 1, [33, 34], [[33, 34, 35]]⟩,
  ⟨[], 1, [25, 26], [[25, 26, 34]]⟩,
  ⟨[], 1, [24, 27], [[24, 26, 27]]⟩,
  ⟨[(0, 4)], 2, [28, 39], [[27, 28, 38], [37, 38, 39]]⟩,
  ⟨[(4, 5)], 1, [2], [[1, 2, 28]]⟩,
  ⟨[], 2, [0, 4], [[0, 2, 5], [4, 5, 39]]⟩,
  ⟨[(1, 5)], 1, [9, 10], [[9, 10, 36]]⟩,
  ⟨[(5, 6)], 1, [8, 13], [[8, 9, 13]]⟩,
  ⟨[(2, 6)], 2, [12, 29], [[12, 13, 31], [29, 31, 33]]⟩,
  ⟨[(1, 6), (5, 7)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(5, 7)], 1, [30, 32], [[29, 30, 32]]⟩,
  ⟨[(3, 7)], 2, [21, 23], [[21, 22, 25], [22, 23, 32]]⟩,
  ⟨[(3, 8)], 1, [17, 18], [[17, 18, 30]]⟩,
  ⟨[(1, 9)], 2, [11, 14], [[14, 15, 17], [11, 12, 15]]⟩,
  ⟨[(1, 8), (3, 9)], 2, [16, 19], [[19, 20, 23], [16, 18, 20]]⟩,
  ⟨[(0, 4), (1, 6), (2, 5), (3, 5), (4, 6), (6, 8), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4425, 4802889, 280905, 585, 69814601, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [], [], [], [14], [], [8], [], [], [8, 9], [], [], [12], [], [3], [], [2, 3], [], [], [1], [], [], [0, 1], [], [5], [], [19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22], [0, 1, 2, 3, 4, 6, 7], [2, 3, 4], [10, 12], [0, 1, 6], [0, 1, 2, 3, 4, 6, 7, 10, 11, 12], [5, 20], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 20, 21], [8, 9, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 20, 21, 22], [14, 15]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0024


open D0024
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0024
namespace Bench.D0025
namespace D0025
noncomputable def patch : Patch := ⟨11, 7, [(0, 1), (0, 10), (0, 17), (1, 2), (1, 15), (1, 17), (2, 3), (2, 15), (3, 4), (3, 15), (3, 16), (4, 5), (4, 16), (5, 6), (5, 11), (5, 13), (5, 16), (6, 7), (6, 11), (7, 8), (7, 11), (7, 12), (8, 9), (8, 12), (9, 10), (9, 12), (9, 14), (10, 14), (10, 17), (11, 12), (11, 13), (11, 14), (12, 14), (13, 14), (13, 15), (13, 16), (13, 17), (14, 17), (15, 16), (15, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 28], [[1, 2, 28]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 39], [[4, 5, 39]]⟩,
  ⟨[], 1, [34, 36], [[34, 36, 39]]⟩,
  ⟨[(0, 3)], 2, [27, 33], [[33, 36, 37], [27, 28, 37]]⟩,
  ⟨[(0, 4)], 1, [35, 38], [[34, 35, 38]]⟩,
  ⟨[(4, 5)], 1, [15, 16], [[15, 16, 35]]⟩,
  ⟨[(4, 6)], 1, [9, 10], [[9, 10, 38]]⟩,
  ⟨[(4, 6)], 2, [8, 11], [[11, 12, 16], [8, 10, 12]]⟩,
  ⟨[(0, 6), (5, 7)], 2, [14, 31], [[30, 31, 33], [14, 15, 30]]⟩,
  ⟨[(2, 6), (4, 7)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(3, 7)], 1, [24, 26], [[24, 26, 27]]⟩,
  ⟨[(4, 7)], 2, [25, 29], [[25, 26, 32], [29, 31, 32]]⟩,
  ⟨[], 1, [20, 21], [[20, 21, 29]]⟩,
  ⟨[(2, 9)], 2, [13, 17], [[17, 18, 20], [13, 14, 18]]⟩,
  ⟨[(2, 8), (7, 9)], 2, [19, 22], [[19, 21, 23], [22, 23, 25]]⟩,
  ⟨[(0, 1), (1, 6), (2, 3), (3, 6), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18761, 2238793, 35145, 71969097, 17, 1097, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [], [], [], [21], [], [8], [], [8, 9], [], [], [13], [], [], [], [12, 13], [], [3], [], [2, 3], [], [], [0], [], [0, 1], [], [7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [2, 3, 4], [11], [0, 1, 2, 3, 4, 5, 6], [0, 1, 5], [0, 1, 2, 3, 4, 5, 6, 10, 11], [8, 9, 12, 13, 14, 15, 16], [12, 13, 15], [8, 9, 12, 13, 14, 15, 16, 19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21], [8, 9, 14], [20, 21]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0025


open D0025
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0025
namespace Bench.D0076
namespace D0076
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 11), (1, 18), (2, 3), (2, 11), (2, 15), (2, 17), (3, 4), (3, 17), (4, 5), (4, 16), (4, 17), (5, 6), (5, 16), (6, 7), (6, 14), (6, 16), (7, 8), (7, 13), (7, 14), (8, 9), (8, 12), (8, 13), (8, 15), (9, 10), (9, 12), (10, 12), (10, 18), (11, 12), (11, 15), (11, 18), (12, 15), (12, 18), (13, 14), (13, 15), (13, 17), (14, 16), (14, 17), (15, 17), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [8, 9, 41], [[8, 9, 41]]⟩,
  ⟨[(0, 2)], 1, [7, 32], [[7, 8, 32]]⟩,
  ⟨[(0, 3)], 1, [37, 38], [[37, 38, 41]]⟩,
  ⟨[(3, 4)], 1, [25, 26], [[25, 26, 37]]⟩,
  ⟨[(0, 4)], 2, [24, 31], [[24, 26, 34], [31, 32, 34]]⟩,
  ⟨[(2, 5)], 1, [3, 4], [[3, 4, 7]]⟩,
  ⟨[(2, 5)], 2, [5, 35], [[31, 33, 35], [4, 5, 33]]⟩,
  ⟨[], 1, [29, 30], [[29, 30, 35]]⟩,
  ⟨[], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(5, 6)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(3, 6)], 1, [36, 40], [[36, 38, 40]]⟩,
  ⟨[(0, 7)], 2, [20, 22], [[20, 21, 25], [21, 22, 36]]⟩,
  ⟨[], 1, [17, 18], [[17, 18, 22]]⟩,
  ⟨[(0, 7)], 2, [19, 42], [[18, 19, 39], [39, 40, 42]]⟩,
  ⟨[(4, 7), (5, 8)], 2, [23, 27], [[27, 28, 29], [23, 24, 28]]⟩,
  ⟨[(5, 8)], 1, [13, 14], [[13, 14, 42]]⟩,
  ⟨[(4, 9)], 2, [12, 15], [[12, 13, 16], [15, 16, 19]]⟩,
  ⟨[(1, 8), (4, 9)], 2, [6, 10], [[10, 11, 14], [6, 9, 11]]⟩,
  ⟨[(0, 3), (1, 2), (2, 8), (3, 9), (4, 8), (5, 8), (6, 9), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 17994825, 2266185, 300105, 265, 9289, 521, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [13], [], [18], [], [], [], [1], [], [], [0, 1], [], [2], [], [], [2, 3], [], [], [9], [], [], [10], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 21, 22, 24], [], [6], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 18, 19, 20, 21, 22, 23, 24], [18, 23], [13, 17], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 19, 21, 22, 24], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24], [9, 11], [0, 1, 2, 3, 4, 7, 8, 9, 11, 12, 22, 24], [0, 1, 2, 3, 4, 7, 8, 9, 11, 12], [2, 3, 7], [0, 1, 2, 3, 4, 7, 8], [24], [0, 1, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0076


open D0076
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0076
namespace Bench.D0077
namespace D0077
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 17), (1, 18), (2, 3), (2, 16), (2, 17), (3, 4), (3, 16), (4, 5), (4, 12), (4, 13), (4, 16), (5, 6), (5, 12), (6, 7), (6, 12), (6, 14), (7, 8), (7, 11), (7, 14), (8, 9), (8, 11), (9, 10), (9, 11), (9, 13), (9, 15), (10, 15), (10, 18), (11, 13), (11, 14), (12, 13), (12, 14), (13, 14), (13, 15), (13, 16), (15, 16), (15, 17), (15, 18), (16, 17), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [7, 8, 41], [[7, 8, 41]]⟩,
  ⟨[(1, 2)], 1, [3, 4], [[3, 4, 8]]⟩,
  ⟨[], 1, [5, 42], [[4, 5, 42]]⟩,
  ⟨[(1, 3)], 2, [38, 40], [[39, 40, 42], [38, 39, 41]]⟩,
  ⟨[], 1, [29, 30], [[29, 30, 40]]⟩,
  ⟨[], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(1, 4)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(3, 4)], 1, [36, 37], [[36, 37, 38]]⟩,
  ⟨[(1, 5)], 2, [25, 27], [[27, 28, 36], [25, 28, 29]]⟩,
  ⟨[(1, 5)], 1, [13, 14], [[13, 14, 37]]⟩,
  ⟨[(0, 5)], 2, [6, 9], [[6, 7, 10], [9, 10, 14]]⟩,
  ⟨[(0, 6)], 1, [12, 33], [[12, 13, 33]]⟩,
  ⟨[(1, 7)], 1, [26, 31], [[26, 27, 31]]⟩,
  ⟨[(1, 7)], 2, [32, 34], [[31, 32, 35], [33, 34, 35]]⟩,
  ⟨[(1, 8)], 1, [23, 24], [[23, 24, 26]]⟩,
  ⟨[(7, 8)], 2, [20, 22], [[20, 21, 24], [21, 22, 32]]⟩,
  ⟨[(1, 8)], 2, [17, 18], [[17, 19, 22], [18, 19, 34]]⟩,
  ⟨[(6, 8)], 2, [11, 15], [[15, 16, 18], [11, 12, 16]]⟩,
  ⟨[(0, 3), (1, 2), (2, 5), (4, 8), (5, 9), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2263625, 4681, 8777, 559689, 278039113, 137, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [17], [], [], [23], [], [11], [], [], [], [11, 12], [], [1], [], [0, 1], [], [], [], [2], [], [4], [], [4, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [], [15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 5, 7, 8, 10], [2, 5], [10], [0, 1, 3], [0, 1, 3, 8, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14], [11, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 21, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 20, 21, 22, 23, 24], [23, 24], [17, 22]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0077


open D0077
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0077
noncomputable def D0018seed1_0 := weave 16 Bench.D0018.init Bench.D0019.init
noncomputable def D0018seed1_1 := weave 16 Bench.D0020.init Bench.D0021.init
noncomputable def D0018seed1_2 := weave 16 Bench.D0024.init Bench.D0025.init
noncomputable def D0018seed1_3 := weave 16 Bench.D0076.init Bench.D0077.init
noncomputable def D0018seed2_0 := weave 17 D0018seed1_0 D0018seed1_1
noncomputable def D0018seed2_1 := weave 17 D0018seed1_2 D0018seed1_3
noncomputable def D0018seed3_0 := weave 18 D0018seed2_0 D0018seed2_1
theorem D0018v0 : Verified Wide11x3.dims Wide11x3.wires D0018seed3_0 0 D0018seed3_0 := start _ _ _
theorem D0018ck9 : checkChunk Wide11x3.dims Wide11x3.wires (validMask Wide11x3.dims) 9 D0018seed3_0 = true := by decide +kernel
theorem D0018v9 : Verified Wide11x3.dims Wide11x3.wires D0018seed3_0 9 (validMask Wide11x3.dims) := chunk_verified (n:=9) Wide11x3.good Wide11x3.perm D0018v0 D0018ck9
theorem D0018split3_0 : Full Wide11x2.dims Wide11x2.wires D0018seed2_0 9 ∧ Full Wide11x2.dims Wide11x2.wires D0018seed2_1 9 :=
  split_batch (n:=18) Wide11x2.good Wide11x3.good Wide11x3.mapped rfl D0018v9
theorem D0018split2_0 : Full Wide11x1.dims Wide11x1.wires D0018seed1_0 9 ∧ Full Wide11x1.dims Wide11x1.wires D0018seed1_1 9 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D0018split3_0.1
theorem D0018split2_1 : Full Wide11x1.dims Wide11x1.wires D0018seed1_2 9 ∧ Full Wide11x1.dims Wide11x1.wires D0018seed1_3 9 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D0018split3_0.2
theorem D0018split1_0 : Full gs net Bench.D0018.init 9 ∧ Full gs net Bench.D0019.init 9 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0018split2_0.1
theorem D0018split1_1 : Full gs net Bench.D0020.init 9 ∧ Full gs net Bench.D0021.init 9 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0018split2_0.2
theorem D0018split1_2 : Full gs net Bench.D0024.init 9 ∧ Full gs net Bench.D0025.init 9 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0018split2_1.1
theorem D0018split1_3 : Full gs net Bench.D0076.init 9 ∧ Full gs net Bench.D0077.init 9 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0018split2_1.2
theorem Bench.D0018.result : Certified Bench.D0018.D0018.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0018.program_ok routing D0018split1_0.1
#print axioms Bench.D0018.result
theorem Bench.D0019.result : Certified Bench.D0019.D0019.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0019.program_ok routing D0018split1_0.2
#print axioms Bench.D0019.result
theorem Bench.D0020.result : Certified Bench.D0020.D0020.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0020.program_ok routing D0018split1_1.1
#print axioms Bench.D0020.result
theorem Bench.D0021.result : Certified Bench.D0021.D0021.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0021.program_ok routing D0018split1_1.2
#print axioms Bench.D0021.result
theorem Bench.D0024.result : Certified Bench.D0024.D0024.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0024.program_ok routing D0018split1_2.1
#print axioms Bench.D0024.result
theorem Bench.D0025.result : Certified Bench.D0025.D0025.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0025.program_ok routing D0018split1_2.2
#print axioms Bench.D0025.result
theorem Bench.D0076.result : Certified Bench.D0076.D0076.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0076.program_ok routing D0018split1_3.1
#print axioms Bench.D0076.result
theorem Bench.D0077.result : Certified Bench.D0077.D0077.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0077.program_ok routing D0018split1_3.2
#print axioms Bench.D0077.result
