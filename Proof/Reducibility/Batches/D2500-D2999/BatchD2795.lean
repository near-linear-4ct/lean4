import Wide11x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires11 Routes11
namespace Bench.D2795
namespace D2795
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 13), (1, 18), (2, 3), (2, 13), (3, 4), (3, 12), (3, 13), (4, 5), (4, 12), (5, 6), (5, 11), (5, 12), (6, 7), (6, 11), (6, 15), (7, 8), (7, 14), (7, 15), (8, 9), (8, 14), (8, 17), (9, 10), (9, 16), (9, 17), (10, 16), (10, 18), (11, 12), (11, 13), (11, 15), (12, 13), (13, 14), (13, 15), (13, 16), (13, 17), (13, 18), (14, 15), (14, 17), (16, 17), (16, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 29], [[1, 2, 29]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 38], [[4, 5, 38]]⟩,
  ⟨[(0, 2)], 2, [28, 36], [[36, 38, 42], [28, 29, 42]]⟩,
  ⟨[], 1, [37, 41], [[36, 37, 41]]⟩,
  ⟨[(3, 4)], 1, [34, 40], [[34, 37, 40]]⟩,
  ⟨[], 1, [23, 24], [[23, 24, 40]]⟩,
  ⟨[(3, 5)], 2, [22, 26], [[26, 27, 41], [22, 24, 27]]⟩,
  ⟨[(4, 6)], 1, [35, 39], [[34, 35, 39]]⟩,
  ⟨[(3, 6)], 2, [19, 21], [[19, 20, 23], [20, 21, 39]]⟩,
  ⟨[(2, 6), (4, 7)], 2, [25], [[25, 26, 28]]⟩,
  ⟨[(4, 6)], 1, [16, 18], [[16, 18, 21]]⟩,
  ⟨[(3, 6)], 2, [17, 31], [[17, 18, 32], [31, 32, 35]]⟩,
  ⟨[], 1, [30, 33], [[30, 31, 33]]⟩,
  ⟨[(0, 8)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(0, 8)], 2, [6, 9], [[9, 10, 33], [6, 7, 10]]⟩,
  ⟨[(6, 8), (7, 9)], 2, [13, 15], [[14, 15, 30], [13, 14, 17]]⟩,
  ⟨[(7, 8)], 2, [8, 11], [[11, 12, 15], [8, 9, 12]]⟩,
  ⟨[(0, 1), (2, 6), (3, 8), (4, 9), (5, 7), (6, 8), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18761, 585, 17, 1124681, 272713, 71903561, 17377609, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [23], [], [6], [], [], [5, 6], [], [1], [], [], [0, 1], [], [3], [], [], [], [10], [], [12], [], [], [], [16], [11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [0, 1, 2], [0, 1, 2, 4, 5, 6, 7], [3, 8], [4, 5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 17, 18], [22, 23], [10, 13], [12, 17], [15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2795


open D2795
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2795
namespace Bench.D2841
namespace D2841
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 11), (1, 2), (1, 11), (1, 12), (1, 13), (2, 3), (2, 13), (3, 4), (3, 13), (3, 14), (3, 15), (4, 5), (4, 15), (5, 6), (5, 15), (5, 16), (6, 7), (6, 16), (7, 8), (7, 16), (7, 17), (8, 9), (8, 17), (8, 18), (9, 10), (9, 18), (10, 11), (10, 18), (11, 12), (11, 18), (12, 13), (12, 17), (12, 18), (13, 14), (13, 17), (14, 15), (14, 16), (14, 17), (15, 16), (16, 17), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [30, 31, 34], [[30, 31, 34]]⟩,
  ⟨[(0, 2)], 1, [4, 5], [[4, 5, 30]]⟩,
  ⟨[], 1, [6, 32], [[5, 6, 32]]⟩,
  ⟨[(0, 3)], 2, [36, 42], [[32, 33, 36], [33, 34, 42]]⟩,
  ⟨[(1, 4)], 1, [28, 29], [[28, 29, 31]]⟩,
  ⟨[(4, 5)], 1, [2], [[1, 2, 28]]⟩,
  ⟨[(2, 4)], 2, [0], [[0, 2, 4]]⟩,
  ⟨[(0, 4)], 1, [3, 8], [[3, 6, 8]]⟩,
  ⟨[], 1, [7, 10], [[7, 8, 10]]⟩,
  ⟨[(3, 5)], 2, [11, 39], [[35, 36, 39], [10, 11, 35]]⟩,
  ⟨[(2, 6)], 1, [26, 27], [[26, 27, 29]]⟩,
  ⟨[(1, 6)], 2, [23, 24], [[24, 25, 42], [23, 25, 27]]⟩,
  ⟨[(5, 7)], 1, [12, 37], [[11, 12, 37]]⟩,
  ⟨[(2, 7)], 2, [40, 41], [[37, 38, 40], [38, 39, 41]]⟩,
  ⟨[(5, 7)], 2, [20, 21], [[20, 22, 24], [21, 22, 41]]⟩,
  ⟨[(2, 8)], 1, [9, 14], [[9, 12, 14]]⟩,
  ⟨[(5, 8)], 2, [13, 17], [[16, 17, 40], [13, 14, 16]]⟩,
  ⟨[(2, 8)], 2, [15, 18], [[15, 17, 19], [18, 19, 21]]⟩,
  ⟨[(1, 4), (2, 3), (3, 5), (4, 5), (5, 8), (6, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 33, 65, 2185, 4233, 139913, 4498057, 34906761],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [17], [], [], [], [16], [], [15, 16], [], [], [], [4], [], [3, 4], [], [], [0], [], [0, 1], [], [], [5], [], [], [11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24], [11, 12], [17, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24], [22], [0, 1, 2, 3, 4, 6, 7, 8, 9, 13, 14, 15, 16, 20, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 20, 21, 22], [14, 15, 16], [0, 1, 2, 3, 4, 6, 7, 8, 9, 13, 14, 15, 16], [9], [2, 3, 4, 7, 9], [0, 1, 2, 3, 4, 6, 7, 8, 9], [2, 3, 4], [0, 1, 6], [5, 10]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2841


open D2841
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2841
namespace Bench.D3093
namespace D3093
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 13), (0, 14), (0, 15), (1, 2), (1, 14), (1, 16), (2, 3), (2, 16), (3, 4), (3, 16), (3, 17), (4, 5), (4, 17), (5, 6), (5, 11), (5, 17), (5, 18), (6, 7), (6, 18), (7, 8), (7, 12), (7, 18), (8, 9), (8, 12), (9, 10), (9, 12), (9, 13), (10, 13), (11, 12), (11, 14), (11, 15), (11, 16), (11, 17), (11, 18), (12, 13), (12, 15), (12, 18), (13, 15), (14, 15), (14, 16), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [31, 33, 41], [[31, 33, 41]]⟩,
  ⟨[], 1, [6, 7], [[6, 7, 41]]⟩,
  ⟨[(2, 3)], 1, [0, 3], [[0, 3, 6]]⟩,
  ⟨[(0, 3)], 2, [4, 32], [[3, 4, 40], [31, 32, 40]]⟩,
  ⟨[], 1, [30, 37], [[30, 32, 37]]⟩,
  ⟨[(3, 4)], 2, [2, 36], [[36, 37, 39], [2, 4, 39]]⟩,
  ⟨[], 1, [27, 28], [[27, 28, 36]]⟩,
  ⟨[(5, 6)], 1, [24, 25], [[24, 25, 27]]⟩,
  ⟨[], 1, [21, 22], [[21, 22, 25]]⟩,
  ⟨[(3, 7)], 2, [23, 35], [[22, 23, 38], [30, 35, 38]]⟩,
  ⟨[(4, 8)], 1, [29], [[1, 2, 29]]⟩,
  ⟨[(5, 7)], 2, [26], [[26, 28, 29]]⟩,
  ⟨[(5, 7)], 1, [19, 20], [[19, 20, 23]]⟩,
  ⟨[(4, 7)], 2, [15, 16], [[15, 18, 20], [16, 18, 35]]⟩,
  ⟨[(1, 7)], 2, [17, 42], [[33, 34, 42], [16, 17, 34]]⟩,
  ⟨[], 1, [11, 12], [[11, 12, 42]]⟩,
  ⟨[(2, 9)], 2, [5, 8], [[8, 9, 11], [5, 7, 9]]⟩,
  ⟨[(2, 8), (7, 9)], 2, [10, 13], [[10, 12, 14], [13, 14, 17]]⟩,
  ⟨[(1, 2), (2, 7), (3, 8), (4, 9), (5, 7), (6, 9), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[75041, 4760865, 4, 8, 16, 129, 4385, 271649],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [], [22], [], [], [3], [], [2, 3], [], [], [0], [], [], [0, 1], [], [], [7], [], [], [7, 9], [], [14], [], [14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [7, 8, 9, 12, 13], [0, 1, 2, 3, 4, 5, 6, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6], [0, 1, 6], [8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 19, 20, 21, 22, 23, 24], [7, 9, 12], [18], [20], [22, 23], [2, 3, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3093


open D3093
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3093
namespace Bench.D3094
namespace D3094
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 12), (0, 17), (1, 2), (1, 17), (1, 18), (2, 3), (2, 18), (3, 4), (3, 11), (3, 18), (4, 5), (4, 11), (5, 6), (5, 11), (5, 14), (5, 15), (6, 7), (6, 15), (6, 16), (7, 8), (7, 16), (8, 9), (8, 13), (8, 16), (9, 10), (9, 13), (10, 12), (10, 13), (11, 12), (11, 14), (11, 17), (11, 18), (12, 13), (12, 14), (12, 17), (13, 14), (13, 15), (13, 16), (14, 15), (15, 16), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [34, 35, 37], [[34, 35, 37]]⟩,
  ⟨[], 1, [38, 40], [[37, 38, 40]]⟩,
  ⟨[], 1, [16, 17], [[16, 17, 40]]⟩,
  ⟨[(1, 4)], 2, [15, 30], [[30, 31, 35], [15, 16, 31]]⟩,
  ⟨[(2, 4)], 1, [39, 41], [[38, 39, 41]]⟩,
  ⟨[(1, 4)], 2, [14, 20], [[19, 20, 41], [14, 17, 19]]⟩,
  ⟨[(0, 5)], 1, [28, 29], [[28, 29, 34]]⟩,
  ⟨[(5, 6)], 1, [2], [[1, 2, 28]]⟩,
  ⟨[(2, 5)], 2, [3, 32], [[2, 3, 36], [30, 32, 36]]⟩,
  ⟨[(0, 6)], 1, [18, 22], [[18, 20, 22]]⟩,
  ⟨[(1, 6)], 2, [21, 24], [[21, 22, 25], [24, 25, 39]]⟩,
  ⟨[(2, 6)], 2, [23, 26], [[26, 27, 29], [23, 24, 27]]⟩,
  ⟨[(0, 7)], 1, [33, 42], [[32, 33, 42]]⟩,
  ⟨[(5, 7)], 2, [0, 6], [[5, 6, 42], [0, 3, 5]]⟩,
  ⟨[(5, 8)], 1, [10, 11], [[10, 11, 33]]⟩,
  ⟨[(5, 8)], 2, [4, 7], [[4, 6, 8], [7, 8, 11]]⟩,
  ⟨[(3, 8), (5, 9)], 2, [9, 12], [[9, 10, 13], [12, 13, 15]]⟩,
  ⟨[(0, 7), (1, 3), (2, 5), (3, 8), (4, 9), (5, 9), (6, 8), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1169, 4, 19157649, 70289, 135825, 1069713, 8, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [6], [], [], [2], [], [], [2, 3], [], [0], [], [0, 1], [], [], [], [18], [], [], [12], [], [], [10, 12], [], [9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24], [8, 9], [2, 3, 4, 5, 6, 7, 13, 14], [0, 1, 21], [2, 3, 4, 5, 6, 7], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 20, 21], [13], [10, 11, 12, 17, 18, 19, 22, 23], [10, 11, 12, 17, 18, 19], [10, 11, 12], [22], [17, 18], [5, 6]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3094


open D3094
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3094
namespace Bench.D3095
namespace D3095
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 16), (1, 2), (1, 15), (1, 16), (2, 3), (2, 15), (3, 4), (3, 11), (3, 15), (4, 5), (4, 11), (4, 14), (4, 18), (5, 6), (5, 18), (6, 7), (6, 17), (6, 18), (7, 8), (7, 13), (7, 17), (8, 9), (8, 12), (8, 13), (8, 19), (9, 10), (9, 19), (10, 16), (10, 19), (11, 12), (11, 13), (11, 14), (11, 15), (11, 16), (12, 13), (12, 16), (12, 19), (13, 14), (13, 17), (14, 17), (14, 18), (15, 16), (16, 19), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [41, 42, 45], [[41, 42, 45]]⟩,
  ⟨[], 1, [18, 19], [[18, 19, 45]]⟩,
  ⟨[(2, 3)], 1, [17, 22], [[17, 18, 22]]⟩,
  ⟨[(0, 3)], 2, [21, 39], [[39, 40, 41], [21, 22, 40]]⟩,
  ⟨[(1, 4)], 1, [13, 14], [[13, 14, 42]]⟩,
  ⟨[(1, 5)], 2, [12, 32], [[32, 33, 39], [12, 13, 33]]⟩,
  ⟨[], 1, [31, 36], [[31, 32, 36]]⟩,
  ⟨[], 1, [24, 25], [[24, 25, 36]]⟩,
  ⟨[(6, 7)], 1, [26, 38], [[24, 26, 38]]⟩,
  ⟨[(5, 7)], 2, [35, 44], [[37, 38, 44], [31, 35, 37]]⟩,
  ⟨[(3, 7), (6, 8)], 2, [20], [[20, 21, 25]]⟩,
  ⟨[(1, 6), (2, 7)], 2, [11, 15], [[11, 14, 16], [15, 16, 19]]⟩,
  ⟨[(1, 7)], 1, [29, 30], [[29, 30, 44]]⟩,
  ⟨[(5, 7)], 2, [23, 27], [[23, 26, 28], [27, 28, 30]]⟩,
  ⟨[(3, 8)], 1, [34, 43], [[34, 35, 43]]⟩,
  ⟨[(4, 9)], 2, [8, 10], [[8, 9, 12], [9, 10, 34]]⟩,
  ⟨[(5, 9)], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(4, 8)], 2, [0, 4], [[0, 2, 5], [4, 5, 43]]⟩,
  ⟨[(5, 8)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(0, 5), (1, 8), (2, 9), (3, 4), (4, 6), (5, 8), (6, 8), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 17992009, 2263369, 8521, 17, 4, 297289, 16713, 68323657],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [], [2], [], [0], [], [], [0, 1], [], [5], [], [], [], [11], [], [], [11, 12], [], [], [24], [], [], [13], [], [], [8], [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [8, 9], [5, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [5, 11, 12, 19, 20, 21, 22, 23, 24, 25, 26], [5, 20], [0, 1, 6], [0, 1, 2, 3, 6, 7], [13, 17], [0, 1, 2, 3, 5, 6, 7, 11, 12, 13, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [16], [11, 12, 21, 22, 23, 24, 25, 26], [23, 24], [11, 12, 21, 25, 26], [21], [2, 3], [0, 1, 2, 3, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [11, 12, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3095


open D3095
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3095
namespace Bench.D5067
namespace D5067
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 17), (1, 2), (1, 16), (1, 17), (2, 3), (2, 15), (2, 16), (3, 4), (3, 14), (3, 15), (4, 5), (4, 14), (5, 6), (5, 13), (5, 14), (6, 7), (6, 12), (6, 13), (7, 8), (7, 12), (8, 9), (8, 11), (8, 12), (8, 18), (9, 10), (9, 18), (10, 17), (10, 18), (11, 12), (11, 13), (11, 14), (11, 15), (11, 16), (11, 17), (11, 18), (12, 13), (13, 14), (14, 15), (15, 16), (16, 17), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 34, 40], [[33, 34, 40]]⟩,
  ⟨[], 1, [7, 8], [[7, 8, 40]]⟩,
  ⟨[(2, 3)], 1, [6, 11], [[6, 7, 11]]⟩,
  ⟨[(0, 3)], 2, [10, 32], [[10, 11, 39], [32, 33, 39]]⟩,
  ⟨[(1, 4)], 1, [35, 41], [[34, 35, 41]]⟩,
  ⟨[(2, 4)], 2, [3, 5], [[4, 5, 41], [3, 4, 8]]⟩,
  ⟨[(2, 5)], 1, [36, 42], [[35, 36, 42]]⟩,
  ⟨[], 1, [28, 29], [[28, 29, 42]]⟩,
  ⟨[(6, 7)], 1, [2], [[1, 2, 28]]⟩,
  ⟨[(2, 6)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(5, 6)], 1, [23, 25], [[23, 25, 36]]⟩,
  ⟨[(6, 7)], 1, [24, 30], [[23, 24, 30]]⟩,
  ⟨[(1, 7)], 2, [37, 38], [[30, 31, 37], [31, 32, 38]]⟩,
  ⟨[(7, 8)], 1, [18, 19], [[18, 19, 37]]⟩,
  ⟨[(1, 9)], 2, [17, 20], [[20, 21, 24], [17, 18, 21]]⟩,
  ⟨[(1, 8), (7, 9)], 2, [14, 16], [[14, 15, 19], [15, 16, 38]]⟩,
  ⟨[(2, 8), (6, 9)], 2, [22, 26], [[26, 27, 29], [22, 25, 27]]⟩,
  ⟨[(3, 8), (6, 9)], 2, [9, 12], [[12, 13, 16], [9, 10, 13]]⟩,
  ⟨[(0, 5), (1, 4), (2, 5), (3, 8), (4, 9), (6, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9589321, 283209, 37449, 1097, 137, 17, 4, 34755145],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [13], [], [], [18], [], [], [22], [], [1], [], [], [0, 1], [], [], [4], [], [7], [], [], [6, 7], [], [], [3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [2, 3], [6, 7, 11], [4, 6, 7, 8, 9, 11], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 20, 21, 22], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 18, 20, 21, 22, 23, 24], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 13, 17, 18, 19, 20, 21, 22, 23, 24], [12], [4, 8], [0, 1, 5], [20, 22], [18, 23], [13, 17], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5067


open D5067
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5067
namespace Bench.D5086
namespace D5086
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 17), (1, 2), (1, 13), (1, 14), (1, 17), (2, 3), (2, 12), (2, 13), (3, 4), (3, 12), (4, 5), (4, 11), (4, 12), (5, 6), (5, 11), (6, 7), (6, 11), (6, 16), (7, 8), (7, 16), (8, 9), (8, 16), (8, 18), (9, 10), (9, 18), (10, 17), (10, 18), (11, 12), (11, 13), (11, 14), (11, 15), (11, 16), (12, 13), (13, 14), (14, 15), (14, 17), (15, 16), (15, 17), (15, 18), (16, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 27], [[1, 2, 27]]⟩,
  ⟨[(0, 1)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[], 1, [5, 37], [[5, 6, 37]]⟩,
  ⟨[], 1, [36, 39], [[36, 37, 39]]⟩,
  ⟨[(0, 3)], 2, [28, 40], [[39, 40, 42], [27, 28, 42]]⟩,
  ⟨[(2, 4)], 1, [4, 35], [[4, 5, 35]]⟩,
  ⟨[(0, 4)], 2, [30, 32], [[30, 31, 35], [31, 32, 36]]⟩,
  ⟨[(2, 4)], 2, [33, 41], [[38, 40, 41], [32, 33, 38]]⟩,
  ⟨[(0, 5)], 1, [3, 9], [[3, 4, 9]]⟩,
  ⟨[(2, 5)], 2, [8, 29], [[8, 9, 34], [29, 30, 34]]⟩,
  ⟨[(3, 6)], 1, [25, 26], [[25, 26, 28]]⟩,
  ⟨[(0, 6)], 2, [22, 23], [[22, 24, 26], [23, 24, 41]]⟩,
  ⟨[(5, 7)], 1, [7, 11], [[7, 8, 11]]⟩,
  ⟨[(3, 7)], 2, [10, 13], [[10, 11, 14], [13, 14, 29]]⟩,
  ⟨[(5, 8)], 1, [20, 21], [[20, 21, 23]]⟩,
  ⟨[(4, 8)], 2, [17, 18], [[18, 19, 33], [17, 19, 21]]⟩,
  ⟨[(5, 8)], 2, [12, 15], [[15, 16, 18], [12, 13, 16]]⟩,
  ⟨[(0, 1), (1, 2), (2, 3), (3, 7), (4, 8), (5, 9), (6, 9), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9353, 265, 17, 33, 4294976649, 562313, 4, 17994889],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [], [23], [], [], [13], [], [7], [], [], [5, 7], [], [1], [], [0, 1], [], [], [3], [], [3, 4], [], [], [8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [8, 10], [5, 6, 7], [5, 6, 7, 11, 12, 13], [5, 6, 7, 11, 12, 13, 16, 18], [], [0, 1, 2], [11, 13], [18], [5, 6, 7, 11, 12, 13, 16, 17, 18], [22, 23], [0, 1, 2, 15], [5, 6, 7, 11, 12, 13, 16, 17, 18, 21, 22, 23], [0, 1, 2, 3, 4, 9, 14, 15], [3, 4, 9], [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5086


open D5086
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5086
namespace Bench.D5087
namespace D5087
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 11), (0, 12), (1, 2), (1, 12), (2, 3), (2, 12), (2, 13), (2, 17), (3, 4), (3, 17), (4, 5), (4, 17), (4, 18), (5, 6), (5, 18), (6, 7), (6, 15), (6, 18), (7, 8), (7, 14), (7, 15), (8, 9), (8, 14), (9, 10), (9, 11), (9, 14), (10, 11), (11, 12), (11, 13), (11, 14), (11, 15), (11, 16), (12, 13), (13, 16), (13, 17), (14, 15), (15, 16), (15, 18), (16, 17), (16, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [29, 30, 34], [[29, 30, 34]]⟩,
  ⟨[(0, 2)], 1, [2, 3], [[2, 3, 29]]⟩,
  ⟨[], 1, [0, 5], [[0, 3, 5]]⟩,
  ⟨[(0, 3)], 2, [4, 8], [[4, 5, 7], [7, 8, 34]]⟩,
  ⟨[(1, 4)], 1, [33, 35], [[30, 33, 35]]⟩,
  ⟨[(1, 4)], 2, [9, 40], [[8, 9, 36], [35, 36, 40]]⟩,
  ⟨[(1, 5)], 1, [32, 38], [[32, 33, 38]]⟩,
  ⟨[(1, 5)], 2, [39, 42], [[38, 39, 41], [40, 41, 42]]⟩,
  ⟨[(2, 6)], 1, [28], [[1, 2, 28]]⟩,
  ⟨[], 1, [25, 26], [[25, 26, 28]]⟩,
  ⟨[(1, 6)], 2, [27, 37], [[26, 27, 31], [31, 32, 37]]⟩,
  ⟨[], 1, [21, 22], [[21, 22, 37]]⟩,
  ⟨[(6, 8)], 2, [20, 23], [[20, 21, 24], [23, 24, 27]]⟩,
  ⟨[(5, 7), (6, 8)], 2, [17, 19], [[17, 18, 22], [18, 19, 39]]⟩,
  ⟨[(2, 8)], 1, [13, 14], [[13, 14, 42]]⟩,
  ⟨[(2, 8)], 2, [12, 15], [[15, 16, 19], [12, 14, 16]]⟩,
  ⟨[(2, 8), (4, 9)], 2, [6, 10], [[10, 11, 13], [6, 9, 11]]⟩,
  ⟨[(1, 3), (2, 8), (3, 9), (4, 8), (5, 8), (6, 7), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 8, 273, 2266193, 300113, 8589934596, 529, 17489],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [22], [], [20, 22], [], [], [], [1], [], [0, 1], [], [], [3], [], [], [2, 3], [], [], [5], [], [7], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [23], [20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 9, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 6, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [20, 21, 22], [19, 20, 21, 22, 23, 24], [17], [5, 9], [0, 1, 2, 3, 4, 6, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24], [2, 3, 6], [17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 4, 15, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5087


open D5087
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5087
noncomputable def D2795seed1_0 := weave 16 Bench.D2795.init Bench.D2841.init
noncomputable def D2795seed1_1 := weave 16 Bench.D3093.init Bench.D3094.init
noncomputable def D2795seed1_2 := weave 16 Bench.D3095.init Bench.D5067.init
noncomputable def D2795seed1_3 := weave 16 Bench.D5086.init Bench.D5087.init
noncomputable def D2795seed2_0 := weave 17 D2795seed1_0 D2795seed1_1
noncomputable def D2795seed2_1 := weave 17 D2795seed1_2 D2795seed1_3
noncomputable def D2795seed3_0 := weave 18 D2795seed2_0 D2795seed2_1
theorem D2795v0 : Verified Wide11x3.dims Wide11x3.wires D2795seed3_0 0 D2795seed3_0 := start _ _ _
theorem D2795ck7 : checkChunk Wide11x3.dims Wide11x3.wires (validMask Wide11x3.dims) 7 D2795seed3_0 = true := by decide +kernel
theorem D2795v7 : Verified Wide11x3.dims Wide11x3.wires D2795seed3_0 7 (validMask Wide11x3.dims) := chunk_verified (n:=7) Wide11x3.good Wide11x3.perm D2795v0 D2795ck7
theorem D2795split3_0 : Full Wide11x2.dims Wide11x2.wires D2795seed2_0 7 ∧ Full Wide11x2.dims Wide11x2.wires D2795seed2_1 7 :=
  split_batch (n:=18) Wide11x2.good Wide11x3.good Wide11x3.mapped rfl D2795v7
theorem D2795split2_0 : Full Wide11x1.dims Wide11x1.wires D2795seed1_0 7 ∧ Full Wide11x1.dims Wide11x1.wires D2795seed1_1 7 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D2795split3_0.1
theorem D2795split2_1 : Full Wide11x1.dims Wide11x1.wires D2795seed1_2 7 ∧ Full Wide11x1.dims Wide11x1.wires D2795seed1_3 7 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D2795split3_0.2
theorem D2795split1_0 : Full gs net Bench.D2795.init 7 ∧ Full gs net Bench.D2841.init 7 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D2795split2_0.1
theorem D2795split1_1 : Full gs net Bench.D3093.init 7 ∧ Full gs net Bench.D3094.init 7 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D2795split2_0.2
theorem D2795split1_2 : Full gs net Bench.D3095.init 7 ∧ Full gs net Bench.D5067.init 7 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D2795split2_1.1
theorem D2795split1_3 : Full gs net Bench.D5086.init 7 ∧ Full gs net Bench.D5087.init 7 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D2795split2_1.2
theorem Bench.D2795.result : Certified Bench.D2795.D2795.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2795.program_ok routing D2795split1_0.1
#print axioms Bench.D2795.result
theorem Bench.D2841.result : Certified Bench.D2841.D2841.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2841.program_ok routing D2795split1_0.2
#print axioms Bench.D2841.result
theorem Bench.D3093.result : Certified Bench.D3093.D3093.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3093.program_ok routing D2795split1_1.1
#print axioms Bench.D3093.result
theorem Bench.D3094.result : Certified Bench.D3094.D3094.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3094.program_ok routing D2795split1_1.2
#print axioms Bench.D3094.result
theorem Bench.D3095.result : Certified Bench.D3095.D3095.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3095.program_ok routing D2795split1_2.1
#print axioms Bench.D3095.result
theorem Bench.D5067.result : Certified Bench.D5067.D5067.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5067.program_ok routing D2795split1_2.2
#print axioms Bench.D5067.result
theorem Bench.D5086.result : Certified Bench.D5086.D5086.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5086.program_ok routing D2795split1_3.1
#print axioms Bench.D5086.result
theorem Bench.D5087.result : Certified Bench.D5087.D5087.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5087.program_ok routing D2795split1_3.2
#print axioms Bench.D5087.result
