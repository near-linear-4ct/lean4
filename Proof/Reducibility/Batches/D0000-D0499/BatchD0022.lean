import Wide11x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires11 Routes11
namespace Bench.D0022
namespace D0022
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 14), (1, 2), (1, 14), (1, 16), (2, 3), (2, 16), (3, 4), (3, 13), (3, 16), (4, 5), (4, 11), (4, 13), (5, 6), (5, 11), (6, 7), (6, 11), (6, 15), (6, 18), (7, 8), (7, 18), (7, 19), (8, 9), (8, 19), (9, 10), (9, 17), (9, 19), (10, 12), (10, 14), (10, 15), (10, 17), (11, 12), (11, 13), (11, 15), (12, 13), (12, 14), (12, 15), (12, 16), (13, 16), (14, 16), (15, 17), (15, 18), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [12, 13, 33], [[12, 13, 33]]⟩,
  ⟨[(1, 2)], 1, [8, 9], [[8, 9, 13]]⟩,
  ⟨[(1, 3)], 1, [32, 35], [[32, 33, 35]]⟩,
  ⟨[(1, 3)], 2, [10, 38], [[9, 10, 39], [35, 38, 39]]⟩,
  ⟨[(1, 4)], 1, [34, 37], [[32, 34, 37]]⟩,
  ⟨[(0, 5)], 1, [11, 15], [[11, 12, 15]]⟩,
  ⟨[(4, 5)], 2, [14, 18], [[14, 15, 17], [17, 18, 34]]⟩,
  ⟨[(1, 6)], 1, [36, 40], [[36, 38, 40]]⟩,
  ⟨[(0, 7)], 2, [29, 30], [[28, 30, 37], [28, 29, 36]]⟩,
  ⟨[(6, 7)], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(0, 6)], 2, [0, 5], [[0, 2, 4], [4, 5, 40]]⟩,
  ⟨[(0, 7)], 1, [31, 41], [[30, 31, 41]]⟩,
  ⟨[(1, 7)], 2, [19, 43], [[18, 19, 42], [41, 42, 43]]⟩,
  ⟨[(0, 7), (3, 8)], 2, [3, 6], [[6, 7, 10], [3, 5, 7]]⟩,
  ⟨[(0, 8)], 1, [16, 21], [[16, 19, 21]]⟩,
  ⟨[(3, 8)], 2, [22, 44], [[43, 44, 45], [21, 22, 45]]⟩,
  ⟨[(1, 8)], 2, [25, 27], [[26, 27, 44], [25, 26, 31]]⟩,
  ⟨[(1, 8)], 2, [20, 23], [[23, 24, 27], [20, 22, 24]]⟩,
  ⟨[(0, 6), (1, 7), (2, 6), (3, 6), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4425, 311511369, 585, 4, 280905, 33, 76630345, 543049, 4278601],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [12], [], [], [8], [], [], [7, 8], [], [], [25], [], [20], [], [18, 20], [], [], [], [6], [], [], [1], [], [], [0, 1], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11], [3], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 15, 18, 19, 20, 21], [25, 26], [18, 19, 20], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 15, 18, 19, 20, 21, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26], [7, 8, 22], [12, 13], [0, 1, 2, 4, 5, 6, 9, 10], [9], [0, 1, 2, 4, 5, 6], [0, 1, 2], [5, 6]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0022


open D0022
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0022
namespace Bench.D0032
namespace D0032
noncomputable def patch : Patch := ⟨11, 7, [(0, 1), (0, 10), (0, 17), (1, 2), (1, 14), (1, 17), (2, 3), (2, 14), (2, 16), (3, 4), (3, 16), (4, 5), (4, 12), (4, 16), (5, 6), (5, 12), (6, 7), (6, 11), (6, 12), (7, 8), (7, 11), (8, 9), (8, 11), (8, 15), (9, 10), (9, 15), (10, 15), (10, 17), (11, 12), (11, 13), (11, 15), (12, 13), (12, 16), (13, 14), (13, 15), (13, 16), (13, 17), (14, 16), (14, 17), (15, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 27], [[1, 2, 27]]⟩,
  ⟨[], 1, [26, 39], [[26, 27, 39]]⟩,
  ⟨[], 1, [34, 36], [[34, 36, 39]]⟩,
  ⟨[(0, 3)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 3)], 2, [4, 33], [[4, 5, 38], [33, 36, 38]]⟩,
  ⟨[], 1, [35, 37], [[33, 35, 37]]⟩,
  ⟨[(4, 5)], 1, [31, 32], [[31, 32, 35]]⟩,
  ⟨[(2, 6)], 2, [28, 30], [[28, 29, 31], [29, 30, 34]]⟩,
  ⟨[(3, 5), (4, 6)], 2, [3, 8], [[3, 4, 7], [7, 8, 37]]⟩,
  ⟨[(4, 6)], 1, [22, 23], [[22, 23, 30]]⟩,
  ⟨[(1, 6)], 2, [21, 24], [[24, 25, 26], [21, 23, 25]]⟩,
  ⟨[(3, 7)], 1, [17, 18], [[17, 18, 28]]⟩,
  ⟨[(1, 8)], 2, [16, 19], [[19, 20, 22], [16, 17, 20]]⟩,
  ⟨[(1, 8)], 1, [14, 15], [[14, 15, 18]]⟩,
  ⟨[(2, 8)], 2, [11, 13], [[11, 12, 15], [12, 13, 32]]⟩,
  ⟨[(4, 8)], 2, [6, 9], [[6, 8, 10], [9, 10, 13]]⟩,
  ⟨[(1, 5), (2, 8), (3, 9), (5, 8), (6, 7), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[150089, 4681, 537021001, 17, 8997449, 265, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [], [], [], [19], [], [11], [], [], [0], [], [], [0, 1], [], [2], [], [], [2, 4], [], [6], [], [5, 6], [], [], [9], [8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [2, 4, 7], [], [5, 6, 10], [2, 4, 7, 13], [0, 1, 3], [0, 1, 2, 3, 4, 7, 11, 12, 13, 15, 16], [5, 6, 10, 14], [0, 1, 2, 3, 4, 7, 13, 15], [0, 1, 2, 3, 4, 7, 11, 12, 13, 15, 16, 17, 18, 19], [11, 12], [17, 19], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0032


open D0032
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0032
namespace Bench.D0080
namespace D0080
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 16), (1, 2), (1, 16), (1, 17), (2, 3), (2, 17), (3, 4), (3, 11), (3, 17), (4, 5), (4, 11), (4, 12), (4, 14), (5, 6), (5, 14), (6, 7), (6, 13), (6, 14), (7, 8), (7, 13), (7, 15), (8, 9), (8, 15), (9, 10), (9, 12), (9, 15), (9, 18), (10, 16), (10, 18), (11, 12), (11, 16), (11, 17), (11, 18), (12, 13), (12, 14), (12, 15), (12, 18), (13, 14), (13, 15), (16, 17), (16, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [31, 34, 38], [[31, 34, 38]]⟩,
  ⟨[(1, 2)], 1, [32, 42], [[32, 34, 42]]⟩,
  ⟨[(2, 3)], 1, [33, 41], [[32, 33, 41]]⟩,
  ⟨[(0, 4)], 1, [12, 13], [[12, 13, 31]]⟩,
  ⟨[(3, 5)], 2, [8, 10], [[8, 9, 12], [9, 10, 33]]⟩,
  ⟨[(0, 5)], 1, [4, 5], [[4, 5, 41]]⟩,
  ⟨[(5, 6)], 1, [0, 2], [[0, 2, 4]]⟩,
  ⟨[], 1, [29], [[1, 2, 29]]⟩,
  ⟨[(2, 6)], 2, [30], [[29, 30, 42]]⟩,
  ⟨[(1, 5)], 2, [25, 26], [[26, 28, 38], [25, 28, 30]]⟩,
  ⟨[(3, 6)], 1, [14, 36], [[13, 14, 36]]⟩,
  ⟨[], 1, [35, 39], [[35, 36, 39]]⟩,
  ⟨[(3, 8)], 2, [27, 40], [[26, 27, 37], [35, 37, 40]]⟩,
  ⟨[(0, 7), (1, 8)], 2, [3, 6], [[6, 7, 10], [3, 5, 7]]⟩,
  ⟨[(1, 8)], 1, [21, 22], [[21, 22, 40]]⟩,
  ⟨[(3, 9)], 2, [17, 19], [[18, 19, 39], [17, 18, 21]]⟩,
  ⟨[(0, 8), (3, 9)], 2, [20, 23], [[23, 24, 27], [20, 22, 24]]⟩,
  ⟨[(3, 8), (6, 9)], 2, [11, 15], [[15, 16, 19], [11, 14, 16]]⟩,
  ⟨[(0, 2), (1, 7), (2, 7), (3, 4), (4, 8), (5, 9), (6, 7), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 8521, 297289, 16713, 4360521, 4, 33, 278038857],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [17], [], [], [8], [], [], [7, 8], [], [19], [], [], [], [1], [], [], [0, 1], [], [5], [], [], [3], [], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12], [2, 3], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24], [14], [19, 21], [7, 8, 17, 18, 20, 22], [7, 8, 20], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 19, 21, 24], [0, 1, 4, 11, 12], [12], [0, 1, 4, 5, 6, 10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13], [0, 1, 4], [5, 6], [17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0080


open D0080
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0080
namespace Bench.D0083
namespace D0083
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 19), (1, 2), (1, 17), (1, 19), (2, 3), (2, 14), (2, 15), (2, 17), (3, 4), (3, 13), (3, 14), (4, 5), (4, 13), (5, 6), (5, 12), (5, 13), (6, 7), (6, 11), (6, 12), (6, 15), (7, 8), (7, 11), (7, 18), (8, 9), (8, 16), (8, 18), (9, 10), (9, 16), (10, 16), (10, 19), (11, 15), (11, 17), (11, 18), (12, 13), (12, 14), (12, 15), (13, 14), (14, 15), (15, 17), (16, 17), (16, 18), (16, 19), (17, 18), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [26, 27, 42], [[26, 27, 42]]⟩,
  ⟨[(1, 2)], 1, [22, 24], [[22, 24, 27]]⟩,
  ⟨[], 1, [23, 34], [[23, 24, 34]]⟩,
  ⟨[(1, 3)], 2, [33, 41], [[41, 42, 44], [33, 34, 44]]⟩,
  ⟨[], 1, [43, 45], [[41, 43, 45]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 45]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(4, 6)], 2, [30], [[30, 31, 43]]⟩,
  ⟨[(1, 6)], 1, [18, 19], [[18, 19, 23]]⟩,
  ⟨[(3, 6)], 2, [21, 40], [[19, 21, 32], [32, 33, 40]]⟩,
  ⟨[(0, 6), (1, 7)], 2, [25, 28], [[28, 29, 30], [25, 26, 29]]⟩,
  ⟨[(1, 7)], 1, [8, 9], [[8, 9, 40]]⟩,
  ⟨[(0, 8)], 1, [20, 37], [[20, 21, 37]]⟩,
  ⟨[(7, 8)], 2, [7, 36], [[36, 37, 39], [7, 8, 39]]⟩,
  ⟨[(0, 8), (5, 9)], 2, [3], [[3, 4, 9]]⟩,
  ⟨[(5, 8)], 1, [35, 38], [[35, 36, 38]]⟩,
  ⟨[(0, 8)], 2, [6, 11], [[11, 12, 38], [6, 7, 12]]⟩,
  ⟨[(0, 8), (7, 9)], 2, [15, 17], [[15, 16, 20], [16, 17, 35]]⟩,
  ⟨[(7, 8)], 2, [10, 13], [[10, 11, 14], [13, 14, 17]]⟩,
  ⟨[(0, 4), (1, 5), (2, 4), (3, 8), (4, 9), (5, 7), (6, 8), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[566345, 74825, 2121, 137, 265, 71607369, 17, 17081417, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [], [19], [], [], [], [7], [], [], [5], [], [0], [], [], [0, 1], [], [], [2], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10], [], [16], [], [], [], [25], [], [13], [12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15], [16, 24], [0, 1, 3], [0, 1, 3, 4, 5, 6], [0, 1, 3, 4, 5, 6, 8, 9], [4, 5], [9], [7, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 22, 23, 24, 25, 26], [25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 23, 24], [19, 20]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0083


open D0083
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0083
namespace Bench.D0101
namespace D0101
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 11), (1, 13), (1, 17), (1, 18), (2, 3), (2, 11), (3, 4), (3, 11), (3, 16), (4, 5), (4, 16), (5, 6), (5, 14), (5, 16), (6, 7), (6, 12), (6, 14), (7, 8), (7, 12), (8, 9), (8, 12), (8, 15), (9, 10), (9, 15), (10, 15), (10, 18), (11, 16), (11, 17), (12, 13), (12, 14), (12, 15), (12, 17), (13, 15), (13, 17), (13, 18), (14, 16), (14, 17), (15, 18), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [5, 7, 38], [[5, 7, 38]]⟩,
  ⟨[(0, 2)], 1, [6, 37], [[5, 6, 37]]⟩,
  ⟨[(0, 3)], 1, [36, 41], [[36, 38, 41]]⟩,
  ⟨[(0, 4)], 2, [34, 35], [[32, 35, 37], [32, 34, 36]]⟩,
  ⟨[(0, 4)], 1, [28, 29], [[28, 29, 41]]⟩,
  ⟨[(4, 5)], 1, [26, 27], [[26, 27, 28]]⟩,
  ⟨[(3, 5)], 2, [23, 24], [[23, 25, 27], [24, 25, 34]]⟩,
  ⟨[(4, 6)], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(1, 5)], 2, [0], [[0, 2, 7]]⟩,
  ⟨[(0, 5)], 1, [33, 40], [[33, 35, 40]]⟩,
  ⟨[(5, 6)], 1, [19, 20], [[19, 20, 33]]⟩,
  ⟨[(4, 7)], 2, [18, 21], [[18, 19, 22], [21, 22, 24]]⟩,
  ⟨[(5, 7)], 1, [39, 42], [[39, 40, 42]]⟩,
  ⟨[(4, 8)], 2, [15, 17], [[16, 17, 39], [15, 16, 20]]⟩,
  ⟨[(2, 7), (4, 8)], 2, [4, 30], [[4, 6, 31], [30, 31, 42]]⟩,
  ⟨[(4, 8)], 1, [13, 14], [[13, 14, 17]]⟩,
  ⟨[(4, 8)], 2, [10, 11], [[11, 12, 30], [10, 12, 14]]⟩,
  ⟨[(7, 8)], 2, [3, 8], [[8, 9, 11], [3, 4, 9]]⟩,
  ⟨[(1, 8), (2, 9), (3, 7), (5, 9), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 566537, 33, 75017, 35955977, 4361, 65, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [], [], [14], [], [1], [], [0, 1], [], [], [3], [], [], [3, 4], [], [], [8], [], [10], [], [10, 11], [], [], [16], [16, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2], [5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 20, 23], [8, 12], [10, 11, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 20, 21, 23], [23], [14, 24], [3, 4, 7], [0, 1, 2, 3, 4, 5, 6, 7, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 20, 21, 22, 23, 24], [0, 1, 2, 5, 6]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0101


open D0101
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0101
namespace Bench.D0103
namespace D0103
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 16), (1, 2), (1, 16), (1, 17), (2, 3), (2, 17), (3, 4), (3, 14), (3, 15), (3, 17), (4, 5), (4, 15), (5, 6), (5, 11), (5, 15), (6, 7), (6, 11), (7, 8), (7, 11), (7, 12), (7, 13), (8, 9), (8, 12), (9, 10), (9, 12), (9, 18), (10, 16), (10, 18), (11, 13), (11, 15), (12, 13), (12, 14), (12, 18), (13, 14), (13, 15), (14, 15), (14, 16), (14, 17), (14, 18), (16, 17), (16, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 34, 40], [[33, 34, 40]]⟩,
  ⟨[], 1, [38, 42], [[38, 40, 42]]⟩,
  ⟨[(1, 3)], 1, [26, 27], [[26, 27, 34]]⟩,
  ⟨[(1, 3)], 2, [25, 28], [[25, 27, 29], [28, 29, 42]]⟩,
  ⟨[], 1, [2], [[1, 2, 28]]⟩,
  ⟨[], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[(2, 4)], 2, [5, 39], [[4, 5, 41], [38, 39, 41]]⟩,
  ⟨[(4, 5)], 1, [3, 7], [[3, 5, 7]]⟩,
  ⟨[(4, 5)], 2, [6, 9], [[6, 7, 11], [9, 11, 39]]⟩,
  ⟨[(0, 6)], 1, [32, 35], [[32, 33, 35]]⟩,
  ⟨[(0, 6)], 2, [10, 36], [[35, 36, 37], [9, 10, 37]]⟩,
  ⟨[(0, 7)], 1, [21, 22], [[21, 22, 32]]⟩,
  ⟨[(1, 8)], 2, [19, 23], [[23, 24, 26], [19, 21, 24]]⟩,
  ⟨[(0, 7), (1, 8)], 2, [20, 31], [[30, 31, 36], [20, 22, 30]]⟩,
  ⟨[(7, 8)], 1, [17, 18], [[17, 18, 20]]⟩,
  ⟨[(7, 8)], 2, [14, 16], [[14, 15, 18], [15, 16, 31]]⟩,
  ⟨[(6, 8)], 2, [8, 12], [[8, 10, 13], [12, 13, 16]]⟩,
  ⟨[(0, 2), (1, 4), (2, 5), (3, 8), (4, 9), (5, 6), (6, 7), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[37193, 2249033, 4346185, 585, 1097, 4, 33, 143282505],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [18], [], [], [15], [], [], [], [13, 15], [], [0], [], [], [0, 1], [], [2], [], [2, 4], [], [], [], [8], [], [7, 8], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24], [20], [2, 4, 6], [0, 1, 3], [9], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12], [7, 8, 22], [0, 1, 2, 3, 4, 5, 6, 10, 11], [0, 1, 2, 3, 4, 5, 6], [11], [13, 14, 15, 16, 17, 18], [13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 22, 24], [16, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0103


open D0103
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0103
namespace Bench.D0105
namespace D0105
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 15), (1, 2), (1, 15), (1, 17), (1, 18), (2, 3), (2, 17), (3, 4), (3, 13), (3, 17), (4, 5), (4, 13), (4, 14), (5, 6), (5, 14), (6, 7), (6, 12), (6, 14), (7, 8), (7, 12), (7, 16), (8, 9), (8, 11), (8, 16), (9, 10), (9, 11), (10, 11), (10, 15), (11, 15), (11, 16), (11, 18), (12, 13), (12, 14), (12, 16), (12, 17), (13, 14), (13, 17), (15, 18), (16, 17), (16, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [40, 41, 42], [[40, 41, 42]]⟩,
  ⟨[(0, 2)], 1, [35, 36], [[35, 36, 40]]⟩,
  ⟨[(2, 3)], 1, [21, 22], [[21, 22, 35]]⟩,
  ⟨[(1, 4)], 1, [31, 32], [[31, 32, 41]]⟩,
  ⟨[(1, 5)], 2, [20, 24], [[20, 22, 25], [24, 25, 31]]⟩,
  ⟨[(1, 5)], 1, [30, 39], [[30, 32, 39]]⟩,
  ⟨[(5, 6)], 1, [28, 29], [[28, 29, 30]]⟩,
  ⟨[], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(5, 6)], 2, [0, 6], [[4, 6, 39], [0, 2, 4]]⟩,
  ⟨[(0, 6)], 2, [5], [[5, 6, 42]]⟩,
  ⟨[], 1, [3, 8], [[3, 5, 8]]⟩,
  ⟨[], 1, [7, 11], [[7, 8, 11]]⟩,
  ⟨[(2, 7)], 2, [10, 33], [[10, 11, 38], [33, 36, 38]]⟩,
  ⟨[], 1, [34, 37], [[33, 34, 37]]⟩,
  ⟨[(3, 9)], 2, [17, 19], [[18, 19, 34], [17, 18, 21]]⟩,
  ⟨[(3, 8), (7, 9)], 2, [9, 14], [[13, 14, 37], [9, 10, 13]]⟩,
  ⟨[(1, 8), (5, 9)], 2, [23, 26], [[26, 27, 28], [23, 24, 27]]⟩,
  ⟨[(5, 8), (7, 9)], 2, [12, 15], [[12, 14, 16], [15, 16, 19]]⟩,
  ⟨[(1, 6), (3, 6), (4, 8), (5, 9), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17994377, 299657, 1161, 17033, 4, 4362889, 33, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [15], [], [], [], [12], [], [], [11, 12], [], [5], [], [], [0], [], [], [0, 1], [], [7], [], [], [], [19], [], [3], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24], [19, 20], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 19, 20, 21, 22, 23, 24], [0, 1, 4, 5, 6, 8], [0, 1, 6], [7, 22], [0, 1, 4, 5, 6, 8, 9, 10, 11, 12], [4, 5], [9, 11, 12], [14, 15], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 22, 23], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 22, 23, 24], [13]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0105


open D0105
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0105
namespace Bench.D0108
namespace D0108
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 17), (1, 18), (2, 3), (2, 17), (3, 4), (3, 14), (3, 17), (4, 5), (4, 14), (5, 6), (5, 14), (5, 15), (6, 7), (6, 11), (6, 15), (7, 8), (7, 11), (7, 12), (8, 9), (8, 12), (9, 10), (9, 12), (9, 13), (9, 16), (10, 16), (10, 18), (11, 12), (11, 13), (11, 15), (12, 13), (13, 15), (13, 16), (14, 15), (14, 16), (14, 17), (15, 16), (16, 17), (16, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [31, 32, 34], [[31, 32, 34]]⟩,
  ⟨[(1, 2)], 1, [17, 18], [[17, 18, 32]]⟩,
  ⟨[(2, 3)], 1, [16, 20], [[16, 17, 20]]⟩,
  ⟨[(0, 3)], 2, [21, 33], [[30, 31, 33], [20, 21, 30]]⟩,
  ⟨[], 1, [25, 26], [[25, 26, 33]]⟩,
  ⟨[(3, 5)], 2, [19, 22], [[22, 23, 25], [19, 21, 23]]⟩,
  ⟨[(1, 4), (3, 5)], 2, [27, 39], [[34, 35, 39], [26, 27, 35]]⟩,
  ⟨[], 1, [36, 37], [[36, 37, 39]]⟩,
  ⟨[(2, 6)], 2, [13, 14], [[14, 15, 36], [13, 15, 18]]⟩,
  ⟨[(2, 6)], 1, [38, 40], [[37, 38, 40]]⟩,
  ⟨[(4, 7)], 1, [24, 28], [[24, 27, 28]]⟩,
  ⟨[(4, 7)], 2, [29, 42], [[40, 41, 42], [28, 29, 41]]⟩,
  ⟨[(7, 8)], 1, [2], [[1, 2, 29]]⟩,
  ⟨[], 2, [0, 4], [[4, 5, 42], [0, 2, 5]]⟩,
  ⟨[(6, 8)], 1, [9, 10], [[9, 10, 38]]⟩,
  ⟨[(2, 9)], 2, [8, 11], [[8, 9, 12], [11, 12, 14]]⟩,
  ⟨[(2, 8), (6, 9)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(0, 7), (1, 8), (2, 9), (3, 9), (4, 6), (6, 7), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[141641, 2173257, 71903561, 585, 35145, 139012425, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [6], [], [0], [], [], [0, 1], [], [2], [], [2, 3], [], [], [], [13], [], [22], [], [], [18], [], [17, 18], [], [], [10], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [21, 22], [17, 18, 19, 20, 21, 22], [13, 23], [17, 18, 19], [13, 17, 18, 19, 20, 21, 22, 23, 24], [16], [2, 3, 12], [2, 3, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 4], [13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [5, 6]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0108


open D0108
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0108
noncomputable def D0022seed1_0 := weave 16 Bench.D0022.init Bench.D0032.init
noncomputable def D0022seed1_1 := weave 16 Bench.D0080.init Bench.D0083.init
noncomputable def D0022seed1_2 := weave 16 Bench.D0101.init Bench.D0103.init
noncomputable def D0022seed1_3 := weave 16 Bench.D0105.init Bench.D0108.init
noncomputable def D0022seed2_0 := weave 17 D0022seed1_0 D0022seed1_1
noncomputable def D0022seed2_1 := weave 17 D0022seed1_2 D0022seed1_3
noncomputable def D0022seed3_0 := weave 18 D0022seed2_0 D0022seed2_1
theorem D0022v0 : Verified Wide11x3.dims Wide11x3.wires D0022seed3_0 0 D0022seed3_0 := start _ _ _
theorem D0022ck8 : checkChunk Wide11x3.dims Wide11x3.wires (validMask Wide11x3.dims) 8 D0022seed3_0 = true := by decide +kernel
theorem D0022v8 : Verified Wide11x3.dims Wide11x3.wires D0022seed3_0 8 (validMask Wide11x3.dims) := chunk_verified (n:=8) Wide11x3.good Wide11x3.perm D0022v0 D0022ck8
theorem D0022split3_0 : Full Wide11x2.dims Wide11x2.wires D0022seed2_0 8 ∧ Full Wide11x2.dims Wide11x2.wires D0022seed2_1 8 :=
  split_batch (n:=18) Wide11x2.good Wide11x3.good Wide11x3.mapped rfl D0022v8
theorem D0022split2_0 : Full Wide11x1.dims Wide11x1.wires D0022seed1_0 8 ∧ Full Wide11x1.dims Wide11x1.wires D0022seed1_1 8 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D0022split3_0.1
theorem D0022split2_1 : Full Wide11x1.dims Wide11x1.wires D0022seed1_2 8 ∧ Full Wide11x1.dims Wide11x1.wires D0022seed1_3 8 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D0022split3_0.2
theorem D0022split1_0 : Full gs net Bench.D0022.init 8 ∧ Full gs net Bench.D0032.init 8 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0022split2_0.1
theorem D0022split1_1 : Full gs net Bench.D0080.init 8 ∧ Full gs net Bench.D0083.init 8 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0022split2_0.2
theorem D0022split1_2 : Full gs net Bench.D0101.init 8 ∧ Full gs net Bench.D0103.init 8 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0022split2_1.1
theorem D0022split1_3 : Full gs net Bench.D0105.init 8 ∧ Full gs net Bench.D0108.init 8 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0022split2_1.2
theorem Bench.D0022.result : Certified Bench.D0022.D0022.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0022.program_ok routing D0022split1_0.1
#print axioms Bench.D0022.result
theorem Bench.D0032.result : Certified Bench.D0032.D0032.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0032.program_ok routing D0022split1_0.2
#print axioms Bench.D0032.result
theorem Bench.D0080.result : Certified Bench.D0080.D0080.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0080.program_ok routing D0022split1_1.1
#print axioms Bench.D0080.result
theorem Bench.D0083.result : Certified Bench.D0083.D0083.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0083.program_ok routing D0022split1_1.2
#print axioms Bench.D0083.result
theorem Bench.D0101.result : Certified Bench.D0101.D0101.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0101.program_ok routing D0022split1_2.1
#print axioms Bench.D0101.result
theorem Bench.D0103.result : Certified Bench.D0103.D0103.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0103.program_ok routing D0022split1_2.2
#print axioms Bench.D0103.result
theorem Bench.D0105.result : Certified Bench.D0105.D0105.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0105.program_ok routing D0022split1_3.1
#print axioms Bench.D0105.result
theorem Bench.D0108.result : Certified Bench.D0108.D0108.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0108.program_ok routing D0022split1_3.2
#print axioms Bench.D0108.result
