import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D0157
namespace D0157
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 14), (1, 17), (1, 19), (2, 3), (2, 14), (3, 4), (3, 12), (3, 14), (4, 5), (4, 12), (5, 6), (5, 12), (5, 18), (6, 7), (6, 18), (7, 8), (7, 13), (7, 18), (8, 9), (8, 13), (8, 15), (9, 10), (9, 15), (9, 16), (10, 11), (10, 16), (11, 16), (11, 17), (12, 13), (12, 14), (12, 18), (13, 14), (13, 15), (13, 18), (14, 15), (14, 19), (15, 16), (15, 19), (16, 17), (16, 19), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [40, 41, 43], [[40, 41, 43]]⟩,
  ⟨[(0, 2)], 1, [26, 27], [[26, 27, 40]]⟩,
  ⟨[(2, 3)], 1, [22, 24], [[22, 24, 26]]⟩,
  ⟨[], 1, [23, 36], [[23, 24, 36]]⟩,
  ⟨[(1, 4)], 2, [35, 39], [[35, 36, 38], [38, 39, 41]]⟩,
  ⟨[], 1, [4, 6], [[4, 6, 39]]⟩,
  ⟨[(0, 5)], 2, [5, 42], [[5, 6, 44], [42, 43, 44]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 42]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(5, 6)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(2, 6)], 2, [25, 28], [[25, 27, 29], [28, 29, 30]]⟩,
  ⟨[(0, 6)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[], 1, [7, 11], [[7, 8, 11]]⟩,
  ⟨[(4, 7)], 2, [10, 32], [[10, 11, 33], [32, 33, 35]]⟩,
  ⟨[(1, 8)], 1, [19, 20], [[19, 20, 23]]⟩,
  ⟨[(1, 8)], 2, [21, 34], [[20, 21, 37], [32, 34, 37]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 34]]⟩,
  ⟨[(7, 10)], 2, [9, 12], [[12, 13, 15], [9, 10, 13]]⟩,
  ⟨[(7, 9), (8, 10)], 2, [14, 17], [[14, 16, 18], [17, 18, 21]]⟩,
  ⟨[(0, 2), (1, 6), (2, 4), (3, 7), (4, 8), (5, 9), (6, 10), (7, 10), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1161, 1200777, 17, 17453705, 139088521, 4, 70281, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [14], [], [], [11], [], [], [10, 11], [], [3], [], [2, 3], [], [], [0], [], [], [0, 1], [], [7], [], [], [23], [], [], [12], [12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6], [8, 10, 11], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11], [7, 22], [0, 1, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 20, 22], [19], [23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 19, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 19, 20, 21, 22, 23, 24, 25], [14, 17]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0157


open D0157
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0157
namespace Bench.D0158
namespace D0158
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 17), (1, 19), (2, 3), (2, 17), (3, 4), (3, 15), (3, 17), (4, 5), (4, 15), (5, 6), (5, 14), (5, 15), (6, 7), (6, 12), (6, 14), (7, 8), (7, 12), (8, 9), (8, 12), (8, 13), (9, 10), (9, 13), (9, 16), (10, 11), (10, 16), (10, 18), (11, 18), (11, 19), (12, 13), (12, 14), (13, 14), (13, 16), (14, 15), (14, 16), (15, 16), (15, 17), (15, 18), (16, 18), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [17, 18, 33], [[17, 18, 33]]⟩,
  ⟨[(0, 2)], 1, [16, 20], [[16, 17, 20]]⟩,
  ⟨[(0, 3)], 1, [32, 34], [[32, 33, 34]]⟩,
  ⟨[(0, 4)], 2, [19, 23], [[22, 23, 32], [19, 20, 22]]⟩,
  ⟨[], 1, [21, 25], [[21, 23, 25]]⟩,
  ⟨[(0, 4)], 2, [26, 37], [[25, 26, 35], [34, 35, 37]]⟩,
  ⟨[], 1, [36, 38], [[36, 37, 38]]⟩,
  ⟨[(4, 6)], 1, [24, 28], [[24, 26, 28]]⟩,
  ⟨[(4, 6)], 2, [29, 40], [[28, 29, 41], [38, 40, 41]]⟩,
  ⟨[(1, 6), (5, 7)], 2, [13, 15], [[14, 15, 36], [13, 14, 18]]⟩,
  ⟨[(1, 7)], 1, [27, 30], [[27, 29, 30]]⟩,
  ⟨[], 1, [31, 44], [[30, 31, 44]]⟩,
  ⟨[(5, 8)], 2, [39, 43], [[42, 43, 44], [39, 40, 42]]⟩,
  ⟨[(5, 9)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(5, 8)], 2, [0, 4], [[4, 5, 43], [0, 2, 5]]⟩,
  ⟨[(1, 9)], 1, [11, 12], [[11, 12, 15]]⟩,
  ⟨[(5, 9)], 2, [8, 10], [[8, 9, 12], [9, 10, 39]]⟩,
  ⟨[(1, 9)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(0, 8), (1, 9), (2, 10), (3, 9), (4, 5), (5, 6), (6, 10), (7, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[141641, 8989001, 18761, 585, 69806409, 17, 556345673, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [6], [], [0], [], [], [0, 1], [], [2], [], [], [2, 4], [], [], [13], [], [24], [], [22, 24], [], [], [20], [], [], [16], [], [11], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [21, 22, 24], [13, 25], [13, 21, 22, 23, 24, 25], [18, 20], [2, 4, 12], [13, 18, 19, 20, 21, 22, 23, 24, 25], [2, 4, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 3], [2, 4, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [14, 16], [0, 1, 2, 3, 4, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [5, 6], [0, 1, 2, 3, 4, 5, 6, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0158


open D0158
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0158
namespace Bench.D0172
namespace D0172
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 16), (1, 18), (1, 19), (2, 3), (2, 18), (3, 4), (3, 13), (3, 14), (3, 18), (4, 5), (4, 14), (5, 6), (5, 12), (5, 14), (6, 7), (6, 12), (7, 8), (7, 12), (7, 15), (8, 9), (8, 15), (9, 10), (9, 15), (9, 17), (10, 11), (10, 17), (11, 17), (11, 19), (12, 13), (12, 14), (12, 15), (13, 14), (13, 15), (13, 16), (13, 18), (15, 16), (15, 17), (16, 17), (16, 18), (16, 19), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[], 1, [4, 43], [[4, 6, 43]]⟩,
  ⟨[(0, 2)], 2, [30, 41], [[41, 43, 44], [30, 31, 44]]⟩,
  ⟨[], 1, [39, 40], [[39, 40, 41]]⟩,
  ⟨[(3, 4)], 1, [36, 37], [[36, 37, 39]]⟩,
  ⟨[(0, 4)], 2, [5, 38], [[37, 38, 42], [4, 5, 42]]⟩,
  ⟨[], 1, [10, 12], [[10, 12, 38]]⟩,
  ⟨[(4, 5)], 2, [3, 7], [[7, 8, 12], [3, 5, 8]]⟩,
  ⟨[(0, 6)], 1, [32, 34], [[32, 34, 36]]⟩,
  ⟨[(4, 7)], 2, [11, 33], [[10, 11, 35], [32, 33, 35]]⟩,
  ⟨[(4, 7)], 1, [21, 22], [[21, 22, 34]]⟩,
  ⟨[(7, 8)], 1, [18, 19], [[18, 19, 21]]⟩,
  ⟨[(4, 8)], 2, [15, 17], [[15, 16, 19], [16, 17, 33]]⟩,
  ⟨[(6, 8)], 2, [9, 13], [[13, 14, 17], [9, 11, 14]]⟩,
  ⟨[(2, 9)], 1, [28, 29], [[28, 29, 30]]⟩,
  ⟨[(3, 9)], 2, [25, 26], [[25, 27, 29], [26, 27, 40]]⟩,
  ⟨[(7, 9)], 2, [20, 23], [[20, 22, 24], [23, 24, 26]]⟩,
  ⟨[(0, 1), (1, 5), (2, 5), (3, 8), (4, 5), (5, 6), (7, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[74377, 1161, 2185, 4498057, 17, 143958665, 33, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [], [24], [], [15], [], [], [], [14, 15], [], [6], [], [], [5, 6], [], [7], [], [7, 9], [], [], [0], [], [0, 1], [], [], [2], [2, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [5, 6, 8, 11, 12], [5, 6, 8], [7, 9, 10], [11], [5, 6, 7, 8, 9, 10, 11, 12, 13], [14, 15, 16, 17, 18], [14, 15, 16], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [0, 1, 3], [0, 1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [18], [23, 24], [0, 1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0172


open D0172
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0172
namespace Bench.D0304
namespace D0304
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 13), (1, 2), (1, 12), (1, 13), (1, 14), (2, 3), (2, 12), (2, 20), (3, 4), (3, 20), (4, 5), (4, 16), (4, 20), (5, 6), (5, 14), (5, 15), (5, 16), (6, 7), (6, 15), (6, 19), (7, 8), (7, 19), (8, 9), (8, 17), (8, 19), (9, 10), (9, 17), (9, 18), (10, 11), (10, 18), (11, 13), (11, 18), (12, 14), (12, 16), (12, 20), (13, 14), (13, 17), (13, 18), (14, 15), (14, 16), (14, 17), (15, 17), (15, 19), (16, 20), (17, 18), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[], 1, [33, 39], [[32, 33, 39]]⟩,
  ⟨[], 1, [38, 46], [[38, 39, 46]]⟩,
  ⟨[(2, 3)], 1, [37, 42], [[37, 38, 42]]⟩,
  ⟨[(0, 4)], 2, [0, 6], [[0, 2, 5], [5, 6, 37]]⟩,
  ⟨[], 1, [4, 34], [[4, 6, 34]]⟩,
  ⟨[], 1, [35, 41], [[34, 35, 41]]⟩,
  ⟨[], 1, [16, 18], [[16, 18, 41]]⟩,
  ⟨[], 1, [12, 13], [[12, 13, 18]]⟩,
  ⟨[(5, 7)], 2, [14, 36], [[35, 36, 45], [13, 14, 45]]⟩,
  ⟨[(0, 7), (6, 8)], 2, [17, 43], [[16, 17, 40], [40, 42, 43]]⟩,
  ⟨[(7, 8)], 1, [15, 20], [[15, 17, 20]]⟩,
  ⟨[(7, 8)], 2, [21, 47], [[20, 21, 44], [43, 44, 47]]⟩,
  ⟨[(0, 9)], 1, [10, 11], [[10, 11, 14]]⟩,
  ⟨[(6, 9)], 2, [7, 8], [[8, 9, 36], [7, 9, 11]]⟩,
  ⟨[(4, 9)], 2, [3], [[3, 4, 8]]⟩,
  ⟨[(0, 9)], 1, [25, 26], [[25, 26, 47]]⟩,
  ⟨[(8, 9)], 2, [19, 22], [[19, 21, 23], [22, 23, 26]]⟩,
  ⟨[(2, 9), (8, 10)], 2, [24, 29], [[28, 29, 46], [24, 25, 28]]⟩,
  ⟨[(1, 9)], 2, [27, 30], [[27, 29, 31], [30, 31, 33]]⟩,
  ⟨[(0, 3), (1, 3), (2, 4), (3, 6), (4, 5), (5, 7), (6, 7), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 4, 65, 136329, 9353, 38311049, 558404745, 2135177, 521],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [22], [], [], [7], [], [], [9], [], [], [9, 10], [], [7, 8, 9, 10, 16, 17, 18, 19, 20, 21], [], [18], [], [13], [], [], [4], [], [], [4, 5], [], [3], [], [], [0], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1], [21], [7, 8, 9, 10, 16, 17], [7, 8], [22, 23], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [7, 8, 9, 10, 14, 16, 17, 18, 19, 20, 21], [7, 8, 9, 10, 16, 17, 20, 21], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [4, 5, 6, 11, 12, 13], [11, 13], [9, 10, 17], [2, 3], [4, 5, 6]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0304


open D0304
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0304
namespace Bench.D0316
namespace D0316
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 17), (1, 19), (2, 3), (2, 17), (3, 4), (3, 16), (3, 17), (4, 5), (4, 16), (5, 6), (5, 14), (5, 16), (6, 7), (6, 14), (7, 8), (7, 12), (7, 14), (8, 9), (8, 12), (9, 10), (9, 12), (9, 13), (9, 15), (10, 11), (10, 15), (11, 15), (11, 18), (11, 19), (12, 13), (12, 14), (13, 14), (13, 15), (13, 16), (13, 17), (13, 18), (14, 16), (15, 18), (16, 17), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [30, 31, 44], [[30, 31, 44]]⟩,
  ⟨[], 1, [42, 43], [[42, 43, 44]]⟩,
  ⟨[(0, 3)], 1, [29, 40], [[29, 30, 40]]⟩,
  ⟨[(2, 3)], 2, [35, 37], [[35, 38, 40], [37, 38, 42]]⟩,
  ⟨[(1, 4)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(0, 3)], 2, [0, 4], [[0, 2, 5], [4, 5, 43]]⟩,
  ⟨[(2, 4)], 1, [27, 28], [[27, 28, 29]]⟩,
  ⟨[(0, 4)], 2, [23, 25], [[25, 26, 35], [23, 26, 28]]⟩,
  ⟨[(1, 5)], 1, [36, 41], [[36, 37, 41]]⟩,
  ⟨[(5, 6)], 1, [34, 39], [[34, 36, 39]]⟩,
  ⟨[(1, 7)], 2, [24, 33], [[32, 33, 34], [24, 25, 32]]⟩,
  ⟨[], 1, [19, 20], [[19, 20, 33]]⟩,
  ⟨[(6, 8)], 2, [18, 21], [[18, 19, 22], [21, 22, 24]]⟩,
  ⟨[(5, 8)], 1, [9, 10], [[9, 10, 41]]⟩,
  ⟨[(2, 8)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(1, 9)], 1, [14, 15], [[14, 15, 39]]⟩,
  ⟨[(6, 10)], 2, [13, 16], [[13, 14, 17], [16, 17, 20]]⟩,
  ⟨[(2, 9), (6, 10)], 2, [8, 11], [[11, 12, 15], [8, 9, 12]]⟩,
  ⟨[(0, 3), (1, 8), (2, 8), (3, 9), (4, 10), (5, 8), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[600393, 35989833, 18761, 69544265, 585, 17, 1218783561, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [18], [], [6], [], [], [5, 6], [], [1], [], [], [0, 1], [], [2], [], [], [2, 3], [], [8], [], [8, 9], [], [], [], [16], [16, 17], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25], [8, 9, 12], [2, 3, 10], [2, 3, 8, 9, 10, 11, 12], [15], [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [15, 16, 17, 21, 23], [0, 1, 4], [16, 17, 23], [5, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 22, 23], [18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0316


open D0316
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0316
namespace Bench.D0318
namespace D0318
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 15), (1, 16), (1, 19), (2, 3), (2, 15), (2, 18), (3, 4), (3, 13), (3, 18), (4, 5), (4, 13), (5, 6), (5, 13), (5, 14), (6, 7), (6, 14), (7, 8), (7, 12), (7, 14), (8, 9), (8, 12), (9, 10), (9, 12), (9, 17), (10, 11), (10, 17), (11, 17), (11, 19), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 18), (14, 15), (14, 18), (15, 16), (15, 18), (16, 17), (16, 19), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [25, 27, 29], [[25, 27, 29]]⟩,
  ⟨[(1, 2)], 1, [26, 35], [[26, 27, 35]]⟩,
  ⟨[(1, 3)], 1, [28, 30], [[28, 29, 30]]⟩,
  ⟨[(1, 4)], 1, [34, 42], [[34, 35, 42]]⟩,
  ⟨[(1, 4)], 2, [31, 43], [[30, 31, 44], [42, 43, 44]]⟩,
  ⟨[], 1, [5, 6], [[5, 6, 43]]⟩,
  ⟨[(1, 6)], 2, [4, 33], [[33, 34, 40], [4, 5, 40]]⟩,
  ⟨[(4, 6)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(1, 5)], 2, [0], [[0, 2, 6]]⟩,
  ⟨[(1, 5)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[], 1, [9, 41], [[8, 9, 41]]⟩,
  ⟨[(4, 6)], 2, [32, 39], [[38, 39, 41], [32, 33, 38]]⟩,
  ⟨[(4, 7)], 1, [7, 12], [[7, 9, 12]]⟩,
  ⟨[(4, 7)], 2, [11, 36], [[11, 12, 37], [36, 37, 39]]⟩,
  ⟨[(7, 8)], 1, [10, 14], [[10, 11, 14]]⟩,
  ⟨[(7, 8)], 2, [13, 17], [[13, 14, 16], [16, 17, 36]]⟩,
  ⟨[(6, 9)], 1, [21, 22], [[21, 22, 32]]⟩,
  ⟨[(2, 10)], 2, [20, 23], [[20, 21, 24], [23, 24, 26]]⟩,
  ⟨[(2, 9), (6, 10)], 2, [15, 18], [[15, 17, 19], [18, 19, 22]]⟩,
  ⟨[(0, 1), (1, 5), (2, 4), (3, 7), (4, 8), (5, 9), (6, 10), (7, 8), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2401417, 2185, 140425, 17, 33, 143959177, 521, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [], [15], [], [14], [], [], [], [10], [], [7], [], [5, 7], [], [], [0], [], [], [0, 1], [], [2], [], [2, 3], [], [], [25], [23, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 4], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18], [2, 3, 24], [5, 6, 7], [8, 10], [5, 6, 7, 8, 9, 10, 11, 13, 14], [5, 6, 7, 8, 9, 10], [18], [13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 22, 24], [15, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0318


open D0318
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0318
namespace Bench.D0321
namespace D0321
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 14), (1, 17), (1, 19), (2, 3), (2, 14), (3, 4), (3, 13), (3, 14), (4, 5), (4, 13), (5, 6), (5, 13), (5, 18), (6, 7), (6, 18), (7, 8), (7, 12), (7, 18), (8, 9), (8, 12), (8, 15), (9, 10), (9, 15), (9, 16), (10, 11), (10, 16), (11, 16), (11, 19), (12, 13), (12, 15), (12, 18), (13, 14), (13, 15), (13, 18), (14, 15), (14, 17), (15, 16), (15, 17), (16, 17), (16, 19), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[], 1, [30, 43], [[30, 31, 43]]⟩,
  ⟨[], 1, [42, 44], [[42, 43, 44]]⟩,
  ⟨[(0, 2)], 2, [0, 5], [[5, 6, 44], [0, 2, 6]]⟩,
  ⟨[], 1, [4, 39], [[4, 5, 39]]⟩,
  ⟨[(0, 3)], 2, [38, 40], [[38, 39, 41], [40, 41, 42]]⟩,
  ⟨[(3, 4)], 1, [35, 36], [[35, 36, 38]]⟩,
  ⟨[(4, 5)], 1, [10, 11], [[10, 11, 35]]⟩,
  ⟨[(0, 5)], 2, [3, 7], [[7, 8, 11], [3, 4, 8]]⟩,
  ⟨[(4, 6)], 1, [32, 33], [[32, 33, 36]]⟩,
  ⟨[(3, 7)], 1, [26, 27], [[26, 27, 40]]⟩,
  ⟨[(3, 8)], 2, [22, 23], [[23, 24, 33], [22, 24, 26]]⟩,
  ⟨[], 1, [19, 20], [[19, 20, 23]]⟩,
  ⟨[(6, 8)], 2, [21, 37], [[32, 34, 37], [20, 21, 34]]⟩,
  ⟨[(1, 8), (3, 9)], 2, [25, 28], [[28, 29, 30], [25, 27, 29]]⟩,
  ⟨[(3, 9)], 1, [15, 16], [[15, 16, 37]]⟩,
  ⟨[(1, 9)], 2, [14, 17], [[14, 16, 18], [17, 18, 21]]⟩,
  ⟨[(0, 9), (1, 10)], 2, [9, 12], [[12, 13, 15], [9, 10, 13]]⟩,
  ⟨[(0, 2), (1, 5), (2, 4), (3, 9), (4, 10), (5, 10), (6, 10), (7, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1200777, 1161, 17, 17453705, 139088521, 33, 70281, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [], [22], [], [15], [], [], [14, 15], [], [1], [], [0, 1], [], [], [2], [], [], [2, 3], [], [9], [], [], [11], [], [], [6], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 7, 8], [9, 10], [2, 3, 8], [14, 15, 16], [0, 1, 2, 3, 4, 7, 8, 9, 10, 13], [0, 1, 4], [0, 1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16, 17], [20], [11, 12], [0, 1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 20], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [21, 22]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0321


open D0321
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0321
namespace Bench.D0339
namespace D0339
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 15), (1, 2), (1, 15), (1, 16), (2, 3), (2, 16), (3, 4), (3, 14), (3, 16), (3, 18), (4, 5), (4, 18), (5, 6), (5, 12), (5, 18), (6, 7), (6, 12), (7, 8), (7, 12), (7, 17), (8, 9), (8, 13), (8, 17), (9, 10), (9, 13), (10, 11), (10, 13), (10, 19), (11, 15), (11, 19), (12, 17), (12, 18), (13, 14), (13, 17), (13, 18), (13, 19), (14, 15), (14, 16), (14, 18), (14, 19), (15, 16), (15, 19), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [38, 41, 43], [[38, 41, 43]]⟩,
  ⟨[(0, 2)], 1, [39, 42], [[38, 39, 42]]⟩,
  ⟨[(1, 3)], 1, [34, 37], [[34, 37, 41]]⟩,
  ⟨[(2, 4)], 1, [9, 10], [[9, 10, 39]]⟩,
  ⟨[(3, 5)], 2, [11, 36], [[34, 36, 40], [9, 11, 40]]⟩,
  ⟨[(0, 5)], 1, [30, 31], [[30, 31, 43]]⟩,
  ⟨[(2, 5)], 2, [27, 28], [[27, 29, 31], [28, 29, 37]]⟩,
  ⟨[(2, 6)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(1, 5)], 2, [0, 5], [[4, 5, 42], [0, 2, 4]]⟩,
  ⟨[(3, 5)], 2, [3, 6], [[6, 7, 10], [3, 5, 7]]⟩,
  ⟨[(2, 6)], 1, [25, 26], [[25, 26, 28]]⟩,
  ⟨[], 1, [22, 23], [[22, 23, 26]]⟩,
  ⟨[(0, 7)], 2, [24, 44], [[23, 24, 35], [35, 36, 44]]⟩,
  ⟨[(7, 8)], 1, [19, 21], [[19, 21, 24]]⟩,
  ⟨[(7, 8)], 2, [20, 33], [[20, 21, 32], [32, 33, 44]]⟩,
  ⟨[(4, 9)], 1, [8, 13], [[8, 11, 13]]⟩,
  ⟨[(4, 9)], 2, [12, 15], [[12, 13, 16], [15, 16, 33]]⟩,
  ⟨[(8, 9)], 2, [14, 17], [[14, 15, 18], [17, 18, 20]]⟩,
  ⟨[(0, 3), (1, 5), (3, 4), (4, 8), (5, 9), (6, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[37193, 9064777, 585, 4, 33, 2249033, 2121, 575295817],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [15], [], [], [13], [], [], [12, 13], [], [], [4], [], [], [2, 4], [], [0], [], [0, 1], [], [], [], [7], [], [10], [], [10, 11], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25], [17], [0, 1, 5], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 20, 21], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 18], [12, 13, 14, 15, 22, 24], [12, 13, 22], [21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 20, 21, 23], [14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0339


open D0339
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0339
noncomputable def D0157seed1_0 := weave 18 Bench.D0157.init Bench.D0158.init
noncomputable def D0157seed1_1 := weave 18 Bench.D0172.init Bench.D0304.init
noncomputable def D0157seed1_2 := weave 18 Bench.D0316.init Bench.D0318.init
noncomputable def D0157seed1_3 := weave 18 Bench.D0321.init Bench.D0339.init
noncomputable def D0157seed2_0 := weave 19 D0157seed1_0 D0157seed1_1
noncomputable def D0157seed2_1 := weave 19 D0157seed1_2 D0157seed1_3
noncomputable def D0157seed3_0 := weave 20 D0157seed2_0 D0157seed2_1
theorem D0157v0 : Verified Wide12x3.dims Wide12x3.wires D0157seed3_0 0 D0157seed3_0 := start _ _ _
theorem D0157ck12 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 12 D0157seed3_0 = true := by decide +kernel
theorem D0157v12 : Verified Wide12x3.dims Wide12x3.wires D0157seed3_0 12 (validMask Wide12x3.dims) := chunk_verified (n:=12) Wide12x3.good Wide12x3.perm D0157v0 D0157ck12
theorem D0157split3_0 : Full Wide12x2.dims Wide12x2.wires D0157seed2_0 12 ∧ Full Wide12x2.dims Wide12x2.wires D0157seed2_1 12 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D0157v12
theorem D0157split2_0 : Full Wide12x1.dims Wide12x1.wires D0157seed1_0 12 ∧ Full Wide12x1.dims Wide12x1.wires D0157seed1_1 12 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0157split3_0.1
theorem D0157split2_1 : Full Wide12x1.dims Wide12x1.wires D0157seed1_2 12 ∧ Full Wide12x1.dims Wide12x1.wires D0157seed1_3 12 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0157split3_0.2
theorem D0157split1_0 : Full gs net Bench.D0157.init 12 ∧ Full gs net Bench.D0158.init 12 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0157split2_0.1
theorem D0157split1_1 : Full gs net Bench.D0172.init 12 ∧ Full gs net Bench.D0304.init 12 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0157split2_0.2
theorem D0157split1_2 : Full gs net Bench.D0316.init 12 ∧ Full gs net Bench.D0318.init 12 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0157split2_1.1
theorem D0157split1_3 : Full gs net Bench.D0321.init 12 ∧ Full gs net Bench.D0339.init 12 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0157split2_1.2
theorem Bench.D0157.result : Certified Bench.D0157.D0157.patch 12 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0157.program_ok routing D0157split1_0.1
#print axioms Bench.D0157.result
theorem Bench.D0158.result : Certified Bench.D0158.D0158.patch 12 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0158.program_ok routing D0157split1_0.2
#print axioms Bench.D0158.result
theorem Bench.D0172.result : Certified Bench.D0172.D0172.patch 12 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0172.program_ok routing D0157split1_1.1
#print axioms Bench.D0172.result
theorem Bench.D0304.result : Certified Bench.D0304.D0304.patch 12 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0304.program_ok routing D0157split1_1.2
#print axioms Bench.D0304.result
theorem Bench.D0316.result : Certified Bench.D0316.D0316.patch 12 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0316.program_ok routing D0157split1_2.1
#print axioms Bench.D0316.result
theorem Bench.D0318.result : Certified Bench.D0318.D0318.patch 12 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0318.program_ok routing D0157split1_2.2
#print axioms Bench.D0318.result
theorem Bench.D0321.result : Certified Bench.D0321.D0321.patch 12 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0321.program_ok routing D0157split1_3.1
#print axioms Bench.D0321.result
theorem Bench.D0339.result : Certified Bench.D0339.D0339.patch 12 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0339.program_ok routing D0157split1_3.2
#print axioms Bench.D0339.result
