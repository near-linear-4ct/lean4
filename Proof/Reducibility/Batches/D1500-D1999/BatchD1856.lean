import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D1856
namespace D1856
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 14), (1, 19), (2, 3), (2, 14), (2, 15), (3, 4), (3, 15), (4, 5), (4, 15), (4, 18), (5, 6), (5, 16), (5, 18), (6, 7), (6, 16), (7, 8), (7, 13), (7, 16), (8, 9), (8, 13), (9, 10), (9, 12), (9, 13), (10, 11), (10, 12), (11, 12), (11, 19), (12, 13), (12, 14), (12, 15), (12, 17), (12, 19), (13, 16), (13, 17), (14, 15), (14, 19), (15, 17), (15, 18), (16, 17), (16, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [12, 13, 41], [[12, 13, 41]]⟩,
  ⟨[(0, 2)], 1, [9, 10], [[9, 10, 12]]⟩,
  ⟨[(0, 3)], 1, [40, 44], [[40, 41, 44]]⟩,
  ⟨[(0, 4)], 1, [6, 8], [[6, 8, 10]]⟩,
  ⟨[], 1, [7, 38], [[7, 8, 38]]⟩,
  ⟨[(3, 5)], 2, [32, 34], [[32, 33, 38], [33, 34, 40]]⟩,
  ⟨[(5, 6)], 1, [35, 39], [[32, 35, 39]]⟩,
  ⟨[(6, 7)], 1, [29, 30], [[29, 30, 35]]⟩,
  ⟨[], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(6, 7)], 2, [0, 4], [[0, 2, 5], [4, 5, 39]]⟩,
  ⟨[(0, 8)], 1, [42, 43], [[42, 43, 44]]⟩,
  ⟨[(5, 9)], 2, [31, 36], [[36, 37, 42], [31, 34, 37]]⟩,
  ⟨[(0, 8), (3, 9)], 2, [3], [[3, 4, 7]]⟩,
  ⟨[(6, 8)], 1, [27, 28], [[27, 28, 29]]⟩,
  ⟨[(0, 8)], 2, [24, 26], [[24, 25, 28], [25, 26, 31]]⟩,
  ⟨[(1, 8), (5, 9)], 2, [11, 15], [[11, 13, 16], [15, 16, 43]]⟩,
  ⟨[(3, 9)], 1, [20, 21], [[20, 21, 36]]⟩,
  ⟨[(3, 9)], 2, [14, 17], [[17, 18, 21], [14, 15, 18]]⟩,
  ⟨[(3, 9), (5, 10)], 2, [19, 22], [[22, 23, 26], [19, 20, 23]]⟩,
  ⟨[(0, 7), (1, 6), (2, 4), (3, 4), (4, 8), (5, 8), (6, 8), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[38423113, 1198665, 17, 265, 35401, 17218292297, 8777, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [14], [], [10], [], [], [22], [], [22, 24], [], [], [], [5], [], [3], [], [], [2, 3], [], [1], [], [], [0, 1], [], [7], [7, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 8], [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 19, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 8, 11, 12, 13, 20, 22, 23, 24, 25], [], [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25], [2, 3, 4], [0, 1, 8, 12], [10, 21], [14, 15], [0, 1, 2, 3, 4, 5, 6, 8, 11, 12, 13, 22, 23, 24, 25], [22, 24, 25], [0, 1, 2, 3, 4, 8, 11, 12], [5, 6], [0, 1, 2, 3, 4, 5, 6, 8, 11, 12, 13]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1856


open D1856
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1856
namespace Bench.D2592
namespace D2592
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 14), (1, 2), (1, 14), (1, 17), (1, 20), (2, 3), (2, 20), (3, 4), (3, 16), (3, 20), (4, 5), (4, 16), (5, 6), (5, 16), (5, 19), (6, 7), (6, 13), (6, 19), (7, 8), (7, 12), (7, 13), (8, 9), (8, 12), (9, 10), (9, 12), (9, 15), (10, 11), (10, 15), (11, 14), (11, 15), (12, 13), (12, 15), (12, 18), (13, 18), (13, 19), (14, 15), (14, 17), (15, 16), (15, 17), (15, 18), (16, 17), (16, 18), (16, 19), (16, 20), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [18, 19, 36], [[18, 19, 36]]⟩,
  ⟨[], 1, [35, 47], [[35, 36, 47]]⟩,
  ⟨[(1, 3)], 1, [14, 16], [[14, 16, 19]]⟩,
  ⟨[(1, 3)], 2, [15, 43], [[43, 44, 47], [15, 16, 44]]⟩,
  ⟨[(2, 4)], 1, [32, 34], [[32, 34, 35]]⟩,
  ⟨[(0, 5)], 2, [17, 21], [[21, 22, 32], [17, 18, 22]]⟩,
  ⟨[(0, 4), (2, 5)], 2, [33, 39], [[39, 41, 43], [33, 34, 41]]⟩,
  ⟨[], 1, [40, 42], [[39, 40, 42]]⟩,
  ⟨[], 1, [45, 46], [[42, 45, 46]]⟩,
  ⟨[(5, 7)], 1, [37, 38], [[37, 38, 40]]⟩,
  ⟨[(5, 7)], 2, [4, 6], [[4, 5, 38], [5, 6, 46]]⟩,
  ⟨[(6, 8)], 1, [10, 11], [[10, 11, 45]]⟩,
  ⟨[(3, 9)], 2, [9, 12], [[9, 10, 13], [12, 13, 15]]⟩,
  ⟨[(7, 9)], 1, [0, 2], [[0, 2, 4]]⟩,
  ⟨[], 1, [30], [[1, 2, 30]]⟩,
  ⟨[(5, 9)], 2, [31], [[30, 31, 37]]⟩,
  ⟨[(3, 8), (6, 9)], 2, [3, 7], [[3, 6, 8], [7, 8, 11]]⟩,
  ⟨[(2, 9)], 1, [20, 24], [[20, 21, 24]]⟩,
  ⟨[(4, 9)], 2, [23, 27], [[26, 27, 33], [23, 24, 26]]⟩,
  ⟨[(6, 9)], 2, [25, 28], [[25, 27, 29], [28, 29, 31]]⟩,
  ⟨[(0, 5), (1, 8), (4, 7), (5, 8), (6, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2249353, 283273, 4, 143807113, 1161, 33, 17182118537, 70281, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [9], [], [], [], [5], [], [], [5, 6], [], [10], [], [10, 11], [], [], [], [25], [], [], [21], [], [4], [], [3, 4], [], [], [0], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1], [20, 21], [2, 3, 4], [], [20, 21, 22], [25, 27], [2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [9, 13], [2, 3, 4, 10, 11, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 4, 5, 6, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 4, 19], [5, 6, 12, 14, 16], [10, 11, 20, 21, 22, 23, 24, 25, 26, 27], [10, 11, 24], [5, 6, 12], [14], [20, 21, 22, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2592


open D2592
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2592
namespace Bench.D2632
namespace D2632
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 12), (1, 16), (1, 19), (2, 3), (2, 12), (2, 17), (3, 4), (3, 17), (4, 5), (4, 17), (4, 18), (5, 6), (5, 13), (5, 18), (6, 7), (6, 13), (7, 8), (7, 13), (7, 14), (8, 9), (8, 14), (9, 10), (9, 14), (9, 15), (10, 11), (10, 15), (11, 15), (11, 19), (12, 14), (12, 16), (12, 17), (13, 14), (13, 18), (14, 15), (14, 16), (14, 17), (14, 18), (15, 16), (15, 19), (16, 19), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [32, 34, 39], [[32, 34, 39]]⟩,
  ⟨[(1, 2)], 1, [8, 9], [[8, 9, 34]]⟩,
  ⟨[(0, 3)], 1, [33, 38], [[32, 33, 38]]⟩,
  ⟨[(2, 4)], 2, [3, 5], [[3, 4, 8], [4, 5, 33]]⟩,
  ⟨[(2, 4)], 1, [37, 41], [[37, 38, 41]]⟩,
  ⟨[(2, 4)], 2, [6, 42], [[5, 6, 43], [41, 42, 43]]⟩,
  ⟨[(4, 5)], 1, [0, 2], [[0, 2, 6]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(4, 5)], 2, [30], [[30, 31, 42]]⟩,
  ⟨[(1, 5)], 1, [40, 44], [[39, 40, 44]]⟩,
  ⟨[], 1, [13, 14], [[13, 14, 44]]⟩,
  ⟨[(0, 7)], 2, [7, 10], [[7, 9, 11], [10, 11, 13]]⟩,
  ⟨[(0, 7)], 1, [12, 17], [[12, 14, 17]]⟩,
  ⟨[(5, 7)], 2, [16, 35], [[16, 17, 36], [35, 36, 40]]⟩,
  ⟨[(1, 8)], 1, [28, 29], [[28, 29, 30]]⟩,
  ⟨[(2, 8)], 2, [25, 26], [[25, 27, 29], [26, 27, 37]]⟩,
  ⟨[(7, 9)], 1, [15, 19], [[15, 16, 19]]⟩,
  ⟨[(1, 9)], 2, [18, 22], [[21, 22, 35], [18, 19, 21]]⟩,
  ⟨[(7, 9)], 2, [20, 23], [[20, 22, 24], [23, 24, 26]]⟩,
  ⟨[(0, 4), (1, 3), (2, 6), (3, 4), (4, 5), (6, 7), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 70793, 4494473, 143955081, 33, 521, 17545, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [], [17], [], [21], [], [], [11], [], [11, 12], [], [], [], [10], [], [4], [], [3, 4], [], [], [0], [], [0, 1], [], [], [5], [5, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25], [2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 21, 24, 25], [22], [21, 24], [2, 3, 4], [8, 10], [0, 1, 6], [2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 21, 22, 23, 24, 25], [2, 3, 4, 8, 9, 10, 11, 12, 13, 14], [2, 3, 4, 8, 9, 10], [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 13, 14, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25], [17, 18], [11, 12, 13]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2632


open D2632
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2632
namespace Bench.D2634
namespace D2634
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 12), (1, 18), (1, 19), (2, 3), (2, 18), (3, 4), (3, 16), (3, 18), (4, 5), (4, 16), (4, 17), (5, 6), (5, 13), (5, 17), (6, 7), (6, 13), (7, 8), (7, 13), (7, 14), (8, 9), (8, 14), (9, 10), (9, 14), (9, 15), (10, 11), (10, 15), (11, 15), (11, 19), (12, 14), (12, 15), (12, 18), (12, 19), (13, 14), (13, 17), (14, 15), (14, 16), (14, 17), (14, 18), (15, 19), (16, 17), (16, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[], 1, [4, 35], [[4, 6, 35]]⟩,
  ⟨[(0, 2)], 2, [30, 33], [[33, 35, 42], [30, 31, 42]]⟩,
  ⟨[(2, 3)], 1, [28, 29], [[28, 29, 30]]⟩,
  ⟨[(2, 4)], 1, [32, 38], [[32, 33, 38]]⟩,
  ⟨[(2, 4)], 2, [25, 26], [[25, 27, 29], [26, 27, 38]]⟩,
  ⟨[(0, 4), (2, 5)], 2, [5, 41], [[32, 34, 41], [4, 5, 34]]⟩,
  ⟨[(4, 5)], 1, [3, 8], [[3, 5, 8]]⟩,
  ⟨[], 1, [7, 11], [[7, 8, 11]]⟩,
  ⟨[(4, 6)], 2, [10, 39], [[10, 11, 44], [39, 41, 44]]⟩,
  ⟨[], 1, [40, 43], [[39, 40, 43]]⟩,
  ⟨[(6, 7)], 2, [9, 14], [[9, 10, 13], [13, 14, 43]]⟩,
  ⟨[(6, 8)], 1, [36, 37], [[36, 37, 40]]⟩,
  ⟨[(6, 8)], 2, [12, 16], [[16, 17, 37], [12, 14, 17]]⟩,
  ⟨[(6, 9)], 1, [21, 22], [[21, 22, 36]]⟩,
  ⟨[(2, 9)], 2, [20, 23], [[23, 24, 26], [20, 22, 24]]⟩,
  ⟨[(2, 9), (6, 10)], 2, [15, 18], [[18, 19, 21], [15, 16, 19]]⟩,
  ⟨[(0, 1), (1, 5), (2, 4), (3, 7), (4, 8), (5, 9), (6, 10), (7, 8), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 70281, 4493961, 143954569, 1161, 17033, 33, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [], [24], [], [14], [], [], [13, 14], [], [8], [], [], [], [6], [], [1], [], [0, 1], [], [], [3], [], [2, 3], [], [], [17], [17, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19], [16], [23, 24], [0, 1, 4], [5, 6], [2, 3, 18], [0, 1, 4, 5, 6, 7, 8, 9, 10], [0, 1, 4, 5, 6, 7], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 23, 24], [8, 9], [11, 13, 14]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2634


open D2634
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2634
namespace Bench.D2638
namespace D2638
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 17), (1, 18), (2, 3), (2, 18), (2, 19), (3, 4), (3, 14), (3, 19), (4, 5), (4, 14), (5, 6), (5, 13), (5, 14), (6, 7), (6, 13), (7, 8), (7, 13), (7, 16), (8, 9), (8, 15), (8, 16), (9, 10), (9, 15), (10, 11), (10, 12), (10, 15), (11, 12), (11, 17), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (13, 14), (13, 16), (14, 19), (15, 16), (17, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[], 1, [30, 36], [[30, 31, 36]]⟩,
  ⟨[], 1, [37, 43], [[36, 37, 43]]⟩,
  ⟨[(0, 2)], 2, [0, 5], [[4, 5, 43], [0, 2, 4]]⟩,
  ⟨[(0, 3)], 1, [38, 44], [[37, 38, 44]]⟩,
  ⟨[(3, 4)], 1, [33, 41], [[33, 38, 41]]⟩,
  ⟨[(3, 5)], 1, [7, 8], [[7, 8, 44]]⟩,
  ⟨[(3, 5)], 2, [6, 10], [[6, 8, 11], [10, 11, 41]]⟩,
  ⟨[(0, 5), (3, 6)], 2, [3], [[3, 5, 7]]⟩,
  ⟨[(1, 5)], 1, [27, 28], [[27, 28, 30]]⟩,
  ⟨[], 1, [29, 34], [[28, 29, 34]]⟩,
  ⟨[], 1, [35, 42], [[34, 35, 42]]⟩,
  ⟨[(7, 8)], 1, [32, 40], [[32, 35, 40]]⟩,
  ⟨[], 1, [20, 21], [[20, 21, 40]]⟩,
  ⟨[(7, 9)], 2, [19, 23], [[19, 21, 24], [23, 24, 42]]⟩,
  ⟨[(6, 9)], 2, [22, 25], [[22, 23, 26], [25, 26, 29]]⟩,
  ⟨[(4, 9), (8, 10)], 2, [39], [[32, 33, 39]]⟩,
  ⟨[(3, 9)], 1, [9, 13], [[9, 10, 13]]⟩,
  ⟨[(3, 9)], 2, [12, 15], [[15, 16, 39], [12, 13, 16]]⟩,
  ⟨[(7, 9)], 2, [14, 17], [[14, 15, 18], [17, 18, 20]]⟩,
  ⟨[(0, 2), (4, 7), (5, 9), (6, 10), (7, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[306860617, 37449, 1097, 9065033, 2249289, 4, 33, 265],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [22], [], [], [15], [], [], [], [16], [], [4], [], [], [3, 4], [], [0], [], [0, 1], [], [], [], [8], [], [6], [], [], [6, 7], [14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 6, 7, 8, 9, 10, 11, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [6, 7, 13], [6, 7, 8, 9, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 19], [2, 3, 4], [0, 1, 10], [16, 17], [8, 9], [21, 22], [15, 18]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2638


open D2638
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2638
namespace Bench.D2689
namespace D2689
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 16), (1, 19), (2, 3), (2, 16), (2, 18), (3, 4), (3, 18), (4, 5), (4, 17), (4, 18), (5, 6), (5, 17), (6, 7), (6, 13), (6, 17), (7, 8), (7, 12), (7, 13), (8, 9), (8, 12), (8, 15), (9, 10), (9, 14), (9, 15), (10, 11), (10, 14), (11, 14), (11, 19), (12, 13), (12, 15), (12, 18), (13, 17), (13, 18), (14, 15), (14, 16), (14, 18), (14, 19), (15, 18), (16, 18), (16, 19), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[], 1, [30, 40], [[30, 31, 40]]⟩,
  ⟨[(0, 2)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 2)], 2, [4, 38], [[38, 40, 43], [4, 5, 43]]⟩,
  ⟨[], 1, [39, 42], [[38, 39, 42]]⟩,
  ⟨[(3, 4)], 1, [37, 41], [[37, 39, 41]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 41]]⟩,
  ⟨[], 1, [32, 36], [[32, 34, 36]]⟩,
  ⟨[(6, 7)], 1, [20, 21], [[20, 21, 32]]⟩,
  ⟨[(5, 8)], 2, [19, 24], [[23, 24, 33], [19, 20, 23]]⟩,
  ⟨[(5, 8)], 1, [16, 17], [[16, 17, 21]]⟩,
  ⟨[(6, 8)], 2, [18, 44], [[17, 18, 35], [35, 36, 44]]⟩,
  ⟨[(2, 8), (3, 9)], 2, [3, 8], [[3, 4, 7], [7, 8, 42]]⟩,
  ⟨[(4, 8), (5, 9)], 2, [22, 26], [[26, 27, 37], [22, 24, 27]]⟩,
  ⟨[(3, 9)], 1, [12, 13], [[12, 13, 44]]⟩,
  ⟨[(2, 10)], 2, [11, 14], [[11, 12, 15], [14, 15, 18]]⟩,
  ⟨[(2, 9), (5, 10)], 2, [6, 9], [[9, 10, 13], [6, 8, 10]]⟩,
  ⟨[(1, 9), (3, 10)], 2, [25, 28], [[25, 26, 29], [28, 29, 30]]⟩,
  ⟨[(1, 4), (2, 4)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1133129, 150089, 71912009, 17386057, 17, 4681, 265, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [23], [], [9], [], [], [3], [], [], [2, 3], [], [4], [], [], [4, 5], [], [], [13], [], [15], [], [], [], [8], [], [0], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [13, 16], [14, 15], [2, 3, 4, 5, 6, 11, 12, 13, 16, 17], [4, 5, 11], [2, 3, 4, 5, 6, 11, 12], [7, 8], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16, 17, 18], [9, 10], [22, 23], [2, 3, 6]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2689


open D2689
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2689
namespace Bench.D2798
namespace D2798
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 17), (1, 19), (2, 3), (2, 17), (3, 4), (3, 16), (3, 17), (4, 5), (4, 16), (5, 6), (5, 16), (5, 18), (6, 7), (6, 13), (6, 18), (7, 8), (7, 12), (7, 13), (8, 9), (8, 12), (8, 15), (9, 10), (9, 15), (10, 11), (10, 14), (10, 15), (11, 14), (11, 19), (12, 13), (12, 15), (12, 17), (13, 17), (13, 18), (14, 15), (14, 17), (14, 19), (15, 17), (16, 17), (16, 18), (17, 18), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [30, 31, 39], [[30, 31, 39]]⟩,
  ⟨[], 1, [38, 44], [[38, 39, 44]]⟩,
  ⟨[(0, 3)], 1, [27, 28], [[27, 28, 30]]⟩,
  ⟨[(2, 3)], 2, [29, 40], [[37, 38, 40], [28, 29, 37]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 40]]⟩,
  ⟨[], 1, [32, 35], [[32, 34, 35]]⟩,
  ⟨[(4, 6)], 1, [23, 24], [[23, 24, 33]]⟩,
  ⟨[(5, 7)], 2, [19, 21], [[20, 21, 32], [19, 20, 23]]⟩,
  ⟨[], 1, [16, 17], [[16, 17, 21]]⟩,
  ⟨[(4, 7)], 2, [18, 43], [[17, 18, 36], [35, 36, 43]]⟩,
  ⟨[], 1, [41, 42], [[41, 42, 43]]⟩,
  ⟨[(7, 8)], 2, [13, 14], [[14, 15, 42], [13, 15, 18]]⟩,
  ⟨[(1, 9)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(0, 8)], 2, [0, 4], [[0, 2, 5], [4, 5, 44]]⟩,
  ⟨[(7, 9)], 1, [9, 10], [[9, 10, 41]]⟩,
  ⟨[(1, 10)], 2, [8, 11], [[11, 12, 14], [8, 9, 12]]⟩,
  ⟨[(3, 9), (5, 10)], 2, [22, 25], [[22, 24, 26], [25, 26, 29]]⟩,
  ⟨[(1, 9), (7, 10)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(0, 8), (1, 9), (2, 10), (4, 5), (5, 8), (6, 8), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1124681, 141641, 306784585, 17377609, 585, 17, 35145, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [7], [], [1], [], [], [0, 1], [], [5], [], [4, 5], [], [], [], [11], [], [], [15], [], [17], [], [], [2], [], [], [2, 3], [23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [15, 16], [17, 18], [0, 1, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 19], [0, 1, 4, 5, 6, 10, 11, 12, 13, 14], [11, 13], [2, 3, 22], [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24], [0, 1, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [0, 1, 6], [4, 5, 10], [0, 1, 4, 5, 6, 10, 12], [7, 8]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2798


open D2798
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2798
namespace Bench.D2842
namespace D2842
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 12), (0, 16), (0, 18), (1, 2), (1, 16), (2, 3), (2, 13), (2, 16), (3, 4), (3, 13), (3, 15), (4, 5), (4, 15), (5, 6), (5, 12), (5, 15), (5, 17), (6, 7), (6, 17), (7, 8), (7, 17), (7, 19), (8, 9), (8, 19), (9, 10), (9, 14), (9, 19), (10, 11), (10, 14), (11, 14), (11, 18), (12, 13), (12, 15), (12, 16), (12, 17), (12, 18), (13, 15), (13, 16), (14, 18), (14, 19), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [16, 18, 36], [[16, 18, 36]]⟩,
  ⟨[(0, 2)], 1, [17, 34], [[16, 17, 34]]⟩,
  ⟨[(0, 3)], 1, [37, 42], [[36, 37, 42]]⟩,
  ⟨[(0, 4)], 1, [33, 38], [[33, 34, 38]]⟩,
  ⟨[(3, 5)], 1, [2, 4], [[2, 4, 37]]⟩,
  ⟨[(4, 6)], 2, [3, 39], [[33, 35, 39], [2, 3, 35]]⟩,
  ⟨[], 1, [8, 9], [[8, 9, 39]]⟩,
  ⟨[(3, 7)], 2, [7, 12], [[11, 12, 38], [7, 8, 11]]⟩,
  ⟨[(2, 6)], 2, [10, 13], [[13, 14, 17], [10, 12, 14]]⟩,
  ⟨[(3, 6), (5, 7)], 2, [0, 5], [[5, 6, 9], [0, 3, 6]]⟩,
  ⟨[(4, 7)], 1, [32], [[1, 4, 32]]⟩,
  ⟨[], 1, [31, 40], [[31, 32, 40]]⟩,
  ⟨[(0, 7)], 2, [41, 43], [[40, 41, 44], [42, 43, 44]]⟩,
  ⟨[], 1, [22, 23], [[22, 23, 43]]⟩,
  ⟨[(1, 9)], 2, [15, 19], [[15, 18, 20], [19, 20, 22]]⟩,
  ⟨[(0, 9)], 1, [29, 30], [[29, 30, 31]]⟩,
  ⟨[(7, 9)], 2, [26, 28], [[26, 27, 30], [27, 28, 41]]⟩,
  ⟨[(1, 9)], 2, [21, 24], [[21, 23, 25], [24, 25, 28]]⟩,
  ⟨[(0, 6), (1, 4), (4, 5), (5, 8), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 289, 153658529, 4257, 8, 271521, 16, 8955041],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [], [13], [], [], [12, 13], [], [17], [], [], [15], [], [12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24], [14, 15], [], [], [5], [], [5, 6], [], [], [0], [], [], [0, 1], [], [2], [2, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [12, 13, 18, 19, 20], [12, 13, 16, 17, 18, 19, 20, 22], [20], [12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25], [21], [16, 17], [12, 13, 18], [0, 1, 3, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 3], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [5, 6, 7], [5, 6, 7, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2842


open D2842
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2842
noncomputable def D1856seed1_0 := weave 18 Bench.D1856.init Bench.D2592.init
noncomputable def D1856seed1_1 := weave 18 Bench.D2632.init Bench.D2634.init
noncomputable def D1856seed1_2 := weave 18 Bench.D2638.init Bench.D2689.init
noncomputable def D1856seed1_3 := weave 18 Bench.D2798.init Bench.D2842.init
noncomputable def D1856seed2_0 := weave 19 D1856seed1_0 D1856seed1_1
noncomputable def D1856seed2_1 := weave 19 D1856seed1_2 D1856seed1_3
noncomputable def D1856seed3_0 := weave 20 D1856seed2_0 D1856seed2_1
theorem D1856v0 : Verified Wide12x3.dims Wide12x3.wires D1856seed3_0 0 D1856seed3_0 := start _ _ _
theorem D1856ck12 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 12 D1856seed3_0 = true := by decide +kernel
theorem D1856v12 : Verified Wide12x3.dims Wide12x3.wires D1856seed3_0 12 (validMask Wide12x3.dims) := chunk_verified (n:=12) Wide12x3.good Wide12x3.perm D1856v0 D1856ck12
theorem D1856split3_0 : Full Wide12x2.dims Wide12x2.wires D1856seed2_0 12 ∧ Full Wide12x2.dims Wide12x2.wires D1856seed2_1 12 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D1856v12
theorem D1856split2_0 : Full Wide12x1.dims Wide12x1.wires D1856seed1_0 12 ∧ Full Wide12x1.dims Wide12x1.wires D1856seed1_1 12 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D1856split3_0.1
theorem D1856split2_1 : Full Wide12x1.dims Wide12x1.wires D1856seed1_2 12 ∧ Full Wide12x1.dims Wide12x1.wires D1856seed1_3 12 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D1856split3_0.2
theorem D1856split1_0 : Full gs net Bench.D1856.init 12 ∧ Full gs net Bench.D2592.init 12 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1856split2_0.1
theorem D1856split1_1 : Full gs net Bench.D2632.init 12 ∧ Full gs net Bench.D2634.init 12 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1856split2_0.2
theorem D1856split1_2 : Full gs net Bench.D2638.init 12 ∧ Full gs net Bench.D2689.init 12 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1856split2_1.1
theorem D1856split1_3 : Full gs net Bench.D2798.init 12 ∧ Full gs net Bench.D2842.init 12 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1856split2_1.2
theorem Bench.D1856.result : Certified Bench.D1856.D1856.patch 12 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1856.program_ok routing D1856split1_0.1
#print axioms Bench.D1856.result
theorem Bench.D2592.result : Certified Bench.D2592.D2592.patch 12 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2592.program_ok routing D1856split1_0.2
#print axioms Bench.D2592.result
theorem Bench.D2632.result : Certified Bench.D2632.D2632.patch 12 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2632.program_ok routing D1856split1_1.1
#print axioms Bench.D2632.result
theorem Bench.D2634.result : Certified Bench.D2634.D2634.patch 12 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2634.program_ok routing D1856split1_1.2
#print axioms Bench.D2634.result
theorem Bench.D2638.result : Certified Bench.D2638.D2638.patch 12 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2638.program_ok routing D1856split1_2.1
#print axioms Bench.D2638.result
theorem Bench.D2689.result : Certified Bench.D2689.D2689.patch 12 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2689.program_ok routing D1856split1_2.2
#print axioms Bench.D2689.result
theorem Bench.D2798.result : Certified Bench.D2798.D2798.patch 12 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2798.program_ok routing D1856split1_3.1
#print axioms Bench.D2798.result
theorem Bench.D2842.result : Certified Bench.D2842.D2842.patch 12 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2842.program_ok routing D1856split1_3.2
#print axioms Bench.D2842.result
