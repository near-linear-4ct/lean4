import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D0030
namespace D0030
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 19), (1, 20), (2, 3), (2, 17), (2, 19), (3, 4), (3, 17), (4, 5), (4, 12), (4, 13), (4, 17), (5, 6), (5, 13), (5, 16), (6, 7), (6, 16), (7, 8), (7, 15), (7, 16), (8, 9), (8, 15), (9, 10), (9, 14), (9, 15), (10, 11), (10, 12), (10, 14), (10, 18), (11, 18), (11, 20), (12, 13), (12, 14), (12, 17), (12, 18), (13, 14), (13, 16), (14, 15), (14, 16), (15, 16), (17, 18), (17, 19), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [38, 39, 41], [[38, 39, 41]]⟩,
  ⟨[(1, 2)], 1, [16, 17], [[16, 17, 39]]⟩,
  ⟨[(2, 3)], 1, [11, 13], [[11, 13, 16]]⟩,
  ⟨[(0, 3)], 2, [12, 35], [[34, 35, 38], [12, 13, 34]]⟩,
  ⟨[], 1, [29, 30], [[29, 30, 35]]⟩,
  ⟨[(4, 5)], 1, [31, 37], [[29, 31, 37]]⟩,
  ⟨[(3, 5)], 2, [14, 43], [[36, 37, 43], [12, 14, 36]]⟩,
  ⟨[(3, 6)], 1, [28, 32], [[28, 31, 32]]⟩,
  ⟨[], 1, [33, 46], [[32, 33, 46]]⟩,
  ⟨[(3, 7)], 2, [44, 47], [[43, 44, 45], [45, 46, 47]]⟩,
  ⟨[(3, 8)], 1, [2], [[1, 2, 33]]⟩,
  ⟨[(3, 7)], 2, [0, 4], [[4, 5, 47], [0, 2, 5]]⟩,
  ⟨[(3, 7)], 2, [3, 7], [[3, 4, 8], [7, 8, 44]]⟩,
  ⟨[(1, 8)], 1, [40, 42], [[40, 41, 42]]⟩,
  ⟨[(4, 9)], 2, [25, 27], [[26, 27, 40], [25, 26, 30]]⟩,
  ⟨[], 1, [23, 24], [[23, 24, 27]]⟩,
  ⟨[(4, 9)], 2, [20, 22], [[20, 21, 24], [21, 22, 42]]⟩,
  ⟨[(1, 9), (5, 10)], 2, [6, 9], [[6, 7, 10], [9, 10, 14]]⟩,
  ⟨[(2, 9), (5, 10)], 2, [15, 18], [[15, 17, 19], [18, 19, 22]]⟩,
  ⟨[(0, 3), (1, 7), (3, 5), (4, 5), (5, 9), (6, 10), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4681, 8777, 76843593, 2394697, 133705, 137, 2190772809, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [13], [], [], [10], [], [2], [], [], [], [2, 3], [], [25], [], [], [0], [], [], [0, 1], [], [4], [], [], [4, 6], [], [0, 1, 4, 5, 6, 7, 8, 9, 22, 23, 24, 25, 26, 27], [8], [], [18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [24], [0, 1, 4, 5, 6, 7, 9, 23, 24, 25, 26, 27], [2, 3, 20], [0, 1, 4, 5, 6, 7, 8, 9, 21, 22, 23, 24, 25, 26, 27], [0, 1, 4, 5, 6, 7, 9, 25, 26, 27], [25, 26], [4, 6, 7], [0, 1, 4, 5, 6, 7, 9], [0, 1, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 19, 20, 21, 22, 23, 24, 25, 26, 27], [10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27], [12, 13]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0030


open D0030
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0030
namespace Bench.D0137
namespace D0137
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 18), (1, 20), (2, 3), (2, 17), (2, 18), (3, 4), (3, 17), (4, 5), (4, 17), (4, 19), (5, 6), (5, 12), (5, 16), (5, 19), (6, 7), (6, 15), (6, 16), (7, 8), (7, 15), (8, 9), (8, 13), (8, 15), (9, 10), (9, 13), (9, 14), (10, 11), (10, 14), (11, 12), (11, 14), (11, 20), (12, 14), (12, 16), (12, 18), (12, 19), (12, 20), (13, 14), (13, 15), (13, 16), (14, 16), (15, 16), (17, 18), (17, 19), (18, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [23, 24, 27], [[23, 24, 27]]⟩,
  ⟨[], 1, [28, 39], [[27, 28, 39]]⟩,
  ⟨[(1, 3)], 1, [25, 40], [[24, 25, 40]]⟩,
  ⟨[(1, 3)], 2, [42, 43], [[39, 41, 42], [40, 41, 43]]⟩,
  ⟨[], 1, [19, 20], [[19, 20, 43]]⟩,
  ⟨[], 1, [14, 16], [[14, 16, 20]]⟩,
  ⟨[(3, 5)], 2, [15, 34], [[15, 16, 35], [34, 35, 42]]⟩,
  ⟨[(2, 6)], 1, [26, 30], [[26, 28, 30]]⟩,
  ⟨[(2, 6)], 2, [29, 31], [[29, 30, 32], [31, 32, 34]]⟩,
  ⟨[(1, 6), (4, 7)], 2, [18, 21], [[21, 22, 25], [18, 19, 22]]⟩,
  ⟨[(5, 7)], 1, [17, 37], [[15, 17, 37]]⟩,
  ⟨[], 1, [36, 46], [[36, 37, 46]]⟩,
  ⟨[(4, 9)], 2, [33, 47], [[36, 38, 47], [31, 33, 38]]⟩,
  ⟨[(8, 9)], 1, [2], [[1, 2, 33]]⟩,
  ⟨[], 2, [0, 4], [[4, 5, 47], [0, 2, 5]]⟩,
  ⟨[(7, 9)], 1, [11, 13], [[11, 13, 17]]⟩,
  ⟨[(4, 9)], 2, [12, 44], [[12, 13, 45], [44, 45, 46]]⟩,
  ⟨[(7, 9)], 2, [3, 7], [[7, 8, 44], [3, 4, 8]]⟩,
  ⟨[(7, 9)], 2, [6, 9], [[9, 10, 12], [6, 7, 10]]⟩,
  ⟨[(0, 8), (1, 7), (2, 9), (3, 10), (5, 10), (7, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[35401, 19155529, 279202377, 543305, 68169, 137, 17, 8777, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [8], [], [], [3], [], [1], [], [0, 1], [], [], [], [], [6], [], [], [21], [], [15], [], [], [14, 15], [], [27], [], [], [18], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [16, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [14, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27], [19], [0, 1, 2, 3, 4, 5, 6, 12, 13], [6, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13], [26, 27], [14, 15, 25], [14, 15, 21, 22, 24, 25], [14, 15, 21, 22, 23, 24, 25, 26, 27], [21, 22], [2, 3], [0, 1, 4], [0, 1, 2, 3, 4, 5], [7, 8]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0137


open D0137
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0137
namespace Bench.D0176
namespace D0176
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 12), (1, 20), (2, 3), (2, 12), (2, 14), (2, 16), (3, 4), (3, 16), (4, 5), (4, 15), (4, 16), (5, 6), (5, 13), (5, 15), (6, 7), (6, 13), (7, 8), (7, 13), (7, 19), (8, 9), (8, 17), (8, 19), (9, 10), (9, 17), (9, 18), (10, 11), (10, 18), (11, 18), (11, 20), (12, 14), (12, 17), (12, 18), (12, 19), (12, 20), (13, 14), (13, 15), (13, 19), (14, 15), (14, 16), (14, 19), (15, 16), (17, 18), (17, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [38, 40, 43], [[38, 40, 43]]⟩,
  ⟨[], 1, [33, 36], [[33, 36, 43]]⟩,
  ⟨[(1, 3)], 1, [21, 22], [[21, 22, 40]]⟩,
  ⟨[(1, 4)], 1, [34, 46], [[34, 36, 46]]⟩,
  ⟨[(1, 4)], 2, [20, 24], [[20, 22, 25], [24, 25, 46]]⟩,
  ⟨[], 1, [23, 27], [[23, 24, 27]]⟩,
  ⟨[(1, 5)], 2, [28, 35], [[27, 28, 45], [34, 35, 45]]⟩,
  ⟨[], 1, [37, 47], [[35, 37, 47]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 47]]⟩,
  ⟨[], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(6, 7)], 2, [0, 4], [[4, 5, 37], [0, 2, 5]]⟩,
  ⟨[(2, 7)], 2, [3, 8], [[7, 8, 33], [3, 4, 7]]⟩,
  ⟨[(5, 7), (6, 8)], 2, [26, 29], [[29, 30, 31], [26, 28, 30]]⟩,
  ⟨[(3, 8)], 1, [18, 19], [[18, 19, 21]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 19]]⟩,
  ⟨[(0, 9)], 2, [17, 41], [[38, 39, 41], [16, 17, 39]]⟩,
  ⟨[(6, 9)], 2, [9, 44], [[41, 42, 44], [8, 9, 42]]⟩,
  ⟨[(6, 9)], 2, [12, 14], [[12, 13, 17], [13, 14, 44]]⟩,
  ⟨[(6, 9)], 2, [6, 10], [[10, 11, 14], [6, 9, 11]]⟩,
  ⟨[(0, 2), (1, 5), (2, 9), (3, 10), (4, 6), (5, 9), (6, 8), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 70729, 265, 9289, 521, 18125897, 278172745, 4494409, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [15], [], [13], [], [], [], [1], [], [], [0, 1], [], [], [2], [], [8], [], [8, 9], [], [], [], [22], [], [21], [], [], [11], [10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 25, 26, 27], [14, 15], [0, 1, 2, 3, 4, 5, 6, 7], [2, 7], [8, 9, 25], [0, 1, 3, 4, 5], [5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 25, 27], [0, 1, 3], [19, 21], [22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0176


open D0176
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0176
namespace Bench.D0178
namespace D0178
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 12), (1, 20), (2, 3), (2, 12), (2, 16), (3, 4), (3, 15), (3, 16), (4, 5), (4, 15), (4, 18), (5, 6), (5, 18), (6, 7), (6, 14), (6, 18), (7, 8), (7, 14), (8, 9), (8, 14), (8, 17), (8, 19), (9, 10), (9, 19), (10, 11), (10, 13), (10, 19), (11, 13), (11, 20), (12, 13), (12, 16), (12, 20), (13, 16), (13, 19), (13, 20), (14, 15), (14, 17), (14, 18), (15, 16), (15, 17), (15, 18), (16, 17), (16, 19), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 35, 38], [[33, 35, 38]]⟩,
  ⟨[(0, 2)], 1, [34, 36], [[33, 34, 36]]⟩,
  ⟨[(1, 3)], 1, [4, 5], [[4, 5, 35]]⟩,
  ⟨[(2, 4)], 2, [3, 8], [[7, 8, 34], [3, 4, 7]]⟩,
  ⟨[(2, 4)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [32], [[1, 2, 32]]⟩,
  ⟨[(0, 4)], 2, [31], [[31, 32, 38]]⟩,
  ⟨[(1, 4)], 1, [37, 46], [[36, 37, 46]]⟩,
  ⟨[], 1, [45, 47], [[45, 46, 47]]⟩,
  ⟨[(2, 6)], 1, [6, 11], [[6, 8, 11]]⟩,
  ⟨[(5, 6)], 2, [10, 43], [[10, 11, 42], [42, 43, 45]]⟩,
  ⟨[(1, 6), (4, 7)], 2, [28, 30], [[29, 30, 37], [28, 29, 31]]⟩,
  ⟨[(1, 7)], 1, [9, 13], [[9, 10, 13]]⟩,
  ⟨[], 1, [14, 44], [[13, 14, 44]]⟩,
  ⟨[(4, 8)], 2, [40, 41], [[39, 41, 44], [39, 40, 43]]⟩,
  ⟨[(2, 9)], 2, [23, 25], [[23, 24, 40], [24, 25, 47]]⟩,
  ⟨[(1, 8)], 2, [22, 26], [[22, 25, 27], [26, 27, 30]]⟩,
  ⟨[(4, 9)], 1, [12, 16], [[12, 14, 16]]⟩,
  ⟨[(2, 9)], 2, [15, 18], [[18, 19, 41], [15, 16, 19]]⟩,
  ⟨[(1, 9)], 2, [17, 20], [[20, 21, 23], [17, 18, 21]]⟩,
  ⟨[(1, 3), (2, 5), (3, 7), (4, 5), (5, 7), (6, 9), (7, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 609391177, 299593, 1097, 265, 17994313, 16969, 34771529, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [22], [], [24], [], [], [], [17], [], [12], [], [], [4], [], [], [3, 4], [], [1], [], [0, 1], [], [], [], [5], [], [], [5, 6], [14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 23, 24, 26], [23, 24], [22, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19], [5, 6, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27], [2, 3, 4, 9, 11, 12], [0, 1, 7], [2, 3, 4], [15, 17], [0, 1, 2, 3, 4, 7, 9, 10, 11, 12], [11, 12], [0, 1, 2, 3, 4, 7, 9, 10, 11, 12, 15, 16, 17], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18], [8]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0178


open D0178
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0178
namespace Bench.D0181
namespace D0181
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 18), (1, 20), (2, 3), (2, 17), (2, 18), (3, 4), (3, 17), (4, 5), (4, 14), (4, 16), (4, 17), (5, 6), (5, 13), (5, 14), (6, 7), (6, 13), (7, 8), (7, 13), (7, 15), (8, 9), (8, 15), (9, 10), (9, 12), (9, 15), (9, 19), (10, 11), (10, 19), (11, 19), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 19), (13, 14), (13, 15), (14, 16), (16, 17), (16, 18), (16, 19), (17, 18), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 4, 8], [[3, 4, 8]]⟩,
  ⟨[], 1, [7, 44], [[7, 8, 44]]⟩,
  ⟨[(1, 3)], 1, [5, 46], [[4, 5, 46]]⟩,
  ⟨[(1, 4)], 1, [41, 42], [[41, 42, 44]]⟩,
  ⟨[(1, 4)], 2, [43, 47], [[42, 43, 45], [45, 46, 47]]⟩,
  ⟨[(1, 5)], 1, [13, 14], [[13, 14, 41]]⟩,
  ⟨[(5, 6)], 1, [12, 40], [[12, 13, 40]]⟩,
  ⟨[(4, 6)], 2, [34, 37], [[36, 37, 43], [34, 36, 40]]⟩,
  ⟨[(1, 7)], 1, [31, 32], [[31, 32, 47]]⟩,
  ⟨[(1, 8)], 1, [26, 28], [[26, 28, 37]]⟩,
  ⟨[(7, 8)], 2, [25, 29], [[25, 28, 30], [29, 30, 31]]⟩,
  ⟨[(1, 9)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(3, 8)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(2, 7), (5, 8)], 2, [6, 9], [[6, 7, 10], [9, 10, 14]]⟩,
  ⟨[(2, 8)], 1, [27, 35], [[26, 27, 35]]⟩,
  ⟨[(6, 8)], 2, [38, 39], [[33, 35, 39], [33, 34, 38]]⟩,
  ⟨[(4, 9)], 2, [11, 16], [[16, 17, 38], [11, 12, 17]]⟩,
  ⟨[(6, 9)], 1, [23, 24], [[23, 24, 27]]⟩,
  ⟨[(4, 9)], 2, [20, 21], [[20, 22, 24], [21, 22, 39]]⟩,
  ⟨[(6, 9)], 2, [15, 18], [[18, 19, 21], [15, 16, 19]]⟩,
  ⟨[(0, 5), (1, 5), (2, 7), (3, 7), (4, 8), (5, 9), (6, 10), (7, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[76843593, 68169, 4681, 4491849, 8777, 137, 17, 278170185, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [12], [], [], [27], [], [10], [], [], [], [10, 11], [], [], [6], [], [1], [], [0, 1], [], [], [2], [], [], [2, 4], [], [], [14], [14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 7, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [2, 4, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 19, 20], [16], [5, 6], [0, 1, 3], [20], [10, 11, 21], [10, 11, 21, 24, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 18, 19, 20], [26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 18, 19, 20, 21, 22, 24, 26, 27], [12, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0181


open D0181
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0181
namespace Bench.D0183
namespace D0183
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 13), (1, 2), (1, 12), (1, 13), (2, 3), (2, 12), (2, 14), (3, 4), (3, 14), (3, 20), (4, 5), (4, 16), (4, 20), (5, 6), (5, 16), (5, 17), (6, 7), (6, 17), (7, 8), (7, 15), (7, 17), (8, 9), (8, 15), (9, 10), (9, 15), (9, 18), (9, 19), (10, 11), (10, 18), (11, 13), (11, 18), (12, 13), (12, 14), (12, 18), (12, 19), (13, 18), (14, 19), (14, 20), (15, 16), (15, 17), (15, 19), (16, 17), (16, 19), (16, 20), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [34, 36, 38], [[34, 36, 38]]⟩,
  ⟨[(0, 2)], 1, [7, 8], [[7, 8, 34]]⟩,
  ⟨[], 1, [6, 10], [[6, 8, 10]]⟩,
  ⟨[(0, 3)], 2, [11, 47], [[10, 11, 39], [38, 39, 47]]⟩,
  ⟨[(1, 4)], 1, [35, 46], [[35, 36, 46]]⟩,
  ⟨[(4, 5)], 1, [33, 37], [[33, 35, 37]]⟩,
  ⟨[(2, 6)], 2, [3, 5], [[4, 5, 33], [3, 4, 7]]⟩,
  ⟨[(3, 6)], 1, [9, 14], [[9, 11, 14]]⟩,
  ⟨[(1, 6)], 2, [13, 44], [[44, 45, 47], [13, 14, 45]]⟩,
  ⟨[(4, 7)], 1, [27, 28], [[27, 28, 46]]⟩,
  ⟨[(2, 8)], 1, [31, 32], [[31, 32, 37]]⟩,
  ⟨[(7, 8)], 2, [25, 29], [[25, 27, 30], [29, 30, 32]]⟩,
  ⟨[(7, 9)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(3, 8)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(2, 7), (4, 8)], 2, [26, 40], [[40, 42, 44], [26, 28, 42]]⟩,
  ⟨[(6, 8)], 1, [12, 16], [[12, 13, 16]]⟩,
  ⟨[(6, 8)], 2, [17, 41], [[16, 17, 43], [40, 41, 43]]⟩,
  ⟨[], 1, [21, 22], [[21, 22, 41]]⟩,
  ⟨[(7, 10)], 2, [20, 23], [[20, 21, 24], [23, 24, 26]]⟩,
  ⟨[(7, 9), (8, 10)], 2, [15, 18], [[18, 19, 22], [15, 17, 19]]⟩,
  ⟨[(0, 4), (1, 5), (2, 4), (3, 5), (4, 6), (5, 9), (6, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 4, 265, 2396745, 8777, 135753, 143954505, 278172233, 2121],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [10], [], [20], [], [], [25], [], [], [], [18], [], [7], [], [], [1], [], [], [0, 1], [], [2], [], [2, 3], [], [], [], [12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [12, 13], [10, 19], [20, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 18, 20, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 17, 18, 20, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 17, 18, 23, 24, 25], [23, 25], [0, 1, 4, 5, 6, 7], [0, 1, 4], [2, 3, 9], [5, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [17, 18], [15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 17, 18]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0183


open D0183
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0183
namespace Bench.D0184
namespace D0184
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 18), (1, 20), (2, 3), (2, 14), (2, 18), (3, 4), (3, 12), (3, 14), (3, 17), (4, 5), (4, 17), (5, 6), (5, 16), (5, 17), (6, 7), (6, 16), (7, 8), (7, 13), (7, 16), (8, 9), (8, 13), (8, 15), (9, 10), (9, 15), (9, 19), (10, 11), (10, 19), (11, 19), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 15), (13, 16), (14, 15), (14, 18), (15, 18), (15, 19), (16, 17), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 2)], 1, [31, 47], [[31, 32, 47]]⟩,
  ⟨[(0, 2)], 2, [4, 45], [[4, 5, 46], [45, 46, 47]]⟩,
  ⟨[], 1, [42, 43], [[42, 43, 45]]⟩,
  ⟨[], 1, [27, 28], [[27, 28, 43]]⟩,
  ⟨[(0, 4)], 2, [26, 29], [[26, 28, 30], [29, 30, 31]]⟩,
  ⟨[(3, 5)], 1, [40, 41], [[40, 41, 42]]⟩,
  ⟨[(5, 6)], 1, [34, 35], [[34, 35, 40]]⟩,
  ⟨[(6, 7)], 1, [10, 11], [[10, 11, 34]]⟩,
  ⟨[(5, 7)], 2, [6, 8], [[6, 7, 11], [7, 8, 41]]⟩,
  ⟨[(2, 7)], 2, [3], [[3, 4, 8]]⟩,
  ⟨[(5, 7)], 1, [12, 37], [[10, 12, 37]]⟩,
  ⟨[(6, 8)], 1, [33, 38], [[33, 35, 38]]⟩,
  ⟨[(6, 9)], 2, [39, 44], [[33, 36, 39], [36, 37, 44]]⟩,
  ⟨[(0, 8), (6, 9)], 2, [23, 24], [[24, 25, 38], [23, 25, 27]]⟩,
  ⟨[(0, 8)], 2, [20, 22], [[21, 22, 39], [20, 21, 24]]⟩,
  ⟨[(6, 9)], 1, [16, 17], [[16, 17, 44]]⟩,
  ⟨[(7, 9)], 2, [9, 13], [[13, 14, 17], [9, 12, 14]]⟩,
  ⟨[(6, 9), (7, 10)], 2, [15, 18], [[15, 16, 19], [18, 19, 22]]⟩,
  ⟨[(0, 1), (1, 5), (3, 6), (4, 7), (5, 9), (6, 10), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1097, 2400841, 137, 34906697, 74313, 4169, 17, 278176329, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [26], [], [], [13], [], [], [14], [], [], [3], [], [], [2, 3], [], [0], [], [], [0, 1], [], [6], [], [], [8], [], [], [19], [19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 5, 9, 10, 12], [14, 16], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12], [2, 3, 4, 10, 12], [12], [6, 7], [0, 1, 5], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 16, 17], [13, 15], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [8, 21], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22], [23, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0184


open D0184
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0184
namespace Bench.D0185
namespace D0185
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 18), (1, 19), (2, 3), (2, 19), (3, 4), (3, 14), (3, 19), (4, 5), (4, 13), (4, 14), (4, 16), (5, 6), (5, 16), (6, 7), (6, 15), (6, 16), (7, 8), (7, 15), (8, 9), (8, 12), (8, 15), (9, 10), (9, 12), (9, 17), (10, 11), (10, 17), (10, 20), (11, 18), (11, 20), (12, 13), (12, 15), (12, 16), (12, 17), (13, 14), (13, 16), (13, 17), (14, 17), (14, 18), (14, 19), (14, 20), (15, 16), (17, 20), (18, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [31, 32, 47], [[31, 32, 47]]⟩,
  ⟨[(1, 2)], 1, [28, 30], [[28, 30, 32]]⟩,
  ⟨[], 1, [29, 45], [[29, 30, 45]]⟩,
  ⟨[(1, 3)], 2, [40, 41], [[40, 43, 45], [41, 43, 47]]⟩,
  ⟨[(3, 4)], 1, [37, 39], [[37, 39, 40]]⟩,
  ⟨[], 1, [33, 36], [[33, 36, 39]]⟩,
  ⟨[(1, 5)], 2, [25, 26], [[25, 27, 29], [26, 27, 36]]⟩,
  ⟨[(0, 6)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(3, 6)], 1, [42, 46], [[41, 42, 46]]⟩,
  ⟨[(3, 6)], 2, [0, 5], [[0, 2, 4], [4, 5, 46]]⟩,
  ⟨[(3, 7)], 1, [9, 10], [[9, 10, 42]]⟩,
  ⟨[(4, 8)], 2, [8, 12], [[12, 13, 37], [8, 9, 13]]⟩,
  ⟨[(3, 7), (4, 8)], 2, [3, 6], [[6, 7, 10], [3, 5, 7]]⟩,
  ⟨[(1, 7), (4, 8)], 2, [14, 35], [[33, 35, 38], [12, 14, 38]]⟩,
  ⟨[], 1, [34, 44], [[34, 35, 44]]⟩,
  ⟨[(0, 9)], 2, [22, 24], [[22, 23, 26], [23, 24, 34]]⟩,
  ⟨[], 1, [20, 21], [[20, 21, 24]]⟩,
  ⟨[(0, 9)], 2, [17, 19], [[17, 18, 21], [18, 19, 44]]⟩,
  ⟨[(7, 9)], 2, [11, 15], [[11, 14, 16], [15, 16, 19]]⟩,
  ⟨[(0, 6), (2, 4), (4, 9), (5, 10), (6, 7), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9603401, 4425, 585, 297289, 16713, 139626825, 4, 33, 1112705353],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [15], [], [], [11], [], [], [10, 11], [], [], [13], [], [], [0], [], [], [0, 1], [], [2], [], [], [2, 4], [], [5], [], [], [19], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27], [26], [0, 1, 2, 3, 4, 6, 7, 8, 9], [2, 4, 6], [0, 1, 2, 3, 4, 6, 7], [5, 20], [12, 13], [9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 20, 21, 22], [10, 11, 14, 15, 16, 17], [10, 11, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 19, 20, 21, 22, 23, 25], [0, 1, 3], [19, 25], [15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0185


open D0185
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0185
noncomputable def D0030seed1_0 := weave 18 Bench.D0030.init Bench.D0137.init
noncomputable def D0030seed1_1 := weave 18 Bench.D0176.init Bench.D0178.init
noncomputable def D0030seed1_2 := weave 18 Bench.D0181.init Bench.D0183.init
noncomputable def D0030seed1_3 := weave 18 Bench.D0184.init Bench.D0185.init
noncomputable def D0030seed2_0 := weave 19 D0030seed1_0 D0030seed1_1
noncomputable def D0030seed2_1 := weave 19 D0030seed1_2 D0030seed1_3
noncomputable def D0030seed3_0 := weave 20 D0030seed2_0 D0030seed2_1
theorem D0030v0 : Verified Wide12x3.dims Wide12x3.wires D0030seed3_0 0 D0030seed3_0 := start _ _ _
theorem D0030ck7 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 7 D0030seed3_0 = true := by decide +kernel
theorem D0030v7 : Verified Wide12x3.dims Wide12x3.wires D0030seed3_0 7 (validMask Wide12x3.dims) := chunk_verified (n:=7) Wide12x3.good Wide12x3.perm D0030v0 D0030ck7
theorem D0030split3_0 : Full Wide12x2.dims Wide12x2.wires D0030seed2_0 7 ∧ Full Wide12x2.dims Wide12x2.wires D0030seed2_1 7 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D0030v7
theorem D0030split2_0 : Full Wide12x1.dims Wide12x1.wires D0030seed1_0 7 ∧ Full Wide12x1.dims Wide12x1.wires D0030seed1_1 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0030split3_0.1
theorem D0030split2_1 : Full Wide12x1.dims Wide12x1.wires D0030seed1_2 7 ∧ Full Wide12x1.dims Wide12x1.wires D0030seed1_3 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0030split3_0.2
theorem D0030split1_0 : Full gs net Bench.D0030.init 7 ∧ Full gs net Bench.D0137.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0030split2_0.1
theorem D0030split1_1 : Full gs net Bench.D0176.init 7 ∧ Full gs net Bench.D0178.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0030split2_0.2
theorem D0030split1_2 : Full gs net Bench.D0181.init 7 ∧ Full gs net Bench.D0183.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0030split2_1.1
theorem D0030split1_3 : Full gs net Bench.D0184.init 7 ∧ Full gs net Bench.D0185.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0030split2_1.2
theorem Bench.D0030.result : Certified Bench.D0030.D0030.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0030.program_ok routing D0030split1_0.1
#print axioms Bench.D0030.result
theorem Bench.D0137.result : Certified Bench.D0137.D0137.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0137.program_ok routing D0030split1_0.2
#print axioms Bench.D0137.result
theorem Bench.D0176.result : Certified Bench.D0176.D0176.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0176.program_ok routing D0030split1_1.1
#print axioms Bench.D0176.result
theorem Bench.D0178.result : Certified Bench.D0178.D0178.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0178.program_ok routing D0030split1_1.2
#print axioms Bench.D0178.result
theorem Bench.D0181.result : Certified Bench.D0181.D0181.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0181.program_ok routing D0030split1_2.1
#print axioms Bench.D0181.result
theorem Bench.D0183.result : Certified Bench.D0183.D0183.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0183.program_ok routing D0030split1_2.2
#print axioms Bench.D0183.result
theorem Bench.D0184.result : Certified Bench.D0184.D0184.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0184.program_ok routing D0030split1_3.1
#print axioms Bench.D0184.result
theorem Bench.D0185.result : Certified Bench.D0185.D0185.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0185.program_ok routing D0030split1_3.2
#print axioms Bench.D0185.result
