import Wide11x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires11 Routes11
namespace Bench.D1600
namespace D1600
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 16), (1, 18), (2, 3), (2, 16), (3, 4), (3, 16), (3, 17), (4, 5), (4, 14), (4, 17), (5, 6), (5, 14), (6, 7), (6, 13), (6, 14), (7, 8), (7, 13), (8, 9), (8, 12), (8, 13), (9, 10), (9, 11), (9, 12), (10, 11), (10, 15), (10, 18), (11, 12), (11, 14), (11, 15), (12, 13), (12, 14), (13, 14), (14, 15), (14, 17), (15, 17), (15, 18), (16, 17), (16, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [27, 28, 32], [[27, 28, 32]]⟩,
  ⟨[(1, 2)], 1, [29, 39], [[28, 29, 39]]⟩,
  ⟨[], 1, [38, 42], [[38, 39, 42]]⟩,
  ⟨[(1, 4)], 2, [31, 37], [[31, 32, 36], [36, 37, 38]]⟩,
  ⟨[(2, 4)], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(1, 4)], 1, [40, 41], [[40, 41, 42]]⟩,
  ⟨[(1, 4)], 2, [0, 4], [[0, 2, 5], [4, 5, 41]]⟩,
  ⟨[(2, 5)], 1, [12, 13], [[12, 13, 37]]⟩,
  ⟨[(1, 5)], 2, [8, 9], [[8, 10, 13], [9, 10, 40]]⟩,
  ⟨[(0, 6)], 1, [24, 25], [[24, 25, 27]]⟩,
  ⟨[(3, 6)], 2, [26, 34], [[30, 31, 34], [25, 26, 30]]⟩,
  ⟨[], 1, [33, 35], [[33, 34, 35]]⟩,
  ⟨[(6, 8)], 2, [21, 23], [[22, 23, 33], [21, 22, 26]]⟩,
  ⟨[(1, 8)], 1, [11, 15], [[11, 12, 15]]⟩,
  ⟨[(6, 8)], 2, [14, 17], [[14, 15, 18], [17, 18, 35]]⟩,
  ⟨[(0, 8), (2, 9)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(1, 8), (2, 9)], 2, [16, 19], [[16, 17, 20], [19, 20, 23]]⟩,
  ⟨[(0, 4), (3, 5), (4, 6), (5, 6), (6, 8), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[36260169, 4802889, 149833, 4425, 287918409, 17, 1097, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [16], [], [3], [], [2, 3], [], [], [], [13], [], [6], [], [], [4, 6], [], [0], [], [], [0, 1], [], [], [8], [12], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24], [8, 11], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11], [12, 24], [0, 1, 7], [0, 1, 4, 5, 6, 7, 9], [4, 5, 6], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 20, 24], [13, 15], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 20, 21, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24], [2, 3, 14], [16, 17], [2, 3, 14, 16, 17, 18]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1600


open D1600
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1600
namespace Bench.D1601
namespace D1601
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 17), (1, 18), (2, 3), (2, 16), (2, 17), (3, 4), (3, 12), (3, 14), (3, 16), (4, 5), (4, 12), (5, 6), (5, 12), (5, 13), (6, 7), (6, 13), (7, 8), (7, 11), (7, 13), (8, 9), (8, 11), (8, 15), (9, 10), (9, 15), (10, 15), (10, 18), (11, 13), (11, 14), (11, 15), (12, 13), (12, 14), (13, 14), (14, 15), (14, 16), (15, 16), (15, 17), (15, 18), (16, 17), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [38, 39, 41], [[38, 39, 41]]⟩,
  ⟨[(1, 2)], 1, [40, 42], [[39, 40, 42]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 42]]⟩,
  ⟨[(1, 4)], 2, [3, 7], [[3, 4, 8], [7, 8, 41]]⟩,
  ⟨[(1, 4)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [29], [[1, 2, 29]]⟩,
  ⟨[(2, 4)], 2, [28], [[28, 29, 40]]⟩,
  ⟨[(1, 4)], 1, [6, 12], [[6, 7, 12]]⟩,
  ⟨[(0, 4)], 2, [11, 36], [[36, 37, 38], [11, 12, 37]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 36]]⟩,
  ⟨[], 1, [24, 25], [[24, 25, 32]]⟩,
  ⟨[(1, 6)], 2, [23, 26], [[26, 27, 28], [23, 25, 27]]⟩,
  ⟨[(4, 7)], 1, [10, 34], [[10, 11, 34]]⟩,
  ⟨[(5, 7)], 2, [30, 33], [[30, 31, 35], [33, 34, 35]]⟩,
  ⟨[(1, 8)], 2, [20, 22], [[21, 22, 30], [20, 21, 24]]⟩,
  ⟨[(1, 8)], 1, [16, 17], [[16, 17, 33]]⟩,
  ⟨[(5, 9)], 2, [9, 13], [[9, 10, 14], [13, 14, 16]]⟩,
  ⟨[(1, 8), (5, 9)], 2, [15, 18], [[15, 17, 19], [18, 19, 22]]⟩,
  ⟨[(0, 2), (1, 3), (4, 5), (5, 8), (6, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2400841, 1097, 139849, 2121, 34906697, 137, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [19], [], [], [20], [], [], [], [16], [], [2], [], [2, 3], [], [], [0], [], [], [0, 1], [], [6], [], [], [11], [10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24], [0, 1, 5], [0, 1, 2, 3, 4, 5, 7, 8, 9], [6, 12], [2, 3, 4], [9], [2, 3, 4, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13], [15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 20, 21, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24], [20, 21], [19, 22]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1601


open D1601
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1601
namespace Bench.D1603
namespace D1603
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 17), (1, 2), (1, 15), (1, 17), (2, 3), (2, 15), (2, 16), (3, 4), (3, 16), (4, 5), (4, 11), (4, 13), (4, 16), (5, 6), (5, 11), (6, 7), (6, 11), (6, 14), (7, 8), (7, 12), (7, 14), (8, 9), (8, 12), (9, 10), (9, 12), (9, 18), (10, 17), (10, 18), (11, 13), (11, 14), (12, 13), (12, 14), (12, 18), (13, 14), (13, 15), (13, 16), (13, 17), (13, 18), (15, 16), (15, 17), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 28], [[1, 2, 28]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 41], [[4, 5, 41]]⟩,
  ⟨[], 1, [36, 38], [[36, 38, 41]]⟩,
  ⟨[(0, 3)], 2, [29, 39], [[38, 39, 42], [28, 29, 42]]⟩,
  ⟨[(3, 4)], 1, [25, 27], [[25, 27, 29]]⟩,
  ⟨[(3, 4)], 2, [26, 32], [[32, 34, 39], [26, 27, 34]]⟩,
  ⟨[], 1, [33, 35], [[32, 33, 35]]⟩,
  ⟨[(5, 6)], 1, [21, 22], [[21, 22, 33]]⟩,
  ⟨[(4, 7)], 2, [20, 23], [[20, 21, 24], [23, 24, 26]]⟩,
  ⟨[(2, 7)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(0, 7)], 2, [8, 37], [[36, 37, 40], [7, 8, 40]]⟩,
  ⟨[(5, 8)], 1, [30, 31], [[30, 31, 35]]⟩,
  ⟨[(5, 9)], 2, [12, 14], [[12, 13, 30], [13, 14, 37]]⟩,
  ⟨[(4, 8), (5, 9)], 2, [17, 18], [[17, 19, 22], [18, 19, 31]]⟩,
  ⟨[(5, 8), (7, 9)], 2, [6, 9], [[9, 10, 14], [6, 8, 10]]⟩,
  ⟨[(4, 8), (7, 9)], 2, [11, 15], [[11, 12, 16], [15, 16, 18]]⟩,
  ⟨[(0, 1), (2, 4), (3, 7), (4, 8), (5, 9), (6, 9), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4681, 2263625, 8777, 559689, 17, 265, 4, 143821385],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [23], [], [11], [], [], [3], [], [], [], [2, 3], [], [0], [], [0, 1], [], [], [], [4], [], [12], [], [12, 13], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [18], [6], [0, 1, 5], [0, 1, 4, 5, 6, 8, 14, 15], [4, 14], [12, 13, 17], [0, 1, 5, 6, 8], [2, 3, 7, 9, 10, 11], [2, 3, 7], [2, 3, 7, 9, 10, 11, 21, 22, 23], [0, 1, 4, 5, 6, 8, 12, 13, 14, 15, 16, 17], [10, 11], [22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1603


open D1603
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1603
namespace Bench.D1604
namespace D1604
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 16), (1, 18), (2, 3), (2, 16), (3, 4), (3, 15), (3, 16), (4, 5), (4, 13), (4, 15), (5, 6), (5, 11), (5, 13), (6, 7), (6, 11), (6, 12), (7, 8), (7, 12), (8, 9), (8, 12), (8, 17), (9, 10), (9, 17), (10, 14), (10, 17), (10, 18), (11, 12), (11, 13), (11, 14), (12, 14), (12, 17), (13, 14), (13, 15), (14, 15), (14, 16), (14, 17), (14, 18), (15, 16), (16, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [35, 36, 37], [[35, 36, 37]]⟩,
  ⟨[(0, 2)], 1, [31, 32], [[31, 32, 35]]⟩,
  ⟨[(1, 3)], 1, [12, 13], [[12, 13, 36]]⟩,
  ⟨[(2, 4)], 2, [11, 15], [[11, 12, 16], [15, 16, 31]]⟩,
  ⟨[(0, 4)], 1, [38, 41], [[37, 38, 41]]⟩,
  ⟨[(4, 5)], 1, [40, 42], [[38, 40, 42]]⟩,
  ⟨[(5, 6)], 1, [27, 29], [[27, 29, 40]]⟩,
  ⟨[], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(5, 6)], 2, [0, 4], [[0, 2, 5], [4, 5, 42]]⟩,
  ⟨[(1, 7)], 1, [30, 33], [[30, 32, 33]]⟩,
  ⟨[(5, 7)], 2, [28, 34], [[33, 34, 39], [27, 28, 39]]⟩,
  ⟨[(2, 7), (4, 8)], 2, [8, 10], [[9, 10, 41], [8, 9, 13]]⟩,
  ⟨[(0, 7), (5, 8)], 2, [14, 19], [[14, 15, 18], [18, 19, 30]]⟩,
  ⟨[(1, 7), (5, 8)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(2, 8)], 1, [25, 26], [[25, 26, 28]]⟩,
  ⟨[(4, 8)], 2, [22, 23], [[22, 24, 26], [23, 24, 34]]⟩,
  ⟨[(5, 8)], 2, [17, 20], [[17, 19, 21], [20, 21, 23]]⟩,
  ⟨[(0, 6), (1, 7), (3, 6), (4, 6), (5, 7), (6, 8), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[35145, 543049, 4425, 173164873, 585, 17, 17975625, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [14], [], [6], [], [], [5, 6], [], [], [10], [], [], [20], [], [7], [], [], [0], [], [0, 1], [], [], [2], [], [2, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24], [7, 8], [20, 21], [0, 1, 2, 3, 4, 7, 8, 11, 12, 13], [0, 1, 2, 3, 4, 11, 12], [0, 1, 3], [0, 1, 2, 3, 4, 7, 8, 11, 12, 13, 20, 21, 23], [10, 22], [0, 1, 2, 3, 4, 7, 8, 10, 11, 12, 13, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 19, 20, 21, 22, 23, 24], [2, 4, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24], [5, 6, 9], [14, 15]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1604


open D1604
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1604
namespace Bench.D1606
namespace D1606
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 15), (1, 2), (1, 14), (1, 15), (2, 3), (2, 14), (2, 19), (3, 4), (3, 18), (3, 19), (4, 5), (4, 11), (4, 18), (5, 6), (5, 11), (5, 17), (6, 7), (6, 17), (7, 8), (7, 12), (7, 16), (7, 17), (8, 9), (8, 12), (9, 10), (9, 12), (9, 13), (10, 13), (10, 15), (11, 16), (11, 17), (11, 18), (12, 13), (12, 14), (12, 16), (12, 18), (12, 19), (13, 14), (13, 15), (14, 15), (14, 19), (16, 17), (16, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [10, 11, 45], [[10, 11, 45]]⟩,
  ⟨[(1, 2)], 1, [6, 8], [[6, 8, 11]]⟩,
  ⟨[(1, 3)], 1, [37, 38], [[37, 38, 45]]⟩,
  ⟨[(1, 3)], 2, [7, 35], [[7, 8, 42], [35, 38, 42]]⟩,
  ⟨[], 1, [34, 39], [[34, 35, 39]]⟩,
  ⟨[], 1, [40, 41], [[39, 40, 41]]⟩,
  ⟨[(3, 5)], 2, [3, 5], [[3, 4, 7], [4, 5, 41]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [30], [[1, 2, 30]]⟩,
  ⟨[(3, 6)], 2, [29], [[29, 30, 40]]⟩,
  ⟨[(0, 6)], 1, [9, 14], [[9, 10, 14]]⟩,
  ⟨[], 1, [13, 33], [[13, 14, 33]]⟩,
  ⟨[(1, 7)], 2, [31, 36], [[31, 33, 44], [36, 37, 44]]⟩,
  ⟨[], 1, [21, 22], [[21, 22, 36]]⟩,
  ⟨[(7, 8)], 2, [23, 32], [[22, 23, 43], [31, 32, 43]]⟩,
  ⟨[(1, 8)], 2, [12, 17], [[12, 13, 16], [16, 17, 32]]⟩,
  ⟨[(0, 8), (4, 9)], 2, [26, 27], [[27, 28, 34], [26, 28, 29]]⟩,
  ⟨[(7, 8)], 2, [20, 24], [[20, 21, 25], [24, 25, 27]]⟩,
  ⟨[(1, 8), (4, 9)], 2, [15, 18], [[15, 17, 19], [18, 19, 23]]⟩,
  ⟨[(0, 3), (1, 5), (3, 6), (4, 6), (5, 8), (6, 9), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[8777, 2396745, 286560841, 17, 4, 4493897, 135753, 1097, 265],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [], [17], [], [18], [], [], [], [25], [], [], [14], [], [6], [], [], [0], [], [], [], [0, 1], [], [2], [], [2, 3], [], [5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 6, 7, 8, 9], [6, 7], [13, 14], [2, 3, 4], [0, 1, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 22, 23, 24, 25, 26], [10], [0, 1, 6, 7, 8, 9, 10, 11, 12, 13, 14], [0, 1, 6, 7, 8, 9, 10, 11, 12, 13, 14, 24, 25, 26], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 21, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [17, 19], [18, 22], [0, 1, 8], [0, 1, 6, 7, 8, 9, 11, 13, 14], [25, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1606


open D1606
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1606
namespace Bench.D1607
namespace D1607
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 15), (1, 2), (1, 15), (1, 16), (2, 3), (2, 16), (2, 19), (3, 4), (3, 11), (3, 19), (4, 5), (4, 11), (4, 12), (5, 6), (5, 12), (5, 17), (6, 7), (6, 17), (7, 8), (7, 13), (7, 17), (7, 18), (8, 9), (8, 13), (8, 14), (9, 10), (9, 14), (10, 14), (10, 15), (11, 12), (11, 13), (11, 18), (11, 19), (12, 17), (12, 18), (13, 14), (13, 15), (13, 16), (13, 18), (13, 19), (14, 15), (15, 16), (16, 19), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [12, 14, 16], [[12, 14, 16]]⟩,
  ⟨[(1, 2)], 1, [13, 31], [[13, 14, 31]]⟩,
  ⟨[], 1, [33, 36], [[31, 33, 36]]⟩,
  ⟨[(1, 3)], 2, [17, 45], [[35, 36, 45], [16, 17, 35]]⟩,
  ⟨[(1, 4)], 1, [32, 40], [[32, 33, 40]]⟩,
  ⟨[(4, 5)], 1, [34, 41], [[32, 34, 41]]⟩,
  ⟨[(2, 6)], 2, [9, 11], [[10, 11, 34], [9, 10, 13]]⟩,
  ⟨[(1, 5), (4, 6)], 2, [21, 22], [[22, 23, 45], [21, 23, 40]]⟩,
  ⟨[(2, 6)], 1, [39, 44], [[39, 41, 44]]⟩,
  ⟨[(4, 6)], 2, [6, 7], [[6, 8, 11], [7, 8, 44]]⟩,
  ⟨[(4, 7)], 1, [38, 43], [[38, 39, 43]]⟩,
  ⟨[(4, 7)], 2, [3, 4], [[4, 5, 43], [3, 5, 7]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 4]]⟩,
  ⟨[], 1, [30], [[1, 2, 30]]⟩,
  ⟨[(4, 8)], 2, [29, 37], [[29, 30, 42], [37, 38, 42]]⟩,
  ⟨[(5, 8)], 2, [20, 26], [[25, 26, 37], [20, 21, 25]]⟩,
  ⟨[(5, 8)], 2, [24, 27], [[27, 28, 29], [24, 26, 28]]⟩,
  ⟨[(2, 8), (3, 9)], 2, [15, 18], [[18, 19, 22], [15, 17, 19]]⟩,
  ⟨[(0, 4), (1, 7), (2, 6), (3, 7), (5, 8), (6, 9), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1097, 16969, 2396745, 68457033, 4, 33, 135753, 8688201, 265],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [9], [], [], [11], [], [], [], [13], [], [19], [], [], [26], [], [], [1], [], [], [0, 1], [], [], [5], [], [], [3], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [19, 25], [0, 1, 16, 17, 19, 21, 22, 23, 24, 25, 26], [0, 1, 16, 19, 22, 23, 24, 25, 26], [13, 18], [23, 26], [0, 1, 16, 22, 23, 26], [4, 5], [0, 1, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [17], [0, 1, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 4, 5, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [9, 10], [11, 14], [0, 1, 16]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1607


open D1607
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1607
namespace Bench.D1609
namespace D1609
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 19), (1, 2), (1, 13), (1, 15), (1, 19), (2, 3), (2, 15), (2, 17), (3, 4), (3, 14), (3, 17), (4, 5), (4, 14), (5, 6), (5, 12), (5, 14), (6, 7), (6, 12), (7, 8), (7, 11), (7, 12), (7, 13), (8, 9), (8, 11), (9, 10), (9, 11), (9, 18), (10, 18), (10, 19), (11, 13), (11, 18), (12, 13), (12, 14), (12, 16), (13, 15), (13, 16), (13, 18), (13, 19), (14, 16), (14, 17), (15, 16), (15, 17), (16, 17), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [29, 30, 45], [[29, 30, 45]]⟩,
  ⟨[], 1, [38, 39], [[38, 39, 45]]⟩,
  ⟨[(2, 3)], 1, [31, 32], [[31, 32, 38]]⟩,
  ⟨[(0, 3)], 2, [26, 27], [[26, 28, 29], [27, 28, 32]]⟩,
  ⟨[(1, 4)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(2, 3)], 2, [0, 4], [[0, 2, 6], [4, 6, 39]]⟩,
  ⟨[(0, 4)], 1, [21, 23], [[21, 23, 31]]⟩,
  ⟨[], 1, [22, 33], [[22, 23, 33]]⟩,
  ⟨[], 1, [35, 37], [[33, 35, 37]]⟩,
  ⟨[(0, 6)], 2, [5, 42], [[36, 37, 42], [4, 5, 36]]⟩,
  ⟨[], 1, [43, 44], [[42, 43, 44]]⟩,
  ⟨[(0, 7)], 2, [34, 41], [[40, 41, 44], [34, 35, 40]]⟩,
  ⟨[(0, 7), (6, 8)], 2, [3, 9], [[8, 9, 43], [3, 5, 8]]⟩,
  ⟨[(6, 7)], 2, [7, 11], [[11, 12, 41], [7, 9, 12]]⟩,
  ⟨[(0, 8)], 1, [16, 17], [[16, 17, 34]]⟩,
  ⟨[(5, 9)], 2, [15, 18], [[15, 16, 19], [18, 19, 22]]⟩,
  ⟨[(1, 8), (4, 9)], 2, [20, 24], [[24, 25, 27], [20, 21, 25]]⟩,
  ⟨[(0, 8), (5, 9)], 2, [10, 13], [[10, 11, 14], [13, 14, 17]]⟩,
  ⟨[(0, 3), (1, 6), (2, 7), (3, 8), (4, 9), (5, 6), (6, 9), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2401417, 74889, 17, 2185, 33, 34359813257, 521, 286565513, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [], [], [19], [], [10], [], [], [], [8], [], [0], [], [], [0, 1], [], [4], [], [], [4, 5], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [], [3], [], [2, 3], [], [22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [2, 3, 23], [0, 1, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], [0, 1, 6], [], [15], [0, 1, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 23, 24], [19, 20], [0, 1, 6, 12], [7, 8], [0, 1, 6, 7, 8, 9, 10, 11, 12, 13], [9, 10], [0, 1, 6, 7, 8, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1609


open D1609
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1609
namespace Bench.D1610
namespace D1610
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 19), (1, 2), (1, 11), (1, 13), (1, 19), (2, 3), (2, 11), (3, 4), (3, 11), (3, 14), (4, 5), (4, 14), (4, 17), (5, 6), (5, 12), (5, 17), (6, 7), (6, 12), (7, 8), (7, 12), (7, 13), (7, 15), (8, 9), (8, 15), (9, 10), (9, 15), (9, 18), (10, 18), (10, 19), (11, 13), (11, 14), (11, 16), (12, 13), (12, 16), (12, 17), (13, 15), (13, 16), (13, 18), (13, 19), (14, 16), (14, 17), (15, 18), (16, 17), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [31, 33, 38], [[31, 33, 38]]⟩,
  ⟨[], 1, [34, 35], [[34, 35, 38]]⟩,
  ⟨[(1, 3)], 1, [32, 41], [[32, 33, 41]]⟩,
  ⟨[(1, 3)], 2, [36, 42], [[41, 42, 44], [35, 36, 44]]⟩,
  ⟨[(2, 4)], 1, [21, 22], [[21, 22, 34]]⟩,
  ⟨[(4, 5)], 1, [18, 19], [[18, 19, 21]]⟩,
  ⟨[(3, 5)], 2, [15, 17], [[16, 17, 36], [15, 16, 19]]⟩,
  ⟨[(2, 6)], 1, [13, 14], [[13, 14, 42]]⟩,
  ⟨[(1, 7)], 2, [9, 10], [[9, 11, 13], [10, 11, 32]]⟩,
  ⟨[(1, 6), (2, 7)], 2, [12], [[12, 14, 17]]⟩,
  ⟨[(2, 6)], 1, [7, 8], [[7, 8, 10]]⟩,
  ⟨[(0, 6)], 2, [3, 5], [[3, 4, 8], [4, 5, 31]]⟩,
  ⟨[], 1, [6, 40], [[5, 6, 40]]⟩,
  ⟨[], 1, [39, 45], [[39, 40, 45]]⟩,
  ⟨[], 1, [29, 30], [[29, 30, 45]]⟩,
  ⟨[], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(7, 9)], 2, [0], [[0, 2, 6]]⟩,
  ⟨[(8, 9)], 1, [37, 43], [[37, 39, 43]]⟩,
  ⟨[(7, 9)], 2, [26, 27], [[27, 28, 43], [26, 28, 29]]⟩,
  ⟨[(4, 9), (7, 10)], 2, [23], [[22, 23, 37]]⟩,
  ⟨[(7, 8)], 2, [20, 24], [[20, 23, 25], [24, 25, 27]]⟩,
  ⟨[(0, 7), (1, 6), (2, 7), (3, 6), (4, 7), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 70281, 33, 2185, 8688265, 8589934609, 17033, 286560905, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [], [], [6], [], [11], [], [11, 13], [], [], [15], [], [], [], [14], [], [19], [], [19, 20], [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [0], [], [0, 1], [], [4], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [12], [11, 13, 16], [], [11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24, 25, 26], [11, 13, 14, 15, 16, 17, 18, 22, 23, 24], [14, 18], [2, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [12, 26], [0, 1, 2, 3, 5, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [6, 10], [11, 13, 16, 24], [15, 17], [0, 1, 3], [11, 13, 15, 16, 17, 22, 24], [0, 1, 2, 3, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1610


open D1610
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1610
noncomputable def D1600seed1_0 := weave 16 Bench.D1600.init Bench.D1601.init
noncomputable def D1600seed1_1 := weave 16 Bench.D1603.init Bench.D1604.init
noncomputable def D1600seed1_2 := weave 16 Bench.D1606.init Bench.D1607.init
noncomputable def D1600seed1_3 := weave 16 Bench.D1609.init Bench.D1610.init
noncomputable def D1600seed2_0 := weave 17 D1600seed1_0 D1600seed1_1
noncomputable def D1600seed2_1 := weave 17 D1600seed1_2 D1600seed1_3
noncomputable def D1600seed3_0 := weave 18 D1600seed2_0 D1600seed2_1
theorem D1600v0 : Verified Wide11x3.dims Wide11x3.wires D1600seed3_0 0 D1600seed3_0 := start _ _ _
theorem D1600ck7 : checkChunk Wide11x3.dims Wide11x3.wires (validMask Wide11x3.dims) 7 D1600seed3_0 = true := by decide +kernel
theorem D1600v7 : Verified Wide11x3.dims Wide11x3.wires D1600seed3_0 7 (validMask Wide11x3.dims) := chunk_verified (n:=7) Wide11x3.good Wide11x3.perm D1600v0 D1600ck7
theorem D1600split3_0 : Full Wide11x2.dims Wide11x2.wires D1600seed2_0 7 ∧ Full Wide11x2.dims Wide11x2.wires D1600seed2_1 7 :=
  split_batch (n:=18) Wide11x2.good Wide11x3.good Wide11x3.mapped rfl D1600v7
theorem D1600split2_0 : Full Wide11x1.dims Wide11x1.wires D1600seed1_0 7 ∧ Full Wide11x1.dims Wide11x1.wires D1600seed1_1 7 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D1600split3_0.1
theorem D1600split2_1 : Full Wide11x1.dims Wide11x1.wires D1600seed1_2 7 ∧ Full Wide11x1.dims Wide11x1.wires D1600seed1_3 7 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D1600split3_0.2
theorem D1600split1_0 : Full gs net Bench.D1600.init 7 ∧ Full gs net Bench.D1601.init 7 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D1600split2_0.1
theorem D1600split1_1 : Full gs net Bench.D1603.init 7 ∧ Full gs net Bench.D1604.init 7 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D1600split2_0.2
theorem D1600split1_2 : Full gs net Bench.D1606.init 7 ∧ Full gs net Bench.D1607.init 7 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D1600split2_1.1
theorem D1600split1_3 : Full gs net Bench.D1609.init 7 ∧ Full gs net Bench.D1610.init 7 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D1600split2_1.2
theorem Bench.D1600.result : Certified Bench.D1600.D1600.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1600.program_ok routing D1600split1_0.1
#print axioms Bench.D1600.result
theorem Bench.D1601.result : Certified Bench.D1601.D1601.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1601.program_ok routing D1600split1_0.2
#print axioms Bench.D1601.result
theorem Bench.D1603.result : Certified Bench.D1603.D1603.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1603.program_ok routing D1600split1_1.1
#print axioms Bench.D1603.result
theorem Bench.D1604.result : Certified Bench.D1604.D1604.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1604.program_ok routing D1600split1_1.2
#print axioms Bench.D1604.result
theorem Bench.D1606.result : Certified Bench.D1606.D1606.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1606.program_ok routing D1600split1_2.1
#print axioms Bench.D1606.result
theorem Bench.D1607.result : Certified Bench.D1607.D1607.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1607.program_ok routing D1600split1_2.2
#print axioms Bench.D1607.result
theorem Bench.D1609.result : Certified Bench.D1609.D1609.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1609.program_ok routing D1600split1_3.1
#print axioms Bench.D1609.result
theorem Bench.D1610.result : Certified Bench.D1610.D1610.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1610.program_ok routing D1600split1_3.2
#print axioms Bench.D1610.result
