import Wide11x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires11 Routes11
namespace Bench.D1625
namespace D1625
noncomputable def patch : Patch := ⟨11, 10, [(0, 1), (0, 10), (0, 20), (1, 2), (1, 19), (1, 20), (2, 3), (2, 17), (2, 19), (3, 4), (3, 17), (4, 5), (4, 17), (4, 18), (5, 6), (5, 15), (5, 18), (6, 7), (6, 12), (6, 13), (6, 15), (7, 8), (7, 13), (7, 14), (8, 9), (8, 14), (9, 10), (9, 11), (9, 14), (10, 11), (10, 12), (10, 20), (11, 12), (11, 13), (11, 14), (12, 13), (12, 15), (12, 16), (12, 19), (12, 20), (13, 14), (15, 16), (15, 18), (16, 17), (16, 18), (16, 19), (17, 18), (17, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [43, 44, 46], [[43, 44, 46]]⟩,
  ⟨[(0, 2)], 1, [45, 47], [[43, 45, 47]]⟩,
  ⟨[(1, 3)], 1, [41, 42], [[41, 42, 44]]⟩,
  ⟨[(2, 4)], 2, [36, 38], [[36, 37, 41], [37, 38, 45]]⟩,
  ⟨[(3, 4)], 1, [18, 20], [[18, 20, 36]]⟩,
  ⟨[(4, 5)], 1, [19, 35], [[18, 19, 35]]⟩,
  ⟨[], 1, [32, 33], [[32, 33, 35]]⟩,
  ⟨[(6, 7)], 1, [29, 30], [[29, 30, 32]]⟩,
  ⟨[(3, 7)], 2, [31, 48], [[30, 31, 39], [38, 39, 48]]⟩,
  ⟨[(2, 7), (4, 8)], 2, [14, 16], [[14, 15, 20], [15, 16, 42]]⟩,
  ⟨[(0, 7)], 2, [11, 12], [[11, 13, 16], [12, 13, 46]]⟩,
  ⟨[(2, 8)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(4, 7)], 2, [0, 4], [[4, 5, 48], [0, 2, 5]]⟩,
  ⟨[(3, 8)], 1, [26, 27], [[26, 27, 29]]⟩,
  ⟨[(6, 8)], 2, [28, 40], [[33, 34, 40], [27, 28, 34]]⟩,
  ⟨[(5, 8)], 2, [17, 23], [[17, 19, 22], [22, 23, 40]]⟩,
  ⟨[(1, 8), (3, 9)], 2, [3, 7], [[7, 8, 47], [3, 4, 8]]⟩,
  ⟨[(2, 8)], 2, [6, 9], [[6, 7, 10], [9, 10, 12]]⟩,
  ⟨[(3, 8), (5, 9)], 2, [21, 24], [[24, 25, 28], [21, 23, 25]]⟩,
  ⟨[(0, 7), (1, 2), (2, 3), (3, 5), (5, 7), (6, 7), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[153242185, 281161, 543305, 8538697, 35401, 137439234633, 137, 8777, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [], [], [], [12], [], [], [5], [], [2], [], [2, 3], [], [], [], [14], [], [], [], [16], [], [6], [], [], [1], [], [], [0, 1], [10], [0, 1, 6, 7, 8, 9, 10, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [0, 1, 6, 7, 8, 9, 21, 22], [0, 1, 6, 7, 8, 9], [0, 1, 9], [22], [16, 23], [], [2, 3, 4, 5, 14, 15, 16, 17, 23, 24, 25, 26, 27, 28], [2, 3, 4, 5, 11, 12, 14, 15, 16, 17, 19, 23, 24, 25, 26, 27, 28], [6, 7], [16, 23, 24], [14, 17], [2, 3, 14, 15, 16, 17, 23, 24, 26, 28], [14, 16, 17, 23, 24, 26], [2, 3, 4, 5, 14, 15, 16, 17, 23, 24, 26, 27, 28], [2, 3, 15], [4, 5], [11, 12]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1625


open D1625
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1625
namespace Bench.D1629
namespace D1629
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 17), (1, 18), (2, 3), (2, 17), (3, 4), (3, 16), (3, 17), (4, 5), (4, 16), (5, 6), (5, 15), (5, 16), (6, 7), (6, 11), (6, 15), (7, 8), (7, 11), (7, 13), (8, 9), (8, 13), (9, 10), (9, 13), (9, 14), (10, 14), (10, 18), (11, 12), (11, 13), (11, 15), (12, 13), (12, 14), (12, 15), (12, 17), (13, 14), (14, 17), (14, 18), (15, 16), (15, 17), (16, 17), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 28], [[1, 2, 28]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 42], [[4, 5, 42]]⟩,
  ⟨[(0, 2)], 2, [27, 37], [[37, 38, 42], [27, 28, 38]]⟩,
  ⟨[], 1, [33, 35], [[33, 35, 37]]⟩,
  ⟨[(3, 4)], 1, [32, 36], [[32, 33, 36]]⟩,
  ⟨[(4, 5)], 1, [29, 30], [[29, 30, 32]]⟩,
  ⟨[(3, 6)], 2, [31, 40], [[29, 31, 34], [34, 35, 40]]⟩,
  ⟨[(3, 6)], 1, [20, 21], [[20, 21, 30]]⟩,
  ⟨[], 1, [19, 23], [[19, 21, 23]]⟩,
  ⟨[(4, 7)], 2, [22, 26], [[22, 23, 25], [25, 26, 36]]⟩,
  ⟨[(2, 7)], 2, [24], [[24, 26, 27]]⟩,
  ⟨[(5, 7)], 2, [16, 18], [[17, 18, 31], [16, 17, 20]]⟩,
  ⟨[(3, 7)], 1, [39, 41], [[39, 40, 41]]⟩,
  ⟨[(3, 8)], 2, [13, 15], [[14, 15, 39], [13, 14, 18]]⟩,
  ⟨[(0, 8)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(3, 8)], 2, [6, 9], [[6, 7, 10], [9, 10, 41]]⟩,
  ⟨[(0, 8)], 2, [8, 11], [[8, 9, 12], [11, 12, 15]]⟩,
  ⟨[(0, 1), (1, 3), (2, 3), (3, 8), (4, 9), (5, 7), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[141641, 537012553, 2173257, 71903561, 18761, 585, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [23], [], [4], [], [], [2, 4], [], [0], [], [], [0, 1], [], [], [6], [], [9], [], [], [13], [], [11, 13], [], [10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [], [9, 14], [6, 8], [9, 14, 17], [9, 11, 12, 13, 14, 17, 18], [6, 8, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 15, 16], [11, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23], [0, 1, 5], [0, 1, 2, 3, 4, 5, 7], [2, 3, 4], [22, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1629


open D1629
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1629
namespace Bench.D1650
namespace D1650
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 19), (1, 2), (1, 11), (1, 19), (2, 3), (2, 11), (3, 4), (3, 11), (3, 12), (4, 5), (4, 12), (5, 6), (5, 12), (5, 17), (6, 7), (6, 17), (7, 8), (7, 14), (7, 16), (7, 17), (7, 18), (8, 9), (8, 15), (8, 16), (9, 10), (9, 15), (10, 15), (10, 19), (11, 12), (11, 13), (11, 14), (11, 18), (11, 19), (12, 17), (12, 18), (13, 14), (13, 15), (13, 16), (13, 19), (14, 16), (14, 18), (15, 16), (15, 19), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 29], [[1, 2, 29]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 2)], 1, [28, 44], [[28, 29, 44]]⟩,
  ⟨[], 1, [38, 40], [[38, 40, 44]]⟩,
  ⟨[(0, 3)], 2, [4, 31], [[31, 34, 40], [4, 5, 34]]⟩,
  ⟨[(0, 4)], 1, [39, 43], [[38, 39, 43]]⟩,
  ⟨[(0, 5)], 2, [32, 41], [[37, 39, 41], [31, 32, 37]]⟩,
  ⟨[(2, 5)], 1, [26, 27], [[26, 27, 28]]⟩,
  ⟨[(0, 5)], 2, [23, 25], [[23, 24, 27], [24, 25, 43]]⟩,
  ⟨[(2, 5)], 2, [18, 19], [[19, 20, 41], [18, 20, 25]]⟩,
  ⟨[(4, 5)], 2, [22, 33], [[19, 22, 42], [32, 33, 42]]⟩,
  ⟨[], 1, [30, 36], [[30, 33, 36]]⟩,
  ⟨[(5, 6)], 2, [21, 35], [[35, 36, 45], [21, 22, 45]]⟩,
  ⟨[(5, 7)], 1, [9, 10], [[9, 10, 30]]⟩,
  ⟨[(3, 8)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(5, 8)], 1, [14, 15], [[14, 15, 35]]⟩,
  ⟨[(3, 9)], 2, [8, 11], [[11, 12, 14], [8, 10, 12]]⟩,
  ⟨[(3, 8), (6, 9)], 2, [13, 16], [[13, 15, 17], [16, 17, 21]]⟩,
  ⟨[(0, 1), (1, 7), (2, 5), (4, 6), (5, 8), (6, 9), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 1097, 2147483665, 600393, 17115465, 1124681, 35145, 4270409, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [], [25], [], [6], [], [5, 6], [], [], [3], [], [2, 3], [], [], [0], [], [], [], [0, 1], [], [], [], [14], [], [15], [15, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [5, 6, 7], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [22, 25], [2, 3, 4], [0, 1, 2, 3, 4, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 19], [21, 22, 25], [13], [11], [14, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 23, 25], [0, 1, 9]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1650


open D1650
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1650
namespace Bench.D1653
namespace D1653
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 19), (1, 2), (1, 17), (1, 19), (2, 3), (2, 17), (3, 4), (3, 17), (3, 18), (4, 5), (4, 14), (4, 15), (4, 18), (5, 6), (5, 12), (5, 14), (6, 7), (6, 12), (7, 8), (7, 12), (7, 13), (8, 9), (8, 13), (8, 16), (9, 10), (9, 16), (10, 16), (10, 19), (11, 15), (11, 16), (11, 17), (11, 18), (11, 19), (12, 13), (12, 14), (13, 14), (13, 16), (14, 15), (14, 16), (15, 16), (15, 18), (16, 19), (17, 18), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [6, 7, 9], [[6, 7, 9]]⟩,
  ⟨[(1, 2)], 1, [3, 4], [[3, 4, 7]]⟩,
  ⟨[], 1, [5, 45], [[4, 5, 45]]⟩,
  ⟨[(1, 4)], 1, [10, 44], [[9, 10, 44]]⟩,
  ⟨[(1, 4)], 2, [33, 34], [[32, 34, 45], [32, 33, 44]]⟩,
  ⟨[(1, 5)], 1, [8, 14], [[8, 10, 14]]⟩,
  ⟨[(4, 5)], 2, [13, 30], [[13, 14, 42], [30, 33, 42]]⟩,
  ⟨[(1, 5)], 2, [41, 43], [[31, 34, 43], [30, 31, 41]]⟩,
  ⟨[(3, 6)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [29], [[1, 2, 29]]⟩,
  ⟨[(3, 6)], 2, [28], [[28, 29, 43]]⟩,
  ⟨[(1, 6)], 2, [12, 40], [[12, 13, 39], [39, 40, 41]]⟩,
  ⟨[], 1, [37, 38], [[37, 38, 40]]⟩,
  ⟨[(5, 7)], 1, [11, 17], [[11, 12, 17]]⟩,
  ⟨[(6, 7)], 2, [16, 35], [[35, 36, 37], [16, 17, 36]]⟩,
  ⟨[(7, 8)], 1, [15, 19], [[15, 16, 19]]⟩,
  ⟨[(7, 8)], 2, [18, 22], [[18, 19, 21], [21, 22, 35]]⟩,
  ⟨[(5, 8)], 2, [20, 25], [[24, 25, 38], [20, 22, 24]]⟩,
  ⟨[(1, 8)], 2, [23, 26], [[23, 25, 27], [26, 27, 28]]⟩,
  ⟨[(0, 3), (1, 2), (2, 3), (3, 4), (4, 6), (5, 7), (6, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1073750345, 67913, 4491593, 4425, 8521, 34900297, 17, 1097, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [], [15], [], [25], [], [25, 26], [], [], [], [], [20], [], [], [9], [], [6], [], [4, 6], [], [], [3], [], [], [0], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17], [18, 19, 20, 22, 23, 25, 26], [18, 19, 20], [15, 18, 19, 20, 21, 22, 23, 24, 25, 26], [4, 5, 6], [8, 9], [4, 5, 6, 7, 8, 9], [2, 3], [11], [2, 3, 4, 5, 6, 7, 8, 9, 10], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [18, 20], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [23, 25, 26], [15, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1653


open D1653
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1653
namespace Bench.D1654
namespace D1654
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 19), (1, 2), (1, 13), (1, 19), (2, 3), (2, 13), (2, 14), (3, 4), (3, 14), (4, 5), (4, 14), (4, 16), (5, 6), (5, 11), (5, 16), (6, 7), (6, 11), (7, 8), (7, 11), (7, 18), (8, 9), (8, 12), (8, 15), (8, 18), (9, 10), (9, 15), (10, 15), (10, 19), (11, 16), (11, 17), (11, 18), (12, 13), (12, 15), (12, 17), (12, 18), (13, 14), (13, 15), (13, 16), (13, 17), (13, 19), (14, 16), (15, 19), (16, 17), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 35, 40], [[33, 35, 40]]⟩,
  ⟨[(1, 2)], 1, [36, 45], [[35, 36, 45]]⟩,
  ⟨[(0, 3)], 1, [34, 38], [[33, 34, 38]]⟩,
  ⟨[(2, 4)], 2, [24, 25], [[23, 25, 36], [23, 24, 34]]⟩,
  ⟨[(2, 4)], 1, [41, 43], [[38, 41, 43]]⟩,
  ⟨[], 1, [28, 29], [[28, 29, 43]]⟩,
  ⟨[(3, 6)], 2, [22, 26], [[22, 24, 27], [26, 27, 28]]⟩,
  ⟨[(0, 6)], 1, [31, 32], [[31, 32, 45]]⟩,
  ⟨[(1, 7)], 2, [30, 39], [[30, 31, 44], [39, 40, 44]]⟩,
  ⟨[(3, 7)], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(4, 6)], 2, [0, 4], [[0, 2, 5], [4, 5, 41]]⟩,
  ⟨[(1, 6), (2, 7)], 2, [19, 20], [[20, 21, 32], [19, 21, 25]]⟩,
  ⟨[(4, 7)], 1, [15, 16], [[15, 16, 30]]⟩,
  ⟨[(4, 8)], 2, [14, 17], [[17, 18, 20], [14, 15, 18]]⟩,
  ⟨[(4, 8)], 1, [11, 13], [[11, 13, 16]]⟩,
  ⟨[(3, 8)], 2, [12, 37], [[12, 13, 42], [37, 39, 42]]⟩,
  ⟨[(2, 8)], 2, [3, 8], [[7, 8, 37], [3, 4, 7]]⟩,
  ⟨[(2, 8)], 2, [6, 9], [[6, 8, 10], [9, 10, 12]]⟩,
  ⟨[(0, 1), (1, 2), (2, 8), (3, 9), (4, 9), (5, 7), (6, 9), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[35401, 9062985, 17, 265, 17451593, 8777, 2147519049, 2247241, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [], [12], [], [3], [], [], [0], [], [0, 1], [], [], [], [6], [], [8], [], [7, 8], [], [], [], [], [11], [], [18], [18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [6, 9], [], [7, 8, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 22, 25, 26], [23], [7, 8, 10, 11, 17, 22, 25], [11, 22], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5, 6, 9, 15, 16], [12, 13], [0, 1, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 21, 22, 23, 24, 25, 26], [6, 9, 15], [7, 8, 10, 17]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1654


open D1654
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1654
namespace Bench.D1655
namespace D1655
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 19), (1, 2), (1, 14), (1, 19), (2, 3), (2, 13), (2, 14), (2, 16), (3, 4), (3, 16), (3, 18), (4, 5), (4, 18), (5, 6), (5, 17), (5, 18), (6, 7), (6, 17), (7, 8), (7, 15), (7, 17), (8, 9), (8, 11), (8, 15), (9, 10), (9, 11), (10, 11), (10, 19), (11, 15), (11, 19), (12, 13), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 15), (13, 16), (14, 15), (14, 19), (15, 17), (15, 19), (16, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 29], [[1, 2, 29]]⟩,
  ⟨[], 1, [28, 31], [[28, 29, 31]]⟩,
  ⟨[(0, 2)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 41], [[4, 5, 41]]⟩,
  ⟨[(0, 3)], 2, [30, 40], [[40, 41, 43], [30, 31, 43]]⟩,
  ⟨[(0, 4)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(0, 4)], 2, [7, 38], [[7, 8, 37], [37, 38, 40]]⟩,
  ⟨[], 1, [32, 33], [[32, 33, 38]]⟩,
  ⟨[(4, 6)], 2, [9, 34], [[7, 9, 39], [32, 34, 39]]⟩,
  ⟨[(4, 6)], 1, [35, 42], [[33, 35, 42]]⟩,
  ⟨[(3, 7)], 1, [24, 25], [[24, 25, 30]]⟩,
  ⟨[(3, 7)], 2, [20, 22], [[21, 22, 42], [20, 21, 25]]⟩,
  ⟨[(1, 7), (3, 8)], 2, [23, 26], [[26, 27, 28], [23, 24, 27]]⟩,
  ⟨[(4, 7), (6, 8)], 2, [44, 45], [[34, 36, 44], [35, 36, 45]]⟩,
  ⟨[(5, 8)], 2, [6, 12], [[6, 9, 11], [11, 12, 44]]⟩,
  ⟨[(5, 8)], 1, [16, 17], [[16, 17, 45]]⟩,
  ⟨[(5, 8)], 2, [10, 13], [[13, 14, 17], [10, 12, 14]]⟩,
  ⟨[(3, 8), (5, 9)], 2, [15, 18], [[15, 16, 19], [18, 19, 22]]⟩,
  ⟨[(0, 2), (1, 2), (2, 7), (4, 5), (5, 8), (6, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18129993, 4294967433, 137, 17, 2401353, 521, 74825, 4169, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [], [24], [], [], [20], [], [], [5], [], [], [3], [], [], [2, 3], [], [0], [], [], [0, 1], [], [], [12], [], [10], [9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 14, 15, 16], [15, 16], [2, 3, 4, 5, 6, 7, 8, 15, 16], [5, 6, 7, 15, 16], [18, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 14, 15, 16, 17], [15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 14, 15, 16, 17, 18, 19, 20], [23, 24], [0, 1, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24], [5, 6], [2, 3, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1655


open D1655
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1655
namespace Bench.D1656
namespace D1656
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 13), (1, 2), (1, 13), (1, 19), (2, 3), (2, 17), (2, 19), (3, 4), (3, 14), (3, 17), (4, 5), (4, 14), (4, 16), (5, 6), (5, 16), (5, 18), (6, 7), (6, 18), (7, 8), (7, 11), (7, 18), (8, 9), (8, 11), (8, 12), (9, 10), (9, 12), (10, 12), (10, 13), (11, 12), (11, 13), (11, 15), (11, 17), (11, 18), (11, 19), (12, 13), (13, 19), (14, 15), (14, 16), (14, 17), (15, 16), (15, 17), (15, 18), (16, 18), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [32, 33, 42], [[32, 33, 42]]⟩,
  ⟨[], 1, [38, 40], [[38, 40, 42]]⟩,
  ⟨[(1, 3)], 1, [35, 45], [[33, 35, 45]]⟩,
  ⟨[(1, 4)], 1, [10, 11], [[10, 11, 40]]⟩,
  ⟨[(1, 4)], 2, [6, 8], [[7, 8, 45], [6, 7, 11]]⟩,
  ⟨[(2, 5)], 1, [39, 41], [[38, 39, 41]]⟩,
  ⟨[(1, 6)], 2, [9, 14], [[13, 14, 39], [9, 10, 13]]⟩,
  ⟨[(0, 5), (1, 6)], 2, [34, 44], [[41, 43, 44], [32, 34, 43]]⟩,
  ⟨[(3, 6)], 1, [31, 37], [[31, 35, 37]]⟩,
  ⟨[(2, 6)], 2, [3, 4], [[4, 5, 37], [3, 5, 8]]⟩,
  ⟨[(1, 6), (3, 7)], 2, [12, 17], [[16, 17, 44], [12, 14, 16]]⟩,
  ⟨[(2, 7)], 1, [30, 36], [[30, 31, 36]]⟩,
  ⟨[], 1, [28, 29], [[28, 29, 36]]⟩,
  ⟨[], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(3, 8)], 2, [0], [[0, 2, 4]]⟩,
  ⟨[(3, 8)], 1, [26, 27], [[26, 27, 28]]⟩,
  ⟨[(7, 8)], 2, [23, 24], [[23, 25, 27], [24, 25, 30]]⟩,
  ⟨[(5, 8)], 2, [20, 22], [[21, 22, 34], [20, 21, 24]]⟩,
  ⟨[(2, 8)], 2, [15, 18], [[15, 17, 19], [18, 19, 22]]⟩,
  ⟨[(0, 3), (2, 4), (4, 6), (5, 8), (6, 9), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2396745, 34902601, 4, 1097, 4297364041, 16969, 137, 135753, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [7], [], [], [], [14], [], [], [22], [], [19], [], [], [12], [], [], [0], [], [], [0, 1], [], [3], [], [], [4], [4, 6], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [3, 5], [0, 1, 2, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [0, 1, 2, 11, 12, 16, 17, 18, 19, 20, 22, 23, 25, 26], [0, 1, 2], [0, 1, 2, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 2, 3, 5, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [7, 13], [0, 1, 2, 11, 12, 16, 17, 18, 19, 20], [18, 19], [22, 23], [0, 1, 2, 11, 12, 16, 17], [0, 1, 2, 11, 12, 16, 17, 18, 19, 20, 22, 23, 25], [0, 1, 2, 17], [11, 12], [14, 21]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1656


open D1656
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1656
namespace Bench.D1657
namespace D1657
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 16), (1, 2), (1, 16), (1, 19), (2, 3), (2, 13), (2, 19), (3, 4), (3, 13), (3, 14), (4, 5), (4, 14), (5, 6), (5, 14), (5, 17), (6, 7), (6, 17), (6, 18), (7, 8), (7, 11), (7, 18), (8, 9), (8, 11), (8, 15), (9, 10), (9, 15), (10, 15), (10, 16), (11, 12), (11, 13), (11, 15), (11, 16), (11, 18), (11, 19), (12, 13), (12, 14), (12, 17), (12, 18), (13, 14), (13, 19), (14, 17), (15, 16), (16, 19), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [30, 31, 36], [[30, 31, 36]]⟩,
  ⟨[(0, 2)], 1, [34, 39], [[30, 34, 39]]⟩,
  ⟨[], 1, [38, 45], [[38, 39, 45]]⟩,
  ⟨[(0, 4)], 2, [40, 42], [[36, 37, 40], [37, 38, 42]]⟩,
  ⟨[(3, 4)], 1, [10, 11], [[10, 11, 40]]⟩,
  ⟨[(4, 5)], 1, [6, 7], [[6, 7, 10]]⟩,
  ⟨[(1, 5)], 2, [8, 35], [[7, 8, 41], [31, 35, 41]]⟩,
  ⟨[(0, 6)], 1, [18, 19], [[18, 19, 45]]⟩,
  ⟨[(2, 6)], 2, [17, 21], [[17, 19, 22], [21, 22, 34]]⟩,
  ⟨[(2, 6), (3, 7)], 2, [14, 15], [[15, 16, 42], [14, 16, 18]]⟩,
  ⟨[(4, 6)], 2, [9, 12], [[12, 13, 15], [9, 11, 13]]⟩,
  ⟨[(5, 7)], 1, [3, 5], [[3, 5, 8]]⟩,
  ⟨[(0, 7)], 2, [4, 33], [[33, 35, 44], [4, 5, 44]]⟩,
  ⟨[], 1, [32, 43], [[32, 33, 43]]⟩,
  ⟨[(3, 9)], 2, [20, 25], [[20, 21, 24], [24, 25, 32]]⟩,
  ⟨[(3, 9)], 1, [28, 29], [[28, 29, 43]]⟩,
  ⟨[], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(7, 9)], 2, [0], [[0, 2, 4]]⟩,
  ⟨[(3, 8), (7, 9)], 2, [23, 26], [[23, 25, 27], [26, 27, 28]]⟩,
  ⟨[(0, 7), (1, 7), (2, 7), (3, 6), (4, 5), (6, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2249289, 1075991113, 137, 2121, 34755145, 4, 70217, 545353, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [2], [], [], [], [10], [], [20], [], [], [12], [], [11, 12], [], [], [14], [], [], [], [15], [], [5], [], [], [0], [0, 1], [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26], [5, 6], [2, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [15, 16], [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25], [11, 12, 13, 14, 15, 16, 17, 23, 24, 25], [14, 15, 16, 17, 24, 25], [15, 16, 25], [20, 21], [10, 18], [11, 12, 13], [2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [2, 9], [14, 17]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1657


open D1657
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1657
noncomputable def D1625seed1_0 := weave 16 Bench.D1625.init Bench.D1629.init
noncomputable def D1625seed1_1 := weave 16 Bench.D1650.init Bench.D1653.init
noncomputable def D1625seed1_2 := weave 16 Bench.D1654.init Bench.D1655.init
noncomputable def D1625seed1_3 := weave 16 Bench.D1656.init Bench.D1657.init
noncomputable def D1625seed2_0 := weave 17 D1625seed1_0 D1625seed1_1
noncomputable def D1625seed2_1 := weave 17 D1625seed1_2 D1625seed1_3
noncomputable def D1625seed3_0 := weave 18 D1625seed2_0 D1625seed2_1
theorem D1625v0 : Verified Wide11x3.dims Wide11x3.wires D1625seed3_0 0 D1625seed3_0 := start _ _ _
theorem D1625ck6 : checkChunk Wide11x3.dims Wide11x3.wires (validMask Wide11x3.dims) 6 D1625seed3_0 = true := by decide +kernel
theorem D1625v6 : Verified Wide11x3.dims Wide11x3.wires D1625seed3_0 6 (validMask Wide11x3.dims) := chunk_verified (n:=6) Wide11x3.good Wide11x3.perm D1625v0 D1625ck6
theorem D1625split3_0 : Full Wide11x2.dims Wide11x2.wires D1625seed2_0 6 ∧ Full Wide11x2.dims Wide11x2.wires D1625seed2_1 6 :=
  split_batch (n:=18) Wide11x2.good Wide11x3.good Wide11x3.mapped rfl D1625v6
theorem D1625split2_0 : Full Wide11x1.dims Wide11x1.wires D1625seed1_0 6 ∧ Full Wide11x1.dims Wide11x1.wires D1625seed1_1 6 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D1625split3_0.1
theorem D1625split2_1 : Full Wide11x1.dims Wide11x1.wires D1625seed1_2 6 ∧ Full Wide11x1.dims Wide11x1.wires D1625seed1_3 6 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D1625split3_0.2
theorem D1625split1_0 : Full gs net Bench.D1625.init 6 ∧ Full gs net Bench.D1629.init 6 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D1625split2_0.1
theorem D1625split1_1 : Full gs net Bench.D1650.init 6 ∧ Full gs net Bench.D1653.init 6 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D1625split2_0.2
theorem D1625split1_2 : Full gs net Bench.D1654.init 6 ∧ Full gs net Bench.D1655.init 6 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D1625split2_1.1
theorem D1625split1_3 : Full gs net Bench.D1656.init 6 ∧ Full gs net Bench.D1657.init 6 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D1625split2_1.2
theorem Bench.D1625.result : Certified Bench.D1625.D1625.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1625.program_ok routing D1625split1_0.1
#print axioms Bench.D1625.result
theorem Bench.D1629.result : Certified Bench.D1629.D1629.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1629.program_ok routing D1625split1_0.2
#print axioms Bench.D1629.result
theorem Bench.D1650.result : Certified Bench.D1650.D1650.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1650.program_ok routing D1625split1_1.1
#print axioms Bench.D1650.result
theorem Bench.D1653.result : Certified Bench.D1653.D1653.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1653.program_ok routing D1625split1_1.2
#print axioms Bench.D1653.result
theorem Bench.D1654.result : Certified Bench.D1654.D1654.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1654.program_ok routing D1625split1_2.1
#print axioms Bench.D1654.result
theorem Bench.D1655.result : Certified Bench.D1655.D1655.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1655.program_ok routing D1625split1_2.2
#print axioms Bench.D1655.result
theorem Bench.D1656.result : Certified Bench.D1656.D1656.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1656.program_ok routing D1625split1_3.1
#print axioms Bench.D1656.result
theorem Bench.D1657.result : Certified Bench.D1657.D1657.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1657.program_ok routing D1625split1_3.2
#print axioms Bench.D1657.result
