import Wide11x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires11 Routes11
namespace Bench.D0124
namespace D0124
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 15), (1, 18), (2, 3), (2, 15), (2, 16), (3, 4), (3, 16), (4, 5), (4, 14), (4, 16), (5, 6), (5, 13), (5, 14), (6, 7), (6, 12), (6, 13), (7, 8), (7, 12), (8, 9), (8, 11), (8, 12), (9, 10), (9, 11), (10, 11), (10, 17), (10, 18), (11, 12), (11, 13), (11, 17), (12, 13), (13, 14), (13, 17), (14, 16), (14, 17), (15, 16), (15, 17), (15, 18), (16, 17), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [38, 39, 41], [[38, 39, 41]]⟩,
  ⟨[(1, 2)], 1, [40, 42], [[39, 40, 42]]⟩,
  ⟨[(2, 3)], 1, [4, 5], [[4, 5, 40]]⟩,
  ⟨[(0, 4)], 2, [3, 8], [[3, 4, 7], [7, 8, 38]]⟩,
  ⟨[(2, 4)], 1, [28, 29], [[28, 29, 42]]⟩,
  ⟨[], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(0, 4)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(1, 4)], 1, [36, 37], [[36, 37, 41]]⟩,
  ⟨[(4, 5)], 1, [12, 13], [[12, 13, 36]]⟩,
  ⟨[(5, 6)], 1, [11, 16], [[11, 12, 16]]⟩,
  ⟨[(4, 6)], 2, [15, 35], [[34, 35, 37], [15, 16, 34]]⟩,
  ⟨[(0, 6)], 2, [27, 31], [[27, 28, 32], [31, 32, 35]]⟩,
  ⟨[], 1, [30, 33], [[30, 31, 33]]⟩,
  ⟨[(0, 7)], 2, [14, 18], [[18, 19, 33], [14, 15, 19]]⟩,
  ⟨[(6, 8)], 1, [25, 26], [[25, 26, 27]]⟩,
  ⟨[(0, 8)], 2, [22, 24], [[23, 24, 30], [22, 23, 26]]⟩,
  ⟨[(2, 8), (5, 9)], 2, [6, 9], [[6, 8, 10], [9, 10, 13]]⟩,
  ⟨[(5, 8), (6, 9)], 2, [17, 20], [[20, 21, 24], [17, 18, 21]]⟩,
  ⟨[(0, 1), (1, 3), (2, 5), (3, 6), (5, 7), (6, 8), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9587273, 281161, 35401, 4681, 17, 265, 307382857, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [17], [], [20], [], [], [2], [], [], [2, 3], [], [], [14], [], [], [8], [], [1], [], [], [0, 1], [], [5], [5, 6], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24], [0, 1, 4], [0, 1, 4, 7, 8, 9], [5, 6, 10], [7, 8], [13, 14], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11], [2, 3, 15], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 24], [17, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0124


open D0124
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0124
namespace Bench.D0127
namespace D0127
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 13), (1, 18), (2, 3), (2, 13), (2, 16), (3, 4), (3, 14), (3, 16), (4, 5), (4, 14), (5, 6), (5, 11), (5, 14), (6, 7), (6, 11), (7, 8), (7, 11), (7, 15), (7, 17), (8, 9), (8, 12), (8, 17), (9, 10), (9, 12), (10, 12), (10, 18), (11, 14), (11, 15), (12, 13), (12, 17), (12, 18), (13, 15), (13, 16), (13, 17), (13, 18), (14, 15), (14, 16), (15, 16), (15, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [19, 22, 25], [[19, 22, 25]]⟩,
  ⟨[(1, 2)], 1, [21, 42], [[21, 22, 42]]⟩,
  ⟨[], 1, [35, 37], [[35, 37, 42]]⟩,
  ⟨[(1, 3)], 2, [24, 32], [[32, 33, 37], [24, 25, 33]]⟩,
  ⟨[(1, 4)], 1, [36, 41], [[35, 36, 41]]⟩,
  ⟨[(4, 5)], 1, [7, 8], [[7, 8, 36]]⟩,
  ⟨[(1, 6)], 1, [34, 38], [[32, 34, 38]]⟩,
  ⟨[(5, 6)], 2, [3, 5], [[3, 4, 7], [4, 5, 38]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [29], [[1, 2, 29]]⟩,
  ⟨[(5, 7)], 2, [28], [[28, 29, 34]]⟩,
  ⟨[(4, 7)], 1, [39, 40], [[39, 40, 41]]⟩,
  ⟨[(1, 7)], 2, [6, 10], [[6, 8, 11], [10, 11, 40]]⟩,
  ⟨[(1, 7), (2, 8)], 2, [20, 30], [[30, 31, 39], [20, 21, 31]]⟩,
  ⟨[(3, 7), (4, 8)], 2, [23, 26], [[26, 27, 28], [23, 24, 27]]⟩,
  ⟨[(4, 8)], 1, [15, 16], [[15, 16, 30]]⟩,
  ⟨[(3, 9)], 2, [14, 17], [[17, 18, 20], [14, 15, 18]]⟩,
  ⟨[(2, 8), (3, 9)], 2, [9, 12], [[9, 10, 13], [12, 13, 16]]⟩,
  ⟨[(0, 5), (1, 6), (2, 6), (3, 8), (4, 9), (5, 6), (6, 8), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[37449, 17453641, 17, 1097, 2249289, 265, 4346441, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [14], [], [15], [], [], [], [9], [], [0], [], [], [0, 1], [], [3], [], [2, 3], [], [], [], [], [24], [], [6], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 4], [2, 3, 8], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 15, 18, 19, 20, 21, 22, 23, 24], [21, 24], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 15, 18, 19], [15, 18], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 15, 18, 19, 22, 23], [14, 16], [0, 1, 2, 3, 4, 7, 8], [9, 10], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11], [23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0127


open D0127
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0127
namespace Bench.D0129
namespace D0129
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 19), (1, 2), (1, 11), (1, 19), (2, 3), (2, 11), (2, 14), (2, 16), (3, 4), (3, 14), (4, 5), (4, 14), (4, 15), (5, 6), (5, 15), (5, 17), (6, 7), (6, 13), (6, 17), (7, 8), (7, 13), (8, 9), (8, 13), (8, 16), (8, 18), (9, 10), (9, 18), (10, 18), (10, 19), (11, 16), (11, 18), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 16), (13, 17), (14, 15), (14, 16), (15, 17), (16, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [13, 14, 41], [[13, 14, 41]]⟩,
  ⟨[], 1, [35, 36], [[35, 36, 41]]⟩,
  ⟨[], 1, [38, 43], [[36, 38, 43]]⟩,
  ⟨[(1, 3)], 2, [12, 17], [[16, 17, 43], [12, 14, 16]]⟩,
  ⟨[(1, 4)], 1, [34, 40], [[34, 38, 40]]⟩,
  ⟨[(2, 5)], 2, [39, 42], [[34, 37, 39], [35, 37, 42]]⟩,
  ⟨[(4, 5)], 1, [24, 25], [[24, 25, 39]]⟩,
  ⟨[(4, 6)], 1, [8, 9], [[8, 9, 42]]⟩,
  ⟨[(4, 7)], 1, [26, 44], [[25, 26, 44]]⟩,
  ⟨[(4, 7)], 2, [7, 32], [[31, 32, 44], [7, 9, 31]]⟩,
  ⟨[(0, 7), (6, 8)], 2, [6, 10], [[10, 11, 13], [6, 8, 11]]⟩,
  ⟨[(1, 7), (2, 8)], 2, [15, 19], [[19, 20, 40], [15, 17, 20]]⟩,
  ⟨[(6, 8)], 1, [33, 45], [[32, 33, 45]]⟩,
  ⟨[(0, 9)], 2, [3, 5], [[4, 5, 33], [3, 4, 7]]⟩,
  ⟨[(0, 9)], 1, [29, 30], [[29, 30, 45]]⟩,
  ⟨[], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(0, 9)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(5, 8), (6, 9)], 2, [18, 21], [[21, 22, 24], [18, 19, 22]]⟩,
  ⟨[(0, 8), (4, 9)], 2, [23, 27], [[23, 26, 28], [27, 28, 29]]⟩,
  ⟨[(0, 6), (1, 5), (2, 5), (3, 5), (4, 5), (5, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 17180431433, 562249, 265, 17481, 521, 136265, 69506121, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [], [4], [], [8], [], [], [], [13], [], [12, 13], [], [], [23], [], [], [], [11], [], [3], [], [2, 3], [2, 3, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [0], [0, 1], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [8, 15], [2, 3, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [4, 7], [], [10, 11, 12, 13, 21, 22, 23, 24, 25, 26], [10, 11, 21, 22, 23, 24], [10, 11, 12, 13, 17, 20, 21, 22, 23, 24, 25, 26], [10, 11, 21], [10, 11, 12, 13, 17, 19, 20, 21, 22, 23, 24, 25, 26], [10, 11], [12, 13, 26], [17], [22, 23], [2, 3, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0129


open D0129
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0129
namespace Bench.D0130
namespace D0130
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 19), (1, 2), (1, 13), (1, 19), (2, 3), (2, 13), (2, 14), (2, 16), (3, 4), (3, 14), (4, 5), (4, 14), (4, 18), (5, 6), (5, 18), (6, 7), (6, 17), (6, 18), (7, 8), (7, 11), (7, 17), (8, 9), (8, 11), (8, 12), (8, 16), (9, 10), (9, 12), (10, 12), (10, 19), (11, 15), (11, 16), (11, 17), (12, 13), (12, 16), (12, 19), (13, 16), (13, 19), (14, 15), (14, 16), (14, 18), (15, 16), (15, 17), (15, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [34, 36, 38], [[34, 36, 38]]⟩,
  ⟨[(0, 2)], 1, [35, 37], [[34, 35, 37]]⟩,
  ⟨[(2, 3)], 1, [25, 26], [[25, 26, 35]]⟩,
  ⟨[(3, 4)], 1, [23, 28], [[23, 25, 28]]⟩,
  ⟨[(1, 4)], 2, [27, 30], [[29, 30, 36], [27, 28, 29]]⟩,
  ⟨[(2, 5)], 1, [7, 9], [[7, 9, 37]]⟩,
  ⟨[(0, 6)], 2, [3, 5], [[3, 4, 7], [4, 5, 38]]⟩,
  ⟨[(2, 6)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(2, 5)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(3, 5)], 1, [24, 32], [[24, 26, 32]]⟩,
  ⟨[], 1, [31, 42], [[31, 32, 42]]⟩,
  ⟨[(0, 6)], 2, [8, 39], [[39, 40, 42], [8, 9, 40]]⟩,
  ⟨[(0, 7)], 1, [33, 43], [[31, 33, 43]]⟩,
  ⟨[(5, 8)], 2, [20, 22], [[21, 22, 33], [20, 21, 24]]⟩,
  ⟨[(0, 7), (5, 8)], 2, [41, 45], [[43, 44, 45], [39, 41, 44]]⟩,
  ⟨[(6, 8)], 1, [6, 11], [[6, 8, 11]]⟩,
  ⟨[(7, 8)], 2, [10, 14], [[10, 11, 13], [13, 14, 41]]⟩,
  ⟨[(5, 8), (6, 9)], 2, [17, 19], [[18, 19, 45], [17, 18, 22]]⟩,
  ⟨[(6, 8)], 2, [12, 15], [[15, 16, 19], [12, 14, 16]]⟩,
  ⟨[(0, 3), (1, 2), (2, 7), (3, 5), (4, 8), (5, 9), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2266185, 34772041, 17, 265, 2149749833, 521, 300105, 17481, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [], [16], [], [18], [], [], [], [6], [], [4, 6], [], [], [1], [], [], [0, 1], [], [], [3], [], [10], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [], [23], [22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14], [3, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 20, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 24, 25, 26], [18, 20], [16, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11], [13], [4, 5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13], [3, 9, 11], [0, 1, 2, 3, 7, 9, 11], [0, 1, 2]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0130


open D0130
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0130
namespace Bench.D0150
namespace D0150
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 12), (1, 13), (1, 18), (2, 3), (2, 11), (2, 13), (3, 4), (3, 11), (4, 5), (4, 11), (4, 16), (5, 6), (5, 16), (6, 7), (6, 16), (6, 17), (7, 8), (7, 17), (8, 9), (8, 15), (8, 17), (9, 10), (9, 15), (10, 15), (10, 18), (11, 13), (11, 14), (11, 16), (12, 13), (12, 14), (12, 15), (12, 17), (12, 18), (13, 14), (14, 16), (14, 17), (15, 17), (15, 18), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 28], [[1, 2, 28]]⟩,
  ⟨[], 1, [27, 41], [[27, 28, 41]]⟩,
  ⟨[(0, 2)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[(0, 2)], 2, [4, 34], [[34, 36, 41], [4, 6, 36]]⟩,
  ⟨[(1, 3)], 1, [25, 26], [[25, 26, 27]]⟩,
  ⟨[(1, 4)], 1, [35, 40], [[34, 35, 40]]⟩,
  ⟨[(1, 4)], 2, [22, 24], [[23, 24, 40], [22, 23, 26]]⟩,
  ⟨[(1, 5)], 1, [33, 39], [[33, 35, 39]]⟩,
  ⟨[(2, 6)], 2, [5, 37], [[32, 33, 37], [4, 5, 32]]⟩,
  ⟨[(5, 6)], 1, [3, 9], [[3, 5, 9]]⟩,
  ⟨[(5, 6)], 2, [8, 30], [[8, 9, 29], [29, 30, 37]]⟩,
  ⟨[(2, 6)], 2, [31, 42], [[30, 31, 38], [38, 39, 42]]⟩,
  ⟨[(2, 7)], 1, [7, 11], [[7, 8, 11]]⟩,
  ⟨[(6, 7)], 2, [10, 14], [[13, 14, 31], [10, 11, 13]]⟩,
  ⟨[], 1, [12, 16], [[12, 14, 16]]⟩,
  ⟨[(2, 8)], 2, [15, 19], [[15, 16, 18], [18, 19, 42]]⟩,
  ⟨[(1, 8)], 2, [17, 20], [[20, 21, 24], [17, 19, 21]]⟩,
  ⟨[(1, 5), (2, 6), (3, 7), (4, 6), (6, 8), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[265, 17, 33, 1073742089, 9606281, 17545, 562313, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [], [22], [], [], [12], [], [7], [], [6, 7], [], [], [4], [], [2, 4], [], [], [1], [], [], [0, 1], [], [17], [17, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [10, 12], [], [5, 6, 7], [14], [10, 11, 12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [21, 22], [10, 11, 12], [5, 6, 7, 8], [2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22], [2, 3, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0150


open D0150
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0150
namespace Bench.D0151
namespace D0151
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 13), (1, 15), (1, 18), (2, 3), (2, 15), (3, 4), (3, 14), (3, 15), (4, 5), (4, 14), (5, 6), (5, 14), (5, 17), (6, 7), (6, 16), (6, 17), (7, 8), (7, 16), (8, 9), (8, 12), (8, 16), (9, 10), (9, 12), (10, 12), (10, 18), (11, 13), (11, 14), (11, 15), (11, 16), (11, 17), (12, 13), (12, 16), (12, 18), (13, 15), (13, 16), (13, 18), (14, 15), (14, 17), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [29, 32, 38], [[29, 32, 38]]⟩,
  ⟨[], 1, [34, 35], [[34, 35, 38]]⟩,
  ⟨[(0, 3)], 1, [31, 37], [[29, 31, 37]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 37]]⟩,
  ⟨[(2, 5)], 2, [6, 36], [[34, 36, 39], [4, 6, 39]]⟩,
  ⟨[(3, 5)], 1, [30, 40], [[30, 31, 40]]⟩,
  ⟨[(1, 6)], 2, [41, 42], [[30, 33, 41], [32, 33, 42]]⟩,
  ⟨[(4, 6)], 1, [0, 2], [[0, 2, 6]]⟩,
  ⟨[], 1, [28], [[1, 2, 28]]⟩,
  ⟨[(3, 6)], 2, [27], [[27, 28, 36]]⟩,
  ⟨[], 1, [25, 26], [[25, 26, 27]]⟩,
  ⟨[(0, 6)], 2, [22, 24], [[22, 23, 26], [23, 24, 35]]⟩,
  ⟨[], 1, [20, 21], [[20, 21, 24]]⟩,
  ⟨[(4, 7)], 2, [17, 19], [[17, 18, 21], [18, 19, 42]]⟩,
  ⟨[(5, 7)], 2, [14, 15], [[14, 16, 19], [15, 16, 41]]⟩,
  ⟨[(1, 8)], 1, [10, 11], [[10, 11, 40]]⟩,
  ⟨[(1, 9)], 2, [9, 12], [[9, 10, 13], [12, 13, 15]]⟩,
  ⟨[(1, 8), (2, 9)], 2, [3, 7], [[3, 5, 8], [7, 8, 11]]⟩,
  ⟨[(0, 3), (1, 8), (2, 9), (3, 8), (4, 9), (5, 7), (6, 7), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[536870929, 9589385, 17, 1161, 33, 283273, 70281, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [], [15], [], [0], [], [], [0, 1], [], [2], [], [2, 3], [], [], [], [5], [], [7], [], [], [7, 9], [], [10], [10, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [0, 1, 4, 18, 21, 22], [21, 22], [0, 1, 2, 3, 4, 5, 6, 8, 16, 17, 18, 21, 22], [0, 1, 2, 3, 4, 6, 16, 18, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 16, 17, 18, 21, 22, 23, 24], [7, 9, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [21], [0, 1, 2, 3, 4, 5, 6, 8, 16, 17, 18, 21, 22, 24], [15, 20], [0, 1, 4], [2, 3, 6], [5, 8]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0151


open D0151
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0151
namespace Bench.D0153
namespace D0153
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 16), (1, 18), (2, 3), (2, 16), (3, 4), (3, 14), (3, 16), (4, 5), (4, 12), (4, 14), (5, 6), (5, 11), (5, 12), (6, 7), (6, 11), (7, 8), (7, 11), (7, 15), (8, 9), (8, 15), (9, 10), (9, 15), (9, 17), (10, 17), (10, 18), (11, 12), (11, 13), (11, 15), (12, 13), (12, 14), (13, 14), (13, 15), (13, 17), (14, 16), (14, 17), (15, 17), (16, 17), (16, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [9, 10, 37], [[9, 10, 37]]⟩,
  ⟨[(0, 2)], 1, [8, 13], [[8, 9, 13]]⟩,
  ⟨[(0, 3)], 1, [38, 40], [[37, 38, 40]]⟩,
  ⟨[(3, 4)], 1, [34, 36], [[34, 36, 38]]⟩,
  ⟨[(0, 5)], 2, [12, 32], [[12, 13, 33], [32, 33, 34]]⟩,
  ⟨[(3, 5)], 1, [41, 42], [[40, 41, 42]]⟩,
  ⟨[(5, 6)], 1, [4, 5], [[4, 5, 41]]⟩,
  ⟨[(1, 7)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(5, 7)], 1, [27, 28], [[27, 28, 42]]⟩,
  ⟨[], 1, [2], [[1, 2, 28]]⟩,
  ⟨[(1, 7)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(0, 7)], 1, [35, 39], [[35, 36, 39]]⟩,
  ⟨[(1, 7)], 2, [24, 25], [[25, 26, 39], [24, 26, 27]]⟩,
  ⟨[(1, 7), (3, 8)], 2, [29, 31], [[29, 30, 32], [30, 31, 35]]⟩,
  ⟨[(4, 8)], 2, [11, 15], [[15, 16, 29], [11, 12, 16]]⟩,
  ⟨[], 1, [14, 18], [[14, 15, 18]]⟩,
  ⟨[(4, 8)], 2, [17, 21], [[17, 18, 20], [20, 21, 31]]⟩,
  ⟨[(3, 8)], 2, [19, 22], [[19, 21, 23], [22, 23, 25]]⟩,
  ⟨[(1, 6), (2, 5), (3, 5), (4, 7), (5, 7), (6, 7), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[35145, 4425, 1073776969, 585, 2246985, 17, 71977289, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [12], [], [16], [], [], [15, 16], [], [], [23], [], [], [6], [], [4], [], [2, 4], [], [], [0], [], [0, 1], [], [10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [5, 6], [], [2, 3, 4], [5, 6, 7], [19, 23], [5, 6, 7, 19, 20, 23], [2, 3, 4, 8], [0, 1, 2, 3, 4, 8, 9, 11], [15, 16, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 19, 20, 21, 23], [0, 1, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 15, 16, 19, 20, 21, 22, 23, 24], [12, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0153


open D0153
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0153
namespace Bench.D0285
namespace D0285
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 17), (1, 18), (2, 3), (2, 17), (3, 4), (3, 11), (3, 17), (4, 5), (4, 11), (4, 13), (5, 6), (5, 13), (6, 7), (6, 12), (6, 13), (7, 8), (7, 12), (8, 9), (8, 12), (8, 15), (9, 10), (9, 15), (10, 14), (10, 15), (10, 16), (10, 18), (11, 12), (11, 13), (11, 14), (11, 16), (11, 17), (12, 13), (12, 14), (12, 15), (14, 15), (14, 16), (16, 17), (16, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [40, 41, 42], [[40, 41, 42]]⟩,
  ⟨[(1, 2)], 1, [28, 29], [[28, 29, 41]]⟩,
  ⟨[(2, 3)], 1, [26, 39], [[26, 28, 39]]⟩,
  ⟨[(0, 3)], 2, [32, 34], [[33, 34, 40], [32, 33, 39]]⟩,
  ⟨[(2, 4)], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(1, 3)], 2, [0, 4], [[4, 5, 42], [0, 2, 5]]⟩,
  ⟨[(0, 4)], 1, [27, 38], [[26, 27, 38]]⟩,
  ⟨[(1, 4)], 2, [30, 37], [[36, 37, 38], [30, 32, 36]]⟩,
  ⟨[(0, 5)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(2, 5)], 2, [6, 9], [[6, 7, 10], [9, 10, 34]]⟩,
  ⟨[(4, 6)], 1, [31, 35], [[30, 31, 35]]⟩,
  ⟨[(4, 7)], 2, [8, 13], [[12, 13, 31], [8, 9, 12]]⟩,
  ⟨[], 1, [11, 15], [[11, 13, 15]]⟩,
  ⟨[(4, 7)], 2, [14, 17], [[14, 15, 18], [17, 18, 35]]⟩,
  ⟨[], 1, [16, 20], [[16, 17, 20]]⟩,
  ⟨[(0, 8)], 2, [19, 23], [[19, 20, 22], [22, 23, 37]]⟩,
  ⟨[(1, 8)], 2, [21, 24], [[24, 25, 27], [21, 23, 25]]⟩,
  ⟨[(0, 3), (1, 2), (2, 5), (3, 6), (5, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 149833, 8521, 86591817, 8997193, 287918409, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [18], [], [13], [], [], [11, 13], [], [9], [], [], [7], [], [], [5, 7], [], [4], [], [2, 4], [], [], [1], [], [0, 1], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24], [5, 6, 7, 8, 9, 10], [8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 21, 22], [11, 12, 13], [5, 6, 7], [0, 1, 2, 3, 4, 14, 16], [2, 3, 4], [0, 1, 16], [22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24], [17, 18]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0285


open D0285
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0285
noncomputable def D0124seed1_0 := weave 16 Bench.D0124.init Bench.D0127.init
noncomputable def D0124seed1_1 := weave 16 Bench.D0129.init Bench.D0130.init
noncomputable def D0124seed1_2 := weave 16 Bench.D0150.init Bench.D0151.init
noncomputable def D0124seed1_3 := weave 16 Bench.D0153.init Bench.D0285.init
noncomputable def D0124seed2_0 := weave 17 D0124seed1_0 D0124seed1_1
noncomputable def D0124seed2_1 := weave 17 D0124seed1_2 D0124seed1_3
noncomputable def D0124seed3_0 := weave 18 D0124seed2_0 D0124seed2_1
theorem D0124v0 : Verified Wide11x3.dims Wide11x3.wires D0124seed3_0 0 D0124seed3_0 := start _ _ _
theorem D0124ck7 : checkChunk Wide11x3.dims Wide11x3.wires (validMask Wide11x3.dims) 7 D0124seed3_0 = true := by decide +kernel
theorem D0124v7 : Verified Wide11x3.dims Wide11x3.wires D0124seed3_0 7 (validMask Wide11x3.dims) := chunk_verified (n:=7) Wide11x3.good Wide11x3.perm D0124v0 D0124ck7
theorem D0124split3_0 : Full Wide11x2.dims Wide11x2.wires D0124seed2_0 7 ∧ Full Wide11x2.dims Wide11x2.wires D0124seed2_1 7 :=
  split_batch (n:=18) Wide11x2.good Wide11x3.good Wide11x3.mapped rfl D0124v7
theorem D0124split2_0 : Full Wide11x1.dims Wide11x1.wires D0124seed1_0 7 ∧ Full Wide11x1.dims Wide11x1.wires D0124seed1_1 7 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D0124split3_0.1
theorem D0124split2_1 : Full Wide11x1.dims Wide11x1.wires D0124seed1_2 7 ∧ Full Wide11x1.dims Wide11x1.wires D0124seed1_3 7 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D0124split3_0.2
theorem D0124split1_0 : Full gs net Bench.D0124.init 7 ∧ Full gs net Bench.D0127.init 7 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0124split2_0.1
theorem D0124split1_1 : Full gs net Bench.D0129.init 7 ∧ Full gs net Bench.D0130.init 7 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0124split2_0.2
theorem D0124split1_2 : Full gs net Bench.D0150.init 7 ∧ Full gs net Bench.D0151.init 7 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0124split2_1.1
theorem D0124split1_3 : Full gs net Bench.D0153.init 7 ∧ Full gs net Bench.D0285.init 7 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0124split2_1.2
theorem Bench.D0124.result : Certified Bench.D0124.D0124.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0124.program_ok routing D0124split1_0.1
#print axioms Bench.D0124.result
theorem Bench.D0127.result : Certified Bench.D0127.D0127.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0127.program_ok routing D0124split1_0.2
#print axioms Bench.D0127.result
theorem Bench.D0129.result : Certified Bench.D0129.D0129.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0129.program_ok routing D0124split1_1.1
#print axioms Bench.D0129.result
theorem Bench.D0130.result : Certified Bench.D0130.D0130.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0130.program_ok routing D0124split1_1.2
#print axioms Bench.D0130.result
theorem Bench.D0150.result : Certified Bench.D0150.D0150.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0150.program_ok routing D0124split1_2.1
#print axioms Bench.D0150.result
theorem Bench.D0151.result : Certified Bench.D0151.D0151.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0151.program_ok routing D0124split1_2.2
#print axioms Bench.D0151.result
theorem Bench.D0153.result : Certified Bench.D0153.D0153.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0153.program_ok routing D0124split1_3.1
#print axioms Bench.D0153.result
theorem Bench.D0285.result : Certified Bench.D0285.D0285.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0285.program_ok routing D0124split1_3.2
#print axioms Bench.D0285.result
