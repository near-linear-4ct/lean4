import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D2851
namespace D2851
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 12), (0, 13), (0, 16), (1, 2), (1, 13), (2, 3), (2, 13), (2, 19), (3, 4), (3, 14), (3, 19), (4, 5), (4, 14), (5, 6), (5, 14), (5, 15), (6, 7), (6, 12), (6, 15), (6, 17), (7, 8), (7, 17), (7, 20), (8, 9), (8, 20), (9, 10), (9, 18), (9, 20), (10, 11), (10, 18), (11, 16), (11, 18), (12, 13), (12, 15), (12, 16), (12, 17), (12, 19), (13, 19), (14, 15), (14, 19), (15, 19), (16, 17), (16, 18), (16, 20), (17, 20), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [15, 17, 20], [[15, 17, 20]]⟩,
  ⟨[(1, 2)], 1, [16, 40], [[16, 17, 40]]⟩,
  ⟨[], 1, [41, 42], [[40, 41, 42]]⟩,
  ⟨[(1, 3)], 2, [19, 38], [[19, 20, 35], [35, 38, 42]]⟩,
  ⟨[(1, 4)], 1, [11, 12], [[11, 12, 41]]⟩,
  ⟨[], 1, [7, 9], [[7, 9, 12]]⟩,
  ⟨[(1, 5)], 2, [8, 34], [[34, 38, 39], [8, 9, 39]]⟩,
  ⟨[], 1, [2, 3], [[2, 3, 34]]⟩,
  ⟨[(6, 7)], 1, [4, 36], [[2, 4, 36]]⟩,
  ⟨[(3, 7)], 2, [21, 43], [[36, 37, 43], [19, 21, 37]]⟩,
  ⟨[(7, 8)], 1, [18, 23], [[18, 21, 23]]⟩,
  ⟨[(7, 8)], 2, [24, 45], [[23, 24, 46], [43, 45, 46]]⟩,
  ⟨[(5, 8), (6, 9)], 2, [0, 5], [[5, 6, 8], [0, 3, 6]]⟩,
  ⟨[(3, 9)], 1, [32], [[1, 4, 32]]⟩,
  ⟨[(6, 8)], 2, [33, 47], [[32, 33, 44], [44, 45, 47]]⟩,
  ⟨[(2, 8), (4, 9)], 2, [10, 13], [[10, 11, 14], [13, 14, 16]]⟩,
  ⟨[(4, 9)], 1, [28, 29], [[28, 29, 47]]⟩,
  ⟨[(5, 9)], 2, [22, 25], [[25, 26, 29], [22, 24, 26]]⟩,
  ⟨[(2, 9), (5, 10)], 2, [27, 30], [[27, 28, 31], [30, 31, 33]]⟩,
  ⟨[(0, 6), (1, 3), (2, 3), (3, 8), (5, 6), (6, 7), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 8, 2209, 140449, 16, 2139297, 306488481, 545, 17081505],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [11], [], [10, 11], [], [], [], [21], [], [5], [], [5, 6], [], [], [5, 6, 10, 11, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [27], [], [], [14], [], [], [3], [], [], [2, 3], [], [0], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1], [18], [5, 6, 10, 11, 18, 19, 20, 21, 22, 24, 25, 26], [17], [5, 6, 10, 11, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [10, 11, 18, 19, 20], [10, 11, 20], [5, 6, 26], [21, 22], [5, 6, 21, 22, 25, 26], [5, 6, 10, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [12, 14], [2, 3, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2851


open D2851
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2851
namespace Bench.D2853
namespace D2853
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 14), (0, 15), (1, 2), (1, 14), (2, 3), (2, 12), (2, 14), (2, 19), (3, 4), (3, 16), (3, 19), (4, 5), (4, 16), (5, 6), (5, 13), (5, 16), (6, 7), (6, 13), (6, 18), (7, 8), (7, 18), (8, 9), (8, 12), (8, 18), (8, 20), (9, 10), (9, 17), (9, 20), (10, 11), (10, 15), (10, 17), (11, 15), (12, 14), (12, 18), (12, 19), (12, 20), (13, 16), (13, 18), (13, 19), (14, 15), (14, 17), (14, 20), (15, 17), (16, 19), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [41, 42, 44], [[41, 42, 44]]⟩,
  ⟨[(1, 2)], 1, [43, 46], [[42, 43, 46]]⟩,
  ⟨[(0, 3)], 1, [2, 3], [[2, 3, 41]]⟩,
  ⟨[(3, 4)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 8], [[4, 5, 8]]⟩,
  ⟨[(2, 5)], 2, [7, 37], [[7, 8, 34], [34, 37, 43]]⟩,
  ⟨[], 1, [24, 26], [[24, 26, 37]]⟩,
  ⟨[(0, 6)], 2, [23, 28], [[28, 29, 46], [23, 26, 29]]⟩,
  ⟨[(1, 6)], 2, [27, 31], [[31, 32, 44], [27, 28, 32]]⟩,
  ⟨[(0, 7)], 1, [25, 35], [[24, 25, 35]]⟩,
  ⟨[(5, 7)], 2, [9, 47], [[7, 9, 36], [35, 36, 47]]⟩,
  ⟨[(3, 8)], 1, [33], [[1, 3, 33]]⟩,
  ⟨[(0, 7)], 2, [30], [[30, 31, 33]]⟩,
  ⟨[(0, 7)], 1, [6, 12], [[6, 9, 12]]⟩,
  ⟨[], 1, [11, 45], [[11, 12, 45]]⟩,
  ⟨[(3, 8)], 2, [38, 39], [[38, 40, 45], [39, 40, 47]]⟩,
  ⟨[], 1, [19, 20], [[19, 20, 39]]⟩,
  ⟨[(8, 10)], 2, [15, 17], [[15, 16, 19], [16, 17, 38]]⟩,
  ⟨[(5, 9), (8, 10)], 2, [18, 21], [[18, 20, 22], [21, 22, 25]]⟩,
  ⟨[(3, 9), (8, 10)], 2, [10, 13], [[10, 11, 14], [13, 14, 17]]⟩,
  ⟨[(0, 4), (1, 2), (2, 7), (3, 9), (4, 10), (6, 9), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[145, 74833, 4, 8, 2129, 279225425, 1090641, 529, 69510225],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [24], [], [], [23, 24], [], [], [], [10], [], [0], [], [], [0, 1], [], [4], [], [], [2], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15], [2, 3], [], [], [], [19], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [21, 23, 24], [0, 1, 4, 5, 6, 7, 8, 9, 10, 13, 14], [13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 20], [0, 1, 5], [4, 6], [0, 1, 5, 7, 9, 10], [25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [9, 10], [18, 19], [0, 1, 4, 5, 6, 7, 8, 9, 10]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2853


open D2853
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2853
namespace Bench.D2855
namespace D2855
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 15), (1, 18), (2, 3), (2, 15), (3, 4), (3, 12), (3, 15), (4, 5), (4, 12), (4, 13), (4, 14), (5, 6), (5, 14), (6, 7), (6, 14), (6, 20), (7, 8), (7, 20), (8, 9), (8, 19), (8, 20), (9, 10), (9, 17), (9, 19), (10, 11), (10, 13), (10, 16), (10, 17), (11, 16), (11, 18), (12, 13), (12, 15), (12, 16), (12, 18), (13, 14), (13, 16), (13, 17), (14, 17), (14, 19), (14, 20), (15, 18), (16, 18), (17, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [34, 36, 39], [[34, 36, 39]]⟩,
  ⟨[(1, 2)], 1, [37, 45], [[36, 37, 45]]⟩,
  ⟨[], 1, [32, 33], [[32, 33, 45]]⟩,
  ⟨[(1, 4)], 2, [28, 29], [[28, 30, 32], [29, 30, 39]]⟩,
  ⟨[(1, 4)], 1, [2], [[1, 2, 33]]⟩,
  ⟨[(2, 4)], 1, [35, 44], [[35, 37, 44]]⟩,
  ⟨[(2, 4)], 2, [0, 4], [[4, 5, 44], [0, 2, 5]]⟩,
  ⟨[(0, 5)], 1, [12, 13], [[12, 13, 34]]⟩,
  ⟨[(2, 6)], 2, [8, 10], [[9, 10, 35], [8, 9, 12]]⟩,
  ⟨[(0, 5)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(2, 6)], 1, [14, 38], [[13, 14, 38]]⟩,
  ⟨[(1, 6)], 2, [31, 41], [[38, 40, 41], [29, 31, 40]]⟩,
  ⟨[(6, 7)], 1, [25, 26], [[25, 26, 31]]⟩,
  ⟨[(6, 7)], 2, [27, 42], [[26, 27, 46], [41, 42, 46]]⟩,
  ⟨[], 1, [43, 47], [[42, 43, 47]]⟩,
  ⟨[(7, 8)], 2, [22, 24], [[23, 24, 47], [22, 23, 27]]⟩,
  ⟨[(1, 9)], 1, [11, 16], [[11, 14, 16]]⟩,
  ⟨[(7, 9)], 2, [15, 19], [[15, 16, 18], [18, 19, 43]]⟩,
  ⟨[(1, 9)], 2, [17, 20], [[17, 19, 21], [20, 21, 24]]⟩,
  ⟨[(0, 4), (1, 5), (3, 4), (4, 7), (6, 9), (7, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 8521, 16713, 17, 1112705353, 72517961, 4, 9603401, 559433],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [20], [], [15], [], [], [14, 15], [], [17], [], [], [], [4], [], [2, 4], [], [], [0], [], [], [0, 1], [], [], [6], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [], [10], [23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27], [17, 18], [14, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 24, 27], [14, 15, 16, 19, 20, 21], [13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 7], [2, 3, 4], [19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 26, 27], [6, 8], [0, 1, 5]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2855


open D2855
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2855
namespace Bench.D2858
namespace D2858
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 12), (1, 2), (1, 12), (1, 13), (1, 14), (2, 3), (2, 14), (3, 4), (3, 14), (3, 15), (3, 16), (4, 5), (4, 16), (5, 6), (5, 16), (5, 17), (6, 7), (6, 17), (6, 18), (7, 8), (7, 18), (8, 9), (8, 15), (8, 18), (8, 19), (8, 20), (9, 10), (9, 20), (9, 21), (10, 11), (10, 21), (11, 12), (11, 21), (12, 13), (12, 21), (13, 14), (13, 15), (13, 20), (13, 21), (14, 15), (15, 16), (15, 19), (15, 20), (16, 17), (16, 19), (17, 18), (17, 19), (18, 19), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 33], [[1, 2, 33]]⟩,
  ⟨[(0, 1)], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[], 1, [5, 35], [[4, 5, 35]]⟩,
  ⟨[(0, 2)], 2, [34, 40], [[33, 34, 36], [35, 36, 40]]⟩,
  ⟨[(0, 3)], 1, [6, 37], [[5, 6, 37]]⟩,
  ⟨[(3, 4)], 1, [3, 8], [[3, 6, 8]]⟩,
  ⟨[(3, 5)], 1, [38, 41], [[37, 38, 41]]⟩,
  ⟨[(3, 5)], 2, [7, 11], [[10, 11, 41], [7, 8, 10]]⟩,
  ⟨[(3, 6)], 1, [39, 44], [[38, 39, 44]]⟩,
  ⟨[], 1, [24, 27], [[24, 27, 44]]⟩,
  ⟨[(3, 8)], 1, [12, 42], [[11, 12, 42]]⟩,
  ⟨[(7, 8)], 2, [26, 46], [[42, 43, 46], [24, 26, 43]]⟩,
  ⟨[(0, 8), (6, 9)], 2, [50], [[39, 40, 50]]⟩,
  ⟨[(3, 7)], 2, [23, 30], [[23, 27, 29], [29, 30, 50]]⟩,
  ⟨[(2, 7)], 2, [28, 31], [[28, 30, 32], [31, 32, 34]]⟩,
  ⟨[(6, 8)], 1, [45, 48], [[45, 46, 48]]⟩,
  ⟨[(8, 9)], 1, [16, 17], [[16, 17, 45]]⟩,
  ⟨[(3, 10)], 2, [9, 13], [[9, 12, 14], [13, 14, 16]]⟩,
  ⟨[(0, 9), (8, 10)], 2, [25, 47], [[47, 48, 49], [25, 26, 49]]⟩,
  ⟨[(3, 9)], 2, [15, 20], [[19, 20, 47], [15, 17, 19]]⟩,
  ⟨[(3, 9)], 2, [18, 21], [[18, 20, 22], [21, 22, 25]]⟩,
  ⟨[(0, 1), (1, 4), (2, 5), (3, 4), (4, 8), (5, 8), (6, 9), (7, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 33, 65, 2185, 4233, 139913, 1090185, 69509769, 136618633, 1084531337],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [28], [], [], [], [23], [], [21, 23], [], [], [], [6], [], [6, 7], [], [], [3], [], [], [0], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17], [0, 1], [], [], [], [12], [], [], [10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [10, 11], [27, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28], [24], [20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [20, 21, 23], [17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 18], [6, 7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [2, 3], [0, 1, 2, 3, 4, 5], [0, 1, 5], [12, 13]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2858


open D2858
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2858
namespace Bench.D2859
namespace D2859
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 12), (1, 2), (1, 12), (1, 13), (2, 3), (2, 13), (3, 4), (3, 13), (3, 14), (4, 5), (4, 14), (4, 15), (4, 16), (4, 17), (5, 6), (5, 17), (6, 7), (6, 17), (6, 18), (7, 8), (7, 18), (7, 19), (8, 9), (8, 19), (9, 10), (9, 15), (9, 19), (9, 20), (10, 11), (10, 20), (11, 12), (11, 20), (11, 21), (12, 13), (12, 14), (12, 21), (13, 14), (14, 15), (14, 21), (15, 16), (15, 19), (15, 20), (15, 21), (16, 17), (16, 18), (16, 19), (17, 18), (18, 19), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [46, 47, 49], [[46, 47, 49]]⟩,
  ⟨[(0, 2)], 1, [45, 48], [[45, 46, 48]]⟩,
  ⟨[(1, 3)], 1, [41, 42], [[41, 42, 47]]⟩,
  ⟨[(2, 4)], 2, [13, 15], [[14, 15, 45], [13, 14, 41]]⟩,
  ⟨[(1, 4)], 1, [19, 20], [[19, 20, 48]]⟩,
  ⟨[(0, 4)], 2, [18, 23], [[18, 20, 22], [22, 23, 49]]⟩,
  ⟨[(3, 5)], 1, [12, 39], [[12, 13, 39]]⟩,
  ⟨[], 1, [40, 44], [[39, 40, 44]]⟩,
  ⟨[], 1, [43, 50], [[43, 44, 50]]⟩,
  ⟨[(2, 8)], 2, [28, 29], [[27, 29, 43], [27, 28, 42]]⟩,
  ⟨[(2, 8)], 1, [33, 34], [[33, 34, 50]]⟩,
  ⟨[(2, 9)], 2, [26, 30], [[26, 29, 31], [30, 31, 33]]⟩,
  ⟨[(2, 8), (6, 9)], 2, [32, 36], [[36, 37, 40], [32, 34, 37]]⟩,
  ⟨[(3, 8), (7, 9)], 2, [21, 24], [[21, 23, 25], [24, 25, 28]]⟩,
  ⟨[(0, 8), (1, 9)], 2, [11, 16], [[11, 15, 17], [16, 17, 19]]⟩,
  ⟨[(3, 9)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[(7, 9)], 2, [5, 38], [[35, 36, 38], [4, 5, 35]]⟩,
  ⟨[(5, 9)], 2, [8, 9], [[9, 10, 38], [8, 10, 12]]⟩,
  ⟨[(5, 9)], 2, [3, 6], [[6, 7, 9], [3, 5, 7]]⟩,
  ⟨[(0, 7), (1, 9), (2, 10), (3, 5), (4, 8), (6, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 33, 1097, 8521, 16713, 33097, 1116489, 8718665, 556075337, 18339924297],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [6], [], [], [1], [], [0, 1], [], [], [3], [], [], [], [], [8], [], [8, 9], [], [], [22], [], [], [10], [], [8, 9, 10, 11, 18, 22, 23, 24, 25, 26, 27, 28, 29], [10, 11], [], [], [14], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [14, 15], [], [5, 6], [0, 1, 2, 4, 5, 6], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2], [3, 21], [3, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [26], [8, 9, 22, 23, 24, 25, 26, 27, 28, 29], [8, 9, 10, 11, 17, 18, 22, 23, 24, 25, 26, 27, 28, 29], [8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28, 29], [25], [8, 9, 24, 25, 28], [8, 9, 22, 23, 24, 25, 28, 29], [8, 9, 24], [22, 23], [14, 15, 16]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2859


open D2859
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2859
namespace Bench.D2862
namespace D2862
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 12), (1, 2), (1, 12), (1, 13), (1, 14), (2, 3), (2, 14), (3, 4), (3, 14), (3, 15), (3, 16), (3, 17), (4, 5), (4, 17), (5, 6), (5, 17), (5, 18), (6, 7), (6, 18), (6, 19), (7, 8), (7, 19), (8, 9), (8, 15), (8, 19), (8, 20), (9, 10), (9, 20), (9, 21), (10, 11), (10, 21), (11, 12), (11, 21), (12, 13), (12, 21), (13, 14), (13, 15), (13, 20), (13, 21), (14, 15), (15, 16), (15, 19), (15, 20), (16, 17), (16, 18), (16, 19), (17, 18), (18, 19), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [39, 40, 50], [[39, 40, 50]]⟩,
  ⟨[], 1, [29, 30], [[29, 30, 50]]⟩,
  ⟨[(0, 3)], 1, [38, 44], [[38, 39, 44]]⟩,
  ⟨[(2, 3)], 2, [24, 25], [[24, 27, 29], [25, 27, 44]]⟩,
  ⟨[(2, 4)], 1, [37, 41], [[37, 38, 41]]⟩,
  ⟨[], 1, [10, 11], [[10, 11, 41]]⟩,
  ⟨[], 1, [12, 42], [[11, 12, 42]]⟩,
  ⟨[(2, 6)], 2, [26, 47], [[42, 43, 47], [25, 26, 43]]⟩,
  ⟨[(0, 7)], 1, [28, 32], [[28, 30, 32]]⟩,
  ⟨[], 1, [31, 34], [[31, 32, 34]]⟩,
  ⟨[(1, 8)], 2, [33, 35], [[35, 36, 40], [33, 34, 36]]⟩,
  ⟨[(8, 9)], 1, [2], [[1, 2, 33]]⟩,
  ⟨[], 2, [0, 5], [[4, 5, 35], [0, 2, 4]]⟩,
  ⟨[(4, 8)], 2, [6], [[5, 6, 37]]⟩,
  ⟨[(0, 8)], 1, [46, 49], [[46, 47, 49]]⟩,
  ⟨[(2, 9)], 2, [13, 48], [[12, 13, 45], [45, 46, 48]]⟩,
  ⟨[(0, 8), (5, 9)], 2, [3, 7], [[7, 8, 10], [3, 6, 8]]⟩,
  ⟨[(2, 9)], 1, [20, 21], [[20, 21, 49]]⟩,
  ⟨[(5, 10)], 2, [16, 17], [[16, 18, 20], [17, 18, 48]]⟩,
  ⟨[(0, 9)], 2, [9, 14], [[9, 13, 15], [14, 15, 17]]⟩,
  ⟨[(5, 9), (6, 10)], 2, [19, 22], [[19, 21, 23], [22, 23, 26]]⟩,
  ⟨[(0, 4), (1, 8), (3, 5), (4, 6), (5, 6), (6, 9), (7, 10), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 33, 65, 2185, 4233, 8329, 279177, 2179721, 139018889, 1095320201],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [14], [], [], [], [8], [], [7, 8], [], [], [], [], [2], [], [2, 3], [], [], [4], [], [], [0], [], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 20, 21, 22], [0, 1], [], [], [25], [], [], [19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [18, 19], [13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [12], [7, 8, 12, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 20, 21, 22, 23, 24, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [7, 8, 23], [22], [2, 3, 4, 5, 6, 9, 10, 11, 20, 22], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 20, 21, 22, 26], [9], [2, 3, 5, 9, 10], [2, 3, 4, 5, 6, 9, 10, 11], [2, 3, 5], [4, 6], [25, 28]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2862


open D2862
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2862
namespace Bench.D2868
namespace D2868
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 16), (1, 18), (2, 3), (2, 12), (2, 16), (3, 4), (3, 12), (4, 5), (4, 12), (4, 13), (5, 6), (5, 13), (5, 17), (6, 7), (6, 17), (7, 8), (7, 17), (7, 19), (8, 9), (8, 19), (9, 10), (9, 14), (9, 15), (9, 19), (9, 20), (10, 11), (10, 20), (11, 18), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (13, 14), (13, 17), (14, 15), (14, 17), (14, 19), (15, 16), (15, 18), (15, 20), (16, 18), (17, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [24, 28, 30], [[24, 28, 30]]⟩,
  ⟨[(1, 2)], 1, [26, 44], [[26, 28, 44]]⟩,
  ⟨[(1, 3)], 1, [29, 32], [[29, 30, 32]]⟩,
  ⟨[(1, 3)], 2, [31, 43], [[31, 32, 47], [43, 44, 47]]⟩,
  ⟨[(3, 4)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(3, 4)], 2, [4, 42], [[4, 5, 45], [42, 43, 45]]⟩,
  ⟨[(4, 5)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(4, 5)], 2, [7, 35], [[7, 8, 36], [35, 36, 42]]⟩,
  ⟨[(2, 5)], 2, [25, 34], [[34, 35, 39], [25, 26, 39]]⟩,
  ⟨[], 1, [33, 37], [[33, 34, 37]]⟩,
  ⟨[], 1, [38, 40], [[37, 38, 40]]⟩,
  ⟨[(5, 7)], 2, [27, 46], [[40, 41, 46], [25, 27, 41]]⟩,
  ⟨[(2, 8)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(6, 8)], 2, [9, 13], [[12, 13, 33], [9, 10, 12]]⟩,
  ⟨[(5, 8)], 2, [11, 16], [[11, 13, 15], [15, 16, 38]]⟩,
  ⟨[(2, 9)], 1, [20, 21], [[20, 21, 46]]⟩,
  ⟨[(2, 10)], 2, [14, 17], [[14, 16, 18], [17, 18, 20]]⟩,
  ⟨[(2, 9), (7, 10)], 2, [19, 22], [[19, 21, 23], [22, 23, 27]]⟩,
  ⟨[(0, 3), (1, 4), (2, 6), (3, 5), (4, 8), (5, 6), (6, 7), (7, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 8777, 38423113, 71977545, 17, 68169, 4, 2247241, 273304137],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [21], [], [], [18], [], [9], [], [8, 9], [], [], [5], [], [], [2], [], [2, 3], [], [], [0], [], [], [], [0, 1], [], [], [27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27], [25, 27], [7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 18], [0, 1, 2, 3, 4, 5, 6, 10, 11, 12], [5, 6], [15], [0, 1, 2, 3, 4, 10, 11], [0, 1, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [26], [19, 21], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2868


open D2868
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2868
namespace Bench.D2869
namespace D2869
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 14), (1, 18), (2, 3), (2, 14), (2, 15), (3, 4), (3, 15), (3, 16), (4, 5), (4, 16), (4, 19), (5, 6), (5, 19), (6, 7), (6, 17), (6, 19), (7, 8), (7, 17), (8, 9), (8, 12), (8, 17), (9, 10), (9, 12), (9, 13), (9, 20), (10, 11), (10, 20), (11, 18), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 18), (13, 20), (14, 15), (14, 18), (15, 16), (16, 17), (16, 19), (17, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [39, 40, 47], [[39, 40, 47]]⟩,
  ⟨[(1, 2)], 1, [27, 28], [[27, 28, 40]]⟩,
  ⟨[(0, 3)], 1, [38, 42], [[38, 39, 42]]⟩,
  ⟨[(2, 4)], 2, [26, 34], [[26, 27, 33], [33, 34, 38]]⟩,
  ⟨[(2, 4)], 1, [4, 5], [[4, 5, 42]]⟩,
  ⟨[(4, 5)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(2, 5)], 2, [8, 35], [[34, 35, 41], [7, 8, 41]]⟩,
  ⟨[(4, 6)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(1, 6)], 2, [32], [[31, 32, 47]]⟩,
  ⟨[(4, 6)], 1, [36, 43], [[35, 36, 43]]⟩,
  ⟨[(5, 6)], 2, [6, 11], [[6, 8, 10], [10, 11, 43]]⟩,
  ⟨[(0, 6), (4, 7)], 2, [25, 29], [[29, 30, 32], [25, 28, 30]]⟩,
  ⟨[(5, 7)], 1, [37, 44], [[36, 37, 44]]⟩,
  ⟨[(3, 8)], 2, [22, 24], [[22, 23, 26], [23, 24, 37]]⟩,
  ⟨[(3, 8)], 1, [45, 46], [[44, 45, 46]]⟩,
  ⟨[(4, 9)], 2, [9, 14], [[13, 14, 45], [9, 11, 13]]⟩,
  ⟨[(4, 9)], 1, [18, 19], [[18, 19, 46]]⟩,
  ⟨[(3, 10)], 2, [17, 20], [[17, 18, 21], [20, 21, 24]]⟩,
  ⟨[(3, 9), (4, 10)], 2, [12, 15], [[12, 14, 16], [15, 16, 19]]⟩,
  ⟨[(0, 1), (1, 2), (3, 8), (4, 9), (5, 10), (6, 8), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9605705, 139629129, 17, 265, 2121, 299593, 4, 16969, 273846857],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [18], [], [21], [], [], [13], [], [], [6], [], [], [0], [], [], [0, 1], [], [2], [], [], [2, 3], [], [8], [], [], [], [12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [11, 12], [8, 23], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 13, 14, 15, 19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10], [2, 3, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 19, 20, 21, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25], [26], [20, 21], [18, 22], [13, 14], [0, 1, 4, 5, 6, 7], [5, 6], [0, 1, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2869


open D2869
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2869
noncomputable def D2851seed1_0 := weave 18 Bench.D2851.init Bench.D2853.init
noncomputable def D2851seed1_1 := weave 18 Bench.D2855.init Bench.D2858.init
noncomputable def D2851seed1_2 := weave 18 Bench.D2859.init Bench.D2862.init
noncomputable def D2851seed1_3 := weave 18 Bench.D2868.init Bench.D2869.init
noncomputable def D2851seed2_0 := weave 19 D2851seed1_0 D2851seed1_1
noncomputable def D2851seed2_1 := weave 19 D2851seed1_2 D2851seed1_3
noncomputable def D2851seed3_0 := weave 20 D2851seed2_0 D2851seed2_1
theorem D2851v0 : Verified Wide12x3.dims Wide12x3.wires D2851seed3_0 0 D2851seed3_0 := start _ _ _
theorem D2851ck8 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 8 D2851seed3_0 = true := by decide +kernel
theorem D2851v8 : Verified Wide12x3.dims Wide12x3.wires D2851seed3_0 8 (validMask Wide12x3.dims) := chunk_verified (n:=8) Wide12x3.good Wide12x3.perm D2851v0 D2851ck8
theorem D2851split3_0 : Full Wide12x2.dims Wide12x2.wires D2851seed2_0 8 ∧ Full Wide12x2.dims Wide12x2.wires D2851seed2_1 8 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D2851v8
theorem D2851split2_0 : Full Wide12x1.dims Wide12x1.wires D2851seed1_0 8 ∧ Full Wide12x1.dims Wide12x1.wires D2851seed1_1 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D2851split3_0.1
theorem D2851split2_1 : Full Wide12x1.dims Wide12x1.wires D2851seed1_2 8 ∧ Full Wide12x1.dims Wide12x1.wires D2851seed1_3 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D2851split3_0.2
theorem D2851split1_0 : Full gs net Bench.D2851.init 8 ∧ Full gs net Bench.D2853.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2851split2_0.1
theorem D2851split1_1 : Full gs net Bench.D2855.init 8 ∧ Full gs net Bench.D2858.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2851split2_0.2
theorem D2851split1_2 : Full gs net Bench.D2859.init 8 ∧ Full gs net Bench.D2862.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2851split2_1.1
theorem D2851split1_3 : Full gs net Bench.D2868.init 8 ∧ Full gs net Bench.D2869.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2851split2_1.2
theorem Bench.D2851.result : Certified Bench.D2851.D2851.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2851.program_ok routing D2851split1_0.1
#print axioms Bench.D2851.result
theorem Bench.D2853.result : Certified Bench.D2853.D2853.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2853.program_ok routing D2851split1_0.2
#print axioms Bench.D2853.result
theorem Bench.D2855.result : Certified Bench.D2855.D2855.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2855.program_ok routing D2851split1_1.1
#print axioms Bench.D2855.result
theorem Bench.D2858.result : Certified Bench.D2858.D2858.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2858.program_ok routing D2851split1_1.2
#print axioms Bench.D2858.result
theorem Bench.D2859.result : Certified Bench.D2859.D2859.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2859.program_ok routing D2851split1_2.1
#print axioms Bench.D2859.result
theorem Bench.D2862.result : Certified Bench.D2862.D2862.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2862.program_ok routing D2851split1_2.2
#print axioms Bench.D2862.result
theorem Bench.D2868.result : Certified Bench.D2868.D2868.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2868.program_ok routing D2851split1_3.1
#print axioms Bench.D2868.result
theorem Bench.D2869.result : Certified Bench.D2869.D2869.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2869.program_ok routing D2851split1_3.2
#print axioms Bench.D2869.result
