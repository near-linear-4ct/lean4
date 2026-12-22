import Wide14x2
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires14 Routes14
namespace Bench.D0610
namespace D0610
noncomputable def patch : Patch := ⟨14, 9, [(0, 1), (0, 13), (0, 22), (1, 2), (1, 15), (1, 17), (1, 22), (2, 3), (2, 17), (3, 4), (3, 14), (3, 17), (4, 5), (4, 14), (5, 6), (5, 14), (5, 20), (5, 21), (6, 7), (6, 21), (7, 8), (7, 19), (7, 21), (8, 9), (8, 19), (9, 10), (9, 16), (9, 19), (10, 11), (10, 16), (11, 12), (11, 16), (11, 18), (12, 13), (12, 18), (13, 18), (13, 22), (14, 17), (14, 20), (15, 16), (15, 17), (15, 18), (15, 20), (15, 22), (16, 18), (16, 19), (16, 20), (17, 20), (18, 22), (19, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [4, 6, 43], [[4, 6, 43]]⟩,
  ⟨[], 1, [41, 48], [[41, 43, 48]]⟩,
  ⟨[(2, 3)], 1, [39, 44], [[39, 41, 44]]⟩,
  ⟨[(0, 4)], 1, [5, 40], [[4, 5, 40]]⟩,
  ⟨[(3, 4)], 2, [46, 47], [[39, 42, 46], [40, 42, 47]]⟩,
  ⟨[(4, 5)], 1, [45, 49], [[45, 46, 49]]⟩,
  ⟨[], 1, [50, 51], [[49, 50, 51]]⟩,
  ⟨[], 1, [16, 17], [[16, 17, 51]]⟩,
  ⟨[(4, 8)], 2, [15, 37], [[37, 38, 47], [15, 16, 38]]⟩,
  ⟨[(2, 8)], 1, [35, 36], [[35, 36, 48]]⟩,
  ⟨[], 1, [2], [[1, 2, 36]]⟩,
  ⟨[(1, 8)], 2, [0], [[0, 2, 6]]⟩,
  ⟨[(0, 8)], 1, [31, 32], [[31, 32, 44]]⟩,
  ⟨[(8, 9)], 1, [28, 29], [[28, 29, 31]]⟩,
  ⟨[(5, 9)], 2, [25, 27], [[25, 26, 29], [26, 27, 45]]⟩,
  ⟨[(1, 9), (8, 10)], 2, [30, 33], [[33, 34, 35], [30, 32, 34]]⟩,
  ⟨[(6, 10)], 1, [21, 22], [[21, 22, 50]]⟩,
  ⟨[(8, 11)], 2, [20, 23], [[20, 21, 24], [23, 24, 27]]⟩,
  ⟨[(4, 10), (8, 11)], 2, [14, 18], [[18, 19, 22], [14, 17, 19]]⟩,
  ⟨[(2, 11)], 1, [10, 11], [[10, 11, 37]]⟩,
  ⟨[(3, 11)], 2, [3, 7], [[3, 5, 8], [7, 8, 11]]⟩,
  ⟨[(3, 11), (7, 12)], 2, [9, 12], [[12, 13, 15], [9, 10, 13]]⟩,
  ⟨[(1, 3), (2, 7), (3, 11), (4, 12), (5, 10), (6, 7), (7, 12), (9, 11)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1161, 17, 76829321, 33, 4606677641, 2380425, 70281, 135817, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [16], [], [2], [], [], [2, 3], [], [1], [], [0, 1], [], [], [], [6], [], [], [5, 6], [], [7], [], [], [7, 8], [], [12], [], [12, 14], [], [], [11], [10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [2, 3, 4], [0, 1, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 19, 20, 21, 22, 23, 24, 25, 26], [26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 19, 20, 25, 26], [16, 29], [12, 14, 15], [7, 8, 13], [5, 6, 7, 8, 9, 13, 21, 22, 23], [0, 1, 2, 3, 4, 19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [5, 6, 9, 21, 22], [5, 6, 9], [21]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0610


open D0610
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0610
namespace Bench.D0927
namespace D0927
noncomputable def patch : Patch := ⟨14, 9, [(0, 1), (0, 13), (0, 22), (1, 2), (1, 20), (1, 22), (2, 3), (2, 20), (3, 4), (3, 17), (3, 20), (3, 21), (4, 5), (4, 21), (5, 6), (5, 15), (5, 21), (6, 7), (6, 15), (7, 8), (7, 15), (7, 18), (8, 9), (8, 18), (9, 10), (9, 14), (9, 18), (10, 11), (10, 14), (11, 12), (11, 14), (11, 16), (11, 19), (12, 13), (12, 19), (13, 19), (13, 22), (14, 16), (14, 18), (15, 17), (15, 18), (15, 21), (16, 17), (16, 18), (16, 19), (16, 22), (17, 18), (17, 20), (17, 21), (17, 22), (19, 22), (20, 22)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [35, 36, 50], [[35, 36, 50]]⟩,
  ⟨[(0, 2)], 1, [33, 34], [[33, 34, 35]]⟩,
  ⟨[(0, 3)], 1, [44, 45], [[44, 45, 50]]⟩,
  ⟨[(0, 4)], 2, [29, 31], [[29, 32, 34], [31, 32, 44]]⟩,
  ⟨[(1, 4)], 1, [2], [[1, 2, 36]]⟩,
  ⟨[], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 51], [[4, 5, 51]]⟩,
  ⟨[(0, 5)], 2, [42, 47], [[42, 45, 49], [47, 49, 51]]⟩,
  ⟨[(5, 6)], 1, [43, 46], [[42, 43, 46]]⟩,
  ⟨[(1, 7)], 2, [30, 38], [[30, 31, 37], [37, 38, 43]]⟩,
  ⟨[(5, 7)], 1, [9, 10], [[9, 10, 47]]⟩,
  ⟨[(0, 7)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(5, 8)], 1, [25, 26], [[25, 26, 38]]⟩,
  ⟨[(6, 9)], 2, [24, 27], [[24, 25, 28], [27, 28, 30]]⟩,
  ⟨[(0, 9)], 1, [11, 48], [[9, 11, 48]]⟩,
  ⟨[(1, 9)], 2, [40, 41], [[39, 40, 46], [39, 41, 48]]⟩,
  ⟨[(9, 10)], 1, [20, 21], [[20, 21, 40]]⟩,
  ⟨[(6, 10)], 2, [19, 22], [[19, 21, 23], [22, 23, 26]]⟩,
  ⟨[(6, 11)], 1, [17, 18], [[17, 18, 20]]⟩,
  ⟨[(9, 11)], 2, [14, 16], [[14, 15, 18], [15, 16, 41]]⟩,
  ⟨[(1, 11)], 2, [8, 12], [[12, 13, 16], [8, 11, 13]]⟩,
  ⟨[(0, 4), (1, 7), (2, 5), (3, 11), (4, 12), (5, 7), (6, 9), (7, 10), (8, 9), (10, 12)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[38424905, 37193, 2303349065, 585, 2249033, 4450832713, 17, 2121, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [23], [], [15], [], [], [14, 15], [], [], [1], [], [], [0, 1], [], [2], [], [2, 4], [], [], [5], [], [], [5, 6], [], [11], [], [11, 12], [], [], [], [25], [25, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29], [11, 12, 17], [5, 6, 13], [0, 1, 3, 9, 10], [2, 4, 7], [0, 1, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19], [5, 6, 11, 12, 13, 17, 18], [26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [0, 1, 2, 3, 4, 7, 8, 9, 10], [14, 15, 16], [10], [14, 15, 16, 21, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27], [22, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0927


open D0927
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0927
namespace Bench.D2043
namespace D2043
noncomputable def patch : Patch := ⟨14, 9, [(0, 1), (0, 13), (0, 22), (1, 2), (1, 21), (1, 22), (2, 3), (2, 19), (2, 21), (3, 4), (3, 19), (4, 5), (4, 15), (4, 18), (4, 19), (5, 6), (5, 15), (6, 7), (6, 15), (6, 17), (7, 8), (7, 17), (8, 9), (8, 17), (8, 20), (9, 10), (9, 20), (10, 11), (10, 16), (10, 20), (11, 12), (11, 14), (11, 16), (12, 13), (12, 14), (13, 14), (13, 22), (14, 16), (14, 18), (14, 19), (14, 21), (14, 22), (15, 17), (15, 18), (16, 18), (16, 20), (17, 18), (17, 20), (18, 19), (18, 20), (19, 21), (21, 22)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [13, 14, 48], [[13, 14, 48]]⟩,
  ⟨[(0, 2)], 1, [12, 43], [[12, 13, 43]]⟩,
  ⟨[(0, 3)], 1, [38, 39], [[38, 39, 48]]⟩,
  ⟨[(3, 4)], 1, [37, 44], [[37, 38, 44]]⟩,
  ⟨[], 1, [45, 49], [[44, 45, 49]]⟩,
  ⟨[(0, 5)], 2, [42, 47], [[42, 43, 46], [46, 47, 49]]⟩,
  ⟨[(3, 6)], 1, [40, 50], [[39, 40, 50]]⟩,
  ⟨[], 1, [7, 8], [[7, 8, 50]]⟩,
  ⟨[], 1, [3, 4], [[3, 4, 8]]⟩,
  ⟨[(6, 8)], 2, [5, 41], [[4, 5, 51], [40, 41, 51]]⟩,
  ⟨[(1, 8), (7, 9)], 2, [6, 9], [[6, 7, 10], [9, 10, 14]]⟩,
  ⟨[(7, 9)], 1, [35, 36], [[35, 36, 41]]⟩,
  ⟨[], 1, [2], [[1, 2, 36]]⟩,
  ⟨[(1, 9)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(4, 9)], 1, [31, 32], [[31, 32, 37]]⟩,
  ⟨[(1, 10)], 2, [30, 33], [[30, 31, 34], [33, 34, 35]]⟩,
  ⟨[(0, 9), (1, 10)], 2, [27, 29], [[28, 29, 45], [27, 28, 32]]⟩,
  ⟨[], 1, [25, 26], [[25, 26, 29]]⟩,
  ⟨[(3, 10)], 2, [22, 23], [[22, 24, 26], [23, 24, 47]]⟩,
  ⟨[(2, 11)], 1, [11, 16], [[11, 12, 16]]⟩,
  ⟨[(5, 11)], 2, [15, 19], [[15, 16, 18], [18, 19, 42]]⟩,
  ⟨[(2, 11)], 2, [17, 20], [[17, 19, 21], [20, 21, 23]]⟩,
  ⟨[(0, 4), (1, 6), (2, 8), (3, 7), (4, 5), (5, 8), (6, 11), (7, 12), (8, 10), (9, 12), (10, 12), (11, 12)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2320665161, 4681, 307399241, 559689, 8777, 137, 17992265, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [13], [], [], [20], [], [16], [], [], [], [16, 17], [], [4], [], [2, 4], [], [], [0], [], [0, 1], [], [], [5], [], [], [5, 7], [], [], [9], [], [10], [10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [9, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 23, 24, 25, 26, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 16, 17, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [2, 3, 4], [28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 23, 24, 25, 28], [5, 7, 8], [2, 3, 4, 23, 28], [0, 1, 6], [16, 17, 29], [0, 1, 2, 3, 4, 6, 23, 24, 28], [20, 21], [13, 18]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2043


open D2043
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2043
namespace Bench.D3420
namespace D3420
noncomputable def patch : Patch := ⟨14, 9, [(0, 1), (0, 13), (0, 21), (1, 2), (1, 17), (1, 18), (1, 21), (2, 3), (2, 17), (2, 19), (3, 4), (3, 19), (4, 5), (4, 16), (4, 19), (5, 6), (5, 16), (6, 7), (6, 14), (6, 16), (7, 8), (7, 14), (8, 9), (8, 14), (8, 15), (9, 10), (9, 15), (9, 20), (10, 11), (10, 20), (11, 12), (11, 20), (11, 22), (12, 13), (12, 22), (13, 21), (13, 22), (14, 15), (14, 16), (14, 17), (14, 18), (15, 18), (15, 20), (16, 17), (16, 19), (17, 18), (17, 19), (18, 20), (18, 21), (18, 22), (20, 22), (21, 22)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [31, 32, 50], [[31, 32, 50]]⟩,
  ⟨[(0, 2)], 1, [28, 29], [[28, 29, 31]]⟩,
  ⟨[], 1, [25, 27], [[25, 27, 29]]⟩,
  ⟨[], 1, [26, 42], [[26, 27, 42]]⟩,
  ⟨[(0, 4)], 2, [41, 49], [[47, 49, 50], [41, 42, 47]]⟩,
  ⟨[(4, 5)], 1, [37, 40], [[37, 40, 41]]⟩,
  ⟨[], 1, [39, 45], [[39, 40, 45]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 45]]⟩,
  ⟨[(4, 7)], 2, [6, 51], [[5, 6, 48], [48, 49, 51]]⟩,
  ⟨[(6, 8)], 1, [38, 43], [[38, 39, 43]]⟩,
  ⟨[(4, 9)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(4, 9)], 2, [9, 44], [[8, 9, 46], [43, 44, 46]]⟩,
  ⟨[(7, 10)], 1, [0, 2], [[0, 2, 6]]⟩,
  ⟨[], 1, [35], [[1, 2, 35]]⟩,
  ⟨[(6, 10)], 2, [36], [[35, 36, 51]]⟩,
  ⟨[(1, 9)], 2, [30, 33], [[33, 34, 36], [30, 32, 34]]⟩,
  ⟨[(0, 9), (5, 10)], 2, [22, 23], [[23, 24, 37], [22, 24, 26]]⟩,
  ⟨[], 1, [20, 21], [[20, 21, 23]]⟩,
  ⟨[(8, 10)], 2, [17, 19], [[17, 18, 21], [18, 19, 38]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 19]]⟩,
  ⟨[(7, 11)], 2, [12, 14], [[12, 13, 16], [13, 14, 44]]⟩,
  ⟨[(1, 11)], 2, [7, 10], [[10, 11, 14], [7, 9, 11]]⟩,
  ⟨[(0, 6), (1, 4), (2, 11), (3, 12), (5, 7), (6, 10), (7, 8), (8, 9), (9, 12), (10, 11)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[300169, 17994889, 9353, 17, 33, 521, 139629705, 4, 4602369161],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [14], [], [17], [], [], [1], [], [], [0, 1], [], [2], [], [], [2, 4], [], [5], [], [5, 7], [], [], [9], [], [], [27], [], [27, 28], [], [], [11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [10, 11], [5, 7, 8], [2, 4, 6], [0, 1, 2, 3, 4, 6, 15, 16, 17, 18], [0, 1, 2, 3, 4, 6, 15, 16, 17, 18, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 15, 16, 17, 18, 21, 22, 23], [9, 26], [0, 1, 3, 15, 16, 17], [0, 1, 3], [21], [15, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 18, 21, 22, 23, 25, 26], [14, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29], [27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3420


open D3420
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3420
noncomputable def D0610seed1_0 := weave 21 Bench.D0610.init Bench.D0927.init
noncomputable def D0610seed1_1 := weave 21 Bench.D2043.init Bench.D3420.init
noncomputable def D0610seed2_0 := weave 22 D0610seed1_0 D0610seed1_1
theorem D0610v0 : Verified Wide14x2.dims Wide14x2.wires D0610seed2_0 0 D0610seed2_0 := start _ _ _
def D0610x6 := expandRows Wide14x2.dims (snapshot% (compressRows Wide14x2.dims (Probe.Feasible.step Wide14x2.dims Wide14x2.wires (Probe.Feasible.step Wide14x2.dims Wide14x2.wires (Probe.Feasible.step Wide14x2.dims Wide14x2.wires (Probe.Feasible.step Wide14x2.dims Wide14x2.wires (Probe.Feasible.step Wide14x2.dims Wide14x2.wires (Probe.Feasible.step Wide14x2.dims Wide14x2.wires (weave 22 (weave 21 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [4, 6, 43], [[4, 6, 43]]⟩,
  ⟨[], 1, [41, 48], [[41, 43, 48]]⟩,
  ⟨[(2, 3)], 1, [39, 44], [[39, 41, 44]]⟩,
  ⟨[(0, 4)], 1, [5, 40], [[4, 5, 40]]⟩,
  ⟨[(3, 4)], 2, [46, 47], [[39, 42, 46], [40, 42, 47]]⟩,
  ⟨[(4, 5)], 1, [45, 49], [[45, 46, 49]]⟩,
  ⟨[], 1, [50, 51], [[49, 50, 51]]⟩,
  ⟨[], 1, [16, 17], [[16, 17, 51]]⟩,
  ⟨[(4, 8)], 2, [15, 37], [[37, 38, 47], [15, 16, 38]]⟩,
  ⟨[(2, 8)], 1, [35, 36], [[35, 36, 48]]⟩,
  ⟨[], 1, [2], [[1, 2, 36]]⟩,
  ⟨[(1, 8)], 2, [0], [[0, 2, 6]]⟩,
  ⟨[(0, 8)], 1, [31, 32], [[31, 32, 44]]⟩,
  ⟨[(8, 9)], 1, [28, 29], [[28, 29, 31]]⟩,
  ⟨[(5, 9)], 2, [25, 27], [[25, 26, 29], [26, 27, 45]]⟩,
  ⟨[(1, 9), (8, 10)], 2, [30, 33], [[33, 34, 35], [30, 32, 34]]⟩,
  ⟨[(6, 10)], 1, [21, 22], [[21, 22, 50]]⟩,
  ⟨[(8, 11)], 2, [20, 23], [[20, 21, 24], [23, 24, 27]]⟩,
  ⟨[(4, 10), (8, 11)], 2, [14, 18], [[18, 19, 22], [14, 17, 19]]⟩,
  ⟨[(2, 11)], 1, [10, 11], [[10, 11, 37]]⟩,
  ⟨[(3, 11)], 2, [3, 7], [[3, 5, 8], [7, 8, 11]]⟩,
  ⟨[(3, 11), (7, 12)], 2, [9, 12], [[12, 13, 15], [9, 10, 13]]⟩,
  ⟨[(1, 3), (2, 7), (3, 11), (4, 12), (5, 10), (6, 7), (7, 12), (9, 11)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [35, 36, 50], [[35, 36, 50]]⟩,
  ⟨[(0, 2)], 1, [33, 34], [[33, 34, 35]]⟩,
  ⟨[(0, 3)], 1, [44, 45], [[44, 45, 50]]⟩,
  ⟨[(0, 4)], 2, [29, 31], [[29, 32, 34], [31, 32, 44]]⟩,
  ⟨[(1, 4)], 1, [2], [[1, 2, 36]]⟩,
  ⟨[], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 51], [[4, 5, 51]]⟩,
  ⟨[(0, 5)], 2, [42, 47], [[42, 45, 49], [47, 49, 51]]⟩,
  ⟨[(5, 6)], 1, [43, 46], [[42, 43, 46]]⟩,
  ⟨[(1, 7)], 2, [30, 38], [[30, 31, 37], [37, 38, 43]]⟩,
  ⟨[(5, 7)], 1, [9, 10], [[9, 10, 47]]⟩,
  ⟨[(0, 7)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(5, 8)], 1, [25, 26], [[25, 26, 38]]⟩,
  ⟨[(6, 9)], 2, [24, 27], [[24, 25, 28], [27, 28, 30]]⟩,
  ⟨[(0, 9)], 1, [11, 48], [[9, 11, 48]]⟩,
  ⟨[(1, 9)], 2, [40, 41], [[39, 40, 46], [39, 41, 48]]⟩,
  ⟨[(9, 10)], 1, [20, 21], [[20, 21, 40]]⟩,
  ⟨[(6, 10)], 2, [19, 22], [[19, 21, 23], [22, 23, 26]]⟩,
  ⟨[(6, 11)], 1, [17, 18], [[17, 18, 20]]⟩,
  ⟨[(9, 11)], 2, [14, 16], [[14, 15, 18], [15, 16, 41]]⟩,
  ⟨[(1, 11)], 2, [8, 12], [[12, 13, 16], [8, 11, 13]]⟩,
  ⟨[(0, 4), (1, 7), (2, 5), (3, 11), (4, 12), (5, 7), (6, 9), (7, 10), (8, 9), (10, 12)], 0, [], []⟩] cnv)) (weave 21 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [13, 14, 48], [[13, 14, 48]]⟩,
  ⟨[(0, 2)], 1, [12, 43], [[12, 13, 43]]⟩,
  ⟨[(0, 3)], 1, [38, 39], [[38, 39, 48]]⟩,
  ⟨[(3, 4)], 1, [37, 44], [[37, 38, 44]]⟩,
  ⟨[], 1, [45, 49], [[44, 45, 49]]⟩,
  ⟨[(0, 5)], 2, [42, 47], [[42, 43, 46], [46, 47, 49]]⟩,
  ⟨[(3, 6)], 1, [40, 50], [[39, 40, 50]]⟩,
  ⟨[], 1, [7, 8], [[7, 8, 50]]⟩,
  ⟨[], 1, [3, 4], [[3, 4, 8]]⟩,
  ⟨[(6, 8)], 2, [5, 41], [[4, 5, 51], [40, 41, 51]]⟩,
  ⟨[(1, 8), (7, 9)], 2, [6, 9], [[6, 7, 10], [9, 10, 14]]⟩,
  ⟨[(7, 9)], 1, [35, 36], [[35, 36, 41]]⟩,
  ⟨[], 1, [2], [[1, 2, 36]]⟩,
  ⟨[(1, 9)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(4, 9)], 1, [31, 32], [[31, 32, 37]]⟩,
  ⟨[(1, 10)], 2, [30, 33], [[30, 31, 34], [33, 34, 35]]⟩,
  ⟨[(0, 9), (1, 10)], 2, [27, 29], [[28, 29, 45], [27, 28, 32]]⟩,
  ⟨[], 1, [25, 26], [[25, 26, 29]]⟩,
  ⟨[(3, 10)], 2, [22, 23], [[22, 24, 26], [23, 24, 47]]⟩,
  ⟨[(2, 11)], 1, [11, 16], [[11, 12, 16]]⟩,
  ⟨[(5, 11)], 2, [15, 19], [[15, 16, 18], [18, 19, 42]]⟩,
  ⟨[(2, 11)], 2, [17, 20], [[17, 19, 21], [20, 21, 23]]⟩,
  ⟨[(0, 4), (1, 6), (2, 8), (3, 7), (4, 5), (5, 8), (6, 11), (7, 12), (8, 10), (9, 12), (10, 12), (11, 12)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [31, 32, 50], [[31, 32, 50]]⟩,
  ⟨[(0, 2)], 1, [28, 29], [[28, 29, 31]]⟩,
  ⟨[], 1, [25, 27], [[25, 27, 29]]⟩,
  ⟨[], 1, [26, 42], [[26, 27, 42]]⟩,
  ⟨[(0, 4)], 2, [41, 49], [[47, 49, 50], [41, 42, 47]]⟩,
  ⟨[(4, 5)], 1, [37, 40], [[37, 40, 41]]⟩,
  ⟨[], 1, [39, 45], [[39, 40, 45]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 45]]⟩,
  ⟨[(4, 7)], 2, [6, 51], [[5, 6, 48], [48, 49, 51]]⟩,
  ⟨[(6, 8)], 1, [38, 43], [[38, 39, 43]]⟩,
  ⟨[(4, 9)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(4, 9)], 2, [9, 44], [[8, 9, 46], [43, 44, 46]]⟩,
  ⟨[(7, 10)], 1, [0, 2], [[0, 2, 6]]⟩,
  ⟨[], 1, [35], [[1, 2, 35]]⟩,
  ⟨[(6, 10)], 2, [36], [[35, 36, 51]]⟩,
  ⟨[(1, 9)], 2, [30, 33], [[33, 34, 36], [30, 32, 34]]⟩,
  ⟨[(0, 9), (5, 10)], 2, [22, 23], [[23, 24, 37], [22, 24, 26]]⟩,
  ⟨[], 1, [20, 21], [[20, 21, 23]]⟩,
  ⟨[(8, 10)], 2, [17, 19], [[17, 18, 21], [18, 19, 38]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 19]]⟩,
  ⟨[(7, 11)], 2, [12, 14], [[12, 13, 16], [13, 14, 44]]⟩,
  ⟨[(1, 11)], 2, [7, 10], [[10, 11, 14], [7, 9, 11]]⟩,
  ⟨[(0, 6), (1, 4), (2, 11), (3, 12), (5, 7), (6, 10), (7, 8), (8, 9), (9, 12), (10, 11)], 0, [], []⟩] cnv)))))))))))
theorem D0610ck6 : checkChunk Wide14x2.dims Wide14x2.wires D0610x6 6 D0610seed2_0 = true := by decide +kernel
theorem D0610v6 : Verified Wide14x2.dims Wide14x2.wires D0610seed2_0 6 D0610x6 := chunk_verified (n:=6) Wide14x2.good Wide14x2.perm D0610v0 D0610ck6
def D0610x12 := expandRows Wide14x2.dims (snapshot% (compressRows Wide14x2.dims (Probe.Feasible.step Wide14x2.dims Wide14x2.wires (Probe.Feasible.step Wide14x2.dims Wide14x2.wires (Probe.Feasible.step Wide14x2.dims Wide14x2.wires (Probe.Feasible.step Wide14x2.dims Wide14x2.wires (Probe.Feasible.step Wide14x2.dims Wide14x2.wires (Probe.Feasible.step Wide14x2.dims Wide14x2.wires D0610x6))))))))
theorem D0610ck12 : checkChunk Wide14x2.dims Wide14x2.wires D0610x12 6 D0610x6 = true := by decide +kernel
theorem D0610v12 : Verified Wide14x2.dims Wide14x2.wires D0610seed2_0 12 D0610x12 := chunk_verified (n:=6) Wide14x2.good Wide14x2.perm D0610v6 D0610ck12
def D0610x18 := expandRows Wide14x2.dims (snapshot% (compressRows Wide14x2.dims (Probe.Feasible.step Wide14x2.dims Wide14x2.wires (Probe.Feasible.step Wide14x2.dims Wide14x2.wires (Probe.Feasible.step Wide14x2.dims Wide14x2.wires (Probe.Feasible.step Wide14x2.dims Wide14x2.wires (Probe.Feasible.step Wide14x2.dims Wide14x2.wires (Probe.Feasible.step Wide14x2.dims Wide14x2.wires D0610x12))))))))
theorem D0610ck18 : checkChunk Wide14x2.dims Wide14x2.wires D0610x18 6 D0610x12 = true := by decide +kernel
theorem D0610v18 : Verified Wide14x2.dims Wide14x2.wires D0610seed2_0 18 D0610x18 := chunk_verified (n:=6) Wide14x2.good Wide14x2.perm D0610v12 D0610ck18
theorem D0610ck19 : checkChunk Wide14x2.dims Wide14x2.wires (validMask Wide14x2.dims) 1 D0610x18 = true := by decide +kernel
theorem D0610v19 : Verified Wide14x2.dims Wide14x2.wires D0610seed2_0 19 (validMask Wide14x2.dims) := chunk_verified (n:=1) Wide14x2.good Wide14x2.perm D0610v18 D0610ck19
theorem D0610split2_0 : Full Wide14x1.dims Wide14x1.wires D0610seed1_0 19 ∧ Full Wide14x1.dims Wide14x1.wires D0610seed1_1 19 :=
  split_batch (n:=22) Wide14x1.good Wide14x2.good Wide14x2.mapped rfl D0610v19
theorem D0610split1_0 : Full gs net Bench.D0610.init 19 ∧ Full gs net Bench.D0927.init 19 :=
  split_batch (n:=21) routing.layout Wide14x1.good Wide14x1.mapped rfl D0610split2_0.1
theorem D0610split1_1 : Full gs net Bench.D2043.init 19 ∧ Full gs net Bench.D3420.init 19 :=
  split_batch (n:=21) routing.layout Wide14x1.good Wide14x1.mapped rfl D0610split2_0.2
theorem Bench.D0610.result : Certified Bench.D0610.D0610.patch 19 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0610.program_ok routing D0610split1_0.1
#print axioms Bench.D0610.result
theorem Bench.D0927.result : Certified Bench.D0927.D0927.patch 19 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0927.program_ok routing D0610split1_0.2
#print axioms Bench.D0927.result
theorem Bench.D2043.result : Certified Bench.D2043.D2043.patch 19 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2043.program_ok routing D0610split1_1.1
#print axioms Bench.D2043.result
theorem Bench.D3420.result : Certified Bench.D3420.D3420.patch 19 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3420.program_ok routing D0610split1_1.2
#print axioms Bench.D3420.result
