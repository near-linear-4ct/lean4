import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D0859
namespace D0859
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 14), (1, 21), (2, 3), (2, 12), (2, 14), (3, 4), (3, 12), (4, 5), (4, 12), (4, 19), (5, 6), (5, 19), (6, 7), (6, 13), (6, 19), (7, 8), (7, 13), (7, 20), (8, 9), (8, 20), (9, 10), (9, 16), (9, 17), (9, 18), (9, 20), (10, 11), (10, 18), (11, 18), (11, 21), (12, 13), (12, 14), (12, 15), (12, 19), (13, 15), (13, 17), (13, 19), (13, 20), (14, 15), (14, 16), (14, 18), (14, 21), (15, 16), (15, 17), (16, 17), (16, 18), (17, 20), (18, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [24, 27, 30], [[24, 27, 30]]⟩,
  ⟨[(1, 2)], 1, [25, 48], [[25, 27, 48]]⟩,
  ⟨[], 1, [42, 43], [[42, 43, 48]]⟩,
  ⟨[(1, 4)], 1, [29, 31], [[29, 30, 31]]⟩,
  ⟨[(1, 4)], 2, [32, 44], [[43, 44, 50], [31, 32, 50]]⟩,
  ⟨[(2, 5)], 1, [26, 47], [[25, 26, 47]]⟩,
  ⟨[(3, 5)], 2, [41, 46], [[45, 46, 47], [41, 42, 45]]⟩,
  ⟨[(5, 6)], 1, [34, 35], [[34, 35, 41]]⟩,
  ⟨[(5, 6)], 2, [33, 38], [[33, 35, 37], [37, 38, 46]]⟩,
  ⟨[(3, 6)], 2, [28, 40], [[26, 28, 49], [38, 40, 49]]⟩,
  ⟨[(4, 7)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(2, 6)], 2, [0, 4], [[0, 2, 5], [4, 5, 44]]⟩,
  ⟨[(5, 6)], 2, [3, 7], [[7, 8, 34], [3, 4, 8]]⟩,
  ⟨[(2, 7)], 1, [22, 23], [[22, 23, 28]]⟩,
  ⟨[(4, 7)], 2, [19, 20], [[20, 21, 40], [19, 21, 23]]⟩,
  ⟨[(3, 8)], 1, [36, 39], [[33, 36, 39]]⟩,
  ⟨[(3, 8)], 2, [16, 18], [[16, 17, 20], [17, 18, 39]]⟩,
  ⟨[(2, 9)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(3, 9)], 2, [9, 13], [[9, 10, 12], [12, 13, 36]]⟩,
  ⟨[(2, 9)], 2, [11, 14], [[11, 13, 15], [14, 15, 18]]⟩,
  ⟨[(0, 5), (1, 6), (2, 3), (4, 9), (5, 10), (6, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 150089, 17, 34359738505, 38357577, 71912009, 139020873, 8777, 2181705, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [13], [], [], [12], [], [4], [], [2, 4], [], [], [0], [], [], [0, 1], [], [5], [], [], [9], [], [], [], [], [9, 10], [], [29], [26, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 6, 7], [11, 12], [], [2, 3, 4], [0, 1, 2, 3, 4, 6, 7, 18], [5, 8, 9, 10, 16, 17], [0, 1, 6], [5, 8], [11, 12, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28], [13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 17, 18, 19, 21, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 17, 18, 19], [23], [28], [9, 10, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0859


open D0859
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0859
namespace Bench.D0860
namespace D0860
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 16), (1, 18), (2, 3), (2, 16), (3, 4), (3, 16), (3, 17), (4, 5), (4, 14), (4, 17), (5, 6), (5, 14), (6, 7), (6, 14), (6, 15), (7, 8), (7, 15), (8, 9), (8, 13), (8, 15), (9, 10), (9, 13), (10, 11), (10, 12), (10, 13), (10, 20), (11, 18), (11, 19), (11, 20), (12, 13), (12, 15), (12, 20), (12, 21), (13, 15), (14, 15), (14, 17), (14, 19), (14, 21), (15, 21), (16, 17), (16, 18), (16, 19), (17, 19), (18, 19), (19, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [35, 36, 50], [[35, 36, 50]]⟩,
  ⟨[], 1, [48, 49], [[48, 49, 50]]⟩,
  ⟨[(1, 3)], 1, [34, 42], [[34, 36, 42]]⟩,
  ⟨[(1, 3)], 2, [38, 40], [[40, 41, 49], [38, 41, 42]]⟩,
  ⟨[(0, 4)], 1, [27, 29], [[27, 29, 35]]⟩,
  ⟨[(2, 4)], 2, [26, 31], [[31, 32, 48], [26, 29, 32]]⟩,
  ⟨[(1, 4), (2, 5)], 2, [28, 37], [[27, 28, 33], [33, 34, 37]]⟩,
  ⟨[(2, 5)], 1, [30, 47], [[30, 31, 47]]⟩,
  ⟨[(5, 6)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(5, 6)], 1, [44, 45], [[44, 45, 47]]⟩,
  ⟨[(5, 7)], 2, [0, 4], [[0, 2, 5], [4, 5, 44]]⟩,
  ⟨[(0, 6), (5, 7)], 2, [39, 43], [[39, 40, 46], [43, 45, 46]]⟩,
  ⟨[], 1, [9, 10], [[9, 10, 43]]⟩,
  ⟨[(6, 7)], 2, [8, 12], [[12, 13, 39], [8, 10, 13]]⟩,
  ⟨[], 1, [11, 15], [[11, 12, 15]]⟩,
  ⟨[(3, 8)], 2, [14, 18], [[14, 15, 17], [17, 18, 38]]⟩,
  ⟨[(5, 8), (6, 9)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(2, 9)], 1, [22, 23], [[22, 23, 37]]⟩,
  ⟨[(4, 10)], 2, [21, 24], [[21, 22, 25], [24, 25, 28]]⟩,
  ⟨[(4, 9), (6, 10)], 2, [16, 19], [[19, 20, 23], [16, 18, 20]]⟩,
  ⟨[(1, 8), (3, 7), (4, 7), (6, 9), (7, 10), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[153700681, 4802889, 4425, 280905, 17, 1097, 4, 2234075465, 556353865, 68873177417],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [15], [], [5], [], [5, 6], [], [], [], [11], [], [9], [], [7, 9], [], [], [1], [], [], [0, 1], [], [2], [], [], [2, 3], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [23], [2, 3, 20], [0, 1, 2, 3, 4, 20, 21], [24], [], [0, 1, 4], [7, 8, 9], [10, 11], [0, 1, 2, 3, 4, 7, 8, 9, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 7, 8, 9, 20, 21, 26, 27], [0, 1, 2, 3, 4, 20, 21, 27], [5, 6, 12], [15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 13, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [22, 23], [22, 23, 24, 28, 29], [24, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0860


open D0860
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0860
namespace Bench.D0861
namespace D0861
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 13), (1, 20), (1, 21), (2, 3), (2, 13), (3, 4), (3, 13), (3, 19), (4, 5), (4, 17), (4, 19), (5, 6), (5, 15), (5, 17), (6, 7), (6, 15), (7, 8), (7, 12), (7, 14), (7, 15), (8, 9), (8, 14), (9, 10), (9, 14), (9, 16), (10, 11), (10, 16), (11, 16), (11, 21), (12, 13), (12, 14), (12, 15), (12, 16), (12, 18), (12, 20), (13, 18), (13, 19), (13, 20), (14, 16), (15, 17), (15, 18), (16, 20), (16, 21), (17, 18), (17, 19), (18, 19), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [47, 48, 49], [[47, 48, 49]]⟩,
  ⟨[(1, 2)], 1, [13, 14], [[13, 14, 48]]⟩,
  ⟨[(0, 3)], 1, [43, 44], [[43, 44, 47]]⟩,
  ⟨[(2, 4)], 2, [12, 16], [[12, 13, 17], [16, 17, 43]]⟩,
  ⟨[(1, 4)], 1, [39, 40], [[39, 40, 49]]⟩,
  ⟨[(2, 5)], 2, [33, 35], [[33, 37, 39], [35, 37, 44]]⟩,
  ⟨[(0, 4), (2, 5)], 2, [9, 10], [[10, 11, 40], [9, 11, 14]]⟩,
  ⟨[(0, 5)], 1, [38, 41], [[33, 38, 41]]⟩,
  ⟨[(5, 6)], 1, [36, 45], [[36, 38, 45]]⟩,
  ⟨[(2, 7)], 1, [21, 23], [[21, 23, 35]]⟩,
  ⟨[(6, 8)], 2, [22, 42], [[21, 22, 34], [34, 36, 42]]⟩,
  ⟨[(5, 8)], 1, [4, 5], [[4, 5, 41]]⟩,
  ⟨[(0, 9)], 2, [3, 7], [[3, 4, 8], [7, 8, 10]]⟩,
  ⟨[(0, 8), (2, 9)], 2, [6, 46], [[5, 6, 50], [45, 46, 50]]⟩,
  ⟨[(1, 8), (6, 9)], 2, [15, 18], [[15, 16, 19], [18, 19, 23]]⟩,
  ⟨[(1, 9)], 1, [0, 2], [[0, 2, 6]]⟩,
  ⟨[], 1, [32], [[1, 2, 32]]⟩,
  ⟨[(6, 9)], 2, [31], [[31, 32, 46]]⟩,
  ⟨[(5, 9)], 1, [27, 28], [[27, 28, 42]]⟩,
  ⟨[(5, 9)], 2, [26, 29], [[26, 28, 30], [29, 30, 31]]⟩,
  ⟨[(5, 9), (7, 10)], 2, [20, 24], [[24, 25, 27], [20, 22, 25]]⟩,
  ⟨[(0, 6), (1, 6), (3, 4), (5, 8), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2396809, 17, 4493961, 70281, 286560905, 8841, 137441350281, 2185, 33, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [7], [], [12], [], [12, 13], [], [], [], [21], [], [], [25], [], [8], [], [], [], [8, 9], [], [1], [], [0, 1], [], [], [2], [2, 3], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [8, 9, 12, 13, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [15], [8, 9, 17], [0, 1, 4, 15, 16], [], [8, 9, 12, 13, 14, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [8, 9, 12, 13, 17, 20, 21, 23, 24, 25, 26, 27, 28, 29], [12, 13, 20], [14], [0, 1, 4], [25, 26], [8, 9, 17, 23], [0, 1, 4, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [8, 9, 17, 23, 25, 26, 27], [21, 28], [8, 9, 17, 21, 23, 25, 26, 27, 28, 29], [7, 10]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0861


open D0861
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0861
namespace Bench.D0862
namespace D0862
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 17), (1, 18), (2, 3), (2, 18), (3, 4), (3, 16), (3, 18), (4, 5), (4, 16), (5, 6), (5, 12), (5, 14), (5, 16), (6, 7), (6, 14), (7, 8), (7, 14), (7, 15), (8, 9), (8, 15), (9, 10), (9, 13), (9, 15), (10, 11), (10, 13), (10, 20), (11, 17), (11, 19), (11, 20), (12, 14), (12, 16), (12, 18), (12, 19), (13, 15), (13, 20), (13, 21), (14, 15), (14, 19), (14, 21), (15, 21), (16, 18), (17, 18), (17, 19), (18, 19), (19, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [38, 39, 50], [[38, 39, 50]]⟩,
  ⟨[(1, 2)], 1, [37, 43], [[37, 39, 43]]⟩,
  ⟨[(1, 3)], 1, [48, 49], [[48, 49, 50]]⟩,
  ⟨[(1, 3)], 2, [40, 41], [[40, 42, 43], [41, 42, 49]]⟩,
  ⟨[(1, 4)], 1, [31, 32], [[31, 32, 48]]⟩,
  ⟨[(4, 5)], 1, [30, 46], [[30, 31, 46]]⟩,
  ⟨[], 1, [45, 47], [[45, 46, 47]]⟩,
  ⟨[(1, 6)], 2, [33, 35], [[35, 36, 47], [33, 36, 41]]⟩,
  ⟨[(0, 6), (4, 7)], 2, [27, 28], [[27, 29, 32], [28, 29, 38]]⟩,
  ⟨[(5, 7)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(1, 6)], 2, [0, 5], [[0, 2, 4], [4, 5, 45]]⟩,
  ⟨[(4, 7)], 1, [34, 44], [[34, 35, 44]]⟩,
  ⟨[(0, 8)], 2, [15, 16], [[14, 15, 33], [14, 16, 34]]⟩,
  ⟨[], 1, [11, 12], [[11, 12, 16]]⟩,
  ⟨[(0, 8)], 2, [8, 10], [[8, 9, 12], [9, 10, 44]]⟩,
  ⟨[(4, 8)], 2, [3, 6], [[3, 5, 7], [6, 7, 10]]⟩,
  ⟨[(2, 8), (5, 9)], 2, [24, 26], [[25, 26, 37], [24, 25, 28]]⟩,
  ⟨[], 1, [22, 23], [[22, 23, 26]]⟩,
  ⟨[(3, 9)], 2, [19, 20], [[19, 21, 23], [20, 21, 40]]⟩,
  ⟨[(7, 9)], 2, [13, 17], [[17, 18, 20], [13, 15, 18]]⟩,
  ⟨[(0, 6), (1, 2), (2, 5), (3, 4), (4, 6), (5, 9), (6, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18761, 38414665, 35145, 2238793, 585, 4, 33, 2303338825, 558508361, 549794228553],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [15], [], [], [7], [], [], [7, 8], [], [9], [], [], [], [9, 11], [], [1], [], [0, 1], [], [], [2], [], [], [2, 4], [], [6], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [18], [12], [9, 11, 13], [7, 8, 9, 10, 11, 13, 14], [0, 1, 2, 3, 4, 5, 6, 12, 18, 19, 21, 24, 25, 26, 27, 28, 29], [2, 4, 5], [6, 19], [], [0, 1, 3], [0, 1, 2, 3, 4, 5, 6, 18, 19, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 25, 28], [2, 4, 5, 28], [7, 8, 10], [15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29], [18, 24], [6, 18, 19, 24, 27, 29], [6, 19, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0862


open D0862
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0862
namespace Bench.D0866
namespace D0866
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 17), (1, 21), (2, 3), (2, 17), (3, 4), (3, 15), (3, 17), (4, 5), (4, 13), (4, 15), (4, 16), (5, 6), (5, 13), (6, 7), (6, 13), (6, 20), (7, 8), (7, 19), (7, 20), (8, 9), (8, 18), (8, 19), (9, 10), (9, 12), (9, 18), (10, 11), (10, 12), (11, 12), (11, 21), (12, 18), (12, 21), (13, 16), (13, 20), (14, 15), (14, 16), (14, 17), (14, 18), (14, 21), (15, 16), (15, 17), (16, 18), (16, 19), (16, 20), (17, 21), (18, 19), (18, 21), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [13, 14, 42], [[13, 14, 42]]⟩,
  ⟨[], 1, [37, 38], [[37, 38, 42]]⟩,
  ⟨[(2, 3)], 1, [39, 43], [[37, 39, 43]]⟩,
  ⟨[(0, 3)], 2, [8, 10], [[8, 9, 13], [9, 10, 43]]⟩,
  ⟨[(1, 4)], 1, [12, 35], [[12, 14, 35]]⟩,
  ⟨[], 1, [36, 46], [[35, 36, 46]]⟩,
  ⟨[(5, 6)], 1, [18, 19], [[18, 19, 36]]⟩,
  ⟨[(4, 7)], 2, [11, 15], [[15, 16, 18], [11, 12, 16]]⟩,
  ⟨[(5, 7)], 1, [45, 50], [[45, 46, 50]]⟩,
  ⟨[(2, 8)], 2, [40, 48], [[44, 45, 48], [38, 40, 44]]⟩,
  ⟨[(2, 7), (4, 8)], 2, [17, 21], [[17, 19, 22], [21, 22, 50]]⟩,
  ⟨[(0, 7), (2, 8)], 2, [47, 49], [[39, 41, 47], [40, 41, 49]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 49]]⟩,
  ⟨[(8, 9)], 1, [27, 28], [[27, 28, 33]]⟩,
  ⟨[(4, 9)], 2, [23, 25], [[24, 25, 48], [23, 24, 28]]⟩,
  ⟨[(2, 9)], 2, [20], [[20, 21, 25]]⟩,
  ⟨[(7, 9)], 1, [4, 5], [[4, 5, 47]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [32], [[1, 2, 32]]⟩,
  ⟨[(8, 10)], 2, [31], [[31, 32, 34]]⟩,
  ⟨[(1, 10)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(1, 9), (4, 10)], 2, [26, 29], [[29, 30, 31], [26, 27, 30]]⟩,
  ⟨[(0, 8), (2, 4), (4, 6), (6, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[143821129, 4425, 137438954057, 585, 16713, 17, 17992009, 2263369, 559433, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [6], [], [3], [], [], [2, 3], [], [], [25], [], [], [21], [], [20, 21], [], [], [], [15], [], [], [8], [], [], [10], [], [1], [0, 1], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [10, 11], [2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [24], [20, 21, 22], [], [25, 28, 29], [2, 3, 26, 27], [8, 9, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29], [2, 3, 6, 7, 13, 26, 27], [25, 29], [2, 3, 26], [8, 9, 15, 16, 17, 19, 20, 21, 22, 23, 24], [15, 16, 19, 20, 21, 22, 23, 24], [20, 21, 22, 23, 24], [6, 7], [8, 9], [2, 3, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [15, 16]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0866


open D0866
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0866
namespace Bench.D0867
namespace D0867
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 19), (1, 21), (2, 3), (2, 19), (3, 4), (3, 13), (3, 19), (4, 5), (4, 13), (4, 14), (4, 15), (5, 6), (5, 15), (5, 16), (6, 7), (6, 16), (6, 18), (7, 8), (7, 18), (8, 9), (8, 17), (8, 18), (9, 10), (9, 17), (10, 11), (10, 17), (10, 20), (11, 20), (11, 21), (12, 14), (12, 15), (12, 16), (12, 18), (12, 20), (13, 14), (13, 19), (13, 21), (14, 15), (14, 20), (14, 21), (15, 16), (16, 18), (17, 18), (17, 20), (18, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [42, 43, 50], [[42, 43, 50]]⟩,
  ⟨[(1, 2)], 1, [38, 40], [[38, 40, 43]]⟩,
  ⟨[(2, 3)], 1, [12, 13], [[12, 13, 38]]⟩,
  ⟨[(0, 4)], 1, [33, 37], [[33, 37, 42]]⟩,
  ⟨[(0, 5)], 2, [14, 34], [[33, 34, 41], [13, 14, 41]]⟩,
  ⟨[], 1, [35, 44], [[34, 35, 44]]⟩,
  ⟨[(0, 6)], 2, [45, 48], [[35, 36, 45], [36, 37, 48]]⟩,
  ⟨[(3, 6)], 1, [8, 9], [[8, 9, 12]]⟩,
  ⟨[(2, 6)], 2, [10, 49], [[9, 10, 39], [39, 40, 49]]⟩,
  ⟨[(1, 7)], 1, [31, 32], [[31, 32, 50]]⟩,
  ⟨[], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(1, 7)], 2, [0, 4], [[0, 2, 5], [4, 5, 49]]⟩,
  ⟨[(1, 8)], 1, [28, 30], [[28, 30, 31]]⟩,
  ⟨[(3, 8)], 2, [29, 46], [[29, 30, 47], [46, 47, 48]]⟩,
  ⟨[(0, 8), (4, 9)], 2, [11, 17], [[16, 17, 44], [11, 14, 16]]⟩,
  ⟨[(1, 8), (6, 9)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(5, 8), (6, 9)], 2, [15, 20], [[15, 17, 19], [19, 20, 45]]⟩,
  ⟨[], 1, [18, 22], [[18, 20, 22]]⟩,
  ⟨[(4, 9)], 2, [21, 24], [[24, 25, 46], [21, 22, 25]]⟩,
  ⟨[(0, 9)], 2, [23, 26], [[26, 27, 29], [23, 24, 27]]⟩,
  ⟨[(0, 7), (1, 5), (2, 6), (3, 6), (4, 5), (5, 8), (6, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[8589943113, 585, 8521, 16713, 133449, 19171657, 1083721, 17, 1151633737, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [14], [], [7], [], [], [7, 8], [], [20], [], [], [], [10], [], [], [5], [], [], [4], [], [], [3, 4], [], [1], [], [0, 1], [], [13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [24, 25], [9, 10, 23, 24, 25], [5, 6, 9, 10, 21, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 21, 22, 23, 24, 25], [20, 27], [7, 8, 18], [7, 8, 14, 15, 18, 19], [25], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 21, 22, 23, 24, 25, 26], [7, 8, 14, 15, 18, 19, 20, 27, 28], [9, 10], [5, 6], [2, 3, 4], [0, 1, 11], [0, 1, 2, 3, 4, 11, 12], [14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0867


open D0867
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0867
namespace Bench.D0868
namespace D0868
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 13), (1, 18), (2, 3), (2, 13), (3, 4), (3, 13), (3, 17), (4, 5), (4, 14), (4, 17), (5, 6), (5, 14), (6, 7), (6, 14), (6, 15), (6, 16), (7, 8), (7, 15), (8, 9), (8, 12), (8, 15), (9, 10), (9, 12), (10, 11), (10, 12), (10, 20), (10, 21), (11, 18), (11, 21), (12, 15), (12, 16), (12, 20), (13, 17), (13, 18), (14, 16), (14, 17), (15, 16), (16, 17), (16, 19), (16, 20), (17, 18), (17, 19), (18, 19), (18, 21), (19, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [42, 43, 48], [[42, 43, 48]]⟩,
  ⟨[], 1, [49, 50], [[48, 49, 50]]⟩,
  ⟨[(0, 3)], 1, [41, 45], [[41, 42, 45]]⟩,
  ⟨[(2, 3)], 2, [44, 47], [[44, 45, 46], [46, 47, 49]]⟩,
  ⟨[(3, 4)], 1, [36, 37], [[36, 37, 44]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 37]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(3, 6)], 2, [32], [[31, 32, 47]]⟩,
  ⟨[(1, 6)], 1, [34, 35], [[34, 35, 43]]⟩,
  ⟨[(0, 6)], 2, [28, 30], [[28, 29, 35], [29, 30, 50]]⟩,
  ⟨[(4, 7)], 1, [9, 10], [[9, 10, 36]]⟩,
  ⟨[(5, 8)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(5, 8)], 1, [8, 13], [[8, 10, 13]]⟩,
  ⟨[(2, 8)], 2, [12, 38], [[12, 13, 39], [38, 39, 41]]⟩,
  ⟨[(1, 8), (4, 9)], 2, [27], [[27, 30, 32]]⟩,
  ⟨[(4, 8)], 1, [17, 19], [[17, 19, 38]]⟩,
  ⟨[(0, 8)], 2, [18, 33], [[33, 34, 40], [18, 19, 40]]⟩,
  ⟨[(0, 8), (1, 9)], 2, [11, 14], [[11, 12, 15], [14, 15, 17]]⟩,
  ⟨[(1, 9)], 1, [23, 24], [[23, 24, 33]]⟩,
  ⟨[(0, 9)], 2, [16, 20], [[20, 21, 24], [16, 18, 21]]⟩,
  ⟨[(0, 9), (6, 10)], 2, [22, 25], [[22, 23, 26], [25, 26, 28]]⟩,
  ⟨[(0, 3), (1, 7), (2, 5), (3, 5), (4, 8), (5, 7), (6, 7), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9521481, 17, 4425, 280905, 543049, 1097, 4, 4398047054153, 575752521, 1112623433],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [22], [], [14], [], [14, 15], [], [], [], [13], [], [5], [], [5, 6], [], [], [], [3], [], [], [2, 3], [], [0], [], [0, 1], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29], [10], [2, 3, 4], [2, 3, 4, 7, 8], [0, 1, 17], [14, 15, 16], [22, 23], [5, 6, 9], [11, 13], [8], [5, 6, 9, 11, 12, 13], [], [0, 1, 2, 3, 4, 7, 8, 17, 19], [14, 15, 16, 22, 23, 24], [5, 6, 9, 11, 12, 13, 27], [5, 6, 9, 11, 12, 13, 14, 15, 16, 22, 23, 24, 25, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 7, 8, 17, 19, 29], [0, 1, 2, 3, 4, 7, 8, 17, 18, 19, 28, 29], [18]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0868


open D0868
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0868
namespace Bench.D0896
namespace D0896
noncomputable def patch : Patch := ⟨12, 11, [(0, 1), (0, 11), (0, 15), (1, 2), (1, 13), (1, 15), (1, 22), (2, 3), (2, 13), (2, 16), (3, 4), (3, 16), (3, 19), (4, 5), (4, 19), (4, 20), (5, 6), (5, 20), (6, 7), (6, 18), (6, 20), (6, 21), (7, 8), (7, 21), (8, 9), (8, 14), (8, 21), (9, 10), (9, 14), (9, 17), (10, 11), (10, 17), (11, 15), (11, 17), (12, 13), (12, 14), (12, 16), (12, 21), (12, 22), (13, 16), (13, 22), (14, 15), (14, 17), (14, 21), (14, 22), (15, 17), (15, 22), (16, 18), (16, 19), (16, 21), (18, 19), (18, 20), (18, 21), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [47, 48, 50], [[47, 48, 50]]⟩,
  ⟨[(0, 2)], 1, [49, 52], [[47, 49, 52]]⟩,
  ⟨[(0, 3)], 1, [51, 53], [[50, 51, 53]]⟩,
  ⟨[(0, 4)], 2, [20, 21], [[19, 21, 52], [19, 20, 51]]⟩,
  ⟨[(3, 4)], 1, [16, 17], [[16, 17, 20]]⟩,
  ⟨[(0, 4)], 2, [13, 14], [[14, 15, 53], [13, 15, 17]]⟩,
  ⟨[(1, 4)], 2, [10, 11], [[10, 12, 14], [11, 12, 48]]⟩,
  ⟨[], 1, [7, 9], [[7, 9, 11]]⟩,
  ⟨[(2, 6)], 1, [36, 37], [[36, 37, 49]]⟩,
  ⟨[(2, 7)], 2, [8, 34], [[8, 9, 39], [34, 36, 39]]⟩,
  ⟨[(2, 7)], 1, [35, 43], [[35, 37, 43]]⟩,
  ⟨[(2, 8)], 2, [40, 44], [[34, 38, 40], [35, 38, 44]]⟩,
  ⟨[(6, 8)], 2, [3, 6], [[3, 4, 8], [4, 6, 40]]⟩,
  ⟨[(6, 7)], 2, [5, 41], [[41, 44, 46], [5, 6, 46]]⟩,
  ⟨[], 1, [42, 45], [[41, 42, 45]]⟩,
  ⟨[], 1, [32, 33], [[32, 33, 45]]⟩,
  ⟨[(9, 10)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(7, 9)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(2, 9)], 1, [25, 26], [[25, 26, 43]]⟩,
  ⟨[(3, 9)], 2, [18, 22], [[22, 23, 26], [18, 21, 23]]⟩,
  ⟨[(7, 10)], 1, [30, 31], [[30, 31, 33]]⟩,
  ⟨[(8, 10)], 2, [27, 28], [[28, 29, 42], [27, 29, 31]]⟩,
  ⟨[(3, 10)], 2, [24], [[24, 25, 28]]⟩,
  ⟨[(0, 2), (1, 6), (2, 5), (3, 4), (4, 6), (6, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17179869201, 17, 38085769, 4, 521, 558179465, 599177, 4233, 33929, 2172041, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [], [], [], [7], [], [], [13], [], [], [21], [], [], [22], [], [], [25], [], [], [25, 26], [], [], [5], [], [], [4, 5], [], [0], [], [], [2], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [2, 3], [], [4, 5, 6, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [13, 18, 19], [13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [14, 15], [13, 18], [14], [4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [0, 1], [4, 5, 6], [4, 5, 6, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [0, 1, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [7, 12], [21, 22, 23, 24, 25, 26, 28, 29, 31], [21, 23], [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [22, 24, 25, 26, 28, 29], [25, 26, 28], [27], [22, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0896


open D0896
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0896
noncomputable def D0859seed1_0 := weave 18 Bench.D0859.init Bench.D0860.init
noncomputable def D0859seed1_1 := weave 18 Bench.D0861.init Bench.D0862.init
noncomputable def D0859seed1_2 := weave 18 Bench.D0866.init Bench.D0867.init
noncomputable def D0859seed1_3 := weave 18 Bench.D0868.init Bench.D0896.init
noncomputable def D0859seed2_0 := weave 19 D0859seed1_0 D0859seed1_1
noncomputable def D0859seed2_1 := weave 19 D0859seed1_2 D0859seed1_3
noncomputable def D0859seed3_0 := weave 20 D0859seed2_0 D0859seed2_1
theorem D0859v0 : Verified Wide12x3.dims Wide12x3.wires D0859seed3_0 0 D0859seed3_0 := start _ _ _
theorem D0859ck6 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 6 D0859seed3_0 = true := by decide +kernel
theorem D0859v6 : Verified Wide12x3.dims Wide12x3.wires D0859seed3_0 6 (validMask Wide12x3.dims) := chunk_verified (n:=6) Wide12x3.good Wide12x3.perm D0859v0 D0859ck6
theorem D0859split3_0 : Full Wide12x2.dims Wide12x2.wires D0859seed2_0 6 ∧ Full Wide12x2.dims Wide12x2.wires D0859seed2_1 6 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D0859v6
theorem D0859split2_0 : Full Wide12x1.dims Wide12x1.wires D0859seed1_0 6 ∧ Full Wide12x1.dims Wide12x1.wires D0859seed1_1 6 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0859split3_0.1
theorem D0859split2_1 : Full Wide12x1.dims Wide12x1.wires D0859seed1_2 6 ∧ Full Wide12x1.dims Wide12x1.wires D0859seed1_3 6 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0859split3_0.2
theorem D0859split1_0 : Full gs net Bench.D0859.init 6 ∧ Full gs net Bench.D0860.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0859split2_0.1
theorem D0859split1_1 : Full gs net Bench.D0861.init 6 ∧ Full gs net Bench.D0862.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0859split2_0.2
theorem D0859split1_2 : Full gs net Bench.D0866.init 6 ∧ Full gs net Bench.D0867.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0859split2_1.1
theorem D0859split1_3 : Full gs net Bench.D0868.init 6 ∧ Full gs net Bench.D0896.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0859split2_1.2
theorem Bench.D0859.result : Certified Bench.D0859.D0859.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0859.program_ok routing D0859split1_0.1
#print axioms Bench.D0859.result
theorem Bench.D0860.result : Certified Bench.D0860.D0860.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0860.program_ok routing D0859split1_0.2
#print axioms Bench.D0860.result
theorem Bench.D0861.result : Certified Bench.D0861.D0861.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0861.program_ok routing D0859split1_1.1
#print axioms Bench.D0861.result
theorem Bench.D0862.result : Certified Bench.D0862.D0862.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0862.program_ok routing D0859split1_1.2
#print axioms Bench.D0862.result
theorem Bench.D0866.result : Certified Bench.D0866.D0866.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0866.program_ok routing D0859split1_2.1
#print axioms Bench.D0866.result
theorem Bench.D0867.result : Certified Bench.D0867.D0867.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0867.program_ok routing D0859split1_2.2
#print axioms Bench.D0867.result
theorem Bench.D0868.result : Certified Bench.D0868.D0868.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0868.program_ok routing D0859split1_3.1
#print axioms Bench.D0868.result
theorem Bench.D0896.result : Certified Bench.D0896.D0896.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0896.program_ok routing D0859split1_3.2
#print axioms Bench.D0896.result
