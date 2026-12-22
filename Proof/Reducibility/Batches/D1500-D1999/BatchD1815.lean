import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D1815
namespace D1815
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 13), (1, 20), (2, 3), (2, 13), (3, 4), (3, 13), (3, 19), (4, 5), (4, 19), (5, 6), (5, 12), (5, 15), (5, 19), (6, 7), (6, 15), (6, 18), (7, 8), (7, 18), (8, 9), (8, 16), (8, 18), (9, 10), (9, 14), (9, 16), (10, 11), (10, 14), (10, 17), (11, 17), (11, 20), (12, 13), (12, 14), (12, 15), (12, 19), (13, 14), (13, 17), (13, 19), (13, 20), (14, 15), (14, 16), (14, 17), (15, 16), (15, 18), (16, 18), (17, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [38, 40, 47], [[38, 40, 47]]⟩,
  ⟨[(0, 2)], 1, [37, 43], [[37, 38, 43]]⟩,
  ⟨[], 1, [29, 30], [[29, 30, 43]]⟩,
  ⟨[(0, 3)], 2, [28, 32], [[28, 30, 31], [31, 32, 47]]⟩,
  ⟨[(2, 4)], 1, [33, 34], [[33, 34, 37]]⟩,
  ⟨[(4, 5)], 1, [36, 39], [[33, 36, 39]]⟩,
  ⟨[(4, 6)], 1, [35, 41], [[34, 35, 41]]⟩,
  ⟨[(5, 7)], 2, [15, 16], [[14, 16, 36], [14, 15, 35]]⟩,
  ⟨[(0, 7)], 1, [25, 26], [[25, 26, 29]]⟩,
  ⟨[(5, 7)], 2, [27, 44], [[41, 42, 44], [26, 27, 42]]⟩,
  ⟨[], 1, [45, 46], [[44, 45, 46]]⟩,
  ⟨[(6, 9)], 2, [13, 19], [[18, 19, 45], [13, 15, 18]]⟩,
  ⟨[(6, 8), (7, 9)], 2, [22, 24], [[23, 24, 46], [22, 23, 27]]⟩,
  ⟨[(2, 9)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(1, 8)], 2, [0, 4], [[0, 2, 5], [4, 5, 40]]⟩,
  ⟨[(2, 8), (7, 9)], 2, [17, 20], [[20, 21, 24], [17, 19, 21]]⟩,
  ⟨[(4, 9)], 1, [9, 10], [[9, 10, 39]]⟩,
  ⟨[(0, 9)], 2, [8, 11], [[8, 10, 12], [11, 12, 16]]⟩,
  ⟨[(0, 9), (7, 10)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(0, 2), (1, 9), (2, 10), (3, 10), (4, 7), (5, 6), (6, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18761, 17, 72493385, 35145, 9578825, 1112680777, 534857, 1097, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [7], [], [1], [], [0, 1], [], [], [2], [], [], [], [2, 3], [], [13], [], [], [6], [], [], [5, 6], [], [], [11], [], [17], [], [23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 18, 21], [5, 6, 10, 11, 12, 13, 14, 15, 16, 19, 20], [19], [2, 3, 18], [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26], [0, 1, 4], [7, 8], [5, 6, 10, 11, 12, 13, 14, 15, 16], [11, 16], [17, 25], [5, 6, 10, 12, 13, 14], [12, 13], [5, 6, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1815


open D1815
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1815
namespace Bench.D1817
namespace D1817
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 13), (1, 2), (1, 13), (1, 17), (2, 3), (2, 12), (2, 17), (3, 4), (3, 12), (3, 19), (4, 5), (4, 18), (4, 19), (5, 6), (5, 18), (6, 7), (6, 15), (6, 18), (7, 8), (7, 15), (7, 20), (8, 9), (8, 20), (9, 10), (9, 14), (9, 16), (9, 20), (10, 11), (10, 16), (11, 13), (11, 16), (12, 15), (12, 17), (12, 19), (13, 16), (13, 17), (14, 15), (14, 16), (14, 17), (14, 20), (15, 17), (15, 18), (15, 19), (15, 20), (16, 17), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [26, 27, 39], [[26, 27, 39]]⟩,
  ⟨[], 1, [40, 46], [[39, 40, 46]]⟩,
  ⟨[(2, 3)], 1, [38, 42], [[38, 40, 42]]⟩,
  ⟨[(0, 4)], 2, [28, 45], [[26, 28, 41], [38, 41, 45]]⟩,
  ⟨[(0, 4)], 1, [33, 34], [[33, 34, 42]]⟩,
  ⟨[], 1, [7, 8], [[7, 8, 34]]⟩,
  ⟨[(2, 6)], 1, [36, 37], [[36, 37, 46]]⟩,
  ⟨[(2, 6)], 2, [3, 4], [[4, 5, 37], [3, 5, 8]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 4]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(2, 7)], 2, [32], [[31, 32, 36]]⟩,
  ⟨[(1, 6)], 2, [25, 29], [[29, 30, 32], [25, 27, 30]]⟩,
  ⟨[(0, 7)], 1, [21, 22], [[21, 22, 45]]⟩,
  ⟨[(3, 7)], 2, [20, 23], [[20, 22, 24], [23, 24, 28]]⟩,
  ⟨[(4, 8)], 1, [35, 44], [[33, 35, 44]]⟩,
  ⟨[(5, 9)], 2, [6, 11], [[6, 7, 10], [10, 11, 35]]⟩,
  ⟨[(5, 9)], 1, [43, 47], [[43, 44, 47]]⟩,
  ⟨[(3, 10)], 2, [17, 19], [[18, 19, 43], [17, 18, 21]]⟩,
  ⟨[(3, 9), (5, 10)], 2, [9, 13], [[13, 14, 47], [9, 11, 14]]⟩,
  ⟨[(5, 9)], 2, [12, 15], [[15, 16, 19], [12, 13, 16]]⟩,
  ⟨[(0, 2), (2, 8), (3, 5), (4, 9), (5, 10), (6, 10), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 4, 76714569, 299593, 143823433, 33, 8777, 2121, 4362825],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [17], [], [], [], [19], [], [7], [], [], [], [3], [], [1], [], [], [0, 1], [], [5], [], [], [10], [], [], [], [10, 11], [], [14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [13, 14], [0, 1, 2, 3, 4, 6, 7, 8, 9], [19, 21], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [17, 18], [5, 10, 11, 12, 23, 24], [27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 19, 21, 22, 23, 24, 25], [10, 11, 23], [0, 1, 2, 3, 4, 6, 7, 8, 9, 19, 21, 22], [0, 1, 4], [0, 1, 2, 3, 4, 6], [5, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 19, 21, 22, 23, 24, 25, 26, 27], [2, 3]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1817


open D1817
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1817
namespace Bench.D1822
namespace D1822
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 16), (1, 20), (2, 3), (2, 14), (2, 16), (3, 4), (3, 14), (4, 5), (4, 12), (4, 14), (5, 6), (5, 12), (6, 7), (6, 12), (6, 13), (7, 8), (7, 13), (7, 19), (8, 9), (8, 19), (9, 10), (9, 17), (9, 19), (10, 11), (10, 15), (10, 17), (10, 18), (11, 15), (11, 20), (12, 13), (12, 14), (13, 14), (13, 17), (13, 18), (13, 19), (14, 15), (14, 16), (14, 18), (15, 16), (15, 18), (15, 20), (16, 20), (17, 18), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [36, 37, 46], [[36, 37, 46]]⟩,
  ⟨[], 1, [29, 30], [[29, 30, 46]]⟩,
  ⟨[(1, 3)], 1, [35, 41], [[35, 37, 41]]⟩,
  ⟨[(1, 3)], 2, [28, 39], [[39, 41, 43], [28, 30, 43]]⟩,
  ⟨[], 1, [40, 42], [[39, 40, 42]]⟩,
  ⟨[], 1, [44, 45], [[42, 44, 45]]⟩,
  ⟨[(3, 6)], 2, [27, 32], [[31, 32, 44], [27, 28, 31]]⟩,
  ⟨[(0, 6)], 1, [38, 47], [[36, 38, 47]]⟩,
  ⟨[(2, 6)], 2, [24, 26], [[25, 26, 47], [24, 25, 29]]⟩,
  ⟨[(0, 7)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(3, 6)], 2, [0, 4], [[0, 2, 5], [4, 5, 45]]⟩,
  ⟨[(1, 7)], 1, [33, 34], [[33, 34, 35]]⟩,
  ⟨[(7, 8)], 1, [17, 18], [[17, 18, 33]]⟩,
  ⟨[(2, 8)], 2, [16, 21], [[20, 21, 38], [16, 18, 20]]⟩,
  ⟨[(1, 8), (4, 9)], 2, [3, 7], [[3, 4, 8], [7, 8, 40]]⟩,
  ⟨[(7, 9)], 1, [12, 13], [[12, 13, 34]]⟩,
  ⟨[(2, 10)], 2, [11, 14], [[14, 15, 17], [11, 12, 15]]⟩,
  ⟨[(2, 9), (7, 10)], 2, [6, 9], [[9, 10, 13], [6, 7, 10]]⟩,
  ⟨[(0, 9), (4, 10)], 2, [19, 22], [[19, 21, 23], [22, 23, 26]]⟩,
  ⟨[(0, 6), (1, 8), (2, 6), (3, 4), (4, 6), (5, 7), (6, 8), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4681, 281161, 137, 290015817, 17, 38357577, 1095322185, 2181705, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [13], [], [], [7], [], [3], [], [], [2, 3], [], [5], [], [4, 5], [], [], [10], [], [], [0], [], [], [0, 1], [], [], [17], [], [20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [4, 5, 11], [2, 3, 6], [2, 3, 4, 5, 6, 11, 12], [0, 1, 9, 10, 16, 18], [0, 1, 9, 10, 16, 17, 18, 26, 27], [9, 10], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 16, 17, 18, 23, 24, 25, 26, 27], [7, 8], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 16, 17, 18, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 22, 23, 24, 25, 26, 27], [24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27], [13, 14], [17, 26], [0, 1, 16]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1822


open D1822
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1822
namespace Bench.D1823
namespace D1823
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 16), (1, 19), (2, 3), (2, 16), (3, 4), (3, 16), (3, 17), (4, 5), (4, 17), (4, 20), (5, 6), (5, 18), (5, 20), (6, 7), (6, 15), (6, 18), (7, 8), (7, 15), (8, 9), (8, 13), (8, 15), (9, 10), (9, 12), (9, 13), (10, 11), (10, 12), (10, 14), (11, 14), (11, 19), (12, 13), (12, 14), (12, 16), (12, 17), (12, 18), (12, 20), (13, 15), (13, 18), (14, 16), (14, 19), (15, 18), (16, 17), (16, 19), (17, 20), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [26, 27, 33], [[26, 27, 33]]⟩,
  ⟨[], 1, [37, 40], [[33, 37, 40]]⟩,
  ⟨[(1, 3)], 1, [22, 23], [[22, 23, 27]]⟩,
  ⟨[(1, 3)], 2, [24, 43], [[23, 24, 39], [39, 40, 43]]⟩,
  ⟨[], 1, [18, 19], [[18, 19, 43]]⟩,
  ⟨[], 1, [14, 15], [[14, 15, 19]]⟩,
  ⟨[(2, 5)], 2, [16, 38], [[15, 16, 47], [37, 38, 47]]⟩,
  ⟨[(3, 5), (4, 6)], 2, [17, 20], [[20, 21, 24], [17, 18, 21]]⟩,
  ⟨[(4, 6)], 1, [36, 46], [[36, 38, 46]]⟩,
  ⟨[(3, 6)], 2, [11, 12], [[12, 13, 46], [11, 13, 16]]⟩,
  ⟨[(0, 7)], 1, [25, 29], [[25, 26, 29]]⟩,
  ⟨[], 1, [30, 34], [[29, 30, 34]]⟩,
  ⟨[(3, 8)], 2, [41, 44], [[34, 35, 41], [35, 36, 44]]⟩,
  ⟨[(0, 8)], 2, [8, 9], [[8, 10, 12], [9, 10, 44]]⟩,
  ⟨[(0, 9)], 1, [42, 45], [[41, 42, 45]]⟩,
  ⟨[(3, 10)], 2, [28, 32], [[28, 30, 31], [31, 32, 42]]⟩,
  ⟨[], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(3, 9)], 2, [0, 4], [[4, 5, 45], [0, 2, 5]]⟩,
  ⟨[(0, 9)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(1, 9), (2, 10), (3, 8), (4, 6), (5, 10), (6, 10), (7, 10), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[72501577, 9587017, 1112688969, 280905, 17, 1097, 35145, 4, 8521],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [3], [], [0], [], [0, 1], [], [], [8], [], [], [], [15], [], [], [21], [], [18], [], [], [17, 18], [], [], [25], [], [13], [], [5], [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [25, 27], [12, 13], [0, 1, 8, 9, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [8, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [17, 18, 21, 22, 23, 24, 25, 26, 27], [15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [17, 18, 23], [17, 18, 21, 22, 23, 24], [0, 1, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [21, 22], [0, 1, 9], [2, 3], [8, 14], [15, 19]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1823


open D1823
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1823
namespace Bench.D1828
namespace D1828
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 13), (1, 20), (2, 3), (2, 13), (2, 16), (3, 4), (3, 16), (4, 5), (4, 16), (4, 17), (5, 6), (5, 17), (5, 18), (6, 7), (6, 14), (6, 18), (7, 8), (7, 14), (8, 9), (8, 14), (8, 19), (9, 10), (9, 12), (9, 15), (9, 19), (10, 11), (10, 15), (11, 15), (11, 20), (12, 13), (12, 15), (12, 18), (12, 19), (13, 15), (13, 16), (13, 17), (13, 18), (13, 20), (14, 18), (14, 19), (15, 20), (16, 17), (17, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [22, 24, 28], [[22, 24, 28]]⟩,
  ⟨[], 1, [26, 36], [[26, 28, 36]]⟩,
  ⟨[], 1, [35, 47], [[35, 36, 47]]⟩,
  ⟨[(1, 3)], 2, [23, 42], [[42, 43, 47], [23, 24, 43]]⟩,
  ⟨[(2, 4)], 1, [27, 34], [[26, 27, 34]]⟩,
  ⟨[(4, 5)], 1, [25, 30], [[25, 27, 30]]⟩,
  ⟨[], 1, [29, 31], [[29, 30, 31]]⟩,
  ⟨[], 1, [32, 44], [[31, 32, 44]]⟩,
  ⟨[(4, 7)], 2, [33, 41], [[37, 41, 44], [33, 34, 37]]⟩,
  ⟨[(1, 8)], 2, [40], [[33, 35, 40]]⟩,
  ⟨[(4, 7)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(1, 6)], 2, [0, 4], [[0, 2, 5], [4, 5, 41]]⟩,
  ⟨[], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[], 1, [8, 38], [[7, 8, 38]]⟩,
  ⟨[(4, 8)], 2, [45, 46], [[38, 39, 45], [39, 40, 46]]⟩,
  ⟨[(2, 9)], 1, [18, 19], [[18, 19, 42]]⟩,
  ⟨[(2, 9)], 2, [14, 15], [[14, 16, 19], [15, 16, 46]]⟩,
  ⟨[(8, 9)], 2, [11, 12], [[11, 13, 15], [12, 13, 45]]⟩,
  ⟨[(4, 9)], 2, [6, 9], [[6, 8, 10], [9, 10, 12]]⟩,
  ⟨[(2, 9), (3, 10)], 2, [17, 20], [[17, 18, 21], [20, 21, 23]]⟩,
  ⟨[(0, 6), (1, 7), (5, 8), (6, 9), (7, 10), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[72501833, 17, 281161, 139610697, 265, 8777, 68169, 17975881, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [13], [], [12], [], [], [2], [], [2, 3], [], [], [4], [], [], [], [6], [], [0], [], [0, 1], [], [], [], [], [27], [], [21], [20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 23, 24, 25, 26, 27], [22], [0, 1, 6, 8, 23, 24, 25, 26, 27], [26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 18, 22, 23, 24, 25, 26, 27], [11, 12], [2, 3, 5, 9, 11, 12], [2, 3, 4, 5, 7, 9, 10, 11, 12], [13, 14], [6, 8], [0, 1, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 22, 23, 24, 25, 26, 27], [2, 3, 5], [4, 7], [0, 1, 6, 8, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1828


open D1828
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1828
namespace Bench.D1830
namespace D1830
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 16), (1, 2), (1, 16), (1, 18), (1, 19), (2, 3), (2, 18), (2, 20), (3, 4), (3, 20), (4, 5), (4, 13), (4, 20), (5, 6), (5, 13), (6, 7), (6, 12), (6, 13), (7, 8), (7, 12), (8, 9), (8, 12), (8, 15), (8, 17), (9, 10), (9, 15), (10, 11), (10, 14), (10, 15), (11, 14), (11, 16), (12, 13), (12, 17), (13, 17), (13, 18), (13, 19), (13, 20), (14, 15), (14, 16), (14, 17), (15, 17), (16, 17), (16, 19), (17, 19), (18, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[], 1, [31, 40], [[31, 32, 40]]⟩,
  ⟨[], 1, [41, 43], [[40, 41, 43]]⟩,
  ⟨[], 1, [44, 45], [[43, 44, 45]]⟩,
  ⟨[(0, 4)], 2, [0, 6], [[4, 6, 44], [0, 2, 4]]⟩,
  ⟨[], 1, [5, 46], [[5, 6, 46]]⟩,
  ⟨[(0, 4)], 2, [35, 36], [[35, 37, 45], [36, 37, 46]]⟩,
  ⟨[(1, 5)], 1, [28, 29], [[28, 29, 31]]⟩,
  ⟨[(2, 5)], 2, [30, 42], [[29, 30, 39], [39, 41, 42]]⟩,
  ⟨[(1, 6)], 1, [38, 47], [[36, 38, 47]]⟩,
  ⟨[(0, 6)], 2, [3, 9], [[8, 9, 47], [3, 5, 8]]⟩,
  ⟨[], 1, [7, 11], [[7, 9, 11]]⟩,
  ⟨[(0, 7)], 2, [10, 13], [[13, 14, 38], [10, 11, 14]]⟩,
  ⟨[(1, 8)], 1, [24, 25], [[24, 25, 42]]⟩,
  ⟨[(5, 9)], 2, [22, 26], [[22, 24, 27], [26, 27, 30]]⟩,
  ⟨[(4, 8), (5, 9)], 2, [23, 33], [[33, 34, 35], [23, 25, 34]]⟩,
  ⟨[], 1, [18, 19], [[18, 19, 33]]⟩,
  ⟨[(1, 9)], 2, [12, 15], [[15, 16, 19], [12, 13, 16]]⟩,
  ⟨[(1, 9), (8, 10)], 2, [17, 20], [[20, 21, 23], [17, 18, 21]]⟩,
  ⟨[(0, 3), (1, 6), (2, 3), (3, 7), (4, 6), (5, 8), (6, 9), (7, 10), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[300169, 9353, 609391753, 17994889, 4, 34772105, 33, 65, 521],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [23], [], [], [], [14], [], [], [12], [], [], [11, 12], [], [3], [], [], [2, 3], [], [1], [], [0, 1], [], [], [], [7], [], [], [7, 8], [18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [2, 3, 4], [0, 1, 6], [0, 1, 2, 3, 4, 5, 6], [10, 11, 12, 13, 14, 15], [10, 11, 12, 13, 14, 15, 20, 21], [10, 11, 12], [7, 8, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25], [7, 8, 9, 16, 17], [9], [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24], [22, 23], [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 19, 20, 21], [21], [13, 14]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1830


open D1830
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1830
namespace Bench.D1831
namespace D1831
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 16), (1, 2), (1, 16), (1, 18), (1, 19), (2, 3), (2, 17), (2, 18), (3, 4), (3, 17), (3, 20), (4, 5), (4, 20), (5, 6), (5, 12), (5, 20), (6, 7), (6, 12), (7, 8), (7, 12), (7, 13), (8, 9), (8, 13), (8, 15), (9, 10), (9, 15), (10, 11), (10, 14), (10, 15), (11, 14), (11, 16), (12, 13), (12, 17), (12, 18), (12, 19), (12, 20), (13, 14), (13, 15), (13, 16), (13, 19), (14, 15), (14, 16), (16, 19), (17, 18), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[], 1, [31, 43], [[31, 32, 43]]⟩,
  ⟨[], 1, [38, 40], [[38, 40, 43]]⟩,
  ⟨[(0, 3)], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[(0, 3)], 2, [6, 41], [[40, 41, 44], [4, 6, 44]]⟩,
  ⟨[(3, 4)], 1, [5, 47], [[5, 6, 47]]⟩,
  ⟨[(3, 4)], 2, [33, 35], [[35, 36, 47], [33, 36, 41]]⟩,
  ⟨[], 1, [34, 45], [[34, 35, 45]]⟩,
  ⟨[(3, 5)], 2, [3, 8], [[8, 9, 45], [3, 5, 9]]⟩,
  ⟨[(1, 6)], 1, [28, 29], [[28, 29, 31]]⟩,
  ⟨[(2, 6)], 2, [30, 39], [[29, 30, 42], [38, 39, 42]]⟩,
  ⟨[(3, 7)], 1, [37, 46], [[34, 37, 46]]⟩,
  ⟨[(1, 7)], 2, [7, 12], [[11, 12, 46], [7, 8, 11]]⟩,
  ⟨[(3, 8)], 1, [24, 25], [[24, 25, 39]]⟩,
  ⟨[(6, 8)], 2, [23, 26], [[26, 27, 30], [23, 25, 27]]⟩,
  ⟨[(1, 9)], 1, [16, 17], [[16, 17, 37]]⟩,
  ⟨[(3, 9)], 2, [10, 13], [[13, 14, 17], [10, 12, 14]]⟩,
  ⟨[(4, 9), (6, 10)], 2, [20, 21], [[20, 22, 24], [21, 22, 33]]⟩,
  ⟨[(3, 9)], 2, [15, 18], [[18, 19, 21], [15, 16, 19]]⟩,
  ⟨[(1, 5), (2, 7), (3, 4), (4, 6), (5, 9), (6, 10), (7, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[74889, 4498569, 613721225, 34907273, 4, 265, 33, 65, 4233],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [24], [], [], [], [], [17], [], [11], [], [], [5], [], [], [4, 5], [], [1], [], [0, 1], [], [], [2], [], [], [8], [], [], [7, 8], [15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 3], [4, 5, 6, 10, 11, 12], [4, 5, 6, 10, 11, 12, 16, 17, 18], [4, 5, 6, 10, 11, 12, 16, 17, 18, 19, 21], [4, 5, 6], [2, 7, 8, 9, 13, 14], [2, 9], [0, 1, 3, 4, 5, 6, 10, 11, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 3, 4, 5, 6, 10, 11, 12, 16, 17, 18, 19, 20, 21], [7, 8, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [23, 24], [16, 17], [10, 11], [21]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1831


open D1831
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1831
namespace Bench.D1832
namespace D1832
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 12), (1, 18), (2, 3), (2, 12), (2, 13), (3, 4), (3, 13), (4, 5), (4, 13), (4, 14), (5, 6), (5, 14), (5, 15), (6, 7), (6, 15), (7, 8), (7, 15), (7, 20), (8, 9), (8, 20), (9, 10), (9, 19), (9, 20), (10, 11), (10, 17), (10, 19), (11, 16), (11, 17), (11, 18), (12, 13), (12, 16), (12, 18), (13, 14), (13, 16), (14, 15), (14, 16), (15, 16), (15, 17), (15, 19), (15, 20), (16, 17), (16, 18), (17, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [34, 35, 45], [[34, 35, 45]]⟩,
  ⟨[(0, 2)], 1, [33, 37], [[33, 34, 37]]⟩,
  ⟨[(2, 3)], 1, [7, 8], [[7, 8, 33]]⟩,
  ⟨[(1, 4)], 2, [3, 5], [[3, 4, 7], [4, 5, 35]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [32], [[1, 2, 32]]⟩,
  ⟨[(0, 4)], 2, [30], [[30, 32, 45]]⟩,
  ⟨[], 1, [31, 44], [[30, 31, 44]]⟩,
  ⟨[], 1, [40, 41], [[40, 41, 44]]⟩,
  ⟨[(2, 6)], 2, [36, 38], [[38, 39, 40], [36, 37, 39]]⟩,
  ⟨[(4, 6)], 1, [27, 28], [[27, 28, 31]]⟩,
  ⟨[(2, 6)], 2, [29, 42], [[28, 29, 46], [41, 42, 46]]⟩,
  ⟨[(4, 7)], 1, [15, 16], [[15, 16, 38]]⟩,
  ⟨[(5, 8)], 2, [11, 12], [[11, 13, 15], [12, 13, 36]]⟩,
  ⟨[(6, 8)], 1, [24, 25], [[24, 25, 29]]⟩,
  ⟨[(4, 8)], 2, [26, 43], [[25, 26, 47], [42, 43, 47]]⟩,
  ⟨[(1, 8), (6, 9)], 2, [6, 9], [[6, 8, 10], [9, 10, 12]]⟩,
  ⟨[(6, 9)], 1, [20, 21], [[20, 21, 43]]⟩,
  ⟨[(5, 10)], 2, [14, 17], [[17, 18, 20], [14, 16, 18]]⟩,
  ⟨[(1, 9), (5, 10)], 2, [19, 22], [[22, 23, 26], [19, 21, 23]]⟩,
  ⟨[(1, 3), (2, 8), (3, 6), (4, 7), (5, 6), (7, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 265, 8777, 68169, 1229605449, 290081353, 4, 38423113, 2247241],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [22], [], [23], [], [], [5], [], [5, 6], [], [], [10], [], [], [3], [], [2, 3], [], [], [1], [], [], [0, 1], [], [], [9], [], [15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27], [23, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 25, 26], [22, 24], [5, 6, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [10, 12], [0, 1, 2, 3, 4, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19], [0, 1, 2, 3, 4, 7, 8, 9, 13, 14, 15, 18, 19], [0, 1, 2, 3, 4, 7, 8, 9, 13, 14], [0, 1, 2, 3, 4, 7, 8], [2, 3, 4], [15, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27], [9, 13], [0, 1, 7]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1832


open D1832
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1832
noncomputable def D1815seed1_0 := weave 18 Bench.D1815.init Bench.D1817.init
noncomputable def D1815seed1_1 := weave 18 Bench.D1822.init Bench.D1823.init
noncomputable def D1815seed1_2 := weave 18 Bench.D1828.init Bench.D1830.init
noncomputable def D1815seed1_3 := weave 18 Bench.D1831.init Bench.D1832.init
noncomputable def D1815seed2_0 := weave 19 D1815seed1_0 D1815seed1_1
noncomputable def D1815seed2_1 := weave 19 D1815seed1_2 D1815seed1_3
noncomputable def D1815seed3_0 := weave 20 D1815seed2_0 D1815seed2_1
theorem D1815v0 : Verified Wide12x3.dims Wide12x3.wires D1815seed3_0 0 D1815seed3_0 := start _ _ _
theorem D1815ck8 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 8 D1815seed3_0 = true := by decide +kernel
theorem D1815v8 : Verified Wide12x3.dims Wide12x3.wires D1815seed3_0 8 (validMask Wide12x3.dims) := chunk_verified (n:=8) Wide12x3.good Wide12x3.perm D1815v0 D1815ck8
theorem D1815split3_0 : Full Wide12x2.dims Wide12x2.wires D1815seed2_0 8 ∧ Full Wide12x2.dims Wide12x2.wires D1815seed2_1 8 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D1815v8
theorem D1815split2_0 : Full Wide12x1.dims Wide12x1.wires D1815seed1_0 8 ∧ Full Wide12x1.dims Wide12x1.wires D1815seed1_1 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D1815split3_0.1
theorem D1815split2_1 : Full Wide12x1.dims Wide12x1.wires D1815seed1_2 8 ∧ Full Wide12x1.dims Wide12x1.wires D1815seed1_3 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D1815split3_0.2
theorem D1815split1_0 : Full gs net Bench.D1815.init 8 ∧ Full gs net Bench.D1817.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1815split2_0.1
theorem D1815split1_1 : Full gs net Bench.D1822.init 8 ∧ Full gs net Bench.D1823.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1815split2_0.2
theorem D1815split1_2 : Full gs net Bench.D1828.init 8 ∧ Full gs net Bench.D1830.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1815split2_1.1
theorem D1815split1_3 : Full gs net Bench.D1831.init 8 ∧ Full gs net Bench.D1832.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1815split2_1.2
theorem Bench.D1815.result : Certified Bench.D1815.D1815.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1815.program_ok routing D1815split1_0.1
#print axioms Bench.D1815.result
theorem Bench.D1817.result : Certified Bench.D1817.D1817.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1817.program_ok routing D1815split1_0.2
#print axioms Bench.D1817.result
theorem Bench.D1822.result : Certified Bench.D1822.D1822.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1822.program_ok routing D1815split1_1.1
#print axioms Bench.D1822.result
theorem Bench.D1823.result : Certified Bench.D1823.D1823.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1823.program_ok routing D1815split1_1.2
#print axioms Bench.D1823.result
theorem Bench.D1828.result : Certified Bench.D1828.D1828.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1828.program_ok routing D1815split1_2.1
#print axioms Bench.D1828.result
theorem Bench.D1830.result : Certified Bench.D1830.D1830.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1830.program_ok routing D1815split1_2.2
#print axioms Bench.D1830.result
theorem Bench.D1831.result : Certified Bench.D1831.D1831.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1831.program_ok routing D1815split1_3.1
#print axioms Bench.D1831.result
theorem Bench.D1832.result : Certified Bench.D1832.D1832.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1832.program_ok routing D1815split1_3.2
#print axioms Bench.D1832.result
