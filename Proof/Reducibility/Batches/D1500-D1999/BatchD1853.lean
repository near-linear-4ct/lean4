import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D1853
namespace D1853
noncomputable def patch : Patch := ⟨12, 11, [(0, 1), (0, 11), (0, 16), (1, 2), (1, 15), (1, 16), (2, 3), (2, 15), (2, 17), (3, 4), (3, 14), (3, 17), (4, 5), (4, 14), (4, 18), (4, 19), (5, 6), (5, 18), (5, 22), (6, 7), (6, 22), (7, 8), (7, 13), (7, 22), (8, 9), (8, 12), (8, 13), (8, 19), (9, 10), (9, 12), (10, 11), (10, 12), (10, 21), (11, 16), (11, 21), (12, 19), (12, 21), (13, 18), (13, 19), (13, 22), (14, 17), (14, 19), (14, 20), (15, 16), (15, 17), (15, 20), (15, 21), (16, 21), (17, 20), (18, 19), (18, 22), (19, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [37, 39, 50], [[37, 39, 50]]⟩,
  ⟨[(0, 2)], 1, [38, 49], [[37, 38, 49]]⟩,
  ⟨[], 1, [14, 15], [[14, 15, 49]]⟩,
  ⟨[(0, 4)], 2, [12, 18], [[12, 14, 17], [17, 18, 50]]⟩,
  ⟨[(1, 4)], 1, [22, 23], [[22, 23, 39]]⟩,
  ⟨[(2, 5)], 2, [21, 27], [[26, 27, 38], [21, 22, 26]]⟩,
  ⟨[(1, 4), (2, 5)], 2, [16, 19], [[16, 18, 20], [19, 20, 23]]⟩,
  ⟨[(2, 5)], 1, [25, 35], [[25, 27, 35]]⟩,
  ⟨[(5, 6)], 1, [24, 29], [[24, 25, 29]]⟩,
  ⟨[], 1, [28, 31], [[28, 29, 31]]⟩,
  ⟨[(5, 7)], 2, [32, 52], [[35, 36, 52], [31, 32, 36]]⟩,
  ⟨[(0, 8)], 1, [13, 41], [[13, 15, 41]]⟩,
  ⟨[(0, 8)], 2, [42, 53], [[41, 42, 51], [51, 52, 53]]⟩,
  ⟨[(8, 9)], 1, [40, 48], [[40, 42, 48]]⟩,
  ⟨[(0, 10)], 2, [9, 11], [[9, 10, 13], [10, 11, 40]]⟩,
  ⟨[(0, 9), (8, 10)], 2, [44, 46], [[44, 45, 48], [45, 46, 53]]⟩,
  ⟨[(8, 10)], 2, [6, 7], [[7, 8, 44], [6, 8, 11]]⟩,
  ⟨[(7, 10)], 1, [30, 34], [[30, 32, 34]]⟩,
  ⟨[(8, 10)], 2, [33, 43], [[33, 34, 47], [43, 46, 47]]⟩,
  ⟨[(7, 10)], 2, [3, 5], [[3, 4, 7], [4, 5, 43]]⟩,
  ⟨[(7, 11)], 1, [2], [[1, 2, 33]]⟩,
  ⟨[(7, 10)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(0, 10), (1, 7), (2, 9), (3, 10), (4, 10), (5, 10), (6, 9), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[36246089, 4788809, 1097, 17, 4, 265, 16969, 33353, 4398046512201, 4582871625, 266825],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [], [], [], [0], [], [2], [], [], [], [8], [], [11], [], [], [], [27], [], [], [22], [], [], [22, 23], [], [], [25], [22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [], [20], [], [19, 20], [], [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [6], [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [18, 19, 20], [22, 23, 26, 27, 28, 31], [22, 23, 26, 27, 28, 29, 30, 31], [22, 23, 26], [8, 12], [11, 16], [], [0, 3], [2, 7], [2, 7, 8, 9, 12, 13], [2, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [0, 2, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [8, 12, 13], [29], [27, 28], [11, 14, 16], [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1853


open D1853
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1853
namespace Bench.D1868
namespace D1868
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 17), (1, 18), (2, 3), (2, 13), (2, 17), (2, 20), (3, 4), (3, 20), (4, 5), (4, 12), (4, 20), (5, 6), (5, 12), (5, 14), (6, 7), (6, 14), (7, 8), (7, 14), (7, 16), (8, 9), (8, 16), (9, 10), (9, 15), (9, 16), (10, 11), (10, 15), (11, 15), (11, 18), (12, 14), (12, 16), (12, 19), (12, 20), (13, 15), (13, 17), (13, 19), (13, 20), (14, 16), (15, 16), (15, 17), (15, 18), (15, 19), (16, 19), (17, 18), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [38, 39, 47], [[38, 39, 47]]⟩,
  ⟨[(0, 2)], 1, [36, 44], [[36, 38, 44]]⟩,
  ⟨[(2, 3)], 1, [37, 42], [[36, 37, 42]]⟩,
  ⟨[(1, 4)], 2, [8, 9], [[7, 8, 37], [7, 9, 39]]⟩,
  ⟨[(1, 4)], 1, [43, 46], [[42, 43, 46]]⟩,
  ⟨[(3, 4)], 2, [3, 5], [[3, 4, 8], [4, 5, 46]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(3, 5)], 2, [30], [[30, 31, 43]]⟩,
  ⟨[(2, 5)], 1, [41, 45], [[41, 44, 45]]⟩,
  ⟨[(2, 6)], 1, [28, 29], [[28, 29, 30]]⟩,
  ⟨[(5, 6)], 2, [25, 27], [[25, 26, 29], [26, 27, 41]]⟩,
  ⟨[(0, 6), (2, 7)], 2, [33, 35], [[34, 35, 47], [33, 34, 45]]⟩,
  ⟨[(1, 7)], 1, [6, 11], [[6, 9, 11]]⟩,
  ⟨[(1, 7)], 2, [10, 13], [[10, 11, 14], [13, 14, 35]]⟩,
  ⟨[(6, 8)], 1, [32, 40], [[32, 33, 40]]⟩,
  ⟨[(6, 9)], 2, [12, 17], [[16, 17, 32], [12, 13, 16]]⟩,
  ⟨[], 1, [15, 19], [[15, 17, 19]]⟩,
  ⟨[(6, 9)], 2, [18, 22], [[18, 19, 21], [21, 22, 40]]⟩,
  ⟨[(2, 9)], 2, [20, 23], [[23, 24, 27], [20, 22, 24]]⟩,
  ⟨[(0, 3), (1, 4), (2, 4), (3, 7), (4, 8), (5, 6), (6, 8), (7, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9289, 137, 136265, 76846153, 4494409, 17, 4, 17179878473, 521],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [19], [], [], [20], [], [], [10], [], [], [8, 10], [], [6], [], [], [4], [], [2, 4], [], [], [1], [], [], [0, 1], [], [13], [13, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27], [5, 6], [2, 3, 4, 5, 6, 7], [], [8, 9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 24, 26, 27], [20, 23], [8, 9, 10, 11, 24, 27], [24], [2, 3, 4], [0, 1, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 20, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 12, 14, 16], [2, 3, 4, 5, 6, 7, 12], [19, 21], [8, 9, 10, 11]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1868


open D1868
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1868
namespace Bench.D1870
namespace D1870
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 13), (1, 20), (2, 3), (2, 12), (2, 13), (3, 4), (3, 12), (3, 19), (4, 5), (4, 15), (4, 19), (5, 6), (5, 14), (5, 15), (6, 7), (6, 14), (7, 8), (7, 14), (7, 16), (8, 9), (8, 16), (9, 10), (9, 16), (9, 18), (10, 11), (10, 18), (11, 18), (11, 20), (12, 13), (12, 17), (12, 18), (12, 19), (13, 18), (13, 20), (14, 15), (14, 16), (15, 16), (15, 17), (15, 19), (16, 17), (16, 18), (17, 18), (17, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 35, 46], [[33, 35, 46]]⟩,
  ⟨[(0, 2)], 1, [34, 45], [[33, 34, 45]]⟩,
  ⟨[(2, 3)], 1, [32, 36], [[32, 34, 36]]⟩,
  ⟨[(1, 4)], 1, [10, 11], [[10, 11, 35]]⟩,
  ⟨[(3, 5)], 2, [6, 8], [[6, 7, 10], [7, 8, 32]]⟩,
  ⟨[(0, 5)], 1, [41, 42], [[41, 42, 46]]⟩,
  ⟨[(2, 6)], 2, [40, 44], [[40, 41, 43], [43, 44, 45]]⟩,
  ⟨[(1, 6)], 1, [37, 47], [[36, 37, 47]]⟩,
  ⟨[(0, 7)], 2, [3, 5], [[3, 4, 8], [4, 5, 37]]⟩,
  ⟨[(2, 6), (3, 7)], 2, [9, 13], [[13, 14, 42], [9, 11, 14]]⟩,
  ⟨[(3, 7)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(0, 7)], 2, [30], [[30, 31, 47]]⟩,
  ⟨[(3, 7)], 1, [12, 17], [[12, 13, 17]]⟩,
  ⟨[(5, 7)], 2, [16, 39], [[16, 17, 38], [38, 39, 40]]⟩,
  ⟨[], 1, [21, 22], [[21, 22, 39]]⟩,
  ⟨[(7, 9)], 2, [15, 18], [[18, 19, 21], [15, 16, 19]]⟩,
  ⟨[(1, 9)], 1, [26, 27], [[26, 27, 44]]⟩,
  ⟨[(3, 9)], 2, [25, 28], [[25, 27, 29], [28, 29, 30]]⟩,
  ⟨[(3, 9), (7, 10)], 2, [20, 23], [[20, 22, 24], [23, 24, 26]]⟩,
  ⟨[(1, 2), (2, 4), (3, 6), (4, 5), (5, 8), (6, 8), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 17, 70217, 8777, 4493897, 8589934729, 143954505, 2121, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [13], [], [], [16], [], [22], [], [], [], [15], [], [], [10], [], [6], [], [5, 6], [], [], [0], [], [0, 1], [], [], [2], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [16, 23], [], [0, 1, 4, 5, 6, 7, 8, 9, 10, 14, 15, 19, 20, 21, 22, 24, 26, 27], [22, 24], [0, 1, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27], [13, 17], [8, 10], [5, 6, 7], [5, 6, 7, 8, 9, 10], [14, 15, 21, 22, 24, 27], [14, 15], [5, 6, 7, 8, 9, 10, 14, 15, 19, 21, 22, 24, 27], [0, 1, 4], [0, 1, 4, 5, 6, 7, 8, 9, 10, 14, 15, 19, 20, 21, 22, 24, 27], [22, 24, 27], [0, 1, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1870


open D1870
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1870
namespace Bench.D1871
namespace D1871
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 18), (1, 20), (2, 3), (2, 17), (2, 18), (3, 4), (3, 17), (3, 19), (4, 5), (4, 16), (4, 19), (5, 6), (5, 16), (6, 7), (6, 12), (6, 16), (7, 8), (7, 12), (8, 9), (8, 12), (8, 15), (9, 10), (9, 15), (10, 11), (10, 14), (10, 15), (11, 14), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (13, 14), (13, 16), (13, 17), (13, 19), (14, 15), (14, 17), (14, 18), (14, 20), (16, 19), (17, 18), (17, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 2)], 1, [30, 43], [[30, 31, 43]]⟩,
  ⟨[(0, 2)], 2, [4, 42], [[4, 5, 47], [42, 43, 47]]⟩,
  ⟨[(2, 3)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(2, 3)], 2, [7, 41], [[41, 42, 45], [7, 8, 45]]⟩,
  ⟨[(0, 4)], 1, [27, 28], [[27, 28, 30]]⟩,
  ⟨[], 1, [29, 40], [[28, 29, 40]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 40]]⟩,
  ⟨[(0, 7)], 2, [32, 38], [[32, 33, 36], [36, 38, 41]]⟩,
  ⟨[], 1, [39, 46], [[38, 39, 46]]⟩,
  ⟨[(3, 7)], 2, [6, 11], [[10, 11, 46], [6, 7, 10]]⟩,
  ⟨[(3, 7), (6, 8)], 2, [35, 44], [[37, 39, 44], [32, 35, 37]]⟩,
  ⟨[(6, 7)], 2, [9, 13], [[13, 14, 44], [9, 11, 14]]⟩,
  ⟨[], 1, [12, 16], [[12, 13, 16]]⟩,
  ⟨[(6, 8)], 2, [15, 18], [[18, 19, 35], [15, 16, 19]]⟩,
  ⟨[(0, 9)], 1, [23, 24], [[23, 24, 34]]⟩,
  ⟨[(5, 9)], 2, [22, 25], [[22, 24, 26], [25, 26, 29]]⟩,
  ⟨[(0, 9), (5, 10)], 2, [17, 20], [[20, 21, 23], [17, 18, 21]]⟩,
  ⟨[(0, 1), (1, 2), (2, 3), (3, 7), (4, 6), (5, 8), (6, 9), (7, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[299593, 4295266889, 307401289, 17994313, 8777, 137, 17, 2121, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [26], [], [], [22], [], [13], [], [], [], [9], [], [7], [], [], [6, 7], [], [1], [], [0, 1], [], [], [2], [], [], [2, 3], [19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [0, 1, 2, 3, 4, 17, 18], [0, 1, 4], [5, 6, 7], [0, 1, 2, 3, 4, 15, 17, 18], [5, 6, 7, 11], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [5, 6, 7, 8, 9, 10, 11], [2, 3, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 26], [8, 9], [21, 22], [12, 13], [23, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1871


open D1871
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1871
namespace Bench.D1874
namespace D1874
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 19), (1, 20), (2, 3), (2, 18), (2, 19), (3, 4), (3, 16), (3, 18), (4, 5), (4, 15), (4, 16), (5, 6), (5, 15), (6, 7), (6, 14), (6, 15), (7, 8), (7, 13), (7, 14), (8, 9), (8, 13), (9, 10), (9, 12), (9, 13), (10, 11), (10, 12), (11, 12), (11, 20), (12, 13), (12, 14), (12, 17), (12, 19), (12, 20), (13, 14), (14, 15), (14, 16), (14, 17), (15, 16), (16, 17), (16, 18), (17, 18), (17, 19), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [44, 45, 46], [[44, 45, 46]]⟩,
  ⟨[(1, 2)], 1, [34, 35], [[34, 35, 45]]⟩,
  ⟨[(0, 3)], 1, [42, 43], [[42, 43, 44]]⟩,
  ⟨[(2, 4)], 2, [33, 39], [[33, 34, 40], [39, 40, 42]]⟩,
  ⟨[(1, 4)], 1, [7, 8], [[7, 8, 46]]⟩,
  ⟨[(2, 5)], 2, [6, 10], [[6, 7, 11], [10, 11, 43]]⟩,
  ⟨[(2, 5)], 1, [3, 4], [[3, 4, 8]]⟩,
  ⟨[(0, 5)], 2, [5, 36], [[4, 5, 47], [35, 36, 47]]⟩,
  ⟨[(2, 6)], 1, [9, 14], [[9, 10, 14]]⟩,
  ⟨[(1, 6)], 2, [13, 38], [[13, 14, 41], [38, 39, 41]]⟩,
  ⟨[(2, 7)], 1, [30, 31], [[30, 31, 36]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(5, 7)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(2, 7)], 1, [18, 19], [[18, 19, 38]]⟩,
  ⟨[(6, 7)], 2, [12, 15], [[12, 13, 16], [15, 16, 19]]⟩,
  ⟨[(6, 8)], 1, [17, 22], [[17, 18, 22]]⟩,
  ⟨[(3, 8)], 2, [21, 32], [[21, 22, 37], [32, 33, 37]]⟩,
  ⟨[(5, 9)], 1, [28, 29], [[28, 29, 30]]⟩,
  ⟨[(5, 9)], 2, [25, 27], [[25, 26, 29], [26, 27, 32]]⟩,
  ⟨[(8, 9)], 2, [20, 23], [[20, 21, 24], [23, 24, 27]]⟩,
  ⟨[(0, 2), (1, 2), (2, 4), (3, 4), (4, 7), (5, 6), (6, 7), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[76714569, 2265673, 299593, 8777, 1097, 17256583753, 137, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [11], [], [], [19], [], [], [20], [], [], [16], [], [8], [], [], [8, 9], [], [], [7], [], [0], [], [], [0, 1], [], [2], [2, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 3], [0, 1, 3, 5, 6, 7], [], [0, 1, 3, 5, 6, 7, 8, 9, 10, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 3, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [5, 7], [8, 9, 10], [8, 9, 10, 14, 15, 16], [0, 1, 3, 5, 6, 7, 23], [14, 16], [0, 1, 3, 5, 6, 7, 8, 9, 10, 14, 15, 16, 23, 24], [20, 21], [0, 1, 3, 5, 6, 7, 8, 9, 10, 14, 15, 16, 20, 21, 23, 24, 25], [0, 1, 3, 5, 6, 7, 8, 9, 10, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 27], [19, 22], [11, 17]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1874


open D1874
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1874
namespace Bench.D1943
namespace D1943
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 12), (1, 13), (1, 19), (1, 20), (2, 3), (2, 19), (2, 21), (3, 4), (3, 21), (4, 5), (4, 14), (4, 21), (5, 6), (5, 14), (6, 7), (6, 14), (6, 18), (7, 8), (7, 16), (7, 18), (8, 9), (8, 16), (9, 10), (9, 16), (9, 17), (10, 11), (10, 17), (11, 17), (11, 20), (12, 13), (12, 15), (12, 18), (12, 19), (13, 17), (13, 18), (13, 20), (14, 15), (14, 18), (14, 21), (15, 18), (15, 19), (15, 21), (16, 17), (16, 18), (17, 18), (17, 20), (19, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [4, 5, 33], [[4, 5, 33]]⟩,
  ⟨[], 1, [35, 38], [[33, 35, 38]]⟩,
  ⟨[], 1, [37, 48], [[37, 38, 48]]⟩,
  ⟨[(1, 4)], 2, [7, 49], [[5, 7, 39], [37, 39, 49]]⟩,
  ⟨[(3, 4)], 1, [0, 2], [[0, 2, 7]]⟩,
  ⟨[], 1, [32], [[1, 2, 32]]⟩,
  ⟨[(3, 4)], 2, [31], [[31, 32, 49]]⟩,
  ⟨[(2, 4)], 1, [34, 43], [[34, 35, 43]]⟩,
  ⟨[(4, 5)], 1, [36, 44], [[34, 36, 44]]⟩,
  ⟨[], 1, [45, 50], [[44, 45, 50]]⟩,
  ⟨[(4, 7)], 2, [41, 42], [[40, 42, 45], [40, 41, 43]]⟩,
  ⟨[(0, 6), (5, 7)], 2, [6], [[4, 6, 36]]⟩,
  ⟨[(4, 5)], 2, [3, 10], [[3, 6, 9], [9, 10, 50]]⟩,
  ⟨[(4, 6)], 1, [14, 15], [[14, 15, 42]]⟩,
  ⟨[(4, 6)], 2, [8, 11], [[8, 10, 12], [11, 12, 15]]⟩,
  ⟨[(0, 7)], 1, [19, 20], [[19, 20, 41]]⟩,
  ⟨[(4, 8)], 2, [13, 16], [[16, 17, 19], [13, 14, 17]]⟩,
  ⟨[(4, 8)], 1, [18, 23], [[18, 20, 23]]⟩,
  ⟨[(1, 8)], 2, [22, 46], [[22, 23, 47], [46, 47, 48]]⟩,
  ⟨[], 1, [27, 28], [[27, 28, 46]]⟩,
  ⟨[(2, 9)], 2, [26, 29], [[26, 28, 30], [29, 30, 31]]⟩,
  ⟨[(2, 9), (8, 10)], 2, [21, 24], [[24, 25, 27], [21, 22, 25]]⟩,
  ⟨[(0, 3), (1, 5), (2, 6), (4, 7), (5, 7), (6, 7), (7, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 33, 18697, 17179869201, 4532489, 287648009, 1124617, 65, 4, 1033],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [], [24], [], [14], [], [], [11], [], [], [11, 12], [], [9], [], [8, 9], [], [], [], [7], [], [1], [], [0, 1], [], [], [2], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29], [29], [], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [16], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 27, 28, 29], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 28, 29], [24, 25], [11, 12, 13, 14, 15, 16, 17, 19, 20], [8, 9, 10], [11, 12, 13], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [16, 20], [14, 15, 16, 19, 20], [0, 1, 4], [5, 7], [0, 1, 4, 5, 6, 7], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29], [14, 15]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1943


open D1943
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1943
namespace Bench.D1945
namespace D1945
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 12), (1, 2), (1, 12), (1, 14), (1, 19), (2, 3), (2, 19), (3, 4), (3, 13), (3, 19), (3, 21), (4, 5), (4, 16), (4, 21), (5, 6), (5, 16), (6, 7), (6, 15), (6, 16), (7, 8), (7, 15), (8, 9), (8, 15), (8, 17), (9, 10), (9, 17), (9, 20), (10, 11), (10, 20), (11, 12), (11, 20), (12, 14), (12, 20), (13, 14), (13, 18), (13, 19), (13, 21), (14, 15), (14, 17), (14, 18), (14, 19), (14, 20), (15, 16), (15, 17), (15, 18), (16, 18), (16, 21), (17, 20), (18, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [36, 38, 50], [[36, 38, 50]]⟩,
  ⟨[(1, 2)], 1, [10, 12], [[10, 12, 38]]⟩,
  ⟨[(2, 3)], 1, [11, 37], [[10, 11, 37]]⟩,
  ⟨[(0, 3)], 2, [41, 42], [[35, 37, 42], [35, 36, 41]]⟩,
  ⟨[], 1, [5, 6], [[5, 6, 42]]⟩,
  ⟨[(0, 4)], 2, [3, 7], [[3, 6, 8], [7, 8, 11]]⟩,
  ⟨[(3, 5)], 1, [39, 46], [[39, 41, 46]]⟩,
  ⟨[(1, 5)], 2, [44, 48], [[44, 46, 47], [47, 48, 50]]⟩,
  ⟨[(1, 6)], 1, [40, 45], [[39, 40, 45]]⟩,
  ⟨[(6, 7)], 1, [43, 49], [[40, 43, 49]]⟩,
  ⟨[(0, 8)], 2, [4, 34], [[4, 5, 33], [33, 34, 43]]⟩,
  ⟨[(1, 7), (2, 8)], 2, [9, 14], [[9, 12, 15], [14, 15, 48]]⟩,
  ⟨[(2, 8)], 1, [31, 32], [[31, 32, 34]]⟩,
  ⟨[(8, 9)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(1, 8)], 2, [0], [[0, 2, 4]]⟩,
  ⟨[(1, 8)], 1, [29, 30], [[29, 30, 32]]⟩,
  ⟨[(0, 8)], 2, [26, 27], [[26, 28, 30], [27, 28, 49]]⟩,
  ⟨[(6, 8)], 2, [23, 24], [[24, 25, 45], [23, 25, 27]]⟩,
  ⟨[(5, 9)], 1, [19, 20], [[19, 20, 44]]⟩,
  ⟨[(2, 9)], 2, [13, 16], [[16, 17, 20], [13, 14, 17]]⟩,
  ⟨[(2, 9), (5, 10)], 2, [18, 21], [[18, 19, 22], [21, 22, 24]]⟩,
  ⟨[(0, 1), (1, 4), (2, 3), (3, 7), (4, 7), (6, 9), (7, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 1161, 33, 598665, 17033, 35988105, 68719477897, 65, 279257737, 4233],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [10], [], [], [], [22], [], [], [22, 23], [], [], [], [13], [], [3], [], [], [2, 3], [], [0], [], [0, 1], [], [], [6], [], [], [7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [7, 9], [10, 15], [0, 1, 2, 3, 4, 5, 6, 8, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [22, 23, 24, 25, 27], [], [22, 23, 27], [28], [2, 3, 4, 13, 14, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 13, 14, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [22, 23, 24, 25, 26, 27], [24], [0, 1, 2, 3, 4, 5, 6, 8, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [2, 3, 4], [0, 1, 5], [2, 3, 4, 13, 14, 19, 20, 28, 29], [13, 14, 20, 28, 29], [13, 14], [6, 8], [28, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1945


open D1945
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1945
namespace Bench.D1948
namespace D1948
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 14), (1, 2), (1, 13), (1, 14), (2, 3), (2, 13), (2, 16), (3, 4), (3, 16), (3, 21), (4, 5), (4, 18), (4, 21), (5, 6), (5, 18), (6, 7), (6, 18), (6, 19), (7, 8), (7, 19), (7, 20), (8, 9), (8, 20), (9, 10), (9, 12), (9, 15), (9, 20), (10, 11), (10, 15), (11, 14), (11, 15), (12, 13), (12, 15), (12, 19), (12, 20), (13, 14), (13, 15), (13, 16), (13, 17), (13, 19), (14, 15), (16, 17), (16, 21), (17, 18), (17, 19), (17, 21), (18, 19), (18, 21), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 37], [[4, 5, 37]]⟩,
  ⟨[(0, 2)], 2, [32, 38], [[37, 38, 42], [31, 32, 42]]⟩,
  ⟨[(0, 3)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[], 1, [8, 39], [[7, 8, 39]]⟩,
  ⟨[(4, 5)], 1, [6, 10], [[6, 8, 10]]⟩,
  ⟨[(4, 6)], 1, [40, 43], [[39, 40, 43]]⟩,
  ⟨[(4, 6)], 2, [11, 47], [[10, 11, 44], [43, 44, 47]]⟩,
  ⟨[], 1, [45, 49], [[45, 47, 49]]⟩,
  ⟨[(6, 7)], 2, [9, 13], [[13, 14, 49], [9, 11, 14]]⟩,
  ⟨[(4, 7), (6, 8)], 2, [41, 48], [[40, 41, 46], [45, 46, 48]]⟩,
  ⟨[(0, 8)], 2, [34, 35], [[33, 34, 38], [33, 35, 41]]⟩,
  ⟨[(0, 8)], 1, [18, 19], [[18, 19, 48]]⟩,
  ⟨[(6, 9)], 2, [12, 15], [[15, 16, 18], [12, 13, 16]]⟩,
  ⟨[(0, 9)], 1, [36, 50], [[35, 36, 50]]⟩,
  ⟨[(7, 10)], 2, [27, 28], [[26, 28, 36], [26, 27, 34]]⟩,
  ⟨[(6, 9), (7, 10)], 2, [17, 22], [[21, 22, 50], [17, 19, 21]]⟩,
  ⟨[(2, 9), (6, 10)], 2, [25, 29], [[29, 30, 32], [25, 27, 30]]⟩,
  ⟨[(6, 9), (7, 10)], 2, [20, 23], [[23, 24, 28], [20, 22, 24]]⟩,
  ⟨[(0, 1), (1, 3), (2, 5), (3, 4), (4, 8), (5, 8), (6, 8), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[76714569, 17, 4, 143823433, 265, 1099511627793, 8777, 561737, 4362825, 2121],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [28], [], [24], [], [], [22], [], [], [], [17], [], [10], [], [9, 10], [], [], [5], [], [], [1], [], [], [], [0, 1], [], [3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [2, 3], [0, 1, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [7], [0, 1, 4, 5, 6, 8], [0, 1, 6], [27, 28], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [23, 24], [], [9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28], [21, 23, 24], [19, 22], [16, 17, 18, 19, 20, 21, 22, 23, 24], [9, 10, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [19, 20, 21, 22, 23, 24], [9, 10, 11], [16, 17], [4, 5]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1948


open D1948
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1948
noncomputable def D1853seed1_0 := weave 18 Bench.D1853.init Bench.D1868.init
noncomputable def D1853seed1_1 := weave 18 Bench.D1870.init Bench.D1871.init
noncomputable def D1853seed1_2 := weave 18 Bench.D1874.init Bench.D1943.init
noncomputable def D1853seed1_3 := weave 18 Bench.D1945.init Bench.D1948.init
noncomputable def D1853seed2_0 := weave 19 D1853seed1_0 D1853seed1_1
noncomputable def D1853seed2_1 := weave 19 D1853seed1_2 D1853seed1_3
noncomputable def D1853seed3_0 := weave 20 D1853seed2_0 D1853seed2_1
theorem D1853v0 : Verified Wide12x3.dims Wide12x3.wires D1853seed3_0 0 D1853seed3_0 := start _ _ _
theorem D1853ck7 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 7 D1853seed3_0 = true := by decide +kernel
theorem D1853v7 : Verified Wide12x3.dims Wide12x3.wires D1853seed3_0 7 (validMask Wide12x3.dims) := chunk_verified (n:=7) Wide12x3.good Wide12x3.perm D1853v0 D1853ck7
theorem D1853split3_0 : Full Wide12x2.dims Wide12x2.wires D1853seed2_0 7 ∧ Full Wide12x2.dims Wide12x2.wires D1853seed2_1 7 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D1853v7
theorem D1853split2_0 : Full Wide12x1.dims Wide12x1.wires D1853seed1_0 7 ∧ Full Wide12x1.dims Wide12x1.wires D1853seed1_1 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D1853split3_0.1
theorem D1853split2_1 : Full Wide12x1.dims Wide12x1.wires D1853seed1_2 7 ∧ Full Wide12x1.dims Wide12x1.wires D1853seed1_3 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D1853split3_0.2
theorem D1853split1_0 : Full gs net Bench.D1853.init 7 ∧ Full gs net Bench.D1868.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1853split2_0.1
theorem D1853split1_1 : Full gs net Bench.D1870.init 7 ∧ Full gs net Bench.D1871.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1853split2_0.2
theorem D1853split1_2 : Full gs net Bench.D1874.init 7 ∧ Full gs net Bench.D1943.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1853split2_1.1
theorem D1853split1_3 : Full gs net Bench.D1945.init 7 ∧ Full gs net Bench.D1948.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1853split2_1.2
theorem Bench.D1853.result : Certified Bench.D1853.D1853.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1853.program_ok routing D1853split1_0.1
#print axioms Bench.D1853.result
theorem Bench.D1868.result : Certified Bench.D1868.D1868.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1868.program_ok routing D1853split1_0.2
#print axioms Bench.D1868.result
theorem Bench.D1870.result : Certified Bench.D1870.D1870.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1870.program_ok routing D1853split1_1.1
#print axioms Bench.D1870.result
theorem Bench.D1871.result : Certified Bench.D1871.D1871.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1871.program_ok routing D1853split1_1.2
#print axioms Bench.D1871.result
theorem Bench.D1874.result : Certified Bench.D1874.D1874.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1874.program_ok routing D1853split1_2.1
#print axioms Bench.D1874.result
theorem Bench.D1943.result : Certified Bench.D1943.D1943.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1943.program_ok routing D1853split1_2.2
#print axioms Bench.D1943.result
theorem Bench.D1945.result : Certified Bench.D1945.D1945.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1945.program_ok routing D1853split1_3.1
#print axioms Bench.D1945.result
theorem Bench.D1948.result : Certified Bench.D1948.D1948.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1948.program_ok routing D1853split1_3.2
#print axioms Bench.D1948.result
