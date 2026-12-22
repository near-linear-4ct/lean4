import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D3098
namespace D3098
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 13), (0, 17), (1, 2), (1, 13), (2, 3), (2, 12), (2, 13), (2, 18), (3, 4), (3, 18), (4, 5), (4, 14), (4, 15), (4, 18), (5, 6), (5, 14), (6, 7), (6, 14), (6, 16), (7, 8), (7, 16), (8, 9), (8, 12), (8, 16), (8, 19), (9, 10), (9, 19), (9, 20), (10, 11), (10, 17), (10, 20), (11, 17), (12, 13), (12, 15), (12, 16), (12, 18), (12, 19), (13, 17), (13, 19), (13, 20), (14, 15), (14, 16), (15, 16), (15, 18), (17, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [24, 26, 38], [[24, 26, 38]]⟩,
  ⟨[(1, 2)], 1, [23, 28], [[23, 26, 28]]⟩,
  ⟨[], 1, [29, 47], [[28, 29, 47]]⟩,
  ⟨[(1, 3)], 2, [34, 41], [[34, 38, 40], [40, 41, 47]]⟩,
  ⟨[(3, 4)], 1, [7, 8], [[7, 8, 34]]⟩,
  ⟨[(4, 5)], 1, [9, 37], [[7, 9, 37]]⟩,
  ⟨[], 1, [35, 45], [[35, 37, 45]]⟩,
  ⟨[], 1, [14, 15], [[14, 15, 45]]⟩,
  ⟨[(5, 7)], 2, [6, 10], [[6, 9, 11], [10, 11, 15]]⟩,
  ⟨[(1, 8)], 1, [27, 32], [[27, 29, 32]]⟩,
  ⟨[(3, 8)], 2, [31, 39], [[39, 41, 46], [31, 32, 46]]⟩,
  ⟨[(0, 8), (6, 9)], 2, [25, 44], [[24, 25, 36], [35, 36, 44]]⟩,
  ⟨[(0, 9)], 1, [30, 33], [[30, 31, 33]]⟩,
  ⟨[], 1, [3], [[1, 3, 33]]⟩,
  ⟨[(6, 9)], 2, [2], [[2, 3, 39]]⟩,
  ⟨[(4, 8)], 2, [0, 4], [[4, 5, 8], [0, 2, 5]]⟩,
  ⟨[(0, 8), (5, 9)], 2, [13, 43], [[42, 43, 44], [13, 14, 42]]⟩,
  ⟨[], 1, [19, 20], [[19, 20, 43]]⟩,
  ⟨[(4, 9)], 2, [18, 21], [[18, 20, 22], [21, 22, 25]]⟩,
  ⟨[(4, 9), (8, 10)], 2, [12, 16], [[16, 17, 19], [12, 13, 17]]⟩,
  ⟨[(1, 5), (2, 7), (3, 5), (4, 9), (5, 10), (6, 9), (7, 8), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[145, 4, 9297, 17489, 1119313, 8, 529, 69538897, 547689553],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [8], [], [], [7, 8], [], [], [17], [], [], [], [17, 18], [], [1], [], [0, 1], [], [], [2], [], [0, 1, 2, 3, 4, 5, 6, 12, 13, 17, 18, 19, 20, 21], [2, 3], [], [], [26], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [7, 8, 22], [17, 18, 19, 20, 21], [0, 1, 4, 5, 6, 13, 17, 18, 19, 20, 21], [21], [0, 1, 2, 3, 4, 5, 6, 12, 13, 17, 18, 19, 20, 21, 27], [9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 17, 18, 19, 20, 21, 22, 23, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [6], [0, 1, 4], [0, 1, 4, 5, 6], [17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [25, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3098


open D3098
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3098
namespace Bench.D3100
namespace D3100
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 17), (1, 20), (2, 3), (2, 19), (2, 20), (3, 4), (3, 16), (3, 19), (4, 5), (4, 16), (5, 6), (5, 13), (5, 16), (5, 18), (6, 7), (6, 18), (7, 8), (7, 15), (7, 18), (8, 9), (8, 12), (8, 15), (9, 10), (9, 12), (10, 11), (10, 12), (10, 13), (10, 14), (11, 14), (11, 17), (12, 13), (12, 15), (13, 14), (13, 15), (13, 16), (13, 18), (14, 16), (14, 17), (14, 19), (14, 20), (15, 18), (16, 19), (17, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [6, 7, 11], [[6, 7, 11]]⟩,
  ⟨[], 1, [10, 45], [[10, 11, 45]]⟩,
  ⟨[(1, 3)], 1, [8, 47], [[7, 8, 47]]⟩,
  ⟨[(1, 3)], 2, [40, 43], [[40, 42, 45], [42, 43, 47]]⟩,
  ⟨[], 1, [41, 46], [[41, 43, 46]]⟩,
  ⟨[(4, 5)], 1, [32, 33], [[32, 33, 41]]⟩,
  ⟨[(5, 6)], 1, [28, 31], [[28, 31, 32]]⟩,
  ⟨[(3, 6)], 2, [30, 38], [[36, 38, 40], [30, 31, 36]]⟩,
  ⟨[(1, 6), (4, 7)], 2, [3, 4], [[3, 5, 8], [4, 5, 46]]⟩,
  ⟨[(5, 7)], 1, [2], [[1, 2, 33]]⟩,
  ⟨[(5, 6)], 2, [0], [[0, 2, 4]]⟩,
  ⟨[(2, 6)], 1, [9, 13], [[9, 10, 13]]⟩,
  ⟨[(4, 6)], 2, [12, 15], [[12, 13, 16], [15, 16, 38]]⟩,
  ⟨[], 1, [17, 39], [[15, 17, 39]]⟩,
  ⟨[], 1, [37, 44], [[37, 39, 44]]⟩,
  ⟨[(1, 9)], 2, [29, 35], [[29, 30, 34], [34, 35, 37]]⟩,
  ⟨[], 1, [24, 25], [[24, 25, 35]]⟩,
  ⟨[(1, 9)], 2, [20, 22], [[21, 22, 44], [20, 21, 25]]⟩,
  ⟨[(7, 9)], 2, [14, 18], [[14, 17, 19], [18, 19, 22]]⟩,
  ⟨[(1, 9), (8, 10)], 2, [23, 26], [[23, 24, 27], [26, 27, 29]]⟩,
  ⟨[(0, 2), (1, 5), (3, 4), (4, 6), (6, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18109001, 37449, 2224312905, 2380361, 1097, 4, 135753, 137, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [14], [], [], [], [16], [], [], [27], [], [13], [], [], [11, 13], [], [], [2], [], [], [2, 3], [], [], [5], [], [0], [], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [], [20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 4, 5, 6, 8, 9, 10], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 19], [2, 3, 4, 9, 10], [11, 12, 13], [10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 19, 23, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 18, 19, 23, 24, 25, 26, 27], [2, 3, 4], [26, 27], [14, 17], [16, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3100


open D3100
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3100
namespace Bench.D3101
namespace D3101
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 16), (1, 18), (2, 3), (2, 16), (3, 4), (3, 12), (3, 16), (3, 17), (4, 5), (4, 17), (5, 6), (5, 17), (5, 20), (6, 7), (6, 20), (7, 8), (7, 19), (7, 20), (8, 9), (8, 13), (8, 14), (8, 19), (9, 10), (9, 14), (10, 11), (10, 12), (10, 14), (10, 15), (11, 15), (11, 18), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 17), (13, 19), (15, 16), (15, 18), (16, 18), (17, 19), (17, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [26, 27, 30], [[26, 27, 30]]⟩,
  ⟨[(1, 2)], 1, [22, 24], [[22, 24, 27]]⟩,
  ⟨[(1, 3)], 1, [29, 35], [[29, 30, 35]]⟩,
  ⟨[(1, 3)], 2, [23, 34], [[23, 24, 39], [34, 35, 39]]⟩,
  ⟨[(1, 4)], 1, [31, 36], [[29, 31, 36]]⟩,
  ⟨[], 1, [37, 42], [[36, 37, 42]]⟩,
  ⟨[(5, 6)], 1, [9, 10], [[9, 10, 37]]⟩,
  ⟨[(1, 7)], 2, [11, 40], [[34, 38, 40], [9, 11, 38]]⟩,
  ⟨[(5, 7)], 1, [43, 44], [[42, 43, 44]]⟩,
  ⟨[(4, 8)], 2, [28, 33], [[32, 33, 43], [28, 31, 32]]⟩,
  ⟨[], 1, [2], [[1, 2, 33]]⟩,
  ⟨[(4, 7)], 2, [0, 4], [[4, 5, 44], [0, 2, 5]]⟩,
  ⟨[(3, 7), (5, 8)], 2, [25, 45], [[40, 41, 45], [23, 25, 41]]⟩,
  ⟨[(7, 8)], 1, [19, 20], [[19, 20, 25]]⟩,
  ⟨[(7, 8)], 2, [21, 46], [[20, 21, 47], [45, 46, 47]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 46]]⟩,
  ⟨[(6, 10)], 2, [8, 12], [[12, 13, 15], [8, 11, 13]]⟩,
  ⟨[(1, 9), (5, 10)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(6, 9), (8, 10)], 2, [14, 17], [[17, 18, 21], [14, 16, 18]]⟩,
  ⟨[(0, 3), (1, 6), (2, 8), (3, 6), (4, 5), (5, 9), (6, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 9064777, 17453385, 2219462985, 17, 2121, 4, 1200457, 69961],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [13], [], [2], [], [], [2, 3], [], [], [5], [], [4, 5], [], [], [1], [], [], [0, 1], [], [], [], [9], [], [26], [], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 18, 19, 23, 24, 25, 26, 27], [26, 27], [], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 18, 19], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 18, 19, 23, 24], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 18, 19, 22, 23, 24, 25, 26, 27], [2, 3, 20], [19], [23], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11], [9, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [12, 13], [0, 1, 4, 5, 6, 7, 8], [4, 5, 6], [0, 1, 7]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3101


open D3101
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3101
namespace Bench.D3102
namespace D3102
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 15), (1, 2), (1, 15), (1, 18), (2, 3), (2, 18), (3, 4), (3, 18), (3, 19), (4, 5), (4, 16), (4, 19), (5, 6), (5, 14), (5, 16), (5, 20), (6, 7), (6, 20), (7, 8), (7, 17), (7, 20), (8, 9), (8, 12), (8, 17), (9, 10), (9, 12), (10, 11), (10, 12), (10, 13), (10, 14), (11, 13), (11, 15), (12, 14), (12, 17), (13, 14), (13, 15), (13, 16), (13, 18), (13, 19), (14, 16), (14, 17), (14, 20), (15, 18), (16, 19), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 33], [[1, 2, 33]]⟩,
  ⟨[(0, 1)], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[], 1, [5, 44], [[4, 5, 44]]⟩,
  ⟨[(0, 2)], 2, [32, 39], [[37, 39, 44], [32, 33, 37]]⟩,
  ⟨[], 1, [40, 47], [[39, 40, 47]]⟩,
  ⟨[(3, 4)], 1, [38, 45], [[38, 40, 45]]⟩,
  ⟨[(4, 5)], 1, [36, 41], [[36, 38, 41]]⟩,
  ⟨[(2, 6)], 2, [28, 31], [[30, 31, 36], [28, 30, 32]]⟩,
  ⟨[(3, 6)], 1, [9, 10], [[9, 10, 47]]⟩,
  ⟨[(4, 6)], 2, [8, 12], [[8, 10, 13], [12, 13, 45]]⟩,
  ⟨[(2, 6)], 2, [11, 15], [[11, 12, 16], [15, 16, 41]]⟩,
  ⟨[], 1, [17, 43], [[15, 17, 43]]⟩,
  ⟨[], 1, [42, 46], [[42, 43, 46]]⟩,
  ⟨[(3, 9)], 2, [29, 35], [[34, 35, 42], [29, 31, 34]]⟩,
  ⟨[(0, 8), (4, 9)], 2, [3, 6], [[6, 7, 9], [3, 5, 7]]⟩,
  ⟨[(3, 9)], 1, [21, 22], [[21, 22, 46]]⟩,
  ⟨[(4, 10)], 2, [20, 24], [[20, 21, 25], [24, 25, 35]]⟩,
  ⟨[(4, 9), (7, 10)], 2, [14, 18], [[18, 19, 22], [14, 17, 19]]⟩,
  ⟨[(0, 9), (7, 10)], 2, [23, 26], [[23, 24, 27], [26, 27, 29]]⟩,
  ⟨[(0, 1), (1, 8), (2, 3), (4, 6), (5, 8), (6, 7), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18106697, 1150568777, 35145, 4, 4425, 2378057, 33, 1097, 133449],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [26], [], [], [8], [], [7, 8], [], [], [], [15], [], [], [13], [], [], [3], [], [], [2, 3], [], [], [4], [], [0], [], [0, 1], [], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12], [19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [2, 3, 4, 5, 6, 9, 11, 12], [4, 5], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 25, 26], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 18, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21], [13, 14], [2, 3, 6, 11, 12], [12], [25, 26], [15, 16], [2, 3, 6], [7, 8, 17]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3102


open D3102
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3102
namespace Bench.D3103
namespace D3103
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 14), (0, 16), (1, 2), (1, 14), (2, 3), (2, 12), (2, 14), (2, 18), (3, 4), (3, 18), (4, 5), (4, 18), (4, 20), (5, 6), (5, 20), (6, 7), (6, 13), (6, 20), (7, 8), (7, 13), (7, 19), (8, 9), (8, 12), (8, 17), (8, 19), (9, 10), (9, 15), (9, 17), (10, 11), (10, 15), (10, 16), (11, 16), (12, 14), (12, 17), (12, 18), (12, 19), (13, 18), (13, 19), (13, 20), (14, 15), (14, 16), (14, 17), (15, 16), (15, 17), (18, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [41, 43, 45], [[41, 43, 45]]⟩,
  ⟨[(0, 2)], 1, [42, 44], [[41, 42, 44]]⟩,
  ⟨[(0, 3)], 1, [28, 29], [[28, 29, 45]]⟩,
  ⟨[(0, 4)], 2, [27, 32], [[27, 28, 31], [31, 32, 44]]⟩,
  ⟨[(2, 4)], 1, [2, 3], [[2, 3, 42]]⟩,
  ⟨[(1, 5)], 1, [34, 35], [[34, 35, 43]]⟩,
  ⟨[(4, 6)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(5, 6)], 2, [4, 7], [[4, 5, 8], [7, 8, 34]]⟩,
  ⟨[(1, 7)], 1, [33], [[1, 3, 33]]⟩,
  ⟨[(2, 6)], 2, [30], [[30, 32, 33]]⟩,
  ⟨[(0, 5), (4, 6)], 2, [23, 24], [[23, 25, 29], [24, 25, 35]]⟩,
  ⟨[(1, 6)], 1, [9, 36], [[7, 9, 36]]⟩,
  ⟨[(1, 6)], 2, [26, 46], [[36, 37, 46], [24, 26, 37]]⟩,
  ⟨[], 1, [38, 39], [[38, 39, 46]]⟩,
  ⟨[], 1, [21, 22], [[21, 22, 39]]⟩,
  ⟨[(7, 9)], 1, [40, 47], [[38, 40, 47]]⟩,
  ⟨[(8, 10)], 2, [17, 19], [[18, 19, 40], [17, 18, 21]]⟩,
  ⟨[(6, 9), (7, 10)], 2, [20], [[20, 22, 26]]⟩,
  ⟨[(1, 9)], 1, [6, 11], [[6, 9, 11]]⟩,
  ⟨[(8, 9)], 2, [10, 14], [[10, 11, 13], [13, 14, 47]]⟩,
  ⟨[(7, 9)], 2, [12, 15], [[12, 14, 16], [15, 16, 19]]⟩,
  ⟨[(1, 2), (2, 8), (3, 7), (4, 9), (5, 10), (7, 8), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[145, 300113, 4, 278041681, 8, 34772049, 529, 4363345, 17489],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [20], [], [], [18, 20], [], [], [4], [], [2, 4], [], [], [0], [], [], [0, 1], [], [7], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [], [5], [], [], [14], [], [23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [18, 19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15], [13], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13], [0, 1, 2, 3, 4, 6, 8], [7, 9], [0, 1, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 25, 27], [22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 18, 19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 25, 26, 27], [14, 25], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10], [2, 3, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3103


open D3103
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3103
namespace Bench.D3108
namespace D3108
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 15), (1, 19), (2, 3), (2, 12), (2, 14), (2, 15), (3, 4), (3, 14), (3, 18), (4, 5), (4, 18), (5, 6), (5, 13), (5, 18), (6, 7), (6, 12), (6, 13), (6, 17), (7, 8), (7, 17), (8, 9), (8, 17), (8, 21), (9, 10), (9, 21), (10, 11), (10, 20), (10, 21), (11, 16), (11, 19), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 18), (14, 18), (15, 16), (15, 19), (16, 17), (16, 19), (16, 20), (17, 20), (17, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [11, 12, 42], [[11, 12, 42]]⟩,
  ⟨[], 1, [40, 41], [[40, 41, 42]]⟩,
  ⟨[(2, 3)], 1, [35, 36], [[35, 36, 40]]⟩,
  ⟨[(0, 3)], 2, [6, 7], [[6, 8, 11], [7, 8, 36]]⟩,
  ⟨[(2, 4)], 1, [16, 17], [[16, 17, 41]]⟩,
  ⟨[(0, 5)], 2, [15, 19], [[15, 16, 20], [19, 20, 35]]⟩,
  ⟨[(2, 5)], 1, [9, 37], [[7, 9, 37]]⟩,
  ⟨[], 1, [38, 43], [[37, 38, 43]]⟩,
  ⟨[], 1, [44, 46], [[43, 44, 46]]⟩,
  ⟨[(5, 8)], 2, [3, 5], [[4, 5, 44], [3, 4, 9]]⟩,
  ⟨[(0, 7), (1, 8)], 2, [10, 13], [[10, 12, 14], [13, 14, 17]]⟩,
  ⟨[(2, 7), (6, 8)], 2, [21, 45], [[38, 39, 45], [19, 21, 39]]⟩,
  ⟨[(1, 8)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [33], [[1, 2, 33]]⟩,
  ⟨[(5, 8)], 2, [32], [[32, 33, 46]]⟩,
  ⟨[(1, 7)], 2, [34, 48], [[32, 34, 47], [45, 47, 48]]⟩,
  ⟨[(7, 8)], 1, [29, 30], [[29, 30, 34]]⟩,
  ⟨[(7, 8)], 2, [31, 49], [[30, 31, 50], [48, 49, 50]]⟩,
  ⟨[(1, 9)], 1, [18, 23], [[18, 21, 23]]⟩,
  ⟨[(1, 9)], 2, [22, 26], [[22, 23, 25], [25, 26, 49]]⟩,
  ⟨[(8, 9)], 2, [24, 27], [[27, 28, 31], [24, 26, 28]]⟩,
  ⟨[(0, 5), (1, 5), (2, 3), (4, 6), (5, 6), (7, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 74825, 265, 17, 4987331657, 2139209, 4169, 4, 1229235273, 71607369],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [12], [], [], [], [18], [], [25], [], [], [15], [], [], [15, 16], [], [15, 16, 22, 23, 24, 25, 26, 27, 28, 29], [22], [], [], [4], [], [2, 4], [], [], [1], [], [], [0, 1], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [7], [15, 16, 24, 25, 26, 27, 28, 29], [26], [18, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 22, 23, 24, 25, 26, 27, 28, 29], [14, 15, 16, 22, 23, 24, 25, 26, 27, 28, 29], [15, 16, 24, 25, 28, 29], [15, 16, 24], [25, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [12, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [7, 8], [0, 1, 2, 3, 4, 5, 6], [2, 3, 4], [0, 1, 5]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3108


open D3108
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3108
namespace Bench.D3109
namespace D3109
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 13), (0, 14), (0, 16), (1, 2), (1, 16), (2, 3), (2, 15), (2, 16), (3, 4), (3, 12), (3, 15), (3, 17), (3, 21), (4, 5), (4, 21), (5, 6), (5, 20), (5, 21), (6, 7), (6, 19), (6, 20), (7, 8), (7, 19), (8, 9), (8, 18), (8, 19), (9, 10), (9, 18), (10, 11), (10, 12), (10, 13), (10, 18), (11, 13), (12, 13), (12, 14), (12, 15), (12, 17), (12, 18), (13, 14), (14, 15), (14, 16), (15, 16), (17, 18), (17, 20), (17, 21), (18, 19), (18, 20), (19, 20), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 34], [[1, 2, 34]]⟩,
  ⟨[], 1, [30, 32], [[30, 32, 34]]⟩,
  ⟨[], 1, [31, 35], [[31, 32, 35]]⟩,
  ⟨[(0, 2)], 2, [3, 36], [[35, 36, 40], [2, 3, 40]]⟩,
  ⟨[], 1, [37, 41], [[36, 37, 41]]⟩,
  ⟨[(2, 3)], 2, [4, 43], [[3, 4, 42], [41, 42, 43]]⟩,
  ⟨[(3, 4)], 1, [0, 6], [[0, 4, 6]]⟩,
  ⟨[(3, 4)], 2, [5, 8], [[8, 9, 43], [5, 6, 9]]⟩,
  ⟨[(2, 4)], 2, [7, 11], [[7, 8, 12], [11, 12, 37]]⟩,
  ⟨[], 1, [13, 38], [[11, 13, 38]]⟩,
  ⟨[(0, 5)], 2, [33, 44], [[38, 39, 44], [31, 33, 39]]⟩,
  ⟨[(0, 6)], 1, [14, 46], [[13, 14, 46]]⟩,
  ⟨[(6, 7)], 1, [10, 16], [[10, 14, 16]]⟩,
  ⟨[], 1, [15, 19], [[15, 16, 19]]⟩,
  ⟨[(6, 8)], 2, [18, 45], [[18, 19, 50], [45, 46, 50]]⟩,
  ⟨[(0, 8)], 2, [48], [[44, 45, 48]]⟩,
  ⟨[(0, 8)], 1, [17, 22], [[17, 18, 22]]⟩,
  ⟨[(0, 8)], 2, [21, 47], [[47, 48, 49], [21, 22, 49]]⟩,
  ⟨[], 1, [26, 27], [[26, 27, 47]]⟩,
  ⟨[(8, 9)], 2, [20, 23], [[23, 24, 27], [20, 21, 24]]⟩,
  ⟨[(5, 9), (8, 10)], 2, [25, 28], [[28, 29, 33], [25, 26, 29]]⟩,
  ⟨[(0, 3), (1, 2), (2, 4), (3, 7), (4, 6), (5, 7), (6, 7), (7, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2209, 4, 8, 289, 16, 8353, 76711073, 2262177, 296097, 16545],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [21], [], [], [20, 21], [], [], [17], [], [], [], [12], [], [], [11, 12], [], [], [7], [], [3], [], [], [2, 3], [], [1], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [17, 18, 19, 20, 21, 22, 23, 24], [17, 18], [16], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16], [26], [19, 20, 21, 22, 23], [22], [19, 20, 21], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [9, 10, 11, 12, 13], [13], [2, 3, 4], [2, 3, 4, 5, 6, 7], [6, 7], [9, 11, 12]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3109


open D3109
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3109
namespace Bench.D3131
namespace D3131
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 17), (1, 18), (2, 3), (2, 18), (3, 4), (3, 12), (3, 13), (3, 18), (4, 5), (4, 13), (4, 19), (5, 6), (5, 19), (6, 7), (6, 14), (6, 15), (6, 19), (7, 8), (7, 15), (8, 9), (8, 15), (8, 16), (9, 10), (9, 16), (9, 20), (10, 11), (10, 20), (11, 17), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 19), (14, 15), (14, 19), (15, 16), (16, 17), (16, 20), (17, 18), (17, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [39, 40, 42], [[39, 40, 42]]⟩,
  ⟨[], 1, [18, 20], [[18, 20, 42]]⟩,
  ⟨[(2, 3)], 1, [19, 41], [[18, 19, 41]]⟩,
  ⟨[(0, 3)], 2, [33, 35], [[34, 35, 41], [33, 34, 39]]⟩,
  ⟨[(3, 4)], 1, [9, 10], [[9, 10, 33]]⟩,
  ⟨[(1, 4)], 2, [8, 14], [[13, 14, 40], [8, 10, 13]]⟩,
  ⟨[(2, 4)], 2, [12, 15], [[12, 14, 16], [15, 16, 20]]⟩,
  ⟨[(1, 5)], 1, [11, 38], [[9, 11, 38]]⟩,
  ⟨[], 1, [37, 46], [[37, 38, 46]]⟩,
  ⟨[(3, 7)], 2, [43, 44], [[36, 37, 44], [35, 36, 43]]⟩,
  ⟨[], 1, [45, 47], [[44, 45, 47]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 47]]⟩,
  ⟨[(8, 9)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(3, 8)], 2, [0, 5], [[4, 5, 46], [0, 2, 4]]⟩,
  ⟨[(5, 8)], 2, [3, 6], [[3, 5, 7], [6, 7, 11]]⟩,
  ⟨[(6, 9)], 1, [24, 25], [[24, 25, 43]]⟩,
  ⟨[(7, 9)], 2, [23, 28], [[27, 28, 45], [23, 25, 27]]⟩,
  ⟨[(3, 9)], 2, [26, 29], [[29, 30, 32], [26, 28, 30]]⟩,
  ⟨[(0, 9), (7, 10)], 2, [17, 21], [[21, 22, 24], [17, 19, 22]]⟩,
  ⟨[(0, 5), (1, 8), (2, 6), (3, 6), (5, 8), (6, 9), (7, 10), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 1097, 299337, 561481, 35819849, 4, 33, 16713, 279089481],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [10], [], [], [7], [], [], [], [7, 8], [], [21], [], [], [18], [], [], [], [18, 19], [], [1], [], [0, 1], [], [], [5], [], [], [3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3], [22], [18, 19, 20, 21, 22, 24, 26, 27], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 6, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [7, 8, 9, 10, 16, 17], [7, 8, 17], [18, 19, 20, 21, 26, 27], [20, 21], [25], [18, 19, 26], [0, 1, 6], [0, 1, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [4, 5], [9, 10], [0, 1, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3131


open D3131
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3131
noncomputable def D3098seed1_0 := weave 18 Bench.D3098.init Bench.D3100.init
noncomputable def D3098seed1_1 := weave 18 Bench.D3101.init Bench.D3102.init
noncomputable def D3098seed1_2 := weave 18 Bench.D3103.init Bench.D3108.init
noncomputable def D3098seed1_3 := weave 18 Bench.D3109.init Bench.D3131.init
noncomputable def D3098seed2_0 := weave 19 D3098seed1_0 D3098seed1_1
noncomputable def D3098seed2_1 := weave 19 D3098seed1_2 D3098seed1_3
noncomputable def D3098seed3_0 := weave 20 D3098seed2_0 D3098seed2_1
theorem D3098v0 : Verified Wide12x3.dims Wide12x3.wires D3098seed3_0 0 D3098seed3_0 := start _ _ _
theorem D3098ck9 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 9 D3098seed3_0 = true := by decide +kernel
theorem D3098v9 : Verified Wide12x3.dims Wide12x3.wires D3098seed3_0 9 (validMask Wide12x3.dims) := chunk_verified (n:=9) Wide12x3.good Wide12x3.perm D3098v0 D3098ck9
theorem D3098split3_0 : Full Wide12x2.dims Wide12x2.wires D3098seed2_0 9 ∧ Full Wide12x2.dims Wide12x2.wires D3098seed2_1 9 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D3098v9
theorem D3098split2_0 : Full Wide12x1.dims Wide12x1.wires D3098seed1_0 9 ∧ Full Wide12x1.dims Wide12x1.wires D3098seed1_1 9 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D3098split3_0.1
theorem D3098split2_1 : Full Wide12x1.dims Wide12x1.wires D3098seed1_2 9 ∧ Full Wide12x1.dims Wide12x1.wires D3098seed1_3 9 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D3098split3_0.2
theorem D3098split1_0 : Full gs net Bench.D3098.init 9 ∧ Full gs net Bench.D3100.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D3098split2_0.1
theorem D3098split1_1 : Full gs net Bench.D3101.init 9 ∧ Full gs net Bench.D3102.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D3098split2_0.2
theorem D3098split1_2 : Full gs net Bench.D3103.init 9 ∧ Full gs net Bench.D3108.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D3098split2_1.1
theorem D3098split1_3 : Full gs net Bench.D3109.init 9 ∧ Full gs net Bench.D3131.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D3098split2_1.2
theorem Bench.D3098.result : Certified Bench.D3098.D3098.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3098.program_ok routing D3098split1_0.1
#print axioms Bench.D3098.result
theorem Bench.D3100.result : Certified Bench.D3100.D3100.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3100.program_ok routing D3098split1_0.2
#print axioms Bench.D3100.result
theorem Bench.D3101.result : Certified Bench.D3101.D3101.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3101.program_ok routing D3098split1_1.1
#print axioms Bench.D3101.result
theorem Bench.D3102.result : Certified Bench.D3102.D3102.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3102.program_ok routing D3098split1_1.2
#print axioms Bench.D3102.result
theorem Bench.D3103.result : Certified Bench.D3103.D3103.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3103.program_ok routing D3098split1_2.1
#print axioms Bench.D3103.result
theorem Bench.D3108.result : Certified Bench.D3108.D3108.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3108.program_ok routing D3098split1_2.2
#print axioms Bench.D3108.result
theorem Bench.D3109.result : Certified Bench.D3109.D3109.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3109.program_ok routing D3098split1_3.1
#print axioms Bench.D3109.result
theorem Bench.D3131.result : Certified Bench.D3131.D3131.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3131.program_ok routing D3098split1_3.2
#print axioms Bench.D3131.result
