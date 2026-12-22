import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D3150
namespace D3150
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 12), (1, 2), (1, 12), (1, 16), (2, 3), (2, 16), (3, 4), (3, 13), (3, 15), (3, 16), (4, 5), (4, 15), (4, 19), (5, 6), (5, 19), (6, 7), (6, 14), (6, 19), (7, 8), (7, 13), (7, 14), (7, 18), (8, 9), (8, 18), (9, 10), (9, 18), (9, 21), (10, 11), (10, 21), (11, 12), (11, 20), (11, 21), (12, 16), (12, 20), (13, 14), (13, 15), (13, 16), (13, 17), (13, 18), (14, 15), (14, 19), (15, 19), (16, 17), (16, 20), (17, 18), (17, 20), (17, 21), (18, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [46, 48, 49], [[46, 48, 49]]⟩,
  ⟨[(1, 2)], 1, [47, 50], [[47, 48, 50]]⟩,
  ⟨[(2, 3)], 1, [44, 45], [[44, 45, 47]]⟩,
  ⟨[(0, 4)], 2, [38, 40], [[39, 40, 46], [38, 39, 44]]⟩,
  ⟨[(0, 4)], 1, [34, 35], [[34, 35, 45]]⟩,
  ⟨[(4, 5)], 1, [4, 5], [[4, 5, 34]]⟩,
  ⟨[], 1, [3, 7], [[3, 5, 7]]⟩,
  ⟨[(3, 6)], 2, [6, 9], [[6, 7, 11], [9, 11, 38]]⟩,
  ⟨[(5, 7)], 1, [0, 2], [[0, 2, 4]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(4, 7)], 2, [32], [[31, 32, 35]]⟩,
  ⟨[(2, 6)], 2, [33], [[32, 33, 50]]⟩,
  ⟨[(5, 6)], 1, [10, 37], [[9, 10, 37]]⟩,
  ⟨[], 1, [36, 41], [[36, 37, 41]]⟩,
  ⟨[(0, 8)], 2, [22, 23], [[21, 22, 36], [21, 23, 40]]⟩,
  ⟨[(7, 8)], 1, [17, 18], [[17, 18, 22]]⟩,
  ⟨[(0, 8)], 2, [19, 43], [[18, 19, 42], [41, 42, 43]]⟩,
  ⟨[(6, 8)], 2, [8, 14], [[13, 14, 43], [8, 10, 13]]⟩,
  ⟨[(6, 8)], 2, [12, 15], [[12, 14, 16], [15, 16, 19]]⟩,
  ⟨[(5, 9)], 1, [29, 30], [[29, 30, 33]]⟩,
  ⟨[(1, 9)], 2, [26, 27], [[26, 28, 30], [27, 28, 49]]⟩,
  ⟨[(7, 9)], 2, [20, 24], [[24, 25, 27], [20, 23, 25]]⟩,
  ⟨[(0, 4), (1, 3), (3, 6), (4, 8), (6, 8), (7, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 585, 299337, 1097, 33, 549755814473, 8556873, 16713, 4916941129, 286429513],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [19], [], [], [22], [], [], [], [20, 22], [], [8], [], [], [5], [], [], [5, 6], [], [5, 6, 7, 8, 9, 10, 11, 12, 14, 15], [11], [], [], [1], [], [0, 1], [], [], [2], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [2, 4], [19, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [5, 6, 7, 8, 9, 10, 14, 15], [15], [20, 21, 22], [], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [5, 6, 7, 8, 9, 10], [5, 6, 9], [7, 8], [20, 21, 22, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 25, 26, 27, 28, 29], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 25, 28, 29], [0, 1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 25, 29], [0, 1, 3], [2, 4, 16]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3150


open D3150
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3150
namespace Bench.D3188
namespace D3188
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 12), (0, 18), (1, 2), (1, 12), (2, 3), (2, 12), (2, 15), (3, 4), (3, 15), (3, 16), (4, 5), (4, 16), (5, 6), (5, 16), (5, 17), (6, 7), (6, 17), (7, 8), (7, 13), (7, 17), (8, 9), (8, 13), (8, 19), (9, 10), (9, 19), (9, 20), (10, 11), (10, 20), (11, 18), (11, 20), (12, 13), (12, 14), (12, 15), (12, 18), (13, 14), (13, 17), (13, 18), (13, 19), (14, 15), (14, 16), (14, 17), (15, 16), (16, 17), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [22, 24, 26], [[22, 24, 26]]⟩,
  ⟨[(1, 2)], 1, [23, 39], [[23, 24, 39]]⟩,
  ⟨[], 1, [38, 45], [[38, 39, 45]]⟩,
  ⟨[(1, 3)], 2, [27, 46], [[26, 27, 47], [45, 46, 47]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 46]]⟩,
  ⟨[(4, 5)], 1, [3], [[1, 3, 30]]⟩,
  ⟨[(1, 4)], 2, [2, 32], [[2, 3, 35], [32, 35, 38]]⟩,
  ⟨[], 1, [33, 36], [[32, 33, 36]]⟩,
  ⟨[(5, 6)], 1, [34, 40], [[33, 34, 40]]⟩,
  ⟨[], 1, [41, 43], [[40, 41, 43]]⟩,
  ⟨[(5, 8)], 2, [37, 44], [[41, 42, 44], [36, 37, 42]]⟩,
  ⟨[(1, 7), (3, 8)], 2, [25, 28], [[25, 27, 29], [28, 29, 31]]⟩,
  ⟨[(1, 7), (2, 8)], 2, [19, 21], [[20, 21, 37], [19, 20, 23]]⟩,
  ⟨[(5, 8)], 1, [10, 11], [[10, 11, 43]]⟩,
  ⟨[(6, 9)], 2, [6, 7], [[7, 8, 34], [6, 8, 10]]⟩,
  ⟨[(4, 8)], 2, [0, 4], [[4, 5, 7], [0, 2, 5]]⟩,
  ⟨[(6, 9)], 1, [9, 13], [[9, 11, 13]]⟩,
  ⟨[(3, 9)], 2, [12, 16], [[12, 13, 15], [15, 16, 44]]⟩,
  ⟨[(5, 9)], 2, [14, 17], [[17, 18, 21], [14, 16, 18]]⟩,
  ⟨[(0, 8), (1, 6), (2, 4), (4, 5), (5, 9), (6, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 1200721, 8589934596, 273, 2129, 70225, 8, 17453649, 139088465],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [6], [], [5, 6], [], [], [8], [], [], [4], [], [2, 4], [], [], [1], [], [], [0, 1], [], [11], [], [], [27], [], [], [12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27], [12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18], [], [5, 6, 7], [19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17], [0, 1, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 19, 20], [11, 26], [5, 6, 7, 17], [5, 6, 7, 8, 9, 16, 17], [2, 3, 4, 5, 6, 7, 8, 9, 14, 16, 17], [8, 9], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27], [23, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3188


open D3188
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3188
namespace Bench.D3191
namespace D3191
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 14), (1, 17), (2, 3), (2, 14), (3, 4), (3, 12), (3, 14), (4, 5), (4, 12), (5, 6), (5, 12), (5, 15), (5, 18), (6, 7), (6, 18), (7, 8), (7, 18), (7, 19), (8, 9), (8, 19), (9, 10), (9, 16), (9, 19), (10, 11), (10, 16), (10, 20), (11, 17), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (13, 14), (13, 16), (13, 17), (13, 20), (14, 17), (15, 16), (15, 18), (15, 19), (16, 19), (16, 20), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [27, 29, 31], [[27, 29, 31]]⟩,
  ⟨[], 1, [30, 46], [[30, 31, 46]]⟩,
  ⟨[], 1, [38, 39], [[38, 39, 46]]⟩,
  ⟨[(1, 3)], 2, [28, 37], [[37, 39, 45], [28, 29, 45]]⟩,
  ⟨[], 1, [32, 35], [[32, 35, 37]]⟩,
  ⟨[], 1, [34, 41], [[34, 35, 41]]⟩,
  ⟨[], 1, [43, 44], [[41, 43, 44]]⟩,
  ⟨[(3, 6)], 2, [24, 26], [[25, 26, 44], [24, 25, 28]]⟩,
  ⟨[(1, 6), (4, 7)], 2, [33, 40], [[36, 38, 40], [32, 33, 36]]⟩,
  ⟨[(2, 7)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(2, 6)], 2, [0, 4], [[0, 2, 5], [4, 5, 40]]⟩,
  ⟨[(5, 7)], 1, [14, 15], [[14, 15, 34]]⟩,
  ⟨[(3, 7)], 2, [16, 47], [[15, 16, 42], [42, 43, 47]]⟩,
  ⟨[], 1, [20, 21], [[20, 21, 47]]⟩,
  ⟨[(7, 9)], 2, [13, 17], [[17, 18, 20], [13, 16, 18]]⟩,
  ⟨[(4, 8), (7, 9)], 2, [19, 22], [[22, 23, 26], [19, 21, 23]]⟩,
  ⟨[(2, 9)], 1, [9, 10], [[9, 10, 33]]⟩,
  ⟨[(3, 10)], 2, [8, 11], [[8, 9, 12], [11, 12, 14]]⟩,
  ⟨[(3, 9), (5, 10)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(0, 6), (1, 9), (2, 10), (4, 5), (6, 7), (7, 8), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 4294967881, 17, 35145, 38414665, 4, 67913, 2238793, 558508361],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [13], [], [1], [], [], [0, 1], [], [2], [], [2, 3], [], [], [], [8], [], [7, 8], [], [], [6], [], [], [5, 6], [], [19], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [27], [], [0, 1, 4], [2, 3, 12], [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 18, 20, 21], [0, 1, 4, 17], [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 18, 20, 21, 22], [0, 1, 4, 13, 14, 16, 17], [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 18, 19, 20, 21, 22, 23, 24], [13, 14], [5, 6, 7, 8, 9, 10, 11, 18, 20], [10], [7, 8, 9, 10, 11], [5, 6, 18], [19, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [7, 8, 9]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3191


open D3191
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3191
namespace Bench.D3248
namespace D3248
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 20), (0, 21), (1, 2), (1, 14), (1, 15), (1, 21), (2, 3), (2, 15), (2, 17), (3, 4), (3, 17), (4, 5), (4, 16), (4, 17), (5, 6), (5, 13), (5, 16), (6, 7), (6, 13), (7, 8), (7, 12), (7, 13), (8, 9), (8, 12), (9, 10), (9, 12), (9, 19), (10, 11), (10, 19), (11, 19), (11, 20), (12, 13), (12, 14), (12, 18), (12, 19), (13, 14), (13, 15), (13, 16), (14, 15), (14, 18), (14, 21), (15, 16), (15, 17), (16, 17), (18, 19), (18, 20), (18, 21), (19, 20), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [47, 48, 50], [[47, 48, 50]]⟩,
  ⟨[(1, 2)], 1, [41, 42], [[41, 42, 48]]⟩,
  ⟨[], 1, [5, 7], [[5, 7, 42]]⟩,
  ⟨[(1, 3)], 2, [0, 2], [[2, 3, 50], [0, 3, 7]]⟩,
  ⟨[(2, 4)], 1, [34, 35], [[34, 35, 41]]⟩,
  ⟨[(0, 4)], 2, [36, 49], [[46, 47, 49], [35, 36, 46]]⟩,
  ⟨[(4, 5)], 1, [27, 28], [[27, 28, 36]]⟩,
  ⟨[(0, 6)], 1, [33, 37], [[33, 34, 37]]⟩,
  ⟨[(6, 7)], 1, [22, 23], [[22, 23, 33]]⟩,
  ⟨[(5, 8)], 2, [21, 24], [[24, 25, 27], [21, 22, 25]]⟩,
  ⟨[(2, 8)], 1, [32], [[1, 2, 32]]⟩,
  ⟨[(4, 7)], 2, [31], [[31, 32, 49]]⟩,
  ⟨[(1, 7)], 2, [6, 38], [[5, 6, 40], [37, 38, 40]]⟩,
  ⟨[(0, 6), (1, 7)], 2, [26, 29], [[26, 28, 30], [29, 30, 31]]⟩,
  ⟨[(5, 7)], 1, [19, 20], [[19, 20, 23]]⟩,
  ⟨[], 1, [16, 17], [[16, 17, 20]]⟩,
  ⟨[(1, 8)], 2, [18, 43], [[17, 18, 39], [38, 39, 43]]⟩,
  ⟨[], 1, [44, 45], [[43, 44, 45]]⟩,
  ⟨[(0, 10)], 2, [4, 10], [[9, 10, 44], [4, 6, 9]]⟩,
  ⟨[(0, 9), (8, 10)], 2, [13, 15], [[14, 15, 45], [13, 14, 18]]⟩,
  ⟨[(8, 9)], 2, [8, 11], [[11, 12, 15], [8, 10, 12]]⟩,
  ⟨[(0, 3), (1, 3), (2, 9), (3, 10), (4, 8), (5, 10), (6, 7), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4794641, 141585, 33, 65, 18705, 1041, 34364533009, 287910161, 4, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [], [26], [], [5], [], [], [1], [], [], [0, 1], [], [], [3], [], [9], [], [], [9, 10], [], [18], [], [17, 18], [], [], [11], [11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [9, 10, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 19, 20], [], [17, 18, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8], [3, 7], [13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 19, 20, 24], [26, 27], [0, 1, 2, 4, 5, 6], [4, 5], [0, 1, 2], [17, 18, 21, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 19, 20, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 19, 20, 24, 26, 27, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3248


open D3248
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3248
namespace Bench.D3885
namespace D3885
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 15), (0, 16), (1, 2), (1, 16), (2, 3), (2, 12), (2, 16), (2, 20), (3, 4), (3, 20), (4, 5), (4, 17), (4, 18), (4, 20), (5, 6), (5, 18), (6, 7), (6, 14), (6, 18), (7, 8), (7, 14), (8, 9), (8, 13), (8, 14), (8, 19), (9, 10), (9, 19), (10, 11), (10, 15), (10, 19), (11, 15), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 20), (13, 14), (13, 15), (13, 19), (14, 17), (14, 18), (15, 16), (15, 19), (17, 18), (17, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[], 1, [29, 30], [[29, 30, 32]]⟩,
  ⟨[], 1, [31, 45], [[30, 31, 45]]⟩,
  ⟨[(0, 3)], 1, [3, 44], [[2, 3, 44]]⟩,
  ⟨[], 1, [35, 36], [[35, 36, 44]]⟩,
  ⟨[(0, 5)], 2, [33, 41], [[33, 35, 40], [40, 41, 45]]⟩,
  ⟨[(4, 5)], 1, [34, 39], [[33, 34, 39]]⟩,
  ⟨[(5, 6)], 1, [37, 42], [[34, 37, 42]]⟩,
  ⟨[(6, 7)], 1, [38, 47], [[37, 38, 47]]⟩,
  ⟨[(0, 8)], 2, [8, 9], [[7, 9, 38], [7, 8, 36]]⟩,
  ⟨[(4, 7), (5, 8)], 2, [25, 26], [[24, 26, 41], [24, 25, 39]]⟩,
  ⟨[(3, 7), (4, 8)], 2, [0, 4], [[4, 5, 8], [0, 3, 5]]⟩,
  ⟨[(0, 8)], 1, [13, 15], [[13, 15, 47]]⟩,
  ⟨[(6, 9)], 2, [14, 43], [[13, 14, 46], [42, 43, 46]]⟩,
  ⟨[(2, 8), (4, 9)], 2, [23, 27], [[23, 26, 28], [27, 28, 31]]⟩,
  ⟨[(5, 8), (6, 9)], 2, [6, 10], [[6, 9, 11], [10, 11, 15]]⟩,
  ⟨[(4, 9)], 1, [19, 20], [[19, 20, 43]]⟩,
  ⟨[(2, 9)], 2, [12, 16], [[12, 14, 17], [16, 17, 20]]⟩,
  ⟨[(2, 9), (3, 10)], 2, [18, 21], [[21, 22, 25], [18, 19, 22]]⟩,
  ⟨[(0, 7), (1, 7), (2, 8), (3, 4), (4, 8), (5, 8), (6, 9), (7, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[145, 19207249, 595025, 4, 8, 9297, 17489, 69538897, 529],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [13], [], [], [12, 13], [], [], [5], [], [], [], [5, 6], [], [2], [], [], [2, 3], [], [1], [], [], [0, 1], [], [], [7], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 15, 16, 18, 19, 20], [2, 3, 4, 5, 6, 9, 10, 11, 16, 18, 19], [12, 13, 17, 23, 24], [12, 13, 17], [5, 6, 11, 16, 18], [16], [0, 1, 15], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 23, 24], [14], [2, 3, 4, 9, 10], [2, 3, 4], [24], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [9], [5, 6, 11]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3885


open D3885
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3885
namespace Bench.D5078
namespace D5078
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 17), (1, 19), (2, 3), (2, 16), (2, 17), (3, 4), (3, 16), (4, 5), (4, 12), (4, 15), (4, 16), (5, 6), (5, 15), (6, 7), (6, 14), (6, 15), (7, 8), (7, 13), (7, 14), (8, 9), (8, 13), (9, 10), (9, 12), (9, 13), (9, 18), (9, 20), (10, 11), (10, 20), (11, 19), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (14, 15), (16, 17), (17, 18), (17, 19), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [45, 46, 47], [[45, 46, 47]]⟩,
  ⟨[(0, 2)], 1, [43, 44], [[43, 44, 45]]⟩,
  ⟨[(2, 3)], 1, [38, 39], [[38, 39, 43]]⟩,
  ⟨[(1, 3)], 2, [26, 29], [[28, 29, 46], [26, 28, 39]]⟩,
  ⟨[(2, 4)], 1, [4, 5], [[4, 5, 44]]⟩,
  ⟨[(4, 5)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(1, 5)], 2, [7, 37], [[7, 8, 42], [37, 38, 42]]⟩,
  ⟨[(0, 6)], 1, [32, 33], [[32, 33, 47]]⟩,
  ⟨[(2, 6)], 2, [25, 30], [[30, 31, 33], [25, 29, 31]]⟩,
  ⟨[(2, 7)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(4, 6)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(3, 6)], 1, [27, 34], [[26, 27, 34]]⟩,
  ⟨[], 1, [35, 40], [[34, 35, 40]]⟩,
  ⟨[(6, 8)], 1, [23, 24], [[23, 24, 27]]⟩,
  ⟨[(6, 8)], 2, [20, 22], [[20, 21, 24], [21, 22, 40]]⟩,
  ⟨[(7, 9)], 1, [36, 41], [[35, 36, 41]]⟩,
  ⟨[(0, 10)], 2, [13, 14], [[12, 14, 37], [12, 13, 36]]⟩,
  ⟨[(0, 9), (7, 10)], 2, [17, 19], [[18, 19, 41], [17, 18, 22]]⟩,
  ⟨[(5, 9), (7, 10)], 2, [6, 9], [[9, 10, 14], [6, 7, 10]]⟩,
  ⟨[(0, 9), (7, 10)], 2, [11, 15], [[11, 13, 16], [15, 16, 19]]⟩,
  ⟨[(0, 3), (2, 3), (3, 7), (4, 9), (5, 10), (6, 10), (7, 8), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4681, 2263625, 297545, 8777, 137, 17, 278039113, 4, 546474569],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [14], [], [], [21], [], [3], [], [], [], [2, 3], [], [0], [], [], [0, 1], [], [], [5], [], [9], [], [0, 1, 4, 5, 7, 8, 9, 10, 11, 12, 13], [9, 11], [], [], [], [17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [16, 17], [0, 1, 4, 5, 7, 8, 10, 12], [0, 1, 4, 7, 8], [7], [2, 3, 6], [2, 3, 6, 19, 20, 21], [0, 1, 4, 5, 7, 8, 9, 10, 11, 12, 13, 24], [5, 10], [0, 1, 4], [19, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 19, 20, 21, 24, 25], [14, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 20, 21, 22, 24, 25, 26], [23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5078


open D5078
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5078
namespace Bench.D5082
namespace D5082
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 16), (1, 20), (2, 3), (2, 12), (2, 15), (2, 16), (3, 4), (3, 15), (4, 5), (4, 15), (4, 19), (5, 6), (5, 19), (6, 7), (6, 13), (6, 14), (6, 19), (6, 21), (7, 8), (7, 21), (8, 9), (8, 18), (8, 21), (9, 10), (9, 18), (10, 11), (10, 12), (10, 17), (10, 18), (11, 17), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 18), (13, 21), (14, 15), (14, 19), (15, 19), (16, 17), (16, 20), (17, 20), (18, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [47, 48, 49], [[47, 48, 49]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 49]]⟩,
  ⟨[(0, 3)], 1, [38, 39], [[38, 39, 47]]⟩,
  ⟨[(2, 3)], 2, [29, 30], [[29, 31, 33], [30, 31, 39]]⟩,
  ⟨[], 1, [32, 40], [[30, 32, 40]]⟩,
  ⟨[], 1, [35, 42], [[35, 40, 42]]⟩,
  ⟨[(5, 6)], 1, [36, 41], [[35, 36, 41]]⟩,
  ⟨[(6, 7)], 1, [37, 44], [[36, 37, 44]]⟩,
  ⟨[(2, 8)], 2, [8, 9], [[7, 8, 37], [7, 9, 38]]⟩,
  ⟨[(6, 8)], 1, [18, 19], [[18, 19, 41]]⟩,
  ⟨[(2, 8)], 2, [20, 46], [[19, 20, 45], [44, 45, 46]]⟩,
  ⟨[(1, 8), (6, 9)], 2, [3, 5], [[3, 4, 9], [4, 5, 48]]⟩,
  ⟨[(0, 9)], 1, [2], [[1, 2, 34]]⟩,
  ⟨[(0, 8)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(2, 7), (5, 8)], 2, [21, 50], [[18, 21, 43], [42, 43, 50]]⟩,
  ⟨[], 1, [25, 26], [[25, 26, 50]]⟩,
  ⟨[(7, 8)], 2, [17, 22], [[17, 21, 23], [22, 23, 26]]⟩,
  ⟨[(4, 8), (7, 9)], 2, [24, 27], [[24, 25, 28], [27, 28, 32]]⟩,
  ⟨[(6, 9)], 1, [13, 14], [[13, 14, 46]]⟩,
  ⟨[(2, 10)], 2, [6, 10], [[10, 11, 13], [6, 8, 11]]⟩,
  ⟨[(1, 9), (2, 10)], 2, [12, 15], [[15, 16, 20], [12, 14, 16]]⟩,
  ⟨[(0, 5), (1, 5), (2, 5), (3, 5), (4, 9), (5, 10), (6, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 300105, 562249, 265, 17, 2302841929, 37917769, 17481, 4, 2135113],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [12], [], [], [], [14], [], [3], [], [2, 3], [], [], [1], [], [], [], [0, 1], [], [], [7], [], [], [7, 8], [], [5], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 17, 18, 19, 21, 22, 23, 24], [], [5, 6], [25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 16, 17, 18, 19, 21, 22], [0, 1, 2, 3, 4, 16, 17, 19, 21], [19], [14, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 17, 18, 19, 21, 22, 23, 24, 26], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 16, 17, 18, 19, 21, 22, 23], [18], [7, 8, 9, 10, 11], [10], [0, 1, 2, 3, 4, 16, 17], [0, 1, 16], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27], [12, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 29], [7, 8, 9]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5082


open D5082
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5082
namespace Bench.D5085
namespace D5085
noncomputable def patch : Patch := ⟨12, 11, [(0, 1), (0, 11), (0, 20), (0, 22), (1, 2), (1, 22), (2, 3), (2, 12), (2, 16), (2, 18), (2, 22), (3, 4), (3, 18), (3, 19), (4, 5), (4, 19), (5, 6), (5, 17), (5, 19), (6, 7), (6, 12), (6, 15), (6, 17), (7, 8), (7, 15), (7, 21), (8, 9), (8, 21), (9, 10), (9, 13), (9, 21), (10, 11), (10, 13), (10, 14), (11, 14), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 15), (13, 21), (14, 16), (14, 20), (15, 21), (16, 20), (16, 22), (17, 18), (17, 19), (18, 19), (20, 22)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 35], [[1, 2, 35]]⟩,
  ⟨[(0, 1)], 1, [3, 53], [[2, 3, 53]]⟩,
  ⟨[(0, 2)], 1, [34, 46], [[34, 35, 46]]⟩,
  ⟨[(0, 2)], 2, [45, 49], [[48, 49, 53], [45, 46, 48]]⟩,
  ⟨[(2, 3)], 1, [37, 39], [[37, 39, 45]]⟩,
  ⟨[(2, 3)], 2, [7, 10], [[7, 8, 39], [8, 10, 49]]⟩,
  ⟨[(1, 3)], 2, [0, 4], [[4, 5, 10], [0, 3, 5]]⟩,
  ⟨[(0, 4)], 1, [31, 33], [[31, 33, 34]]⟩,
  ⟨[(2, 4)], 2, [32, 36], [[36, 37, 42], [32, 33, 42]]⟩,
  ⟨[(4, 5)], 1, [28, 29], [[28, 29, 32]]⟩,
  ⟨[], 1, [30, 44], [[29, 30, 44]]⟩,
  ⟨[(4, 6)], 2, [38, 47], [[36, 38, 43], [43, 44, 47]]⟩,
  ⟨[(6, 7)], 1, [20, 21], [[20, 21, 38]]⟩,
  ⟨[(7, 8)], 1, [22, 40], [[20, 22, 40]]⟩,
  ⟨[(1, 8)], 2, [9, 50], [[40, 41, 50], [7, 9, 41]]⟩,
  ⟨[(6, 8), (7, 9)], 2, [19, 25], [[19, 21, 24], [24, 25, 47]]⟩,
  ⟨[(7, 9)], 1, [51, 52], [[50, 51, 52]]⟩,
  ⟨[(1, 10)], 2, [16, 18], [[17, 18, 51], [16, 17, 22]]⟩,
  ⟨[(4, 9), (7, 10)], 2, [23, 26], [[23, 25, 27], [26, 27, 30]]⟩,
  ⟨[(1, 9), (6, 10)], 2, [6, 13], [[6, 9, 12], [12, 13, 52]]⟩,
  ⟨[(7, 9)], 2, [11, 14], [[14, 15, 18], [11, 13, 15]]⟩,
  ⟨[(0, 3), (1, 3), (2, 7), (3, 9), (4, 10), (5, 10), (6, 8), (7, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[145, 612976721, 8934475857, 2181201, 273, 149585, 529, 8273, 4, 34162769, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [], [], [], [23], [], [], [], [], [22, 23], [], [2], [], [], [1], [], [], [0, 1], [], [0, 1, 2, 3, 6, 7, 8, 11, 12, 13], [], [7], [], [9], [], [], [4], [], [], [4, 5], [], [18], [], [21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [0, 1, 2, 3, 6, 7, 8, 11, 12, 13, 14], [24], [0, 1, 2, 3, 6, 8, 11, 12], [12], [18, 20], [4, 5, 9, 10, 16, 17], [4, 5, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 24, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 30], [9, 10], [22, 23, 25, 27, 30], [22, 23, 25], [0, 1, 2, 3, 6, 8], [0, 1, 6], [2, 3], [30]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5085


open D5085
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5085
noncomputable def D3150seed1_0 := weave 18 Bench.D3150.init Bench.D3188.init
noncomputable def D3150seed1_1 := weave 18 Bench.D3191.init Bench.D3248.init
noncomputable def D3150seed1_2 := weave 18 Bench.D3885.init Bench.D5078.init
noncomputable def D3150seed1_3 := weave 18 Bench.D5082.init Bench.D5085.init
noncomputable def D3150seed2_0 := weave 19 D3150seed1_0 D3150seed1_1
noncomputable def D3150seed2_1 := weave 19 D3150seed1_2 D3150seed1_3
noncomputable def D3150seed3_0 := weave 20 D3150seed2_0 D3150seed2_1
theorem D3150v0 : Verified Wide12x3.dims Wide12x3.wires D3150seed3_0 0 D3150seed3_0 := start _ _ _
theorem D3150ck8 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 8 D3150seed3_0 = true := by decide +kernel
theorem D3150v8 : Verified Wide12x3.dims Wide12x3.wires D3150seed3_0 8 (validMask Wide12x3.dims) := chunk_verified (n:=8) Wide12x3.good Wide12x3.perm D3150v0 D3150ck8
theorem D3150split3_0 : Full Wide12x2.dims Wide12x2.wires D3150seed2_0 8 ∧ Full Wide12x2.dims Wide12x2.wires D3150seed2_1 8 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D3150v8
theorem D3150split2_0 : Full Wide12x1.dims Wide12x1.wires D3150seed1_0 8 ∧ Full Wide12x1.dims Wide12x1.wires D3150seed1_1 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D3150split3_0.1
theorem D3150split2_1 : Full Wide12x1.dims Wide12x1.wires D3150seed1_2 8 ∧ Full Wide12x1.dims Wide12x1.wires D3150seed1_3 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D3150split3_0.2
theorem D3150split1_0 : Full gs net Bench.D3150.init 8 ∧ Full gs net Bench.D3188.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D3150split2_0.1
theorem D3150split1_1 : Full gs net Bench.D3191.init 8 ∧ Full gs net Bench.D3248.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D3150split2_0.2
theorem D3150split1_2 : Full gs net Bench.D3885.init 8 ∧ Full gs net Bench.D5078.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D3150split2_1.1
theorem D3150split1_3 : Full gs net Bench.D5082.init 8 ∧ Full gs net Bench.D5085.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D3150split2_1.2
theorem Bench.D3150.result : Certified Bench.D3150.D3150.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3150.program_ok routing D3150split1_0.1
#print axioms Bench.D3150.result
theorem Bench.D3188.result : Certified Bench.D3188.D3188.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3188.program_ok routing D3150split1_0.2
#print axioms Bench.D3188.result
theorem Bench.D3191.result : Certified Bench.D3191.D3191.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3191.program_ok routing D3150split1_1.1
#print axioms Bench.D3191.result
theorem Bench.D3248.result : Certified Bench.D3248.D3248.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3248.program_ok routing D3150split1_1.2
#print axioms Bench.D3248.result
theorem Bench.D3885.result : Certified Bench.D3885.D3885.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3885.program_ok routing D3150split1_2.1
#print axioms Bench.D3885.result
theorem Bench.D5078.result : Certified Bench.D5078.D5078.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5078.program_ok routing D3150split1_2.2
#print axioms Bench.D5078.result
theorem Bench.D5082.result : Certified Bench.D5082.D5082.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5082.program_ok routing D3150split1_3.1
#print axioms Bench.D5082.result
theorem Bench.D5085.result : Certified Bench.D5085.D5085.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5085.program_ok routing D3150split1_3.2
#print axioms Bench.D5085.result
