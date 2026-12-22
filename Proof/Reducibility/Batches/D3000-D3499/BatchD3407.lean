import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D3407
namespace D3407
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 15), (1, 18), (2, 3), (2, 15), (3, 4), (3, 12), (3, 15), (4, 5), (4, 12), (5, 6), (5, 12), (5, 16), (6, 7), (6, 16), (7, 8), (7, 16), (7, 20), (8, 9), (8, 20), (9, 10), (9, 19), (9, 20), (10, 11), (10, 17), (10, 19), (11, 17), (11, 18), (12, 13), (12, 14), (12, 15), (12, 16), (13, 14), (13, 16), (13, 17), (13, 19), (14, 15), (14, 17), (14, 18), (15, 18), (16, 19), (16, 20), (17, 18), (17, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [40, 41, 45], [[40, 41, 45]]⟩,
  ⟨[(0, 2)], 1, [35, 37], [[35, 37, 40]]⟩,
  ⟨[(0, 3)], 1, [29, 30], [[29, 30, 45]]⟩,
  ⟨[(3, 4)], 1, [26, 27], [[26, 27, 29]]⟩,
  ⟨[(0, 4)], 2, [28, 38], [[27, 28, 46], [37, 38, 46]]⟩,
  ⟨[], 1, [36, 43], [[36, 38, 43]]⟩,
  ⟨[], 1, [44, 47], [[43, 44, 47]]⟩,
  ⟨[(4, 6)], 2, [23, 25], [[23, 24, 28], [24, 25, 47]]⟩,
  ⟨[(1, 7)], 1, [39, 42], [[39, 41, 42]]⟩,
  ⟨[(2, 8)], 2, [31, 33], [[32, 33, 39], [31, 32, 35]]⟩,
  ⟨[(5, 8)], 2, [34], [[31, 34, 36]]⟩,
  ⟨[(3, 7)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(2, 6)], 2, [0, 4], [[4, 5, 42], [0, 2, 5]]⟩,
  ⟨[(4, 7)], 1, [19, 20], [[19, 20, 44]]⟩,
  ⟨[(1, 7)], 2, [18, 21], [[18, 20, 22], [21, 22, 25]]⟩,
  ⟨[(5, 8)], 1, [9, 10], [[9, 10, 33]]⟩,
  ⟨[(4, 8)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(1, 9)], 1, [16, 17], [[16, 17, 19]]⟩,
  ⟨[(3, 9)], 2, [13, 14], [[14, 15, 34], [13, 15, 17]]⟩,
  ⟨[(4, 9)], 2, [8, 11], [[8, 9, 12], [11, 12, 14]]⟩,
  ⟨[(0, 6), (1, 8), (2, 8), (3, 9), (4, 10), (5, 10), (6, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 2147484233, 4294967881, 17, 35145, 145041737, 4, 19212617, 1124681],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [12], [], [6], [], [], [5, 6], [], [0], [], [0, 1], [], [], [3], [], [3, 4], [], [], [8], [], [], [8, 9], [], [], [18], [24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [5, 6, 7], [0, 1, 2], [16], [0, 1, 2, 14], [0, 1, 2, 3, 4, 8, 9, 10, 14, 18, 19, 20, 21, 22, 23], [0, 1, 2, 3, 4, 8, 9, 10, 14, 19, 20, 21], [5, 6, 7, 15], [0, 1, 2, 3, 4, 8, 9, 10, 14, 16, 18, 19, 20, 21, 22, 23, 26], [5, 6, 7, 11, 12, 15, 17], [11, 12], [3, 4, 8, 9, 10, 19, 20], [3, 4, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27], [18, 22], [8, 9, 19]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3407


open D3407
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3407
namespace Bench.D3421
namespace D3421
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 14), (1, 17), (2, 3), (2, 14), (3, 4), (3, 14), (3, 18), (4, 5), (4, 18), (5, 6), (5, 12), (5, 18), (6, 7), (6, 12), (7, 8), (7, 12), (7, 13), (8, 9), (8, 13), (9, 10), (9, 13), (9, 16), (9, 19), (9, 20), (10, 11), (10, 20), (11, 17), (11, 20), (12, 13), (12, 18), (12, 21), (13, 19), (13, 21), (14, 15), (14, 16), (14, 17), (14, 18), (15, 16), (15, 18), (15, 19), (15, 21), (16, 17), (16, 19), (16, 20), (17, 20), (18, 21), (19, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [23, 27, 29], [[23, 27, 29]]⟩,
  ⟨[], 1, [28, 31], [[28, 29, 31]]⟩,
  ⟨[], 1, [30, 48], [[30, 31, 48]]⟩,
  ⟨[(1, 3)], 2, [25, 45], [[25, 27, 47], [45, 47, 48]]⟩,
  ⟨[(3, 4)], 1, [26, 46], [[25, 26, 46]]⟩,
  ⟨[(4, 5)], 1, [24, 35], [[24, 26, 35]]⟩,
  ⟨[(4, 6)], 1, [41, 43], [[41, 43, 46]]⟩,
  ⟨[(4, 6)], 2, [36, 44], [[43, 44, 50], [35, 36, 50]]⟩,
  ⟨[(3, 6), (4, 7)], 2, [37, 39], [[38, 39, 45], [37, 38, 41]]⟩,
  ⟨[(4, 7)], 2, [40, 49], [[37, 40, 42], [42, 44, 49]]⟩,
  ⟨[(1, 7)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(4, 6)], 2, [0, 4], [[0, 2, 5], [4, 5, 39]]⟩,
  ⟨[(1, 6), (3, 7)], 2, [32, 33], [[32, 34, 36], [33, 34, 49]]⟩,
  ⟨[(6, 7)], 1, [19, 20], [[19, 20, 32]]⟩,
  ⟨[(5, 7)], 2, [18, 21], [[21, 22, 24], [18, 20, 22]]⟩,
  ⟨[(3, 8)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(4, 8)], 2, [6, 10], [[9, 10, 40], [6, 7, 9]]⟩,
  ⟨[], 1, [8, 12], [[8, 10, 12]]⟩,
  ⟨[(6, 9)], 2, [11, 14], [[11, 12, 15], [14, 15, 33]]⟩,
  ⟨[(5, 9)], 2, [13, 16], [[13, 14, 17], [16, 17, 19]]⟩,
  ⟨[(0, 1), (1, 4), (2, 8), (3, 6), (4, 5), (5, 9), (6, 10), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18761, 1124681, 17, 137438953489, 35989833, 4, 1097, 69544265, 136653129, 17179887945],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [13], [], [7], [], [6, 7], [], [], [4], [], [], [2, 4], [], [0], [], [0, 1], [], [], [9], [], [8, 9], [], [], [], [], [29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [28, 29], [0, 1, 10], [2, 3, 4], [], [8, 9, 23], [0, 1, 10, 11], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 19, 20, 21, 22, 23, 24], [13, 14], [5, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 20, 21, 22, 23, 24], [5, 6, 7, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 20, 21, 23], [2, 3, 4, 5, 6, 7, 12, 16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24], [24], [25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [2, 3, 4, 12], [0, 1, 8, 9, 10, 11, 21, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3421


open D3421
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3421
namespace Bench.D3932
namespace D3932
noncomputable def patch : Patch := ⟨12, 11, [(0, 1), (0, 11), (0, 12), (0, 16), (0, 21), (1, 2), (1, 21), (1, 22), (2, 3), (2, 22), (3, 4), (3, 19), (3, 20), (3, 22), (4, 5), (4, 19), (5, 6), (5, 13), (5, 19), (6, 7), (6, 13), (6, 18), (7, 8), (7, 18), (8, 9), (8, 14), (8, 18), (9, 10), (9, 14), (10, 11), (10, 14), (10, 17), (11, 16), (11, 17), (12, 13), (12, 15), (12, 16), (12, 19), (12, 20), (12, 21), (13, 14), (13, 15), (13, 18), (13, 19), (14, 15), (14, 17), (14, 18), (15, 16), (15, 17), (16, 17), (19, 20), (20, 21), (20, 22), (21, 22)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [37, 38, 50], [[37, 38, 50]]⟩,
  ⟨[(1, 2)], 1, [39, 51], [[38, 39, 51]]⟩,
  ⟨[(1, 3)], 1, [11, 12], [[11, 12, 50]]⟩,
  ⟨[(1, 3)], 2, [13, 53], [[12, 13, 52], [51, 52, 53]]⟩,
  ⟨[(2, 4)], 1, [2, 4], [[2, 4, 39]]⟩,
  ⟨[(2, 4)], 2, [0, 7], [[0, 4, 6], [6, 7, 53]]⟩,
  ⟨[(3, 4)], 2, [5, 8], [[8, 9, 13], [5, 7, 9]]⟩,
  ⟨[(1, 5)], 1, [10, 15], [[10, 11, 15]]⟩,
  ⟨[], 1, [14, 18], [[14, 15, 18]]⟩,
  ⟨[(0, 6)], 2, [17, 34], [[17, 18, 43], [34, 37, 43]]⟩,
  ⟨[(2, 7)], 1, [3, 36], [[2, 3, 36]]⟩,
  ⟨[(2, 7)], 2, [41, 47], [[35, 36, 47], [34, 35, 41]]⟩,
  ⟨[(7, 8)], 1, [40, 44], [[40, 41, 44]]⟩,
  ⟨[(7, 8)], 2, [45, 49], [[44, 45, 48], [47, 48, 49]]⟩,
  ⟨[(2, 9)], 1, [32], [[1, 3, 32]]⟩,
  ⟨[(2, 8)], 2, [33], [[32, 33, 49]]⟩,
  ⟨[(2, 7)], 2, [29, 30], [[29, 31, 33], [30, 31, 45]]⟩,
  ⟨[(2, 8)], 1, [42, 46], [[40, 42, 46]]⟩,
  ⟨[(6, 9)], 2, [16, 21], [[20, 21, 42], [16, 17, 20]]⟩,
  ⟨[], 1, [19, 23], [[19, 21, 23]]⟩,
  ⟨[(6, 9)], 2, [22, 25], [[22, 23, 26], [25, 26, 46]]⟩,
  ⟨[(2, 9)], 2, [24, 27], [[24, 25, 28], [27, 28, 30]]⟩,
  ⟨[(0, 3), (1, 4), (2, 4), (3, 5), (4, 5), (5, 8), (7, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 148769, 38356257, 34359738372, 8, 2303280417, 2180385, 2337, 4385, 16, 129],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [], [], [], [], [24], [], [], [23], [], [], [], [22, 23], [], [21], [], [], [20, 21], [], [6], [], [], [4], [], [], [2, 4], [], [0], [], [0, 1], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [8], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [], [17], [22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [22, 23, 24, 25, 26, 27, 28, 30], [26], [2, 3, 4, 5, 6, 7], [16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [5, 6], [18, 20, 21], [2, 3, 4, 5, 6, 7, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [0, 1, 9], [2, 3, 4], [15, 17], [0, 1, 2, 3, 4, 5, 6, 7, 9, 12, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [0, 1, 2, 3, 4, 5, 6, 7, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [29], [22, 23, 24, 25, 27, 28], [22, 23, 27], [24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3932


open D3932
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3932
namespace Bench.D4054
namespace D4054
noncomputable def patch : Patch := ⟨12, 11, [(0, 1), (0, 11), (0, 13), (0, 14), (1, 2), (1, 14), (2, 3), (2, 14), (2, 22), (3, 4), (3, 22), (4, 5), (4, 19), (4, 22), (5, 6), (5, 16), (5, 19), (6, 7), (6, 12), (6, 16), (6, 18), (7, 8), (7, 18), (7, 20), (8, 9), (8, 20), (8, 21), (9, 10), (9, 21), (10, 11), (10, 13), (10, 21), (11, 13), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 17), (13, 21), (14, 15), (14, 22), (15, 16), (15, 19), (15, 22), (16, 19), (17, 18), (17, 20), (17, 21), (18, 20), (19, 22), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [25, 26, 53], [[25, 26, 53]]⟩,
  ⟨[], 1, [49, 50], [[49, 50, 53]]⟩,
  ⟨[(0, 3)], 1, [21, 23], [[21, 23, 25]]⟩,
  ⟨[(2, 3)], 2, [22, 48], [[48, 49, 51], [22, 23, 51]]⟩,
  ⟨[], 1, [37, 38], [[37, 38, 48]]⟩,
  ⟨[(0, 5)], 2, [33, 41], [[40, 41, 50], [33, 37, 40]]⟩,
  ⟨[(1, 5)], 1, [24, 28], [[24, 26, 28]]⟩,
  ⟨[(1, 5)], 2, [27, 30], [[27, 28, 31], [30, 31, 41]]⟩,
  ⟨[(0, 6)], 1, [18, 20], [[18, 20, 38]]⟩,
  ⟨[(4, 7)], 1, [34, 39], [[33, 34, 39]]⟩,
  ⟨[(6, 8)], 1, [19, 36], [[18, 19, 36]]⟩,
  ⟨[(7, 8)], 2, [42, 44], [[35, 36, 44], [34, 35, 42]]⟩,
  ⟨[(3, 8), (4, 9)], 2, [17], [[17, 20, 22]]⟩,
  ⟨[(6, 8)], 1, [2, 3], [[2, 3, 39]]⟩,
  ⟨[(8, 9)], 1, [32], [[1, 2, 32]]⟩,
  ⟨[(0, 8)], 2, [29], [[29, 30, 32]]⟩,
  ⟨[(4, 8)], 1, [45, 47], [[44, 45, 47]]⟩,
  ⟨[(7, 8)], 2, [14, 16], [[15, 16, 47], [14, 15, 19]]⟩,
  ⟨[(3, 8), (7, 9)], 2, [43, 52], [[42, 43, 46], [45, 46, 52]]⟩,
  ⟨[(7, 8)], 2, [11, 13], [[12, 13, 52], [11, 12, 16]]⟩,
  ⟨[(7, 9)], 1, [7, 8], [[7, 8, 43]]⟩,
  ⟨[(0, 10)], 2, [0, 4], [[4, 5, 7], [0, 3, 5]]⟩,
  ⟨[(0, 9), (7, 10)], 2, [6, 9], [[6, 8, 10], [9, 10, 13]]⟩,
  ⟨[(1, 7), (2, 9), (3, 10), (4, 8), (5, 10), (7, 9), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[281169, 4, 8, 34360019537, 35409, 137439234641, 1067601, 4689, 8538705, 69356113, 273],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [], [], [], [3], [], [2, 3], [], [], [0], [], [], [0, 1], [], [], [6], [], [], [10], [], [], [15], [], [], [29], [], [], [23], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [21, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 16, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 17, 18], [], [10, 18], [], [20], [14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 16, 17, 18, 19, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 24, 25, 26, 27, 28, 29, 30, 31], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 18], [2, 3, 4], [10, 16, 18], [6, 9, 10, 11, 16, 18], [0, 1, 5, 6, 8, 9, 10, 11, 16, 18], [6, 9], [20, 26], [15, 20, 26, 27, 28], [15, 20, 26, 27, 28, 29, 30, 31], [15, 28], [0, 1, 5], [29, 31]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4054


open D4054
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D4054
namespace Bench.D5156
namespace D5156
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 15), (0, 16), (1, 2), (1, 16), (1, 19), (2, 3), (2, 19), (3, 4), (3, 18), (3, 19), (4, 5), (4, 18), (5, 6), (5, 17), (5, 18), (6, 7), (6, 17), (7, 8), (7, 14), (7, 17), (8, 9), (8, 13), (8, 14), (9, 10), (9, 13), (9, 20), (10, 11), (10, 20), (11, 15), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (12, 20), (13, 14), (13, 20), (14, 17), (15, 16), (15, 20), (16, 19), (17, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [32, 33, 40], [[32, 33, 40]]⟩,
  ⟨[(0, 2)], 1, [39, 41], [[32, 39, 41]]⟩,
  ⟨[(0, 3)], 1, [23, 24], [[23, 24, 40]]⟩,
  ⟨[(0, 4)], 2, [22, 27], [[22, 23, 26], [26, 27, 41]]⟩,
  ⟨[(2, 4)], 1, [34, 44], [[34, 39, 44]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 44]]⟩,
  ⟨[(5, 6)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(4, 5)], 2, [3, 35], [[34, 35, 43], [2, 3, 43]]⟩,
  ⟨[], 1, [38, 45], [[35, 38, 45]]⟩,
  ⟨[(6, 7)], 1, [37, 47], [[37, 38, 47]]⟩,
  ⟨[(1, 8)], 2, [42, 46], [[36, 37, 46], [33, 36, 42]]⟩,
  ⟨[(0, 8)], 2, [19, 21], [[20, 21, 42], [19, 20, 24]]⟩,
  ⟨[(5, 7), (6, 8)], 2, [0, 6], [[5, 6, 45], [0, 3, 5]]⟩,
  ⟨[(2, 7), (4, 8)], 2, [25, 28], [[28, 29, 31], [25, 27, 29]]⟩,
  ⟨[(6, 8)], 1, [17, 18], [[17, 18, 21]]⟩,
  ⟨[(0, 8)], 2, [14, 16], [[15, 16, 46], [14, 15, 18]]⟩,
  ⟨[], 1, [12, 13], [[12, 13, 16]]⟩,
  ⟨[(1, 9)], 2, [9, 11], [[9, 10, 13], [10, 11, 47]]⟩,
  ⟨[(4, 9)], 2, [4, 7], [[7, 8, 11], [4, 6, 8]]⟩,
  ⟨[(0, 2), (1, 9), (2, 10), (3, 4), (4, 9), (5, 8), (6, 10), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4304032401, 9065105, 1200785, 4, 8, 37521, 1169, 65, 139088529],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [11], [], [], [1], [], [], [0, 1], [], [2], [], [], [2, 4], [], [6], [], [], [6, 7], [], [], [13], [], [23], [], [], [9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27], [8, 9], [], [13, 25, 27], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 25, 27], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 25, 27], [6, 7, 12, 13, 15, 25, 27], [2, 4, 5, 6, 7, 12, 13, 14, 15, 25, 27], [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 16, 25, 27], [23, 24, 26], [13, 25], [23, 24], [6, 7, 12], [19], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27], [10, 11], [2, 4, 5], [0, 1, 3]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5156


open D5156
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5156
namespace Bench.D5182
namespace D5182
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 12), (0, 17), (1, 2), (1, 12), (2, 3), (2, 12), (2, 15), (3, 4), (3, 15), (3, 21), (4, 5), (4, 21), (5, 6), (5, 20), (5, 21), (6, 7), (6, 20), (7, 8), (7, 14), (7, 16), (7, 20), (8, 9), (8, 16), (8, 18), (9, 10), (9, 18), (9, 19), (10, 11), (10, 17), (10, 19), (11, 17), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 16), (13, 17), (13, 18), (13, 19), (14, 15), (14, 16), (14, 20), (15, 20), (15, 21), (16, 18), (17, 19), (18, 19), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [38, 40, 47], [[38, 40, 47]]⟩,
  ⟨[], 1, [24, 25], [[24, 25, 47]]⟩,
  ⟨[(2, 3)], 1, [19, 21], [[19, 21, 24]]⟩,
  ⟨[], 1, [20, 43], [[20, 21, 43]]⟩,
  ⟨[(0, 4)], 2, [33, 34], [[33, 36, 38], [34, 36, 43]]⟩,
  ⟨[(2, 5)], 1, [23, 27], [[23, 25, 27]]⟩,
  ⟨[(1, 5)], 2, [28, 41], [[27, 28, 49], [40, 41, 49]]⟩,
  ⟨[(4, 5)], 2, [37, 48], [[39, 41, 48], [33, 37, 39]]⟩,
  ⟨[(0, 6)], 1, [22, 44], [[20, 22, 44]]⟩,
  ⟨[(2, 6)], 2, [35, 45], [[42, 44, 45], [34, 35, 42]]⟩,
  ⟨[(0, 6), (4, 7)], 2, [26, 30], [[30, 31, 48], [26, 28, 31]]⟩,
  ⟨[], 1, [29, 32], [[29, 30, 32]]⟩,
  ⟨[], 1, [3], [[1, 3, 32]]⟩,
  ⟨[(5, 7)], 2, [2], [[2, 3, 37]]⟩,
  ⟨[(2, 7)], 1, [17, 18], [[17, 18, 22]]⟩,
  ⟨[], 1, [14, 15], [[14, 15, 18]]⟩,
  ⟨[(4, 8)], 2, [16, 46], [[45, 46, 50], [15, 16, 50]]⟩,
  ⟨[(0, 9)], 1, [7, 8], [[7, 8, 35]]⟩,
  ⟨[(2, 10)], 2, [0, 4], [[4, 5, 7], [0, 2, 5]]⟩,
  ⟨[(0, 9), (2, 10)], 2, [6, 11], [[10, 11, 46], [6, 8, 10]]⟩,
  ⟨[(8, 9)], 2, [9, 12], [[12, 13, 16], [9, 11, 13]]⟩,
  ⟨[(1, 2), (2, 8), (3, 9), (4, 10), (5, 10), (6, 7), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 8589934596, 1200721, 273, 2249297, 8, 34230865, 277500497, 37457, 2129],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [5], [], [4, 5], [], [], [3], [], [], [1], [], [], [0, 1], [], [9], [], [], [], [9, 10], [], [27], [], [], [23], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 17, 18], [4, 5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 17, 18, 25, 26], [11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 17, 18, 24, 25, 26], [11, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 17, 18, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 7, 8, 9, 10, 16, 18], [26], [9, 10, 18], [0, 1, 2, 3, 7, 8], [2, 3], [27, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [21, 23], [0, 1, 8]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5182


open D5182
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5182
namespace Bench.D5183
namespace D5183
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 15), (1, 2), (1, 15), (1, 16), (2, 3), (2, 16), (2, 17), (3, 4), (3, 17), (4, 5), (4, 17), (4, 18), (5, 6), (5, 18), (6, 7), (6, 12), (6, 18), (6, 19), (7, 8), (7, 19), (8, 9), (8, 19), (8, 21), (9, 10), (9, 21), (10, 11), (10, 20), (10, 21), (11, 14), (11, 15), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (13, 14), (13, 19), (13, 20), (13, 21), (14, 15), (14, 20), (15, 16), (16, 17), (17, 18), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [30, 31, 44], [[30, 31, 44]]⟩,
  ⟨[], 1, [34, 35], [[34, 35, 44]]⟩,
  ⟨[(0, 3)], 1, [32, 45], [[30, 32, 45]]⟩,
  ⟨[(2, 3)], 2, [33, 42], [[40, 42, 45], [33, 34, 40]]⟩,
  ⟨[], 1, [43, 50], [[42, 43, 50]]⟩,
  ⟨[(2, 4)], 2, [27, 29], [[27, 28, 32], [28, 29, 50]]⟩,
  ⟨[(0, 5)], 1, [36, 46], [[35, 36, 46]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 46]]⟩,
  ⟨[], 1, [3, 7], [[3, 5, 7]]⟩,
  ⟨[(5, 7)], 2, [8, 37], [[7, 8, 47], [36, 37, 47]]⟩,
  ⟨[(1, 8)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(6, 7)], 2, [0], [[0, 2, 4]]⟩,
  ⟨[(2, 6), (3, 7)], 2, [39, 49], [[41, 43, 49], [33, 39, 41]]⟩,
  ⟨[(6, 7)], 1, [17, 19], [[17, 19, 39]]⟩,
  ⟨[], 1, [16, 21], [[16, 19, 21]]⟩,
  ⟨[(6, 8)], 2, [20, 24], [[23, 24, 49], [20, 21, 23]]⟩,
  ⟨[(0, 8)], 2, [22, 25], [[22, 24, 26], [25, 26, 29]]⟩,
  ⟨[(1, 8), (7, 9)], 2, [18, 48], [[17, 18, 38], [37, 38, 48]]⟩,
  ⟨[], 1, [12, 13], [[12, 13, 48]]⟩,
  ⟨[(8, 9)], 2, [11, 14], [[11, 13, 15], [14, 15, 18]]⟩,
  ⟨[(2, 9), (8, 10)], 2, [6, 9], [[9, 10, 12], [6, 8, 10]]⟩,
  ⟨[(0, 3), (1, 5), (2, 9), (3, 10), (4, 9), (5, 8), (7, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[150089, 8590084681, 1246841417, 4, 33, 265, 8777, 543305, 307317321, 17910345],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [15], [], [], [19], [], [], [1], [], [0, 1], [], [], [2], [], [], [2, 3], [], [], [11], [], [10, 11], [], [], [7], [], [], [7, 8], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [22], [], [7, 8, 9, 10, 11, 12, 13, 14, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 15, 17, 18, 19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6], [2, 3, 5], [12], [7, 8, 9, 10, 11, 12, 13, 14, 22, 23, 24, 25, 27], [12, 14], [7, 8, 9, 10, 11, 12, 13, 14, 23, 24], [9, 10, 11, 12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [22, 27], [15, 20], [17, 19], [0, 1, 4], [9, 10, 11], [7, 8, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5183


open D5183
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5183
namespace Bench.D5184
namespace D5184
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 14), (1, 15), (1, 18), (1, 19), (2, 3), (2, 18), (2, 20), (3, 4), (3, 20), (4, 5), (4, 17), (4, 20), (5, 6), (5, 17), (6, 7), (6, 12), (6, 17), (7, 8), (7, 12), (8, 9), (8, 12), (8, 16), (9, 10), (9, 16), (9, 21), (10, 11), (10, 21), (11, 19), (11, 21), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 17), (13, 18), (13, 20), (14, 15), (14, 18), (15, 16), (15, 19), (16, 19), (16, 21), (17, 20), (18, 20), (19, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [38, 40, 43], [[38, 40, 43]]⟩,
  ⟨[], 1, [4, 6], [[4, 6, 43]]⟩,
  ⟨[(2, 3)], 1, [5, 42], [[4, 5, 42]]⟩,
  ⟨[(0, 3)], 2, [33, 35], [[34, 35, 42], [33, 34, 38]]⟩,
  ⟨[], 1, [36, 44], [[35, 36, 44]]⟩,
  ⟨[(0, 4)], 2, [7, 46], [[44, 45, 46], [5, 7, 45]]⟩,
  ⟨[(1, 5)], 1, [41, 49], [[40, 41, 49]]⟩,
  ⟨[(2, 5)], 2, [3, 10], [[9, 10, 49], [3, 6, 9]]⟩,
  ⟨[(1, 6)], 1, [47, 50], [[46, 47, 50]]⟩,
  ⟨[(0, 7)], 1, [24, 25], [[24, 25, 36]]⟩,
  ⟨[(6, 7)], 2, [23, 28], [[23, 25, 27], [27, 28, 47]]⟩,
  ⟨[(0, 8)], 1, [31, 32], [[31, 32, 50]]⟩,
  ⟨[(0, 8)], 2, [26, 29], [[26, 28, 30], [29, 30, 32]]⟩,
  ⟨[(2, 8), (3, 9)], 2, [37, 48], [[33, 37, 39], [39, 41, 48]]⟩,
  ⟨[(0, 9)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(4, 8)], 2, [0], [[0, 2, 7]]⟩,
  ⟨[(1, 8)], 1, [8, 12], [[8, 10, 12]]⟩,
  ⟨[(0, 8)], 2, [11, 14], [[11, 12, 15], [14, 15, 48]]⟩,
  ⟨[], 1, [13, 17], [[13, 14, 17]]⟩,
  ⟨[(4, 9)], 2, [16, 19], [[16, 17, 20], [19, 20, 37]]⟩,
  ⟨[(6, 9)], 2, [18, 21], [[18, 19, 22], [21, 22, 24]]⟩,
  ⟨[(0, 1), (1, 5), (2, 5), (3, 8), (5, 6), (6, 9), (7, 10), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[600329, 8590534921, 17, 33, 35989769, 18697, 65, 4, 1033, 279259401],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [], [8], [], [20], [], [], [7], [], [], [5, 7], [], [4], [], [], [2, 4], [], [0], [], [0, 1], [], [], [15], [], [], [12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [12, 13], [], [2, 3, 4, 5, 6, 7, 10, 11, 19, 20, 21, 26, 28, 29], [2, 3, 4, 5, 6, 7, 10, 11, 19, 20, 21, 25, 26, 27, 28, 29], [0, 1, 17], [2, 3, 4], [2, 3, 4, 5, 6, 7, 10, 11, 19, 20, 21, 28, 29], [2, 3, 4, 10], [2, 3, 4, 5, 6, 7, 10, 11, 19, 20, 21], [2, 3, 4, 5, 6, 7, 10, 11], [27], [28], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 17, 19, 20, 21, 24, 25, 26, 27, 28, 29], [8, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [15, 16], [5, 6, 7], [19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5184


open D5184
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5184
noncomputable def D3407seed1_0 := weave 18 Bench.D3407.init Bench.D3421.init
noncomputable def D3407seed1_1 := weave 18 Bench.D3932.init Bench.D4054.init
noncomputable def D3407seed1_2 := weave 18 Bench.D5156.init Bench.D5182.init
noncomputable def D3407seed1_3 := weave 18 Bench.D5183.init Bench.D5184.init
noncomputable def D3407seed2_0 := weave 19 D3407seed1_0 D3407seed1_1
noncomputable def D3407seed2_1 := weave 19 D3407seed1_2 D3407seed1_3
noncomputable def D3407seed3_0 := weave 20 D3407seed2_0 D3407seed2_1
theorem D3407v0 : Verified Wide12x3.dims Wide12x3.wires D3407seed3_0 0 D3407seed3_0 := start _ _ _
theorem D3407ck6 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 6 D3407seed3_0 = true := by decide +kernel
theorem D3407v6 : Verified Wide12x3.dims Wide12x3.wires D3407seed3_0 6 (validMask Wide12x3.dims) := chunk_verified (n:=6) Wide12x3.good Wide12x3.perm D3407v0 D3407ck6
theorem D3407split3_0 : Full Wide12x2.dims Wide12x2.wires D3407seed2_0 6 ∧ Full Wide12x2.dims Wide12x2.wires D3407seed2_1 6 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D3407v6
theorem D3407split2_0 : Full Wide12x1.dims Wide12x1.wires D3407seed1_0 6 ∧ Full Wide12x1.dims Wide12x1.wires D3407seed1_1 6 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D3407split3_0.1
theorem D3407split2_1 : Full Wide12x1.dims Wide12x1.wires D3407seed1_2 6 ∧ Full Wide12x1.dims Wide12x1.wires D3407seed1_3 6 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D3407split3_0.2
theorem D3407split1_0 : Full gs net Bench.D3407.init 6 ∧ Full gs net Bench.D3421.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D3407split2_0.1
theorem D3407split1_1 : Full gs net Bench.D3932.init 6 ∧ Full gs net Bench.D4054.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D3407split2_0.2
theorem D3407split1_2 : Full gs net Bench.D5156.init 6 ∧ Full gs net Bench.D5182.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D3407split2_1.1
theorem D3407split1_3 : Full gs net Bench.D5183.init 6 ∧ Full gs net Bench.D5184.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D3407split2_1.2
theorem Bench.D3407.result : Certified Bench.D3407.D3407.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3407.program_ok routing D3407split1_0.1
#print axioms Bench.D3407.result
theorem Bench.D3421.result : Certified Bench.D3421.D3421.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3421.program_ok routing D3407split1_0.2
#print axioms Bench.D3421.result
theorem Bench.D3932.result : Certified Bench.D3932.D3932.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3932.program_ok routing D3407split1_1.1
#print axioms Bench.D3932.result
theorem Bench.D4054.result : Certified Bench.D4054.D4054.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D4054.program_ok routing D3407split1_1.2
#print axioms Bench.D4054.result
theorem Bench.D5156.result : Certified Bench.D5156.D5156.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5156.program_ok routing D3407split1_2.1
#print axioms Bench.D5156.result
theorem Bench.D5182.result : Certified Bench.D5182.D5182.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5182.program_ok routing D3407split1_2.2
#print axioms Bench.D5182.result
theorem Bench.D5183.result : Certified Bench.D5183.D5183.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5183.program_ok routing D3407split1_3.1
#print axioms Bench.D5183.result
theorem Bench.D5184.result : Certified Bench.D5184.D5184.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5184.program_ok routing D3407split1_3.2
#print axioms Bench.D5184.result
