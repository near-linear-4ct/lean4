import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D5672
namespace D5672
noncomputable def patch : Patch := ⟨12, 11, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 12), (1, 16), (1, 21), (2, 3), (2, 12), (2, 17), (3, 4), (3, 17), (4, 5), (4, 17), (4, 18), (5, 6), (5, 18), (6, 7), (6, 18), (6, 22), (7, 8), (7, 22), (8, 9), (8, 19), (8, 22), (9, 10), (9, 14), (9, 15), (9, 19), (10, 11), (10, 15), (10, 20), (11, 20), (11, 21), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 18), (13, 19), (13, 22), (14, 15), (14, 19), (15, 16), (15, 20), (16, 20), (16, 21), (17, 18), (18, 22), (19, 22), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 33], [[1, 2, 33]]⟩,
  ⟨[(0, 1)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[], 1, [5, 49], [[5, 6, 49]]⟩,
  ⟨[(0, 2)], 2, [32, 48], [[32, 33, 53], [48, 49, 53]]⟩,
  ⟨[], 1, [46, 47], [[46, 47, 48]]⟩,
  ⟨[(3, 4)], 1, [36, 37], [[36, 37, 46]]⟩,
  ⟨[(3, 5)], 1, [30, 31], [[30, 31, 47]]⟩,
  ⟨[(4, 6)], 1, [35, 44], [[35, 36, 44]]⟩,
  ⟨[(5, 6)], 2, [25, 26], [[25, 27, 30], [26, 27, 44]]⟩,
  ⟨[(5, 7)], 1, [34, 40], [[34, 35, 40]]⟩,
  ⟨[(5, 7)], 2, [28, 42], [[40, 42, 45], [26, 28, 45]]⟩,
  ⟨[(2, 7), (4, 8)], 2, [29], [[29, 31, 32]]⟩,
  ⟨[(2, 7)], 1, [22, 23], [[22, 23, 28]]⟩,
  ⟨[(4, 7)], 2, [24, 43], [[23, 24, 52], [42, 43, 52]]⟩,
  ⟨[(0, 7), (3, 8)], 2, [4], [[4, 5, 37]]⟩,
  ⟨[(3, 6), (5, 7)], 2, [39, 51], [[41, 43, 51], [34, 39, 41]]⟩,
  ⟨[(6, 7)], 1, [38, 50], [[38, 39, 50]]⟩,
  ⟨[(5, 8)], 2, [3, 9], [[8, 9, 38], [3, 4, 8]]⟩,
  ⟨[(0, 8)], 1, [20, 21], [[20, 21, 24]]⟩,
  ⟨[(6, 8)], 2, [17, 18], [[17, 19, 21], [18, 19, 51]]⟩,
  ⟨[(0, 9)], 1, [7, 11], [[7, 9, 11]]⟩,
  ⟨[(5, 9)], 2, [10, 14], [[10, 11, 13], [13, 14, 50]]⟩,
  ⟨[(0, 9)], 2, [12, 15], [[12, 14, 16], [15, 16, 18]]⟩,
  ⟨[(0, 1), (1, 7), (2, 5), (3, 7), (4, 9), (5, 10), (6, 8), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 17179869201, 72520841, 139629705, 33, 521, 17545, 9606281, 2186450057, 4, 562313],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [], [], [], [], [30], [], [9], [], [], [4], [], [2, 4], [], [], [0], [], [0, 1], [], [], [5], [], [], [5, 7], [], [], [], [16], [], [21], [], [17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 20, 22, 23], [13], [8, 9], [2, 3, 4, 8, 9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19], [2, 3, 4, 8, 9, 10, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15], [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12], [22], [16, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 25], [21, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26], [29, 30], [2, 3, 4], [0, 1, 6], [5, 7, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5672


open D5672
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5672
namespace Bench.D5748
namespace D5748
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 12), (0, 16), (0, 20), (1, 2), (1, 20), (2, 3), (2, 20), (2, 21), (3, 4), (3, 21), (4, 5), (4, 13), (4, 21), (5, 6), (5, 13), (5, 19), (6, 7), (6, 19), (7, 8), (7, 14), (7, 19), (8, 9), (8, 14), (9, 10), (9, 14), (9, 18), (10, 11), (10, 18), (11, 12), (11, 18), (12, 14), (12, 15), (12, 16), (12, 18), (13, 14), (13, 15), (13, 17), (13, 19), (13, 21), (14, 15), (14, 18), (14, 19), (15, 16), (15, 17), (16, 17), (16, 20), (17, 20), (17, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 30], [[1, 2, 30]]⟩,
  ⟨[(0, 1)], 1, [3, 34], [[2, 3, 34]]⟩,
  ⟨[], 1, [33, 44], [[33, 34, 44]]⟩,
  ⟨[(2, 3)], 1, [32, 41], [[32, 33, 41]]⟩,
  ⟨[(0, 4)], 2, [31, 42], [[30, 31, 35], [32, 35, 42]]⟩,
  ⟨[(2, 4)], 1, [45, 46], [[44, 45, 46]]⟩,
  ⟨[(0, 5)], 2, [36, 38], [[37, 38, 45], [36, 37, 41]]⟩,
  ⟨[(0, 4), (1, 5)], 2, [4, 48], [[46, 47, 48], [3, 4, 47]]⟩,
  ⟨[(1, 4)], 2, [40, 50], [[38, 40, 49], [48, 49, 50]]⟩,
  ⟨[], 1, [8, 9], [[8, 9, 50]]⟩,
  ⟨[], 1, [7, 11], [[7, 9, 11]]⟩,
  ⟨[(4, 6)], 2, [10, 13], [[10, 11, 14], [13, 14, 40]]⟩,
  ⟨[(1, 6), (5, 7)], 2, [0, 5], [[5, 6, 8], [0, 4, 6]]⟩,
  ⟨[(2, 7)], 1, [26, 27], [[26, 27, 42]]⟩,
  ⟨[(3, 7)], 2, [25, 28], [[25, 27, 29], [28, 29, 31]]⟩,
  ⟨[(0, 8)], 1, [39, 43], [[36, 39, 43]]⟩,
  ⟨[(5, 9)], 2, [12, 17], [[16, 17, 39], [12, 13, 16]]⟩,
  ⟨[], 1, [15, 19], [[15, 17, 19]]⟩,
  ⟨[(5, 9)], 2, [18, 21], [[18, 19, 22], [21, 22, 43]]⟩,
  ⟨[(3, 9)], 2, [20, 23], [[20, 21, 24], [23, 24, 26]]⟩,
  ⟨[(0, 6), (1, 2), (2, 4), (3, 4), (4, 8), (6, 8), (7, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 9377, 2397345, 8589934596, 8, 274877916321, 143955105, 136353, 16, 545],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [12], [], [11, 12], [], [], [15], [], [], [13, 15], [], [6], [], [], [4], [], [], [2, 4], [], [0], [], [0, 1], [], [], [8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [8, 9], [2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28], [], [28], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28], [2, 3, 4, 5, 6, 7], [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 27, 28], [], [5, 6], [13, 14, 15], [2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28], [0, 1, 10], [2, 3, 4], [27, 28], [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 27, 28], [11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [20], [11, 12, 13, 14, 15, 16, 17, 18], [13, 14, 15, 17], [11, 12, 16]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5748


open D5748
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5748
namespace Bench.D6343
namespace D6343
noncomputable def patch : Patch := ⟨12, 11, [(0, 1), (0, 11), (0, 12), (0, 19), (0, 22), (1, 2), (1, 12), (1, 21), (2, 3), (2, 21), (3, 4), (3, 13), (3, 21), (4, 5), (4, 13), (5, 6), (5, 13), (5, 17), (6, 7), (6, 16), (6, 17), (6, 18), (7, 8), (7, 18), (8, 9), (8, 14), (8, 18), (9, 10), (9, 14), (9, 20), (10, 11), (10, 20), (10, 22), (11, 22), (12, 13), (12, 14), (12, 15), (12, 19), (12, 21), (13, 15), (13, 17), (13, 21), (14, 15), (14, 16), (14, 18), (14, 19), (14, 20), (15, 16), (15, 17), (16, 17), (16, 18), (19, 20), (19, 22), (20, 22)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [19, 20, 49], [[19, 20, 49]]⟩,
  ⟨[(1, 2)], 1, [15, 17], [[15, 17, 20]]⟩,
  ⟨[], 1, [16, 40], [[16, 17, 40]]⟩,
  ⟨[(1, 3)], 2, [39, 47], [[39, 40, 48], [47, 48, 49]]⟩,
  ⟨[], 1, [42, 43], [[42, 43, 47]]⟩,
  ⟨[(3, 5)], 2, [34, 35], [[35, 36, 42], [34, 36, 39]]⟩,
  ⟨[(0, 4), (3, 5)], 2, [21, 44], [[19, 21, 50], [43, 44, 50]]⟩,
  ⟨[(3, 5)], 1, [37, 45], [[35, 37, 45]]⟩,
  ⟨[], 1, [46, 51], [[45, 46, 51]]⟩,
  ⟨[], 1, [52, 53], [[51, 52, 53]]⟩,
  ⟨[(7, 8)], 1, [3, 4], [[3, 4, 52]]⟩,
  ⟨[], 1, [33], [[1, 4, 33]]⟩,
  ⟨[(7, 8)], 2, [30, 31], [[30, 32, 33], [31, 32, 53]]⟩,
  ⟨[(5, 8), (7, 9)], 2, [2], [[2, 3, 37]]⟩,
  ⟨[(6, 8)], 2, [27, 28], [[27, 29, 31], [28, 29, 46]]⟩,
  ⟨[(6, 8)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[(0, 8)], 2, [7, 41], [[34, 38, 41], [6, 7, 38]]⟩,
  ⟨[(4, 9)], 1, [18, 23], [[18, 21, 23]]⟩,
  ⟨[(3, 9)], 2, [22, 25], [[22, 23, 26], [25, 26, 44]]⟩,
  ⟨[(6, 9)], 2, [24], [[24, 25, 28]]⟩,
  ⟨[(1, 9)], 1, [13, 14], [[13, 14, 16]]⟩,
  ⟨[(4, 9)], 2, [10, 12], [[11, 12, 41], [10, 11, 14]]⟩,
  ⟨[(8, 9)], 2, [5, 8], [[5, 7, 9], [8, 9, 12]]⟩,
  ⟨[(1, 9), (2, 10), (3, 8), (5, 10), (6, 8), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 2337, 38053153, 68719476740, 566561, 140577, 2139425, 8, 558146849, 129, 16],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [], [], [], [], [11], [], [], [0], [], [], [0, 1], [], [3], [], [3, 4], [], [], [], [30], [], [], [8], [], [], [6, 8], [], [5], [], [], [12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [0, 1, 2, 9, 10, 11], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [], [14], [10, 11], [0, 1, 2, 9, 10, 11, 25], [3, 4, 29], [0, 1, 2], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 22, 23, 25, 26, 27, 28, 29, 30, 31], [6, 7, 8, 22, 23], [6, 7, 8], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 14, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [5, 13], [0, 1, 2, 3, 4, 9, 10, 11, 25, 27, 28, 29, 30, 31], [0, 1, 2, 3, 4, 9, 10, 11, 25, 27, 29], [30, 31], [22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D6343


open D6343
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D6343
namespace Bench.D7024
namespace D7024
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 14), (0, 15), (1, 2), (1, 12), (1, 14), (2, 3), (2, 12), (3, 4), (3, 12), (3, 20), (4, 5), (4, 20), (5, 6), (5, 19), (5, 20), (6, 7), (6, 16), (6, 17), (6, 19), (7, 8), (7, 17), (7, 21), (8, 9), (8, 18), (8, 21), (9, 10), (9, 18), (10, 11), (10, 13), (10, 15), (10, 18), (11, 15), (12, 13), (12, 14), (12, 16), (12, 19), (12, 20), (13, 14), (13, 15), (13, 16), (13, 17), (13, 18), (13, 21), (14, 15), (16, 17), (16, 19), (17, 21), (18, 21), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 33], [[1, 3, 33]]⟩,
  ⟨[], 1, [29, 31], [[29, 31, 33]]⟩,
  ⟨[], 1, [30, 40], [[30, 31, 40]]⟩,
  ⟨[(0, 2)], 2, [2, 39], [[2, 3, 45], [39, 40, 45]]⟩,
  ⟨[(0, 3)], 1, [32, 43], [[30, 32, 43]]⟩,
  ⟨[], 1, [44, 49], [[43, 44, 49]]⟩,
  ⟨[], 1, [25, 26], [[25, 26, 49]]⟩,
  ⟨[(3, 6)], 2, [24, 27], [[24, 25, 28], [27, 28, 32]]⟩,
  ⟨[(4, 6)], 1, [42, 48], [[42, 44, 48]]⟩,
  ⟨[(3, 6)], 2, [21, 22], [[22, 23, 48], [21, 23, 26]]⟩,
  ⟨[(3, 7)], 1, [41, 46], [[41, 42, 46]]⟩,
  ⟨[(3, 7)], 2, [17, 18], [[18, 19, 46], [17, 19, 22]]⟩,
  ⟨[(3, 8)], 1, [34, 36], [[34, 36, 41]]⟩,
  ⟨[(3, 8)], 2, [20, 37], [[36, 37, 47], [18, 20, 47]]⟩,
  ⟨[(0, 8), (3, 9)], 2, [35], [[34, 35, 39]]⟩,
  ⟨[(3, 8)], 1, [38, 50], [[37, 38, 50]]⟩,
  ⟨[(0, 8)], 2, [14, 16], [[15, 16, 50], [14, 15, 20]]⟩,
  ⟨[(2, 8), (3, 9)], 2, [0, 5], [[5, 6, 35], [0, 2, 6]]⟩,
  ⟨[(0, 9)], 1, [10, 11], [[10, 11, 38]]⟩,
  ⟨[(3, 9)], 2, [9, 12], [[12, 13, 16], [9, 11, 13]]⟩,
  ⟨[(0, 9), (3, 10)], 2, [4, 7], [[7, 8, 10], [4, 5, 8]]⟩,
  ⟨[(0, 8), (1, 9), (2, 10), (3, 8), (4, 8), (5, 10), (6, 7), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[33, 1226986129, 4, 8, 283281, 545425, 35803793, 37521, 2193, 8540817],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [6], [], [1], [], [0, 1], [], [], [3], [], [], [2, 3], [], [], [], [8], [], [15], [], [], [], [18], [], [20], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [0, 1, 2, 3, 4, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [5, 6], [0, 1, 2, 3, 4, 7, 8, 9, 11, 12], [0, 1, 2, 3, 4, 7, 9], [0, 1, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [15, 17, 18, 19, 20, 21, 22, 23, 24], [20, 21, 24], [18, 20, 21, 22, 23, 24], [25], [14], [8, 12], [15, 17], [18, 22], [2, 3, 7]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7024


open D7024
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7024
namespace Bench.D7308
namespace D7308
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 12), (0, 18), (1, 2), (1, 12), (1, 21), (2, 3), (2, 21), (3, 4), (3, 20), (3, 21), (4, 5), (4, 20), (5, 6), (5, 15), (5, 20), (6, 7), (6, 13), (6, 15), (7, 8), (7, 13), (7, 14), (7, 17), (8, 9), (8, 17), (8, 19), (9, 10), (9, 19), (10, 11), (10, 18), (10, 19), (11, 18), (12, 13), (12, 14), (12, 15), (12, 16), (12, 18), (12, 20), (12, 21), (13, 14), (13, 15), (14, 16), (14, 17), (15, 20), (16, 17), (16, 18), (16, 19), (17, 19), (18, 19), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [42, 43, 45], [[42, 43, 45]]⟩,
  ⟨[(0, 2)], 1, [34, 36], [[34, 36, 42]]⟩,
  ⟨[], 1, [37, 46], [[36, 37, 46]]⟩,
  ⟨[(0, 3)], 2, [48, 49], [[45, 47, 48], [46, 47, 49]]⟩,
  ⟨[(2, 4)], 1, [33, 40], [[33, 34, 40]]⟩,
  ⟨[], 1, [21, 22], [[21, 22, 40]]⟩,
  ⟨[(5, 6)], 1, [17, 18], [[17, 18, 21]]⟩,
  ⟨[(4, 6)], 2, [19, 35], [[18, 19, 41], [33, 35, 41]]⟩,
  ⟨[(1, 6), (5, 7)], 2, [23], [[22, 23, 43]]⟩,
  ⟨[(3, 5)], 2, [20, 26], [[20, 23, 25], [25, 26, 48]]⟩,
  ⟨[(3, 6)], 1, [38, 44], [[35, 38, 44]]⟩,
  ⟨[(6, 7)], 1, [39, 50], [[38, 39, 50]]⟩,
  ⟨[(7, 8)], 1, [5, 6], [[5, 6, 39]]⟩,
  ⟨[(0, 9)], 2, [0, 3], [[0, 2, 5], [2, 3, 37]]⟩,
  ⟨[(1, 8), (6, 9)], 2, [14, 16], [[15, 16, 44], [14, 15, 19]]⟩,
  ⟨[(6, 9)], 1, [32], [[1, 3, 32]]⟩,
  ⟨[(2, 8)], 2, [29, 31], [[30, 31, 49], [29, 30, 32]]⟩,
  ⟨[(3, 8)], 2, [24, 27], [[27, 28, 31], [24, 26, 28]]⟩,
  ⟨[(0, 9)], 1, [4, 8], [[4, 6, 8]]⟩,
  ⟨[(7, 9)], 2, [7, 10], [[7, 8, 11], [10, 11, 50]]⟩,
  ⟨[(6, 9)], 2, [9, 12], [[12, 13, 16], [9, 10, 13]]⟩,
  ⟨[(0, 1), (1, 7), (2, 6), (3, 9), (4, 10), (5, 6), (6, 10), (7, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 283281, 4346513, 37521, 68719476740, 8540817, 8, 68309649, 1169, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [12], [], [], [4], [], [], [2, 4], [], [1], [], [], [0, 1], [], [], [11], [], [22], [], [], [], [17], [], [], [6], [], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 10, 11, 12, 14, 15, 16, 20, 21], [0, 1, 2, 3, 4, 10, 11, 12, 14, 15, 16, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 10, 12, 14, 15, 16], [], [13], [2, 3, 4, 12, 14, 15], [12, 14], [22, 23], [11, 20], [0, 1, 2, 3, 4, 10, 11, 12, 14, 15, 16, 20, 21, 22, 23, 24, 28], [19], [0, 1, 10], [0, 1, 2, 3, 4, 10, 11, 12, 14, 15, 16, 19, 20, 21, 22, 23, 24, 28, 29], [13, 27], [0, 1, 2, 3, 4, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29], [17, 18], [0, 1, 2, 3, 4, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [2, 3, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7308


open D7308
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7308
namespace Bench.D7312
namespace D7312
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 16), (1, 2), (1, 16), (1, 17), (2, 3), (2, 17), (3, 4), (3, 12), (3, 17), (4, 5), (4, 12), (4, 18), (5, 6), (5, 18), (6, 7), (6, 18), (6, 19), (7, 8), (7, 19), (7, 21), (8, 9), (8, 21), (9, 10), (9, 20), (9, 21), (10, 11), (10, 14), (10, 15), (10, 20), (11, 15), (11, 16), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (13, 14), (13, 19), (13, 20), (13, 21), (14, 15), (14, 20), (15, 16), (16, 17), (18, 19), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 39, 41], [[33, 39, 41]]⟩,
  ⟨[(0, 2)], 1, [34, 40], [[33, 34, 40]]⟩,
  ⟨[], 1, [42, 45], [[40, 42, 45]]⟩,
  ⟨[(0, 4)], 2, [49, 50], [[42, 43, 50], [41, 43, 49]]⟩,
  ⟨[(0, 4)], 1, [28, 30], [[28, 30, 45]]⟩,
  ⟨[(0, 4)], 2, [24, 26], [[24, 25, 30], [25, 26, 50]]⟩,
  ⟨[(0, 4), (2, 5)], 2, [29, 35], [[28, 29, 44], [34, 35, 44]]⟩,
  ⟨[(1, 5)], 1, [38, 48], [[38, 39, 48]]⟩,
  ⟨[], 1, [17, 18], [[17, 18, 48]]⟩,
  ⟨[(3, 6)], 2, [16, 21], [[16, 18, 20], [20, 21, 49]]⟩,
  ⟨[(2, 6)], 2, [19, 22], [[19, 21, 23], [22, 23, 26]]⟩,
  ⟨[(4, 7)], 1, [27, 31], [[27, 29, 31]]⟩,
  ⟨[(1, 7)], 2, [32, 36], [[35, 36, 46], [31, 32, 46]]⟩,
  ⟨[(7, 8)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(7, 8)], 1, [37, 47], [[36, 37, 47]]⟩,
  ⟨[(7, 8)], 2, [0, 5], [[4, 5, 47], [0, 2, 4]]⟩,
  ⟨[(5, 9)], 1, [12, 13], [[12, 13, 38]]⟩,
  ⟨[(7, 10)], 2, [8, 10], [[8, 9, 12], [9, 10, 37]]⟩,
  ⟨[(5, 9)], 2, [3, 6], [[6, 7, 10], [3, 5, 7]]⟩,
  ⟨[(3, 9), (7, 10)], 2, [11, 14], [[11, 13, 15], [14, 15, 17]]⟩,
  ⟨[(0, 8), (1, 3), (2, 7), (3, 5), (4, 9), (5, 10), (6, 7), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 8589935177, 290015561, 558451017, 4, 33, 8521, 280905, 38357321, 2181449],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [8], [], [], [3], [], [], [2, 3], [], [4], [], [], [0], [], [0, 1], [], [], [16], [], [], [14], [], [], [14, 15], [], [], [], [22], [13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [0, 1, 4, 6, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 4, 6, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [2, 3, 5, 7, 8, 9], [2, 3, 5], [4, 6], [0, 1, 4, 6, 18, 19], [0, 1, 4, 6, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 29], [0, 1, 4, 6, 18, 19, 29], [0, 1, 4, 6, 14, 15, 16, 17, 18, 19, 23, 25, 26, 29], [0, 1, 4, 6, 16, 17, 18, 19, 26, 29], [20], [22, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [7, 8], [0, 1, 18], [16, 17], [14, 15, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7312


open D7312
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7312
namespace Bench.D7314
namespace D7314
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 13), (0, 20), (1, 2), (1, 13), (1, 16), (2, 3), (2, 16), (2, 17), (3, 4), (3, 17), (3, 21), (4, 5), (4, 21), (5, 6), (5, 18), (5, 21), (6, 7), (6, 18), (7, 8), (7, 12), (7, 18), (8, 9), (8, 12), (8, 19), (9, 10), (9, 15), (9, 19), (10, 11), (10, 15), (10, 20), (11, 20), (12, 13), (12, 14), (12, 16), (12, 17), (12, 18), (12, 19), (12, 21), (13, 14), (13, 16), (13, 20), (14, 15), (14, 19), (14, 20), (15, 19), (15, 20), (16, 17), (17, 21), (18, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [27, 28, 46], [[27, 28, 46]]⟩,
  ⟨[], 1, [43, 44], [[43, 44, 46]]⟩,
  ⟨[(1, 3)], 1, [23, 25], [[23, 25, 28]]⟩,
  ⟨[(1, 3)], 2, [24, 34], [[24, 25, 38], [34, 38, 44]]⟩,
  ⟨[(2, 4)], 1, [45, 47], [[43, 45, 47]]⟩,
  ⟨[(2, 5)], 2, [33, 42], [[33, 34, 40], [40, 42, 45]]⟩,
  ⟨[], 1, [2, 3], [[2, 3, 42]]⟩,
  ⟨[(5, 6)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(4, 6)], 2, [6, 35], [[5, 6, 41], [33, 35, 41]]⟩,
  ⟨[(5, 7)], 1, [32], [[1, 3, 32]]⟩,
  ⟨[(2, 6)], 2, [29, 30], [[30, 31, 47], [29, 31, 32]]⟩,
  ⟨[(2, 7)], 1, [4, 8], [[4, 6, 8]]⟩,
  ⟨[(5, 7)], 2, [9, 36], [[8, 9, 48], [35, 36, 48]]⟩,
  ⟨[(0, 7), (2, 8)], 2, [26], [[26, 27, 30]]⟩,
  ⟨[(0, 7)], 1, [7, 11], [[7, 9, 11]]⟩,
  ⟨[(2, 7)], 2, [12, 39], [[11, 12, 49], [36, 39, 49]]⟩,
  ⟨[], 1, [37, 50], [[37, 39, 50]]⟩,
  ⟨[(3, 9)], 2, [20, 22], [[21, 22, 37], [20, 21, 24]]⟩,
  ⟨[], 1, [18, 19], [[18, 19, 22]]⟩,
  ⟨[(3, 9)], 2, [15, 17], [[15, 16, 19], [16, 17, 50]]⟩,
  ⟨[(7, 9)], 2, [10, 13], [[10, 12, 14], [13, 14, 17]]⟩,
  ⟨[(0, 4), (1, 5), (3, 9), (4, 10), (5, 7), (6, 9), (7, 8), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2401425, 4, 17182270609, 143959185, 65, 529, 74897, 34907281, 8, 4241],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [20], [], [], [14], [], [], [10], [], [], [0], [], [], [0, 1], [], [2], [], [], [2, 4], [], [6], [], [], [], [27], [], [11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 18, 19, 20], [], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10], [2, 4, 5], [6, 25], [0, 1, 2, 3, 4, 5, 7], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 18, 19, 20, 22], [18, 20], [21], [6, 25, 26, 27, 28, 29], [6, 25, 26], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 18, 19, 20, 21, 22, 23], [27, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [12, 14], [8, 10], [0, 1, 3]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7314


open D7314
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7314
namespace Bench.D7315
namespace D7315
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 13), (0, 21), (1, 2), (1, 21), (2, 3), (2, 12), (2, 21), (3, 4), (3, 12), (3, 20), (4, 5), (4, 20), (5, 6), (5, 19), (5, 20), (6, 7), (6, 19), (7, 8), (7, 18), (7, 19), (8, 9), (8, 17), (8, 18), (9, 10), (9, 16), (9, 17), (10, 11), (10, 15), (10, 16), (11, 13), (11, 15), (12, 13), (12, 14), (12, 17), (12, 18), (12, 19), (12, 20), (12, 21), (13, 14), (13, 15), (13, 21), (14, 15), (14, 16), (14, 17), (15, 16), (16, 17), (17, 18), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [34, 35, 45], [[34, 35, 45]]⟩,
  ⟨[], 1, [44, 47], [[44, 45, 47]]⟩,
  ⟨[(0, 3)], 1, [33, 40], [[33, 34, 40]]⟩,
  ⟨[(2, 3)], 2, [41, 46], [[40, 41, 43], [43, 44, 46]]⟩,
  ⟨[(3, 4)], 1, [31, 32], [[31, 32, 41]]⟩,
  ⟨[(4, 5)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(2, 4)], 2, [3, 39], [[2, 3, 42], [33, 39, 42]]⟩,
  ⟨[(0, 5)], 1, [26, 27], [[26, 27, 47]]⟩,
  ⟨[(3, 6)], 2, [25, 29], [[25, 26, 30], [29, 30, 46]]⟩,
  ⟨[(2, 5)], 2, [28], [[28, 29, 32]]⟩,
  ⟨[(0, 5)], 1, [7, 8], [[7, 8, 39]]⟩,
  ⟨[(4, 5)], 2, [0, 4], [[4, 5, 8], [0, 3, 5]]⟩,
  ⟨[(1, 6)], 1, [36, 48], [[35, 36, 48]]⟩,
  ⟨[(6, 7)], 1, [37, 49], [[36, 37, 49]]⟩,
  ⟨[(7, 8)], 1, [38, 50], [[37, 38, 50]]⟩,
  ⟨[(4, 9)], 2, [6, 11], [[10, 11, 38], [6, 7, 10]]⟩,
  ⟨[(6, 9)], 1, [23, 24], [[23, 24, 48]]⟩,
  ⟨[(7, 9)], 2, [19, 21], [[20, 21, 49], [19, 20, 24]]⟩,
  ⟨[(3, 9), (7, 10)], 2, [22], [[22, 23, 27]]⟩,
  ⟨[(7, 9)], 1, [17, 18], [[17, 18, 21]]⟩,
  ⟨[(4, 9)], 2, [14, 16], [[14, 15, 18], [15, 16, 50]]⟩,
  ⟨[(6, 9)], 2, [9, 12], [[12, 13, 16], [9, 11, 13]]⟩,
  ⟨[(0, 5), (2, 8), (3, 9), (4, 10), (5, 6), (6, 10), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[145, 4, 17179869329, 575296081, 71979601, 9065041, 1200721, 37457, 2129, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [15], [], [], [14, 15], [], [10], [], [], [1], [], [], [0, 1], [], [2], [], [], [2, 4], [], [], [7], [], [], [5], [], [], [18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29], [17], [14, 15, 16, 21, 22], [], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13], [0, 1, 2, 3, 4, 6, 9, 10, 11, 12], [0, 1, 3, 9, 10, 11], [9, 10], [14, 15, 16], [14, 15, 16, 21, 22, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 25, 26, 27, 28, 29], [21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 19, 20, 26, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 20, 28, 29], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 29], [18, 19], [5, 20], [7, 8], [2, 4, 6], [0, 1, 3]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7315


open D7315
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7315
noncomputable def D5672seed1_0 := weave 18 Bench.D5672.init Bench.D5748.init
noncomputable def D5672seed1_1 := weave 18 Bench.D6343.init Bench.D7024.init
noncomputable def D5672seed1_2 := weave 18 Bench.D7308.init Bench.D7312.init
noncomputable def D5672seed1_3 := weave 18 Bench.D7314.init Bench.D7315.init
noncomputable def D5672seed2_0 := weave 19 D5672seed1_0 D5672seed1_1
noncomputable def D5672seed2_1 := weave 19 D5672seed1_2 D5672seed1_3
noncomputable def D5672seed3_0 := weave 20 D5672seed2_0 D5672seed2_1
theorem D5672v0 : Verified Wide12x3.dims Wide12x3.wires D5672seed3_0 0 D5672seed3_0 := start _ _ _
theorem D5672ck6 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 6 D5672seed3_0 = true := by decide +kernel
theorem D5672v6 : Verified Wide12x3.dims Wide12x3.wires D5672seed3_0 6 (validMask Wide12x3.dims) := chunk_verified (n:=6) Wide12x3.good Wide12x3.perm D5672v0 D5672ck6
theorem D5672split3_0 : Full Wide12x2.dims Wide12x2.wires D5672seed2_0 6 ∧ Full Wide12x2.dims Wide12x2.wires D5672seed2_1 6 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D5672v6
theorem D5672split2_0 : Full Wide12x1.dims Wide12x1.wires D5672seed1_0 6 ∧ Full Wide12x1.dims Wide12x1.wires D5672seed1_1 6 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D5672split3_0.1
theorem D5672split2_1 : Full Wide12x1.dims Wide12x1.wires D5672seed1_2 6 ∧ Full Wide12x1.dims Wide12x1.wires D5672seed1_3 6 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D5672split3_0.2
theorem D5672split1_0 : Full gs net Bench.D5672.init 6 ∧ Full gs net Bench.D5748.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5672split2_0.1
theorem D5672split1_1 : Full gs net Bench.D6343.init 6 ∧ Full gs net Bench.D7024.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5672split2_0.2
theorem D5672split1_2 : Full gs net Bench.D7308.init 6 ∧ Full gs net Bench.D7312.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5672split2_1.1
theorem D5672split1_3 : Full gs net Bench.D7314.init 6 ∧ Full gs net Bench.D7315.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5672split2_1.2
theorem Bench.D5672.result : Certified Bench.D5672.D5672.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5672.program_ok routing D5672split1_0.1
#print axioms Bench.D5672.result
theorem Bench.D5748.result : Certified Bench.D5748.D5748.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5748.program_ok routing D5672split1_0.2
#print axioms Bench.D5748.result
theorem Bench.D6343.result : Certified Bench.D6343.D6343.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D6343.program_ok routing D5672split1_1.1
#print axioms Bench.D6343.result
theorem Bench.D7024.result : Certified Bench.D7024.D7024.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7024.program_ok routing D5672split1_1.2
#print axioms Bench.D7024.result
theorem Bench.D7308.result : Certified Bench.D7308.D7308.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7308.program_ok routing D5672split1_2.1
#print axioms Bench.D7308.result
theorem Bench.D7312.result : Certified Bench.D7312.D7312.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7312.program_ok routing D5672split1_2.2
#print axioms Bench.D7312.result
theorem Bench.D7314.result : Certified Bench.D7314.D7314.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7314.program_ok routing D5672split1_3.1
#print axioms Bench.D7314.result
theorem Bench.D7315.result : Certified Bench.D7315.D7315.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7315.program_ok routing D5672split1_3.2
#print axioms Bench.D7315.result
