import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D0186
namespace D0186
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 18), (1, 20), (2, 3), (2, 18), (3, 4), (3, 18), (3, 19), (4, 5), (4, 16), (4, 19), (5, 6), (5, 16), (6, 7), (6, 12), (6, 16), (7, 8), (7, 12), (7, 14), (8, 9), (8, 14), (9, 10), (9, 14), (9, 15), (10, 11), (10, 15), (11, 13), (11, 15), (11, 17), (11, 20), (12, 13), (12, 14), (12, 16), (13, 14), (13, 15), (13, 16), (13, 17), (14, 15), (16, 17), (16, 19), (17, 19), (17, 20), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[], 1, [31, 44], [[31, 32, 44]]⟩,
  ⟨[], 1, [43, 47], [[43, 44, 47]]⟩,
  ⟨[], 1, [45, 46], [[45, 46, 47]]⟩,
  ⟨[(0, 3)], 2, [0, 4], [[0, 2, 5], [4, 5, 46]]⟩,
  ⟨[(2, 4)], 1, [41, 42], [[41, 42, 43]]⟩,
  ⟨[(0, 5)], 1, [9, 10], [[9, 10, 45]]⟩,
  ⟨[(0, 5)], 2, [8, 12], [[12, 13, 42], [8, 10, 13]]⟩,
  ⟨[(0, 5), (2, 6)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(1, 5), (4, 6)], 2, [29, 38], [[29, 31, 39], [38, 39, 41]]⟩,
  ⟨[], 1, [33, 35], [[33, 35, 38]]⟩,
  ⟨[(6, 7)], 1, [34, 36], [[33, 34, 36]]⟩,
  ⟨[(6, 8)], 1, [17, 18], [[17, 18, 35]]⟩,
  ⟨[(7, 9)], 2, [16, 21], [[20, 21, 34], [16, 17, 20]]⟩,
  ⟨[(5, 8), (6, 9)], 2, [30, 40], [[36, 37, 40], [29, 30, 37]]⟩,
  ⟨[], 1, [25, 26], [[25, 26, 40]]⟩,
  ⟨[(6, 10)], 2, [19, 22], [[22, 23, 25], [19, 21, 23]]⟩,
  ⟨[(6, 9), (8, 10)], 2, [24, 27], [[27, 28, 30], [24, 26, 28]]⟩,
  ⟨[(2, 9), (7, 10)], 2, [11, 14], [[14, 15, 18], [11, 12, 15]]⟩,
  ⟨[(0, 3), (2, 4), (4, 9), (5, 10), (6, 10), (7, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[149833, 692668745, 2181449, 71911753, 4425, 2303281481, 17, 1097, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [22], [], [16], [], [16, 17], [], [], [], [19], [], [1], [], [], [0, 1], [], [10], [], [], [5], [], [4, 5], [], [], [3], [], [2, 3], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [2, 3, 4, 5, 6, 7, 8, 9, 10, 12], [9, 10], [0, 1, 11], [2, 3, 4, 5, 6, 7, 8], [2, 3, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [14], [4, 5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [16, 17, 20], [22, 23], [16, 17, 20, 22, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0186


open D0186
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0186
namespace Bench.D0187
namespace D0187
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 18), (1, 20), (2, 3), (2, 18), (3, 4), (3, 18), (3, 19), (4, 5), (4, 15), (4, 19), (5, 6), (5, 15), (6, 7), (6, 13), (6, 14), (6, 15), (7, 8), (7, 14), (8, 9), (8, 14), (8, 17), (9, 10), (9, 17), (10, 11), (10, 12), (10, 17), (11, 12), (11, 16), (11, 20), (12, 13), (12, 14), (12, 16), (12, 17), (13, 14), (13, 15), (13, 16), (14, 17), (15, 16), (15, 19), (16, 18), (16, 19), (16, 20), (18, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [38, 39, 41], [[38, 39, 41]]⟩,
  ⟨[], 1, [42, 44], [[41, 42, 44]]⟩,
  ⟨[(0, 3)], 1, [17, 19], [[17, 19, 38]]⟩,
  ⟨[], 1, [14, 15], [[14, 15, 19]]⟩,
  ⟨[(2, 4)], 2, [11, 13], [[11, 12, 15], [12, 13, 42]]⟩,
  ⟨[(0, 5)], 1, [43, 46], [[43, 44, 46]]⟩,
  ⟨[(5, 6)], 1, [45, 47], [[43, 45, 47]]⟩,
  ⟨[(6, 7)], 1, [31, 32], [[31, 32, 45]]⟩,
  ⟨[(1, 8)], 2, [30, 33], [[33, 35, 39], [30, 31, 35]]⟩,
  ⟨[(1, 8)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(6, 7)], 2, [0, 4], [[0, 2, 5], [4, 5, 47]]⟩,
  ⟨[(1, 7), (3, 8)], 2, [18, 34], [[17, 18, 37], [33, 34, 37]]⟩,
  ⟨[(0, 7), (5, 8)], 2, [8, 9], [[8, 10, 13], [9, 10, 46]]⟩,
  ⟨[(6, 8)], 1, [27, 28], [[27, 28, 30]]⟩,
  ⟨[(5, 8)], 2, [29, 40], [[28, 29, 36], [34, 36, 40]]⟩,
  ⟨[], 1, [23, 24], [[23, 24, 40]]⟩,
  ⟨[(0, 10)], 2, [16, 20], [[20, 21, 23], [16, 18, 21]]⟩,
  ⟨[(3, 9), (6, 10)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(0, 9), (8, 10)], 2, [22, 25], [[22, 24, 26], [25, 26, 29]]⟩,
  ⟨[(0, 1), (2, 8), (3, 7), (5, 8), (6, 7), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[307317065, 149833, 280905, 4425, 2320582985, 17910089, 17, 1097, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [14], [], [2], [], [2, 3], [], [], [], [10], [], [22], [], [], [], [22, 24], [], [5], [], [4, 5], [], [], [0], [], [], [0, 1], [9], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 4, 5, 6, 7, 8, 12, 13], [0, 1, 4, 5, 6, 7, 8], [9, 18], [0, 1, 7], [12], [22, 24, 25], [0, 1, 4, 5, 6, 7, 8, 9, 12, 13, 17, 18], [4, 5, 6], [0, 1, 4, 5, 6, 7, 8, 9, 12, 13, 17, 18, 22, 24, 25, 27], [10, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 21, 22, 23, 24, 25, 26, 27], [0, 1, 4, 5, 6, 7, 8, 9, 10, 12, 13, 17, 18, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 11], [14, 15]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0187


open D0187
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0187
namespace Bench.D0207
namespace D0207
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 16), (1, 18), (2, 3), (2, 16), (3, 4), (3, 14), (3, 16), (4, 5), (4, 14), (4, 15), (5, 6), (5, 15), (6, 7), (6, 13), (6, 15), (7, 8), (7, 13), (8, 9), (8, 13), (8, 17), (9, 10), (9, 17), (9, 20), (10, 11), (10, 20), (11, 18), (11, 19), (11, 20), (12, 13), (12, 14), (12, 16), (12, 17), (12, 18), (12, 19), (13, 14), (13, 15), (13, 17), (14, 15), (14, 16), (16, 18), (17, 19), (17, 20), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [25, 26, 45], [[25, 26, 45]]⟩,
  ⟨[(1, 2)], 1, [24, 28], [[24, 26, 28]]⟩,
  ⟨[(1, 3)], 1, [44, 47], [[44, 45, 47]]⟩,
  ⟨[(1, 3)], 2, [27, 30], [[27, 28, 31], [30, 31, 47]]⟩,
  ⟨[], 1, [29, 46], [[29, 30, 46]]⟩,
  ⟨[(1, 4)], 2, [35, 36], [[36, 37, 46], [35, 37, 44]]⟩,
  ⟨[(1, 5)], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(1, 5)], 1, [34, 43], [[34, 36, 43]]⟩,
  ⟨[(1, 5)], 2, [0, 4], [[0, 2, 5], [4, 5, 43]]⟩,
  ⟨[(1, 6)], 1, [33, 42], [[33, 34, 42]]⟩,
  ⟨[], 1, [9, 10], [[9, 10, 42]]⟩,
  ⟨[(1, 7)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(4, 7), (6, 8)], 2, [38, 40], [[32, 35, 40], [32, 33, 38]]⟩,
  ⟨[(7, 8)], 1, [39, 41], [[38, 39, 41]]⟩,
  ⟨[(1, 8)], 2, [8, 13], [[8, 9, 12], [12, 13, 41]]⟩,
  ⟨[(0, 8), (7, 9)], 2, [21, 22], [[22, 23, 40], [21, 23, 25]]⟩,
  ⟨[(1, 9)], 1, [17, 18], [[17, 18, 39]]⟩,
  ⟨[(7, 9)], 2, [11, 14], [[14, 15, 18], [11, 13, 15]]⟩,
  ⟨[(1, 9), (7, 10)], 2, [16, 19], [[16, 17, 20], [19, 20, 22]]⟩,
  ⟨[(0, 5), (1, 4), (2, 6), (3, 5), (5, 7), (6, 9), (7, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4295117129, 149833, 585, 8521, 17, 8997193, 4, 1227442505, 69814601],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [16], [], [12], [], [], [12, 13], [], [7], [], [], [3], [], [], [2, 3], [], [0], [], [0, 1], [], [], [6], [], [], [26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27], [], [23, 26], [], [2, 3, 4, 7, 8, 9, 11], [2, 3, 4, 7, 8, 9, 11, 12, 13, 14, 15], [0, 1, 5, 10], [2, 3, 4, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18], [0, 1, 5, 6, 10, 21, 23, 24, 25, 26, 27], [2, 3, 4, 7, 8, 9], [2, 3, 4], [0, 1, 5], [7, 8], [12, 13, 14], [16, 17], [6, 23, 24, 25, 26, 27], [6, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25, 26, 27], [23, 24, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0207


open D0207
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0207
namespace Bench.D0208
namespace D0208
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 15), (1, 2), (1, 15), (1, 18), (2, 3), (2, 18), (3, 4), (3, 12), (3, 14), (3, 18), (4, 5), (4, 14), (5, 6), (5, 13), (5, 14), (6, 7), (6, 13), (6, 19), (7, 8), (7, 19), (8, 9), (8, 17), (8, 19), (9, 10), (9, 17), (10, 11), (10, 17), (10, 20), (11, 15), (11, 20), (12, 13), (12, 14), (12, 16), (12, 18), (12, 19), (13, 14), (13, 19), (15, 16), (15, 18), (15, 20), (16, 17), (16, 18), (16, 19), (16, 20), (17, 19), (17, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [39, 41, 45], [[39, 41, 45]]⟩,
  ⟨[], 1, [42, 47], [[42, 45, 47]]⟩,
  ⟨[(2, 3)], 1, [44, 46], [[42, 44, 46]]⟩,
  ⟨[(0, 4)], 1, [40, 43], [[39, 40, 43]]⟩,
  ⟨[(3, 4)], 2, [35, 36], [[34, 35, 43], [34, 36, 44]]⟩,
  ⟨[(1, 5)], 1, [30, 31], [[30, 31, 41]]⟩,
  ⟨[(5, 6)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(3, 5)], 2, [0, 5], [[4, 5, 40], [0, 2, 4]]⟩,
  ⟨[(2, 5), (3, 6)], 2, [27, 28], [[28, 29, 47], [27, 29, 31]]⟩,
  ⟨[(4, 6)], 1, [9, 11], [[9, 11, 35]]⟩,
  ⟨[(3, 6)], 2, [3, 6], [[6, 7, 11], [3, 5, 7]]⟩,
  ⟨[(1, 7)], 1, [32, 38], [[32, 36, 38]]⟩,
  ⟨[(3, 8)], 2, [10, 37], [[9, 10, 33], [32, 33, 37]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 37]]⟩,
  ⟨[(3, 9)], 2, [14, 19], [[14, 15, 18], [18, 19, 38]]⟩,
  ⟨[(3, 8), (7, 9)], 2, [8, 12], [[12, 13, 16], [8, 10, 13]]⟩,
  ⟨[(4, 9)], 1, [25, 26], [[25, 26, 28]]⟩,
  ⟨[(0, 9)], 2, [22, 24], [[22, 23, 26], [23, 24, 46]]⟩,
  ⟨[(7, 9)], 2, [17, 20], [[17, 19, 21], [20, 21, 24]]⟩,
  ⟨[(0, 2), (1, 6), (2, 6), (3, 8), (5, 8), (6, 9), (7, 10), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 37193, 1097, 4, 17179869769, 9589065, 33, 545097, 575820105],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [19], [], [], [14], [], [], [], [13, 14], [], [6], [], [], [5, 6], [], [7], [], [], [0], [], [], [0, 1], [], [2], [], [2, 4], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27], [17], [5, 6, 9, 10, 11], [10], [], [13, 14, 15], [5, 6, 7, 8, 9, 10, 11, 12], [5, 6, 9], [7, 8], [13, 14, 15, 18, 19, 22, 24], [18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 22, 23, 24, 25, 26, 27], [0, 1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 23, 25], [13, 14, 15, 22], [5, 6, 7, 8, 9, 10, 11, 12, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 23, 25, 26], [0, 1, 3], [2, 4, 16]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0208


open D0208
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0208
namespace Bench.D0209
namespace D0209
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 19), (1, 20), (2, 3), (2, 14), (2, 19), (3, 4), (3, 14), (3, 16), (4, 5), (4, 15), (4, 16), (5, 6), (5, 15), (6, 7), (6, 15), (6, 18), (7, 8), (7, 18), (8, 9), (8, 17), (8, 18), (9, 10), (9, 12), (9, 17), (10, 11), (10, 12), (11, 12), (11, 20), (12, 17), (12, 19), (12, 20), (13, 14), (13, 15), (13, 16), (13, 17), (13, 18), (14, 16), (14, 17), (14, 19), (15, 16), (15, 18), (17, 18), (17, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 47], [[4, 5, 47]]⟩,
  ⟨[(0, 2)], 2, [30, 33], [[33, 34, 47], [30, 31, 34]]⟩,
  ⟨[(0, 3)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[], 1, [7, 42], [[7, 8, 42]]⟩,
  ⟨[(0, 4)], 2, [32, 41], [[32, 33, 46], [41, 42, 46]]⟩,
  ⟨[], 1, [35, 38], [[35, 38, 41]]⟩,
  ⟨[(5, 6)], 1, [37, 40], [[35, 37, 40]]⟩,
  ⟨[(6, 7)], 1, [36, 43], [[36, 37, 43]]⟩,
  ⟨[(5, 8)], 2, [44, 45], [[36, 39, 44], [38, 39, 45]]⟩,
  ⟨[(5, 8)], 1, [13, 14], [[13, 14, 43]]⟩,
  ⟨[(6, 8)], 2, [9, 10], [[10, 11, 40], [9, 11, 14]]⟩,
  ⟨[(7, 9)], 1, [18, 19], [[18, 19, 44]]⟩,
  ⟨[(6, 10)], 2, [12, 15], [[15, 16, 18], [12, 13, 16]]⟩,
  ⟨[(0, 9), (7, 10)], 2, [6], [[6, 7, 10]]⟩,
  ⟨[(4, 9)], 1, [26, 27], [[26, 27, 32]]⟩,
  ⟨[(5, 9)], 2, [22, 24], [[22, 23, 27], [23, 24, 45]]⟩,
  ⟨[(2, 9), (5, 10)], 2, [25, 28], [[25, 26, 29], [28, 29, 30]]⟩,
  ⟨[(5, 9), (6, 10)], 2, [17, 20], [[20, 21, 24], [17, 19, 21]]⟩,
  ⟨[(0, 1), (1, 3), (2, 4), (3, 8), (4, 8), (5, 7), (6, 9), (7, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[72520265, 34359738505, 137, 8777, 2121, 9605705, 561737, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [26], [], [], [22], [], [7], [], [], [], [12], [], [9], [], [8, 9], [], [], [1], [], [], [0, 1], [], [], [4], [], [2], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [4, 6], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26], [], [7, 11, 12, 13, 16, 17], [7, 11, 17], [0, 1, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [7, 8, 9, 10, 11, 12, 13, 14, 16, 17], [7, 11], [0, 1, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [21, 22], [12, 13], [8, 9, 10], [0, 1, 5], [0, 1, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22], [25, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0209


open D0209
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0209
namespace Bench.D0210
namespace D0210
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 16), (1, 20), (2, 3), (2, 15), (2, 16), (3, 4), (3, 13), (3, 15), (4, 5), (4, 13), (5, 6), (5, 13), (5, 18), (6, 7), (6, 18), (7, 8), (7, 18), (7, 19), (8, 9), (8, 14), (8, 19), (9, 10), (9, 14), (9, 17), (10, 11), (10, 17), (11, 17), (11, 20), (12, 13), (12, 14), (12, 15), (12, 18), (12, 19), (13, 15), (13, 18), (14, 15), (14, 16), (14, 17), (14, 19), (15, 16), (16, 17), (16, 20), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[], 1, [30, 46], [[30, 31, 46]]⟩,
  ⟨[(0, 2)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 2)], 2, [4, 44], [[44, 45, 46], [4, 5, 45]]⟩,
  ⟨[(1, 3)], 1, [28, 29], [[28, 29, 30]]⟩,
  ⟨[(1, 4)], 1, [40, 41], [[40, 41, 44]]⟩,
  ⟨[(1, 4)], 2, [25, 26], [[25, 27, 29], [26, 27, 41]]⟩,
  ⟨[(2, 5)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(1, 5)], 2, [7, 39], [[7, 8, 43], [39, 40, 43]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 39]]⟩,
  ⟨[(2, 7)], 1, [22, 23], [[22, 23, 26]]⟩,
  ⟨[(6, 7)], 2, [24, 36], [[33, 36, 42], [23, 24, 42]]⟩,
  ⟨[], 1, [35, 47], [[35, 36, 47]]⟩,
  ⟨[(7, 8)], 2, [19, 20], [[20, 21, 47], [19, 21, 24]]⟩,
  ⟨[(2, 8), (7, 9)], 2, [37, 38], [[32, 34, 37], [32, 35, 38]]⟩,
  ⟨[(5, 9)], 2, [6, 10], [[10, 11, 37], [6, 7, 11]]⟩,
  ⟨[], 1, [9, 13], [[9, 10, 13]]⟩,
  ⟨[(5, 9)], 2, [12, 16], [[12, 13, 15], [15, 16, 38]]⟩,
  ⟨[(7, 9)], 2, [14, 17], [[17, 18, 20], [14, 16, 18]]⟩,
  ⟨[(2, 8), (3, 5), (4, 7), (5, 9), (6, 10), (7, 8), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4294968393, 1097, 9065033, 137, 17, 139088457, 70217, 2249289, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [25], [], [], [18], [], [], [6], [], [4], [], [2, 4], [], [], [1], [], [0, 1], [], [], [], [10], [], [14], [], [], [19], [19, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13], [5, 6, 7], [2, 3, 4, 8], [0, 1, 2, 3, 4, 8, 9, 11], [5, 6], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18], [14, 20], [10, 13], [16, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21], [24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25], [0, 1, 9]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0210


open D0210
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0210
namespace Bench.D0211
namespace D0211
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 12), (1, 20), (2, 3), (2, 12), (3, 4), (3, 12), (3, 19), (4, 5), (4, 19), (5, 6), (5, 18), (5, 19), (6, 7), (6, 18), (7, 8), (7, 13), (7, 14), (7, 18), (8, 9), (8, 14), (8, 17), (9, 10), (9, 16), (9, 17), (10, 11), (10, 16), (11, 16), (11, 20), (12, 13), (12, 15), (12, 19), (12, 20), (13, 14), (13, 15), (13, 18), (13, 19), (14, 15), (14, 17), (15, 16), (15, 17), (15, 20), (16, 17), (16, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 35], [[4, 5, 35]]⟩,
  ⟨[], 1, [33, 44], [[33, 35, 44]]⟩,
  ⟨[(0, 3)], 2, [30, 42], [[30, 31, 46], [42, 44, 46]]⟩,
  ⟨[], 1, [43, 45], [[42, 43, 45]]⟩,
  ⟨[(4, 5)], 1, [40, 41], [[40, 41, 43]]⟩,
  ⟨[(0, 6)], 2, [32, 36], [[32, 33, 37], [36, 37, 40]]⟩,
  ⟨[(5, 6)], 1, [34, 39], [[32, 34, 39]]⟩,
  ⟨[], 1, [38, 47], [[38, 39, 47]]⟩,
  ⟨[(5, 8)], 2, [20, 21], [[19, 21, 38], [19, 20, 36]]⟩,
  ⟨[(0, 8)], 2, [18, 24], [[23, 24, 41], [18, 20, 23]]⟩,
  ⟨[(4, 7)], 2, [22, 26], [[26, 27, 45], [22, 24, 27]]⟩,
  ⟨[(2, 8)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(6, 8)], 2, [6, 10], [[6, 7, 9], [9, 10, 34]]⟩,
  ⟨[(5, 9)], 1, [14, 15], [[14, 15, 47]]⟩,
  ⟨[(0, 10)], 2, [13, 16], [[13, 14, 17], [16, 17, 21]]⟩,
  ⟨[(2, 9), (3, 10)], 2, [25, 28], [[28, 29, 30], [25, 26, 29]]⟩,
  ⟨[(0, 9), (5, 10)], 2, [8, 11], [[11, 12, 15], [8, 10, 12]]⟩,
  ⟨[(0, 1), (1, 6), (2, 8), (3, 9), (4, 10), (5, 8), (6, 9), (7, 10), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 600393, 1124681, 8589934609, 71641417, 17115465, 18761, 1097, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [26], [], [9], [], [7, 9], [], [], [1], [], [], [0, 1], [], [4], [], [], [], [4, 5], [], [13], [], [], [], [11], [], [3], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 4, 5, 6, 7, 8, 9, 14, 16, 17], [], [7, 8, 9], [25, 26], [15], [0, 1, 4, 5, 6, 7, 8, 9, 14, 16, 17, 18], [4, 5, 14], [0, 1, 4, 5, 6, 14, 16], [0, 1, 4, 5, 6, 7, 8, 9, 14, 15, 16, 17, 18, 19], [12, 13], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [0, 1, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20], [24, 25, 26], [10, 11], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26], [0, 1, 6]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0211


open D0211
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0211
namespace Bench.D0212
namespace D0212
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 12), (1, 18), (1, 20), (2, 3), (2, 12), (3, 4), (3, 12), (3, 16), (4, 5), (4, 15), (4, 16), (5, 6), (5, 15), (5, 19), (6, 7), (6, 19), (7, 8), (7, 13), (7, 19), (8, 9), (8, 13), (9, 10), (9, 13), (9, 17), (10, 11), (10, 17), (11, 17), (11, 20), (12, 14), (12, 16), (12, 18), (13, 14), (13, 17), (13, 18), (13, 19), (14, 15), (14, 16), (14, 18), (14, 19), (15, 16), (15, 19), (17, 18), (17, 20), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[], 1, [5, 47], [[5, 6, 47]]⟩,
  ⟨[(0, 2)], 2, [30, 45], [[45, 46, 47], [30, 31, 46]]⟩,
  ⟨[], 1, [36, 37], [[36, 37, 45]]⟩,
  ⟨[], 1, [35, 41], [[35, 37, 41]]⟩,
  ⟨[(0, 4)], 2, [4, 32], [[4, 5, 34], [32, 34, 41]]⟩,
  ⟨[], 1, [33, 40], [[32, 33, 40]]⟩,
  ⟨[], 1, [39, 43], [[39, 40, 43]]⟩,
  ⟨[(0, 7)], 2, [38, 44], [[39, 42, 44], [35, 38, 42]]⟩,
  ⟨[(5, 7)], 1, [10, 11], [[10, 11, 33]]⟩,
  ⟨[(0, 7)], 2, [9, 13], [[9, 11, 14], [13, 14, 43]]⟩,
  ⟨[(5, 7)], 2, [12, 17], [[12, 13, 16], [16, 17, 44]]⟩,
  ⟨[(0, 7), (4, 8)], 2, [3, 7], [[7, 8, 10], [3, 4, 8]]⟩,
  ⟨[(2, 8)], 1, [28, 29], [[28, 29, 30]]⟩,
  ⟨[(3, 8)], 2, [25, 26], [[25, 27, 29], [26, 27, 36]]⟩,
  ⟨[(4, 9)], 1, [15, 19], [[15, 17, 19]]⟩,
  ⟨[(6, 9)], 2, [18, 21], [[18, 19, 22], [21, 22, 38]]⟩,
  ⟨[(4, 9)], 2, [20, 23], [[23, 24, 26], [20, 21, 24]]⟩,
  ⟨[(0, 1), (1, 7), (3, 5), (4, 7), (5, 6), (6, 7), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 2396809, 4294967313, 8841, 2185, 143954569, 33, 135817, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [26], [], [9], [], [8, 9], [], [], [], [12], [], [10], [], [], [4], [], [], [2, 4], [], [1], [], [0, 1], [], [], [5], [5, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [8, 9, 14], [19], [2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [0, 1, 6], [2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [2, 3, 4], [8, 9, 12, 13, 14, 17, 18], [8, 9, 14, 18], [19, 20], [8, 9, 10, 11, 12, 13, 14, 15, 17, 18], [12, 13], [10, 11], [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26], [25, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0212


open D0212
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0212
noncomputable def D0186seed1_0 := weave 18 Bench.D0186.init Bench.D0187.init
noncomputable def D0186seed1_1 := weave 18 Bench.D0207.init Bench.D0208.init
noncomputable def D0186seed1_2 := weave 18 Bench.D0209.init Bench.D0210.init
noncomputable def D0186seed1_3 := weave 18 Bench.D0211.init Bench.D0212.init
noncomputable def D0186seed2_0 := weave 19 D0186seed1_0 D0186seed1_1
noncomputable def D0186seed2_1 := weave 19 D0186seed1_2 D0186seed1_3
noncomputable def D0186seed3_0 := weave 20 D0186seed2_0 D0186seed2_1
theorem D0186v0 : Verified Wide12x3.dims Wide12x3.wires D0186seed3_0 0 D0186seed3_0 := start _ _ _
theorem D0186ck7 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 7 D0186seed3_0 = true := by decide +kernel
theorem D0186v7 : Verified Wide12x3.dims Wide12x3.wires D0186seed3_0 7 (validMask Wide12x3.dims) := chunk_verified (n:=7) Wide12x3.good Wide12x3.perm D0186v0 D0186ck7
theorem D0186split3_0 : Full Wide12x2.dims Wide12x2.wires D0186seed2_0 7 ∧ Full Wide12x2.dims Wide12x2.wires D0186seed2_1 7 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D0186v7
theorem D0186split2_0 : Full Wide12x1.dims Wide12x1.wires D0186seed1_0 7 ∧ Full Wide12x1.dims Wide12x1.wires D0186seed1_1 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0186split3_0.1
theorem D0186split2_1 : Full Wide12x1.dims Wide12x1.wires D0186seed1_2 7 ∧ Full Wide12x1.dims Wide12x1.wires D0186seed1_3 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0186split3_0.2
theorem D0186split1_0 : Full gs net Bench.D0186.init 7 ∧ Full gs net Bench.D0187.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0186split2_0.1
theorem D0186split1_1 : Full gs net Bench.D0207.init 7 ∧ Full gs net Bench.D0208.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0186split2_0.2
theorem D0186split1_2 : Full gs net Bench.D0209.init 7 ∧ Full gs net Bench.D0210.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0186split2_1.1
theorem D0186split1_3 : Full gs net Bench.D0211.init 7 ∧ Full gs net Bench.D0212.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0186split2_1.2
theorem Bench.D0186.result : Certified Bench.D0186.D0186.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0186.program_ok routing D0186split1_0.1
#print axioms Bench.D0186.result
theorem Bench.D0187.result : Certified Bench.D0187.D0187.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0187.program_ok routing D0186split1_0.2
#print axioms Bench.D0187.result
theorem Bench.D0207.result : Certified Bench.D0207.D0207.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0207.program_ok routing D0186split1_1.1
#print axioms Bench.D0207.result
theorem Bench.D0208.result : Certified Bench.D0208.D0208.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0208.program_ok routing D0186split1_1.2
#print axioms Bench.D0208.result
theorem Bench.D0209.result : Certified Bench.D0209.D0209.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0209.program_ok routing D0186split1_2.1
#print axioms Bench.D0209.result
theorem Bench.D0210.result : Certified Bench.D0210.D0210.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0210.program_ok routing D0186split1_2.2
#print axioms Bench.D0210.result
theorem Bench.D0211.result : Certified Bench.D0211.D0211.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0211.program_ok routing D0186split1_3.1
#print axioms Bench.D0211.result
theorem Bench.D0212.result : Certified Bench.D0212.D0212.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0212.program_ok routing D0186split1_3.2
#print axioms Bench.D0212.result
