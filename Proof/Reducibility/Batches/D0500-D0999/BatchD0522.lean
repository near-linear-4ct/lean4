import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D0522
namespace D0522
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 19), (1, 21), (2, 3), (2, 19), (3, 4), (3, 19), (3, 20), (4, 5), (4, 17), (4, 20), (5, 6), (5, 15), (5, 17), (6, 7), (6, 15), (7, 8), (7, 13), (7, 15), (8, 9), (8, 13), (8, 14), (9, 10), (9, 14), (9, 16), (10, 11), (10, 16), (11, 16), (11, 18), (11, 21), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 15), (14, 16), (15, 17), (16, 17), (16, 18), (17, 18), (17, 20), (18, 20), (18, 21), (19, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 35, 39], [[33, 35, 39]]⟩,
  ⟨[(1, 2)], 1, [37, 41], [[35, 37, 41]]⟩,
  ⟨[(2, 3)], 1, [36, 42], [[36, 37, 42]]⟩,
  ⟨[(0, 4)], 2, [38, 40], [[34, 36, 40], [33, 34, 38]]⟩,
  ⟨[], 1, [26, 27], [[26, 27, 40]]⟩,
  ⟨[(3, 5)], 2, [22, 23], [[23, 24, 38], [22, 24, 26]]⟩,
  ⟨[(0, 5)], 1, [43, 44], [[42, 43, 44]]⟩,
  ⟨[(2, 6)], 1, [15, 16], [[15, 16, 41]]⟩,
  ⟨[], 1, [11, 12], [[11, 12, 16]]⟩,
  ⟨[(2, 7)], 2, [13, 46], [[12, 13, 45], [44, 45, 46]]⟩,
  ⟨[(5, 8)], 1, [30, 31], [[30, 31, 43]]⟩,
  ⟨[(3, 9)], 2, [25, 28], [[25, 27, 29], [28, 29, 30]]⟩,
  ⟨[(0, 8), (1, 9)], 2, [19, 21], [[19, 20, 23], [20, 21, 39]]⟩,
  ⟨[(6, 8)], 2, [14, 17], [[17, 18, 21], [14, 15, 18]]⟩,
  ⟨[(3, 8), (5, 9)], 2, [32, 50], [[46, 47, 50], [31, 32, 47]]⟩,
  ⟨[(8, 9)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(8, 9)], 2, [4, 48], [[48, 49, 50], [4, 5, 49]]⟩,
  ⟨[(7, 9)], 2, [8, 9], [[8, 10, 13], [9, 10, 48]]⟩,
  ⟨[(7, 9)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(0, 8), (1, 9), (2, 10), (3, 7), (4, 10), (5, 7), (6, 7), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[8591133001, 1198409, 17451337, 35145, 139086153, 4425, 2454341961, 17, 1097, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [6], [], [1], [], [0, 1], [], [], [], [2], [], [], [19], [], [11], [], [], [10, 11], [], [12], [], [], [23], [], [], [14], [14, 15], [], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [12, 22, 26], [10, 11, 13, 29], [12, 22, 23, 24, 25, 26], [10, 11, 13, 19, 20, 28, 29], [12, 22], [10, 11, 13], [23, 24], [19, 20], [10, 11, 12, 13, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29], [14, 15, 16], [10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [2, 17], [2, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 3], [5, 6], [0, 1, 3, 4, 5, 6]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0522


open D0522
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0522
namespace Bench.D0612
namespace D0612
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 19), (1, 21), (2, 3), (2, 19), (3, 4), (3, 18), (3, 19), (4, 5), (4, 18), (5, 6), (5, 15), (5, 18), (6, 7), (6, 15), (7, 8), (7, 15), (7, 20), (8, 9), (8, 20), (9, 10), (9, 13), (9, 14), (9, 17), (9, 20), (10, 11), (10, 17), (11, 17), (11, 21), (12, 13), (12, 14), (12, 15), (12, 16), (12, 18), (13, 14), (13, 15), (13, 20), (14, 16), (14, 17), (15, 18), (15, 20), (16, 17), (16, 18), (16, 19), (16, 21), (17, 21), (18, 19), (19, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [32, 33, 37], [[32, 33, 37]]⟩,
  ⟨[], 1, [24, 25], [[24, 25, 37]]⟩,
  ⟨[], 1, [26, 41], [[25, 26, 41]]⟩,
  ⟨[(1, 3)], 2, [35, 44], [[33, 35, 40], [40, 41, 44]]⟩,
  ⟨[(0, 4)], 1, [34, 38], [[32, 34, 38]]⟩,
  ⟨[(3, 5)], 2, [42, 45], [[34, 36, 42], [35, 36, 45]]⟩,
  ⟨[(0, 5)], 1, [47, 48], [[44, 47, 48]]⟩,
  ⟨[(1, 6)], 1, [23, 29], [[23, 26, 29]]⟩,
  ⟨[(1, 6)], 2, [28, 31], [[30, 31, 48], [28, 29, 30]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(5, 7)], 1, [46, 50], [[46, 47, 50]]⟩,
  ⟨[(5, 7)], 2, [0, 4], [[0, 2, 5], [4, 5, 50]]⟩,
  ⟨[(0, 7), (5, 8)], 2, [49], [[45, 46, 49]]⟩,
  ⟨[(2, 6), (3, 7)], 2, [27, 43], [[24, 27, 39], [38, 39, 43]]⟩,
  ⟨[(3, 7)], 1, [9, 10], [[9, 10, 49]]⟩,
  ⟨[(5, 7)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(3, 8)], 1, [19, 20], [[19, 20, 43]]⟩,
  ⟨[(6, 8)], 2, [18, 21], [[21, 22, 27], [18, 20, 22]]⟩,
  ⟨[(5, 9)], 1, [8, 12], [[8, 9, 12]]⟩,
  ⟨[(4, 9)], 2, [11, 14], [[14, 15, 42], [11, 12, 15]]⟩,
  ⟨[(6, 9)], 2, [13, 16], [[16, 17, 19], [13, 14, 17]]⟩,
  ⟨[(1, 7), (2, 3), (3, 4), (4, 6), (5, 9), (6, 10), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4314179913, 19212617, 35989833, 18761, 38673918281, 69544265, 585, 17, 1124681, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [14], [], [9], [], [], [8, 9], [], [4], [], [], [3, 4], [], [1], [], [0, 1], [], [], [6], [], [], [], [], [5, 6], [], [20], [19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [28, 29], [0, 1, 5, 6, 7, 11, 12, 24], [], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 22, 24], [28], [0, 1, 5, 6, 7, 11, 12], [5, 6, 11], [25, 28, 29], [27], [2, 3, 4], [0, 1, 7], [25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 21, 22, 23, 24, 25, 26, 27, 28, 29], [8, 9, 10], [14, 15]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0612


open D0612
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0612
namespace Bench.D0614
namespace D0614
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 20), (1, 21), (2, 3), (2, 20), (3, 4), (3, 15), (3, 20), (4, 5), (4, 15), (4, 19), (5, 6), (5, 19), (6, 7), (6, 16), (6, 19), (7, 8), (7, 16), (8, 9), (8, 13), (8, 16), (9, 10), (9, 13), (9, 14), (9, 18), (10, 11), (10, 14), (11, 14), (11, 21), (12, 14), (12, 15), (12, 17), (12, 18), (12, 20), (12, 21), (13, 16), (13, 17), (13, 18), (14, 18), (14, 21), (15, 16), (15, 17), (15, 19), (15, 20), (16, 17), (16, 19), (17, 18), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [22, 23, 38], [[22, 23, 38]]⟩,
  ⟨[(0, 2)], 1, [21, 25], [[21, 22, 25]]⟩,
  ⟨[], 1, [27, 40], [[25, 27, 40]]⟩,
  ⟨[(0, 3)], 2, [47, 49], [[38, 39, 47], [39, 40, 49]]⟩,
  ⟨[], 1, [34, 35], [[34, 35, 49]]⟩,
  ⟨[(0, 4)], 2, [26, 32], [[26, 27, 41], [32, 35, 41]]⟩,
  ⟨[(0, 4), (3, 5)], 2, [33, 43], [[33, 34, 44], [43, 44, 47]]⟩,
  ⟨[(3, 5)], 1, [37, 42], [[32, 37, 42]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 42]]⟩,
  ⟨[(0, 7)], 2, [24, 28], [[24, 26, 29], [28, 29, 30]]⟩,
  ⟨[(4, 6), (5, 7)], 2, [46, 50], [[36, 37, 50], [33, 36, 46]]⟩,
  ⟨[(0, 7)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(0, 6)], 2, [0, 4], [[0, 2, 5], [4, 5, 50]]⟩,
  ⟨[(0, 7)], 1, [9, 10], [[9, 10, 46]]⟩,
  ⟨[(0, 7)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(3, 8)], 1, [45, 48], [[43, 45, 48]]⟩,
  ⟨[(0, 9)], 2, [8, 13], [[8, 9, 12], [12, 13, 45]]⟩,
  ⟨[(0, 9)], 1, [17, 18], [[17, 18, 48]]⟩,
  ⟨[(1, 10)], 2, [16, 19], [[16, 17, 20], [19, 20, 23]]⟩,
  ⟨[(0, 9), (1, 10)], 2, [11, 14], [[14, 15, 18], [11, 13, 15]]⟩,
  ⟨[(0, 6), (1, 7), (2, 3), (3, 8), (4, 9), (5, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4364781897, 4802889, 69814601, 585, 149833, 21544651081, 136923465, 8521, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [11], [], [8], [], [], [8, 9], [], [5], [], [], [1], [], [], [0, 1], [], [2], [], [], [2, 3], [], [28], [], [], [], [16], [16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [0, 1, 2, 3, 4, 5, 6, 7, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [2, 3, 29], [22, 23, 24, 26, 27, 28], [27, 28], [22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 4, 5, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7, 21, 22, 23, 24, 25, 26, 27, 28, 29], [5, 6], [8, 9, 10], [2, 3, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 4], [22, 23, 24], [11, 12]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0614


open D0614
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0614
namespace Bench.D1741
namespace D1741
noncomputable def patch : Patch := ⟨12, 11, [(0, 1), (0, 11), (0, 22), (1, 2), (1, 21), (1, 22), (2, 3), (2, 21), (3, 4), (3, 17), (3, 19), (3, 21), (4, 5), (4, 16), (4, 19), (5, 6), (5, 16), (5, 18), (6, 7), (6, 18), (7, 8), (7, 14), (7, 18), (8, 9), (8, 14), (9, 10), (9, 13), (9, 14), (9, 17), (10, 11), (10, 13), (10, 20), (11, 20), (11, 22), (12, 13), (12, 17), (12, 20), (12, 21), (12, 22), (13, 17), (13, 20), (14, 15), (14, 17), (14, 18), (15, 16), (15, 17), (15, 18), (15, 19), (16, 18), (16, 19), (17, 19), (17, 21), (20, 22), (21, 22)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [34, 35, 39], [[34, 35, 39]]⟩,
  ⟨[(1, 2)], 1, [37, 51], [[35, 37, 51]]⟩,
  ⟨[(2, 3)], 1, [38, 53], [[37, 38, 53]]⟩,
  ⟨[(0, 4)], 2, [40, 52], [[36, 38, 52], [34, 36, 40]]⟩,
  ⟨[(1, 4)], 1, [26, 28], [[26, 28, 39]]⟩,
  ⟨[(3, 5)], 2, [25, 31], [[25, 26, 30], [30, 31, 40]]⟩,
  ⟨[(1, 4)], 2, [29, 33], [[32, 33, 52], [29, 31, 32]]⟩,
  ⟨[(2, 5)], 1, [9, 11], [[9, 11, 51]]⟩,
  ⟨[(3, 6)], 1, [27, 42], [[27, 28, 42]]⟩,
  ⟨[], 1, [41, 45], [[41, 42, 45]]⟩,
  ⟨[(5, 7)], 2, [10, 47], [[45, 47, 50], [9, 10, 50]]⟩,
  ⟨[(2, 8)], 1, [2], [[1, 2, 33]]⟩,
  ⟨[(0, 7)], 2, [0, 4], [[0, 2, 5], [4, 5, 53]]⟩,
  ⟨[(2, 8)], 1, [44, 49], [[44, 47, 49]]⟩,
  ⟨[(0, 8)], 2, [8, 13], [[8, 10, 14], [13, 14, 49]]⟩,
  ⟨[(2, 8), (3, 9)], 2, [3, 6], [[6, 7, 11], [3, 4, 7]]⟩,
  ⟨[(0, 9)], 1, [46, 48], [[44, 46, 48]]⟩,
  ⟨[(3, 9)], 2, [12, 17], [[16, 17, 48], [12, 13, 16]]⟩,
  ⟨[(3, 9), (5, 10)], 2, [43], [[41, 43, 46]]⟩,
  ⟨[(5, 9)], 1, [15, 19], [[15, 17, 19]]⟩,
  ⟨[(5, 9)], 2, [18, 21], [[18, 19, 22], [21, 22, 43]]⟩,
  ⟨[(6, 9)], 2, [20, 23], [[20, 21, 24], [23, 24, 27]]⟩,
  ⟨[(0, 7), (1, 8), (2, 7), (3, 7), (4, 7), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17256714569, 76845385, 2396489, 2199025652041, 8521, 585, 135497, 1097, 2190774601, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [], [], [], [14], [], [10], [], [], [], [9, 10], [], [], [11], [], [7], [], [], [4], [], [], [2, 4], [], [0], [], [], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 17, 18, 19, 20], [], [24], [], [23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 17, 18, 19, 20, 26, 31], [24, 25, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 26, 30, 31], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 26, 29, 30, 31], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 17, 18, 19, 20, 26], [24, 25], [], [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 17, 18, 19], [2, 3, 4], [2, 3, 4, 5, 6, 7, 8], [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 17, 18], [2, 3, 4, 5], [2, 3, 4, 5, 6, 7, 8, 11, 12, 13], [6, 7], [11, 12], [18], [9, 10, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31], [14, 15]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1741


open D1741
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1741
namespace Bench.D1743
namespace D1743
noncomputable def patch : Patch := ⟨12, 11, [(0, 1), (0, 11), (0, 22), (1, 2), (1, 21), (1, 22), (2, 3), (2, 21), (3, 4), (3, 13), (3, 17), (3, 21), (4, 5), (4, 17), (5, 6), (5, 17), (5, 18), (6, 7), (6, 18), (7, 8), (7, 12), (7, 18), (8, 9), (8, 12), (8, 16), (9, 10), (9, 13), (9, 16), (9, 19), (10, 11), (10, 19), (10, 20), (11, 20), (11, 22), (12, 15), (12, 16), (12, 18), (13, 14), (13, 15), (13, 16), (13, 17), (13, 19), (13, 21), (14, 19), (14, 20), (14, 21), (14, 22), (15, 16), (15, 17), (15, 18), (17, 18), (19, 20), (20, 22), (21, 22)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 33], [[1, 2, 33]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 53], [[4, 5, 53]]⟩,
  ⟨[], 1, [45, 46], [[45, 46, 53]]⟩,
  ⟨[(0, 3)], 2, [32, 44], [[44, 46, 52], [32, 33, 52]]⟩,
  ⟨[], 1, [43, 51], [[43, 44, 51]]⟩,
  ⟨[(0, 5)], 2, [41, 42], [[37, 41, 43], [37, 42, 45]]⟩,
  ⟨[(0, 5)], 1, [30, 31], [[30, 31, 51]]⟩,
  ⟨[(4, 6)], 2, [25, 26], [[26, 28, 41], [25, 28, 30]]⟩,
  ⟨[(0, 6)], 1, [9, 11], [[9, 11, 42]]⟩,
  ⟨[(0, 7)], 1, [27, 39], [[26, 27, 39]]⟩,
  ⟨[], 1, [38, 47], [[38, 39, 47]]⟩,
  ⟨[(6, 9)], 2, [10, 48], [[38, 40, 48], [9, 10, 40]]⟩,
  ⟨[(3, 8), (4, 9)], 2, [29], [[29, 31, 32]]⟩,
  ⟨[(0, 7), (2, 8)], 2, [3, 6], [[6, 7, 11], [3, 4, 7]]⟩,
  ⟨[(0, 8)], 1, [22, 24], [[22, 24, 27]]⟩,
  ⟨[(6, 8)], 2, [23, 34], [[34, 35, 47], [23, 24, 35]]⟩,
  ⟨[(4, 8)], 2, [36, 50], [[34, 36, 49], [48, 49, 50]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 50]]⟩,
  ⟨[(3, 10)], 2, [8, 12], [[12, 13, 15], [8, 10, 13]]⟩,
  ⟨[(4, 9), (8, 10)], 2, [19, 21], [[19, 20, 23], [20, 21, 36]]⟩,
  ⟨[(3, 9)], 2, [14, 17], [[17, 18, 21], [14, 16, 18]]⟩,
  ⟨[(0, 1), (1, 7), (2, 7), (3, 4), (4, 8), (5, 9), (6, 10), (7, 8), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1200457, 585, 137438954057, 17181069641, 17453385, 1097, 69961, 273305929, 2185908553, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [], [], [], [30], [], [13], [], [], [], [12, 13], [], [5], [], [4, 5], [], [], [1], [], [], [0, 1], [], [2], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 18], [11], [], [], [21], [], [14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30], [], [2, 10], [0, 1, 3], [], [0, 1, 3, 4, 5, 6, 7, 8, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 18, 20], [12, 13, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 18, 20, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 18, 20, 21, 22, 23, 25], [12, 13, 19, 24], [12, 13, 19, 24, 28, 29, 30], [2, 9, 10], [0, 1, 3, 4, 5, 6, 7, 8], [0, 1, 3, 7], [4, 5, 6], [21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30], [29, 30]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1743


open D1743
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1743
namespace Bench.D1751
namespace D1751
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 17), (1, 20), (2, 3), (2, 17), (3, 4), (3, 14), (3, 17), (4, 5), (4, 14), (5, 6), (5, 12), (5, 14), (6, 7), (6, 12), (7, 8), (7, 12), (7, 18), (8, 9), (8, 18), (9, 10), (9, 15), (9, 18), (10, 11), (10, 15), (10, 21), (11, 19), (11, 20), (11, 21), (12, 13), (12, 14), (12, 15), (12, 16), (12, 18), (13, 14), (13, 16), (13, 17), (13, 19), (13, 20), (14, 17), (15, 16), (15, 18), (15, 21), (16, 19), (16, 21), (17, 20), (19, 20), (19, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [34, 35, 43], [[34, 35, 43]]⟩,
  ⟨[(1, 2)], 1, [32, 38], [[32, 35, 38]]⟩,
  ⟨[], 1, [40, 46], [[38, 40, 46]]⟩,
  ⟨[(1, 3)], 2, [45, 50], [[46, 47, 50], [43, 45, 47]]⟩,
  ⟨[], 1, [29, 31], [[29, 31, 50]]⟩,
  ⟨[(1, 5)], 2, [30, 41], [[29, 30, 49], [40, 41, 49]]⟩,
  ⟨[(1, 4), (3, 5)], 2, [26, 27], [[26, 28, 31], [27, 28, 45]]⟩,
  ⟨[], 1, [23, 24], [[23, 24, 27]]⟩,
  ⟨[(0, 5)], 2, [25, 36], [[24, 25, 44], [34, 36, 44]]⟩,
  ⟨[(1, 6)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(3, 6)], 1, [39, 48], [[39, 41, 48]]⟩,
  ⟨[(3, 6)], 2, [0, 4], [[0, 2, 5], [4, 5, 48]]⟩,
  ⟨[(2, 6), (3, 7)], 2, [33, 42], [[37, 39, 42], [32, 33, 37]]⟩,
  ⟨[], 1, [9, 10], [[9, 10, 42]]⟩,
  ⟨[(3, 7)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(5, 8)], 1, [21, 22], [[21, 22, 25]]⟩,
  ⟨[(1, 8)], 2, [18, 19], [[18, 20, 22], [19, 20, 36]]⟩,
  ⟨[(3, 9)], 1, [8, 12], [[8, 9, 12]]⟩,
  ⟨[(6, 9)], 2, [11, 14], [[11, 12, 15], [14, 15, 33]]⟩,
  ⟨[(3, 9)], 2, [13, 16], [[16, 17, 19], [13, 14, 17]]⟩,
  ⟨[(0, 2), (1, 7), (2, 5), (3, 6), (4, 6), (5, 9), (6, 10), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18761, 4294986057, 585, 19212617, 34359757129, 17, 1124681, 614803785, 4, 279259465],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [13], [], [8], [], [], [8, 9], [], [4], [], [], [2, 4], [], [1], [], [0, 1], [], [], [5], [], [], [5, 7], [], [19], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [20], [], [2, 3, 4], [0, 1, 5, 6, 7, 17, 18], [], [0, 1, 6], [2, 3, 4, 12], [28], [2, 3, 4, 8, 9, 10, 11, 12], [0, 1, 5, 6, 7, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29], [2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15], [8, 9, 10], [0, 1, 5, 6, 7, 17, 18, 29], [5, 7, 17], [19, 21], [0, 1, 5, 6, 7, 17, 18, 19, 20, 21, 24, 25, 26, 29], [0, 1, 5, 6, 7, 17, 18, 19, 21, 26, 29], [13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29], [20, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1751


open D1751
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1751
namespace Bench.D1752
namespace D1752
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 20), (1, 21), (2, 3), (2, 18), (2, 20), (3, 4), (3, 18), (4, 5), (4, 13), (4, 18), (5, 6), (5, 13), (6, 7), (6, 13), (6, 15), (6, 17), (7, 8), (7, 12), (7, 17), (8, 9), (8, 12), (9, 10), (9, 12), (9, 19), (10, 11), (10, 19), (11, 19), (11, 21), (12, 14), (12, 17), (12, 19), (13, 15), (13, 16), (13, 18), (14, 15), (14, 16), (14, 17), (14, 19), (15, 16), (15, 17), (16, 18), (16, 19), (16, 20), (18, 20), (19, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [18, 19, 43], [[18, 19, 43]]⟩,
  ⟨[(1, 2)], 1, [16, 22], [[16, 19, 22]]⟩,
  ⟨[], 1, [21, 33], [[21, 22, 33]]⟩,
  ⟨[(1, 3)], 2, [32, 38], [[38, 40, 43], [32, 33, 40]]⟩,
  ⟨[(3, 4)], 1, [34, 41], [[32, 34, 41]]⟩,
  ⟨[(3, 4)], 2, [42, 45], [[39, 41, 45], [38, 39, 42]]⟩,
  ⟨[(4, 5)], 1, [35, 36], [[35, 36, 42]]⟩,
  ⟨[], 1, [37, 44], [[36, 37, 44]]⟩,
  ⟨[(4, 6)], 2, [47, 48], [[44, 46, 47], [45, 46, 48]]⟩,
  ⟨[(4, 7)], 1, [12, 13], [[12, 13, 37]]⟩,
  ⟨[], 1, [9, 10], [[9, 10, 13]]⟩,
  ⟨[(6, 8)], 2, [6, 8], [[7, 8, 47], [6, 7, 10]]⟩,
  ⟨[(0, 8), (5, 9)], 2, [17], [[17, 18, 35]]⟩,
  ⟨[], 2, [11, 14], [[14, 15, 17], [11, 12, 15]]⟩,
  ⟨[(4, 8)], 1, [49, 50], [[48, 49, 50]]⟩,
  ⟨[(5, 8)], 2, [3, 5], [[4, 5, 50], [3, 4, 8]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(5, 9)], 2, [30], [[30, 31, 49]]⟩,
  ⟨[(3, 9)], 1, [26, 27], [[26, 27, 34]]⟩,
  ⟨[(3, 9)], 2, [25, 28], [[28, 29, 30], [25, 27, 29]]⟩,
  ⟨[(1, 9), (3, 10)], 2, [20, 23], [[23, 24, 26], [20, 21, 24]]⟩,
  ⟨[(0, 5), (1, 8), (2, 5), (3, 6), (4, 7), (5, 7), (6, 7), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2181705, 4681, 4297149001, 281161, 68719481417, 543305, 137, 143739465, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [7], [], [], [9], [], [15], [], [], [15, 16], [], [12], [], [11, 12], [], [], [], [], [28], [], [1], [], [0, 1], [], [], [3], [2, 3], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [27, 28], [0, 1, 4], [11, 12, 13], [], [15, 16, 17], [25, 26, 27, 28, 29], [11, 12, 13, 21, 23, 25, 26, 27, 28, 29], [26, 27, 28], [0, 1, 4, 24], [11, 12, 13, 21], [29], [15, 16, 17, 20], [0, 1, 4, 11, 12, 13, 21, 22, 23, 24, 25, 26, 27, 28, 29], [9, 14, 15, 16, 17, 18, 20], [9, 14], [0, 1, 4, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [7, 8]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1752


open D1752
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1752
namespace Bench.D2144
namespace D2144
noncomputable def patch : Patch := ⟨12, 11, [(0, 1), (0, 11), (0, 15), (1, 2), (1, 15), (1, 16), (2, 3), (2, 16), (3, 4), (3, 12), (3, 16), (4, 5), (4, 12), (4, 13), (5, 6), (5, 13), (6, 7), (6, 13), (6, 14), (7, 8), (7, 14), (8, 9), (8, 14), (8, 20), (9, 10), (9, 20), (9, 22), (10, 11), (10, 18), (10, 21), (10, 22), (11, 15), (11, 21), (12, 13), (12, 14), (12, 16), (12, 17), (12, 18), (12, 19), (13, 14), (14, 19), (14, 20), (15, 16), (15, 17), (15, 21), (16, 17), (17, 18), (17, 21), (18, 19), (18, 21), (18, 22), (19, 20), (19, 22), (20, 22)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [37, 38, 48], [[37, 38, 48]]⟩,
  ⟨[], 1, [50, 52], [[48, 50, 52]]⟩,
  ⟨[(1, 3)], 1, [34, 40], [[34, 38, 40]]⟩,
  ⟨[(1, 3)], 2, [41, 53], [[40, 41, 51], [51, 52, 53]]⟩,
  ⟨[(2, 4)], 1, [28, 30], [[28, 30, 50]]⟩,
  ⟨[(4, 5)], 1, [29, 49], [[28, 29, 49]]⟩,
  ⟨[(0, 5)], 2, [36, 47], [[46, 47, 49], [36, 37, 46]]⟩,
  ⟨[], 1, [43, 44], [[43, 44, 47]]⟩,
  ⟨[(0, 6)], 2, [27, 31], [[31, 32, 44], [27, 29, 32]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(0, 7)], 1, [42, 45], [[42, 43, 45]]⟩,
  ⟨[(0, 8)], 2, [0, 5], [[4, 5, 42], [0, 2, 4]]⟩,
  ⟨[(0, 7), (5, 8)], 2, [35], [[35, 36, 45]]⟩,
  ⟨[(5, 7)], 1, [3, 7], [[3, 5, 7]]⟩,
  ⟨[(5, 7)], 2, [6, 9], [[6, 7, 10], [9, 10, 35]]⟩,
  ⟨[(2, 7), (4, 8)], 2, [24, 25], [[24, 26, 30], [25, 26, 53]]⟩,
  ⟨[(3, 7)], 2, [21, 22], [[21, 23, 25], [22, 23, 41]]⟩,
  ⟨[(4, 8)], 1, [8, 12], [[8, 9, 12]]⟩,
  ⟨[(1, 8)], 2, [13, 39], [[33, 34, 39], [12, 13, 33]]⟩,
  ⟨[], 1, [17, 18], [[17, 18, 39]]⟩,
  ⟨[(4, 9)], 2, [16, 19], [[19, 20, 22], [16, 18, 20]]⟩,
  ⟨[(4, 9), (8, 10)], 2, [11, 14], [[14, 15, 17], [11, 13, 15]]⟩,
  ⟨[(1, 5), (3, 5), (4, 9), (5, 10), (6, 9), (7, 8), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 8521, 280905, 4, 33, 68719477321, 287918409, 274877907529, 8997193, 556353865, 69814601],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [], [], [17], [], [], [14], [], [], [12, 14], [], [7], [], [], [1], [], [0, 1], [], [], [3], [], [2, 3], [], [], [8], [], [], [], [], [10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [21], [6, 7], [0, 1, 4, 5, 6, 7], [12, 13, 14], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 26, 27, 28, 29, 30, 31], [], [0, 1, 4], [0, 1, 4, 5, 6, 7, 29], [2, 3, 9], [16, 17], [12, 13, 14, 15, 16, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 24, 26, 27, 28, 29, 30, 31], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 23, 24, 25, 26, 27, 28, 29, 30, 31], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 26, 27, 28, 29, 30], [25], [10, 26], [0, 1, 2, 3, 4, 5, 6, 7, 9, 27, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 27, 28, 29], [8, 11]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2144


open D2144
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2144
noncomputable def D0522seed1_0 := weave 18 Bench.D0522.init Bench.D0612.init
noncomputable def D0522seed1_1 := weave 18 Bench.D0614.init Bench.D1741.init
noncomputable def D0522seed1_2 := weave 18 Bench.D1743.init Bench.D1751.init
noncomputable def D0522seed1_3 := weave 18 Bench.D1752.init Bench.D2144.init
noncomputable def D0522seed2_0 := weave 19 D0522seed1_0 D0522seed1_1
noncomputable def D0522seed2_1 := weave 19 D0522seed1_2 D0522seed1_3
noncomputable def D0522seed3_0 := weave 20 D0522seed2_0 D0522seed2_1
theorem D0522v0 : Verified Wide12x3.dims Wide12x3.wires D0522seed3_0 0 D0522seed3_0 := start _ _ _
theorem D0522ck5 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 5 D0522seed3_0 = true := by decide +kernel
theorem D0522v5 : Verified Wide12x3.dims Wide12x3.wires D0522seed3_0 5 (validMask Wide12x3.dims) := chunk_verified (n:=5) Wide12x3.good Wide12x3.perm D0522v0 D0522ck5
theorem D0522split3_0 : Full Wide12x2.dims Wide12x2.wires D0522seed2_0 5 ∧ Full Wide12x2.dims Wide12x2.wires D0522seed2_1 5 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D0522v5
theorem D0522split2_0 : Full Wide12x1.dims Wide12x1.wires D0522seed1_0 5 ∧ Full Wide12x1.dims Wide12x1.wires D0522seed1_1 5 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0522split3_0.1
theorem D0522split2_1 : Full Wide12x1.dims Wide12x1.wires D0522seed1_2 5 ∧ Full Wide12x1.dims Wide12x1.wires D0522seed1_3 5 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0522split3_0.2
theorem D0522split1_0 : Full gs net Bench.D0522.init 5 ∧ Full gs net Bench.D0612.init 5 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0522split2_0.1
theorem D0522split1_1 : Full gs net Bench.D0614.init 5 ∧ Full gs net Bench.D1741.init 5 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0522split2_0.2
theorem D0522split1_2 : Full gs net Bench.D1743.init 5 ∧ Full gs net Bench.D1751.init 5 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0522split2_1.1
theorem D0522split1_3 : Full gs net Bench.D1752.init 5 ∧ Full gs net Bench.D2144.init 5 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0522split2_1.2
theorem Bench.D0522.result : Certified Bench.D0522.D0522.patch 5 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0522.program_ok routing D0522split1_0.1
#print axioms Bench.D0522.result
theorem Bench.D0612.result : Certified Bench.D0612.D0612.patch 5 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0612.program_ok routing D0522split1_0.2
#print axioms Bench.D0612.result
theorem Bench.D0614.result : Certified Bench.D0614.D0614.patch 5 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0614.program_ok routing D0522split1_1.1
#print axioms Bench.D0614.result
theorem Bench.D1741.result : Certified Bench.D1741.D1741.patch 5 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1741.program_ok routing D0522split1_1.2
#print axioms Bench.D1741.result
theorem Bench.D1743.result : Certified Bench.D1743.D1743.patch 5 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1743.program_ok routing D0522split1_2.1
#print axioms Bench.D1743.result
theorem Bench.D1751.result : Certified Bench.D1751.D1751.patch 5 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1751.program_ok routing D0522split1_2.2
#print axioms Bench.D1751.result
theorem Bench.D1752.result : Certified Bench.D1752.D1752.patch 5 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1752.program_ok routing D0522split1_3.1
#print axioms Bench.D1752.result
theorem Bench.D2144.result : Certified Bench.D2144.D2144.patch 5 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2144.program_ok routing D0522split1_3.2
#print axioms Bench.D2144.result
