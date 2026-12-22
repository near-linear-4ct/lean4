import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D1792
namespace D1792
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 18), (1, 19), (2, 3), (2, 16), (2, 18), (3, 4), (3, 16), (4, 5), (4, 15), (4, 16), (5, 6), (5, 14), (5, 15), (6, 7), (6, 14), (7, 8), (7, 13), (7, 14), (8, 9), (8, 12), (8, 13), (9, 10), (9, 12), (9, 17), (10, 11), (10, 17), (11, 17), (11, 19), (12, 13), (12, 15), (12, 17), (13, 14), (13, 15), (14, 15), (15, 16), (15, 17), (16, 17), (16, 18), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [23, 24, 32], [[23, 24, 32]]⟩,
  ⟨[(1, 2)], 1, [19, 20], [[19, 20, 24]]⟩,
  ⟨[], 1, [21, 35], [[20, 21, 35]]⟩,
  ⟨[(1, 3)], 2, [33, 37], [[32, 33, 36], [35, 36, 37]]⟩,
  ⟨[(3, 4)], 1, [34, 39], [[33, 34, 39]]⟩,
  ⟨[(0, 5)], 2, [22, 27], [[26, 27, 34], [22, 23, 26]]⟩,
  ⟨[(0, 5)], 1, [38, 40], [[38, 39, 40]]⟩,
  ⟨[], 1, [41, 42], [[40, 41, 42]]⟩,
  ⟨[], 1, [43, 44], [[42, 43, 44]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 44]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(7, 9)], 2, [30], [[30, 31, 43]]⟩,
  ⟨[(0, 8)], 2, [25, 28], [[28, 29, 30], [25, 27, 29]]⟩,
  ⟨[(3, 9)], 1, [15, 16], [[15, 16, 37]]⟩,
  ⟨[(5, 9)], 2, [11, 13], [[11, 12, 16], [12, 13, 38]]⟩,
  ⟨[(0, 9), (6, 10)], 2, [3, 7], [[7, 8, 41], [3, 4, 8]]⟩,
  ⟨[(1, 9), (5, 10)], 2, [14, 17], [[14, 15, 18], [17, 18, 21]]⟩,
  ⟨[(5, 9), (6, 10)], 2, [6, 9], [[6, 7, 10], [9, 10, 13]]⟩,
  ⟨[(0, 7), (2, 9), (3, 10), (4, 7), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9062985, 1198665, 35401, 4681, 137, 139086409, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [13], [], [], [5], [], [0], [], [], [0, 1], [], [], [6], [], [2], [], [], [2, 3], [], [], [24], [], [19], [], [], [10], [9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [24, 25], [2, 3, 6, 8, 21, 22, 23, 24, 25], [18, 19], [2, 3, 23], [2, 3, 6, 8, 22, 23], [6, 8], [0, 1, 7], [2, 3, 6, 8, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 6, 7, 8, 17, 18, 19, 20, 21, 22, 23, 24, 25], [4, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [13, 14]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1792


open D1792
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1792
namespace Bench.D1794
namespace D1794
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 15), (1, 19), (2, 3), (2, 15), (3, 4), (3, 13), (3, 15), (4, 5), (4, 13), (5, 6), (5, 13), (5, 14), (6, 7), (6, 14), (7, 8), (7, 12), (7, 14), (8, 9), (8, 12), (8, 16), (9, 10), (9, 16), (9, 18), (10, 11), (10, 17), (10, 18), (11, 17), (11, 19), (12, 13), (12, 14), (12, 16), (13, 14), (13, 15), (13, 16), (15, 16), (15, 17), (15, 18), (15, 19), (16, 18), (17, 18), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 41], [[4, 5, 41]]⟩,
  ⟨[(0, 2)], 2, [30, 39], [[39, 41, 44], [30, 31, 44]]⟩,
  ⟨[(2, 3)], 1, [27, 28], [[27, 28, 30]]⟩,
  ⟨[(2, 3)], 2, [29, 40], [[39, 40, 43], [28, 29, 43]]⟩,
  ⟨[], 1, [38, 42], [[38, 40, 42]]⟩,
  ⟨[(3, 4)], 2, [24, 25], [[25, 26, 42], [24, 26, 29]]⟩,
  ⟨[], 1, [21, 23], [[21, 23, 25]]⟩,
  ⟨[], 1, [22, 34], [[22, 23, 34]]⟩,
  ⟨[(3, 6)], 2, [32, 36], [[32, 34, 37], [36, 37, 38]]⟩,
  ⟨[(0, 7)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(0, 7)], 2, [6, 9], [[6, 7, 10], [9, 10, 36]]⟩,
  ⟨[(6, 8)], 1, [33, 35], [[32, 33, 35]]⟩,
  ⟨[(3, 9)], 2, [18, 20], [[19, 20, 33], [18, 19, 22]]⟩,
  ⟨[(3, 9)], 1, [14, 15], [[14, 15, 35]]⟩,
  ⟨[(3, 9)], 2, [13, 16], [[13, 15, 17], [16, 17, 20]]⟩,
  ⟨[(3, 9), (6, 10)], 2, [8, 11], [[8, 9, 12], [11, 12, 14]]⟩,
  ⟨[(0, 1), (2, 7), (3, 9), (4, 10), (5, 9), (7, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[600393, 585, 35145, 17, 8726857, 287648073, 69544265, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [24], [], [10], [], [], [8, 10], [], [0], [], [0, 1], [], [], [2], [], [], [2, 3], [], [6], [], [], [14], [], [], [], [16], [20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 7], [2, 3, 5], [6, 13], [0, 1, 4], [8, 9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 11, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17], [23, 24], [14, 15], [16, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1794


open D1794
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1794
namespace Bench.D1796
namespace D1796
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 18), (1, 19), (2, 3), (2, 17), (2, 18), (3, 4), (3, 14), (3, 17), (4, 5), (4, 14), (5, 6), (5, 12), (5, 14), (6, 7), (6, 12), (7, 8), (7, 12), (7, 15), (8, 9), (8, 15), (9, 10), (9, 15), (9, 16), (10, 11), (10, 13), (10, 16), (11, 13), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (13, 14), (13, 16), (13, 17), (13, 18), (13, 19), (14, 17), (15, 16), (17, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [6, 7, 11], [[6, 7, 11]]⟩,
  ⟨[(1, 2)], 1, [8, 43], [[7, 8, 43]]⟩,
  ⟨[(1, 3)], 1, [10, 41], [[10, 11, 41]]⟩,
  ⟨[(1, 3)], 2, [36, 39], [[38, 39, 43], [36, 38, 41]]⟩,
  ⟨[(3, 4)], 1, [32, 33], [[32, 33, 36]]⟩,
  ⟨[(4, 5)], 1, [35, 37], [[32, 35, 37]]⟩,
  ⟨[], 1, [28, 29], [[28, 29, 37]]⟩,
  ⟨[(6, 7)], 1, [27, 30], [[27, 28, 30]]⟩,
  ⟨[(3, 7)], 2, [31, 44], [[39, 40, 44], [30, 31, 40]]⟩,
  ⟨[(2, 7)], 2, [3, 5], [[3, 4, 8], [4, 5, 44]]⟩,
  ⟨[(2, 8)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(2, 7)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(6, 7)], 1, [24, 26], [[24, 26, 29]]⟩,
  ⟨[(5, 7)], 2, [25, 34], [[34, 35, 42], [25, 26, 42]]⟩,
  ⟨[(1, 8)], 1, [9, 13], [[9, 10, 13]]⟩,
  ⟨[(4, 8)], 2, [12, 15], [[15, 16, 33], [12, 13, 16]]⟩,
  ⟨[(1, 9)], 1, [20, 21], [[20, 21, 34]]⟩,
  ⟨[(7, 9)], 2, [19, 22], [[22, 23, 25], [19, 21, 23]]⟩,
  ⟨[(1, 9), (7, 10)], 2, [14, 17], [[17, 18, 20], [14, 15, 18]]⟩,
  ⟨[(0, 6), (1, 2), (2, 6), (3, 4), (4, 8), (5, 9), (6, 10), (7, 10), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[37449, 290083401, 1097, 2249289, 71979593, 137, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [11], [], [], [13], [], [], [25], [], [7], [], [], [6, 7], [], [1], [], [0, 1], [], [], [3], [], [2, 3], [], [], [], [10], [17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 8, 9, 10, 18, 19], [5, 6, 7], [0, 1, 4], [0, 1, 2, 3, 4, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 18, 19, 20], [10, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 18, 19, 20, 22, 23, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25], [23, 25], [2, 3, 9], [13, 24], [11, 14]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1796


open D1796
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1796
namespace Bench.D1797
namespace D1797
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 18), (1, 19), (2, 3), (2, 16), (2, 18), (3, 4), (3, 16), (4, 5), (4, 16), (4, 17), (5, 6), (5, 12), (5, 17), (6, 7), (6, 12), (7, 8), (7, 12), (7, 14), (8, 9), (8, 14), (9, 10), (9, 13), (9, 14), (10, 11), (10, 13), (10, 15), (11, 15), (11, 19), (12, 13), (12, 14), (12, 15), (12, 17), (13, 14), (13, 15), (15, 16), (15, 17), (15, 18), (15, 19), (16, 17), (16, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 2)], 1, [30, 41], [[30, 31, 41]]⟩,
  ⟨[(0, 2)], 2, [4, 40], [[40, 41, 44], [4, 5, 44]]⟩,
  ⟨[], 1, [38, 43], [[38, 40, 43]]⟩,
  ⟨[(3, 4)], 1, [39, 42], [[38, 39, 42]]⟩,
  ⟨[], 1, [12, 13], [[12, 13, 42]]⟩,
  ⟨[(5, 6)], 1, [9, 10], [[9, 10, 12]]⟩,
  ⟨[(3, 6)], 2, [6, 8], [[6, 7, 10], [7, 8, 43]]⟩,
  ⟨[(2, 6)], 2, [3], [[3, 4, 8]]⟩,
  ⟨[(4, 6)], 1, [34, 35], [[34, 35, 39]]⟩,
  ⟨[(5, 6)], 2, [11, 15], [[11, 13, 16], [15, 16, 35]]⟩,
  ⟨[(5, 7)], 1, [32, 37], [[32, 34, 37]]⟩,
  ⟨[(0, 7)], 2, [27, 28], [[27, 29, 30], [28, 29, 37]]⟩,
  ⟨[(0, 8)], 1, [33, 36], [[32, 33, 36]]⟩,
  ⟨[(0, 8)], 2, [24, 26], [[25, 26, 36], [24, 25, 28]]⟩,
  ⟨[(0, 9)], 1, [20, 21], [[20, 21, 33]]⟩,
  ⟨[(0, 9)], 2, [19, 22], [[22, 23, 26], [19, 21, 23]]⟩,
  ⟨[(0, 9), (5, 10)], 2, [14, 17], [[17, 18, 20], [14, 15, 18]]⟩,
  ⟨[(0, 1), (1, 4), (4, 6), (5, 9), (6, 10), (7, 10), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[35401, 38423113, 2247241, 558516809, 137, 8777, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [24], [], [], [14], [], [15], [], [15, 17], [], [], [], [11], [], [1], [], [0, 1], [], [], [3], [], [], [2, 3], [], [6], [], [8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 7], [0, 1, 4], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10], [11, 12], [2, 3, 5], [6, 9], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24], [15, 17, 18], [14, 16], [22, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1797


open D1797
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1797
namespace Bench.D1807
namespace D1807
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 14), (1, 18), (2, 3), (2, 14), (3, 4), (3, 14), (3, 19), (4, 5), (4, 19), (5, 6), (5, 16), (5, 19), (5, 20), (6, 7), (6, 20), (7, 8), (7, 17), (7, 20), (8, 9), (8, 12), (8, 17), (9, 10), (9, 12), (9, 13), (10, 11), (10, 13), (11, 13), (11, 15), (11, 18), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 19), (13, 15), (14, 15), (14, 18), (14, 19), (15, 18), (16, 17), (16, 19), (16, 20), (17, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 41], [[4, 5, 41]]⟩,
  ⟨[(0, 2)], 2, [31, 40], [[31, 32, 43], [40, 41, 43]]⟩,
  ⟨[], 1, [34, 35], [[34, 35, 40]]⟩,
  ⟨[(3, 4)], 1, [38, 42], [[34, 38, 42]]⟩,
  ⟨[(4, 5)], 1, [36, 45], [[36, 38, 45]]⟩,
  ⟨[], 1, [14, 15], [[14, 15, 45]]⟩,
  ⟨[(5, 7)], 1, [37, 44], [[36, 37, 44]]⟩,
  ⟨[(6, 7)], 2, [16, 47], [[44, 46, 47], [14, 16, 46]]⟩,
  ⟨[(2, 7), (3, 8)], 2, [30, 33], [[33, 35, 39], [30, 31, 39]]⟩,
  ⟨[(7, 8)], 1, [28, 29], [[28, 29, 30]]⟩,
  ⟨[(7, 8)], 2, [25, 26], [[25, 27, 29], [26, 27, 33]]⟩,
  ⟨[(6, 8)], 2, [22, 24], [[22, 23, 26], [23, 24, 37]]⟩,
  ⟨[(3, 8)], 2, [19, 21], [[19, 20, 24], [20, 21, 47]]⟩,
  ⟨[(4, 9)], 1, [9, 10], [[9, 10, 42]]⟩,
  ⟨[(0, 10)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(2, 9), (4, 10)], 2, [13, 17], [[17, 18, 21], [13, 16, 18]]⟩,
  ⟨[(0, 9), (5, 10)], 2, [8, 11], [[8, 10, 12], [11, 12, 15]]⟩,
  ⟨[(0, 1), (1, 2), (2, 4), (3, 9), (4, 10), (5, 10), (6, 10), (7, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9054537, 139077961, 17, 2454333769, 18761, 1190217, 4, 1097, 67913],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [26], [], [5], [], [4, 5], [], [], [0], [], [], [0, 1], [], [], [3], [], [], [2, 3], [], [], [7], [], [9], [], [], [11], [11, 13], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [9, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 16, 17, 18, 19, 20, 21], [9, 11, 12, 13, 14, 15], [2, 3, 7, 8, 10, 16, 17, 18], [7, 10], [0, 1, 2, 3, 7, 8, 10, 16, 17, 18, 19, 20], [11, 13, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [25, 26], [4, 5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26], [2, 3, 8, 16, 17], [0, 1, 19], [17], [2, 3, 8]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1807


open D1807
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1807
namespace Bench.D1816
namespace D1816
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 12), (1, 18), (2, 3), (2, 12), (3, 4), (3, 12), (3, 14), (4, 5), (4, 14), (4, 17), (5, 6), (5, 17), (6, 7), (6, 13), (6, 17), (7, 8), (7, 13), (7, 16), (8, 9), (8, 16), (8, 20), (9, 10), (9, 20), (10, 11), (10, 15), (10, 19), (10, 20), (11, 18), (11, 19), (12, 13), (12, 14), (12, 18), (12, 19), (13, 14), (13, 15), (13, 16), (13, 17), (13, 19), (14, 17), (15, 16), (15, 19), (15, 20), (16, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [38, 39, 43], [[38, 39, 43]]⟩,
  ⟨[], 1, [45, 46], [[43, 45, 46]]⟩,
  ⟨[], 1, [23, 24], [[23, 24, 46]]⟩,
  ⟨[(1, 4)], 2, [19, 20], [[20, 21, 39], [19, 21, 23]]⟩,
  ⟨[(2, 4)], 1, [28, 30], [[28, 30, 45]]⟩,
  ⟨[(0, 5)], 2, [29, 41], [[38, 41, 44], [28, 29, 44]]⟩,
  ⟨[(0, 4), (1, 5)], 2, [22, 25], [[25, 26, 30], [22, 24, 26]]⟩,
  ⟨[(2, 5)], 1, [16, 17], [[16, 17, 20]]⟩,
  ⟨[], 1, [18, 40], [[17, 18, 40]]⟩,
  ⟨[], 1, [37, 42], [[37, 40, 42]]⟩,
  ⟨[(1, 8)], 2, [34, 36], [[33, 36, 41], [33, 34, 37]]⟩,
  ⟨[], 1, [35, 47], [[35, 36, 47]]⟩,
  ⟨[(0, 8)], 2, [27, 31], [[27, 29, 32], [31, 32, 47]]⟩,
  ⟨[(1, 9)], 1, [12, 13], [[12, 13, 42]]⟩,
  ⟨[(7, 10)], 2, [8, 9], [[9, 10, 34], [8, 10, 12]]⟩,
  ⟨[(1, 10)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(0, 9)], 2, [0, 4], [[0, 2, 5], [4, 5, 35]]⟩,
  ⟨[(6, 9), (7, 10)], 2, [11, 14], [[14, 15, 18], [11, 13, 15]]⟩,
  ⟨[(1, 9), (7, 10)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(0, 6), (1, 9), (2, 10), (3, 6), (4, 9), (5, 7), (6, 7), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 149833, 1097, 306792777, 2181449, 8521, 4, 575228233, 17385801],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [4], [], [1], [], [0, 1], [], [], [8], [], [], [3], [], [], [2, 3], [], [17], [], [], [24], [], [], [19], [], [], [], [18, 19], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [10], [0, 1, 2, 3, 7, 8, 9, 14, 15, 16], [0, 1, 7], [4, 5], [0, 1, 2, 3, 7, 8, 9, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 8, 9, 15, 16], [17, 18, 19, 22, 23, 24, 25, 26, 27], [17, 23], [2, 3, 16], [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [8, 9], [18, 19, 22, 24, 25, 26], [21], [18, 19, 22], [24, 25], [0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1816


open D1816
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1816
namespace Bench.D1819
namespace D1819
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 15), (1, 20), (2, 3), (2, 15), (3, 4), (3, 15), (3, 19), (4, 5), (4, 17), (4, 19), (5, 6), (5, 17), (6, 7), (6, 12), (6, 16), (6, 17), (7, 8), (7, 12), (8, 9), (8, 12), (8, 14), (9, 10), (9, 14), (9, 18), (10, 11), (10, 18), (11, 13), (11, 18), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (13, 14), (13, 15), (13, 18), (13, 20), (14, 18), (15, 16), (15, 19), (15, 20), (16, 17), (16, 19), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [37, 39, 41], [[37, 39, 41]]⟩,
  ⟨[(0, 2)], 1, [33, 34], [[33, 34, 37]]⟩,
  ⟨[(0, 3)], 1, [26, 27], [[26, 27, 41]]⟩,
  ⟨[(0, 4)], 2, [22, 23], [[23, 24, 34], [22, 24, 26]]⟩,
  ⟨[(1, 4)], 1, [30, 31], [[30, 31, 39]]⟩,
  ⟨[(0, 4)], 2, [25, 28], [[25, 27, 29], [28, 29, 31]]⟩,
  ⟨[(0, 5)], 1, [32, 40], [[30, 32, 40]]⟩,
  ⟨[(5, 6)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(5, 6)], 1, [38, 44], [[38, 40, 44]]⟩,
  ⟨[(5, 6)], 2, [0, 4], [[0, 2, 5], [4, 5, 44]]⟩,
  ⟨[(2, 6), (5, 7)], 2, [35], [[33, 35, 38]]⟩,
  ⟨[], 1, [36, 42], [[35, 36, 42]]⟩,
  ⟨[(6, 7)], 1, [17, 18], [[17, 18, 36]]⟩,
  ⟨[(1, 8)], 2, [16, 20], [[16, 17, 21], [20, 21, 23]]⟩,
  ⟨[(6, 8)], 1, [43, 46], [[42, 43, 46]]⟩,
  ⟨[(1, 8)], 2, [19, 47], [[45, 46, 47], [18, 19, 45]]⟩,
  ⟨[(1, 9)], 1, [9, 10], [[9, 10, 43]]⟩,
  ⟨[(5, 10)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(1, 9), (5, 10)], 2, [8, 12], [[12, 13, 47], [8, 10, 13]]⟩,
  ⟨[(8, 9)], 2, [11, 14], [[11, 12, 15], [14, 15, 19]]⟩,
  ⟨[(0, 2), (2, 5), (3, 8), (4, 9), (5, 10), (6, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[149833, 1381058889, 17910089, 17, 280905, 4425, 139544905, 1097, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [15], [], [4], [], [4, 5], [], [], [], [3], [], [0], [], [], [], [0, 1], [], [10], [], [10, 11], [], [], [24], [], [], [20], [], [20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27], [10, 11, 20, 21, 22, 23, 24, 25, 26, 27], [10, 11, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13], [12], [20, 21, 22, 24, 25, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 20, 21, 22, 23, 24, 25, 26, 27], [20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27], [24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [4, 5, 6], [15, 16], [0, 1, 8], [0, 1, 2, 3, 7, 8], [2, 3]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1819


open D1819
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1819
namespace Bench.D1862
namespace D1862
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 12), (1, 13), (1, 20), (2, 3), (2, 12), (3, 4), (3, 12), (3, 16), (4, 5), (4, 14), (4, 16), (5, 6), (5, 14), (5, 19), (6, 7), (6, 19), (7, 8), (7, 18), (7, 19), (8, 9), (8, 18), (9, 10), (9, 17), (9, 18), (10, 11), (10, 17), (11, 17), (11, 20), (12, 13), (12, 15), (12, 16), (12, 18), (13, 17), (13, 18), (13, 20), (14, 15), (14, 16), (14, 19), (15, 16), (15, 18), (15, 19), (17, 18), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[], 1, [30, 46], [[30, 31, 46]]⟩,
  ⟨[(0, 2)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[(0, 2)], 2, [5, 36], [[5, 6, 38], [36, 38, 46]]⟩,
  ⟨[(2, 3)], 1, [4, 32], [[4, 5, 32]]⟩,
  ⟨[(2, 3)], 2, [35, 45], [[32, 35, 37], [36, 37, 45]]⟩,
  ⟨[(3, 4)], 1, [33, 43], [[33, 35, 43]]⟩,
  ⟨[(4, 5)], 1, [34, 42], [[33, 34, 42]]⟩,
  ⟨[(4, 6)], 1, [44, 47], [[43, 44, 47]]⟩,
  ⟨[(4, 7)], 2, [40, 41], [[39, 40, 42], [39, 41, 44]]⟩,
  ⟨[(6, 7)], 1, [13, 14], [[13, 14, 40]]⟩,
  ⟨[(5, 7)], 2, [9, 10], [[9, 11, 14], [10, 11, 34]]⟩,
  ⟨[(2, 7)], 2, [3, 7], [[3, 4, 8], [7, 8, 10]]⟩,
  ⟨[(5, 7), (6, 8)], 2, [12, 17], [[16, 17, 41], [12, 13, 16]]⟩,
  ⟨[(4, 8)], 1, [21, 22], [[21, 22, 47]]⟩,
  ⟨[(8, 9)], 1, [20, 24], [[20, 21, 24]]⟩,
  ⟨[(3, 9)], 2, [23, 26], [[26, 27, 45], [23, 24, 27]]⟩,
  ⟨[(4, 9), (8, 10)], 2, [15, 18], [[15, 17, 19], [18, 19, 22]]⟩,
  ⟨[(1, 9), (8, 10)], 2, [25, 28], [[28, 29, 30], [25, 26, 29]]⟩,
  ⟨[(1, 5), (2, 6), (3, 6), (4, 7), (6, 8), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 33, 8841, 8589934609, 2185, 76845705, 2396809, 135817, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [25], [], [10], [], [10, 11], [], [], [], [12], [], [9], [], [], [2], [], [], [2, 3], [], [6], [], [], [5, 6], [], [1], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [22], [], [10, 11, 13], [2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22], [23, 25], [10, 11, 12, 13, 14, 15, 18], [12, 14], [8, 9], [10, 11, 13, 18], [2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [8, 9, 10, 11, 12, 13, 14, 15, 16, 18], [4, 5, 6], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [2, 3, 7]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1862


open D1862
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1862
noncomputable def D1792seed1_0 := weave 18 Bench.D1792.init Bench.D1794.init
noncomputable def D1792seed1_1 := weave 18 Bench.D1796.init Bench.D1797.init
noncomputable def D1792seed1_2 := weave 18 Bench.D1807.init Bench.D1816.init
noncomputable def D1792seed1_3 := weave 18 Bench.D1819.init Bench.D1862.init
noncomputable def D1792seed2_0 := weave 19 D1792seed1_0 D1792seed1_1
noncomputable def D1792seed2_1 := weave 19 D1792seed1_2 D1792seed1_3
noncomputable def D1792seed3_0 := weave 20 D1792seed2_0 D1792seed2_1
theorem D1792v0 : Verified Wide12x3.dims Wide12x3.wires D1792seed3_0 0 D1792seed3_0 := start _ _ _
theorem D1792ck11 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 11 D1792seed3_0 = true := by decide +kernel
theorem D1792v11 : Verified Wide12x3.dims Wide12x3.wires D1792seed3_0 11 (validMask Wide12x3.dims) := chunk_verified (n:=11) Wide12x3.good Wide12x3.perm D1792v0 D1792ck11
theorem D1792split3_0 : Full Wide12x2.dims Wide12x2.wires D1792seed2_0 11 ∧ Full Wide12x2.dims Wide12x2.wires D1792seed2_1 11 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D1792v11
theorem D1792split2_0 : Full Wide12x1.dims Wide12x1.wires D1792seed1_0 11 ∧ Full Wide12x1.dims Wide12x1.wires D1792seed1_1 11 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D1792split3_0.1
theorem D1792split2_1 : Full Wide12x1.dims Wide12x1.wires D1792seed1_2 11 ∧ Full Wide12x1.dims Wide12x1.wires D1792seed1_3 11 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D1792split3_0.2
theorem D1792split1_0 : Full gs net Bench.D1792.init 11 ∧ Full gs net Bench.D1794.init 11 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1792split2_0.1
theorem D1792split1_1 : Full gs net Bench.D1796.init 11 ∧ Full gs net Bench.D1797.init 11 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1792split2_0.2
theorem D1792split1_2 : Full gs net Bench.D1807.init 11 ∧ Full gs net Bench.D1816.init 11 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1792split2_1.1
theorem D1792split1_3 : Full gs net Bench.D1819.init 11 ∧ Full gs net Bench.D1862.init 11 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1792split2_1.2
theorem Bench.D1792.result : Certified Bench.D1792.D1792.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1792.program_ok routing D1792split1_0.1
#print axioms Bench.D1792.result
theorem Bench.D1794.result : Certified Bench.D1794.D1794.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1794.program_ok routing D1792split1_0.2
#print axioms Bench.D1794.result
theorem Bench.D1796.result : Certified Bench.D1796.D1796.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1796.program_ok routing D1792split1_1.1
#print axioms Bench.D1796.result
theorem Bench.D1797.result : Certified Bench.D1797.D1797.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1797.program_ok routing D1792split1_1.2
#print axioms Bench.D1797.result
theorem Bench.D1807.result : Certified Bench.D1807.D1807.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1807.program_ok routing D1792split1_2.1
#print axioms Bench.D1807.result
theorem Bench.D1816.result : Certified Bench.D1816.D1816.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1816.program_ok routing D1792split1_2.2
#print axioms Bench.D1816.result
theorem Bench.D1819.result : Certified Bench.D1819.D1819.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1819.program_ok routing D1792split1_3.1
#print axioms Bench.D1819.result
theorem Bench.D1862.result : Certified Bench.D1862.D1862.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1862.program_ok routing D1792split1_3.2
#print axioms Bench.D1862.result
