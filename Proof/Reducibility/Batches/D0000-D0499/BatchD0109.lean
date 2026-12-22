import Wide11x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires11 Routes11
namespace Bench.D0109
namespace D0109
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 17), (1, 18), (2, 3), (2, 15), (2, 17), (3, 4), (3, 13), (3, 15), (4, 5), (4, 13), (4, 14), (5, 6), (5, 14), (6, 7), (6, 12), (6, 14), (7, 8), (7, 12), (8, 9), (8, 11), (8, 12), (9, 10), (9, 11), (9, 16), (10, 16), (10, 18), (11, 12), (11, 13), (11, 14), (11, 15), (11, 16), (12, 14), (13, 14), (13, 15), (15, 16), (15, 17), (16, 17), (16, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 29], [[1, 2, 29]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 2)], 1, [28, 41], [[28, 29, 41]]⟩,
  ⟨[(0, 2)], 2, [4, 40], [[40, 41, 42], [4, 5, 42]]⟩,
  ⟨[(2, 3)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(2, 3)], 2, [7, 38], [[7, 8, 39], [38, 39, 40]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 38]]⟩,
  ⟨[(4, 5)], 1, [31, 37], [[31, 33, 37]]⟩,
  ⟨[(3, 5)], 2, [6, 10], [[6, 7, 11], [10, 11, 37]]⟩,
  ⟨[(4, 6)], 1, [26, 27], [[26, 27, 34]]⟩,
  ⟨[(6, 7)], 1, [22, 23], [[22, 23, 26]]⟩,
  ⟨[], 1, [24, 30], [[23, 24, 30]]⟩,
  ⟨[(3, 8)], 2, [35, 36], [[30, 32, 35], [31, 32, 36]]⟩,
  ⟨[(4, 8)], 2, [9, 14], [[9, 10, 13], [13, 14, 36]]⟩,
  ⟨[(0, 8), (6, 9)], 2, [25], [[25, 27, 28]]⟩,
  ⟨[(4, 8)], 1, [18, 19], [[18, 19, 35]]⟩,
  ⟨[(3, 9)], 2, [17, 20], [[17, 18, 21], [20, 21, 24]]⟩,
  ⟨[(3, 8), (6, 9)], 2, [12, 15], [[15, 16, 19], [12, 14, 16]]⟩,
  ⟨[(0, 1), (1, 2), (2, 5), (3, 5), (4, 8), (5, 9), (6, 9), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9605705, 299593, 1097, 16969, 137, 139629129, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [23], [], [], [19], [], [], [13], [], [6], [], [], [1], [], [], [0, 1], [], [2], [], [], [2, 3], [], [11], [], [5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [2, 3, 10], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10], [0, 1, 2, 3, 4, 8, 10], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 13, 14, 15], [11, 12], [0, 1, 4], [6, 7], [13, 14], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], [17, 19], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23], [21, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0109


open D0109
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0109
namespace Bench.D0115
namespace D0115
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 12), (1, 17), (1, 18), (2, 3), (2, 12), (2, 14), (3, 4), (3, 14), (4, 5), (4, 13), (4, 14), (5, 6), (5, 11), (5, 13), (6, 7), (6, 11), (7, 8), (7, 11), (7, 16), (8, 9), (8, 15), (8, 16), (9, 10), (9, 15), (10, 15), (10, 18), (11, 12), (11, 13), (11, 16), (11, 17), (12, 13), (12, 14), (12, 17), (13, 14), (15, 16), (15, 17), (15, 18), (16, 17), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 29], [[1, 2, 29]]⟩,
  ⟨[(0, 1)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[], 1, [5, 42], [[5, 6, 42]]⟩,
  ⟨[(0, 2)], 2, [28, 39], [[28, 29, 40], [39, 40, 42]]⟩,
  ⟨[], 1, [38, 41], [[38, 39, 41]]⟩,
  ⟨[(3, 4)], 1, [24, 25], [[24, 25, 38]]⟩,
  ⟨[], 1, [20, 22], [[20, 22, 25]]⟩,
  ⟨[(3, 5)], 2, [21, 33], [[21, 22, 32], [32, 33, 41]]⟩,
  ⟨[(0, 5)], 2, [4, 30], [[30, 33, 36], [4, 5, 36]]⟩,
  ⟨[(2, 5), (4, 6)], 2, [23, 26], [[26, 27, 28], [23, 24, 27]]⟩,
  ⟨[(4, 6)], 1, [31, 34], [[30, 31, 34]]⟩,
  ⟨[(6, 7)], 1, [16, 17], [[16, 17, 31]]⟩,
  ⟨[], 1, [12, 13], [[12, 13, 17]]⟩,
  ⟨[(6, 8)], 2, [14, 35], [[13, 14, 37], [34, 35, 37]]⟩,
  ⟨[(2, 8)], 2, [3, 9], [[3, 4, 8], [8, 9, 35]]⟩,
  ⟨[(0, 8), (7, 9)], 2, [15, 18], [[18, 19, 21], [15, 16, 19]]⟩,
  ⟨[(2, 8), (7, 9)], 2, [7, 10], [[10, 11, 14], [7, 9, 11]]⟩,
  ⟨[(0, 1), (2, 8), (3, 9), (4, 6), (5, 8), (6, 7), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[70793, 17, 9353, 521, 18125961, 4494473, 33, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [], [23], [], [4], [], [], [1], [], [], [0, 1], [], [], [8], [], [3], [], [2, 3], [], [], [], [17], [], [12], [11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [0, 1, 4, 5, 6, 7, 8, 9, 10], [8, 9], [2, 3, 15], [0, 1, 4, 5, 6, 7, 8, 9, 10, 13, 14], [0, 1, 4, 5, 6, 7], [4, 5], [14], [0, 1, 6], [17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16], [22, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0115


open D0115
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0115
namespace Bench.D0118
namespace D0118
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 15), (1, 2), (1, 11), (1, 15), (2, 3), (2, 11), (3, 4), (3, 11), (3, 14), (4, 5), (4, 13), (4, 14), (5, 6), (5, 13), (5, 17), (6, 7), (6, 12), (6, 17), (7, 8), (7, 12), (8, 9), (8, 12), (8, 18), (9, 10), (9, 16), (9, 18), (10, 15), (10, 16), (11, 14), (11, 15), (12, 17), (12, 18), (13, 14), (13, 16), (13, 17), (14, 15), (14, 16), (15, 16), (16, 17), (16, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [22, 24, 27], [[22, 24, 27]]⟩,
  ⟨[(1, 2)], 1, [23, 33], [[23, 24, 33]]⟩,
  ⟨[(1, 3)], 1, [26, 41], [[26, 27, 41]]⟩,
  ⟨[(1, 3)], 2, [32, 40], [[32, 33, 42], [40, 41, 42]]⟩,
  ⟨[(3, 4)], 1, [18, 19], [[18, 19, 32]]⟩,
  ⟨[(2, 5)], 2, [17, 20], [[17, 18, 21], [20, 21, 23]]⟩,
  ⟨[(3, 5)], 1, [35, 36], [[35, 36, 40]]⟩,
  ⟨[(2, 5)], 2, [14, 15], [[14, 16, 19], [15, 16, 36]]⟩,
  ⟨[(1, 6)], 1, [25, 29], [[25, 26, 29]]⟩,
  ⟨[], 1, [28, 39], [[28, 29, 39]]⟩,
  ⟨[(2, 7)], 2, [34, 37], [[34, 35, 38], [37, 38, 39]]⟩,
  ⟨[(1, 8)], 2, [11, 13], [[12, 13, 34], [11, 12, 15]]⟩,
  ⟨[(1, 8)], 1, [30, 31], [[30, 31, 37]]⟩,
  ⟨[(1, 9)], 2, [8, 9], [[9, 10, 30], [8, 10, 13]]⟩,
  ⟨[(2, 9)], 1, [2], [[1, 2, 28]]⟩,
  ⟨[(1, 8)], 2, [0, 4], [[0, 2, 5], [4, 5, 31]]⟩,
  ⟨[(2, 8)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(0, 2), (1, 8), (2, 9), (3, 8), (4, 7), (6, 7), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 280905, 4425, 1097, 4, 72501577, 67913, 17975625],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [2], [], [0], [], [0, 1], [], [], [], [6], [], [9], [], [], [], [14], [], [17], [], [17, 18], [], [], [], [24], [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [13], [0, 1, 5], [2, 3], [14, 19], [17, 18, 23], [6, 8], [9, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [9, 15], [0, 1, 2, 3, 5, 7], [6, 8, 9, 10, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [14, 17, 18, 19, 20, 21, 22, 23, 24], [22, 24], [14, 17, 18, 19, 20, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0118


open D0118
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0118
namespace Bench.D0273
namespace D0273
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 17), (1, 18), (2, 3), (2, 17), (3, 4), (3, 11), (3, 12), (3, 17), (4, 5), (4, 11), (5, 6), (5, 11), (5, 15), (6, 7), (6, 14), (6, 15), (7, 8), (7, 14), (8, 9), (8, 12), (8, 13), (8, 14), (9, 10), (9, 13), (9, 16), (10, 16), (10, 18), (11, 12), (11, 15), (12, 13), (12, 14), (12, 15), (12, 17), (13, 16), (13, 17), (14, 15), (16, 17), (16, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 30], [[1, 2, 30]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 42], [[4, 5, 42]]⟩,
  ⟨[(0, 2)], 2, [29, 40], [[29, 30, 41], [40, 41, 42]]⟩,
  ⟨[(2, 3)], 1, [26, 28], [[26, 28, 29]]⟩,
  ⟨[(2, 3)], 2, [27, 38], [[27, 28, 37], [37, 38, 40]]⟩,
  ⟨[], 1, [33, 36], [[33, 36, 38]]⟩,
  ⟨[(3, 5)], 2, [22, 23], [[23, 24, 33], [22, 24, 27]]⟩,
  ⟨[(3, 5)], 1, [10, 11], [[10, 11, 36]]⟩,
  ⟨[(0, 5)], 2, [3, 6], [[3, 4, 7], [6, 7, 11]]⟩,
  ⟨[(0, 6)], 1, [9, 31], [[9, 10, 31]]⟩,
  ⟨[], 1, [32, 35], [[31, 32, 35]]⟩,
  ⟨[(3, 7)], 2, [25, 39], [[34, 35, 39], [23, 25, 34]]⟩,
  ⟨[], 1, [18, 19], [[18, 19, 39]]⟩,
  ⟨[(7, 9)], 2, [17, 20], [[20, 21, 25], [17, 18, 21]]⟩,
  ⟨[(3, 8), (7, 9)], 2, [14, 15], [[15, 16, 32], [14, 16, 19]]⟩,
  ⟨[(6, 8)], 2, [8, 12], [[12, 13, 15], [8, 9, 13]]⟩,
  ⟨[(0, 1), (1, 5), (2, 5), (3, 8), (4, 9), (5, 6), (6, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 1097, 17977673, 282953, 69961, 273830217, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [23], [], [11], [], [], [], [11, 12], [], [1], [], [0, 1], [], [], [], [3], [], [5], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [], [4, 5], [], [15], [], [19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [10], [0, 1, 2], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14], [0, 1, 2, 3, 6, 7, 9, 10], [0, 1, 2, 9, 10], [11, 12, 13], [15, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16], [3, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23], [22, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0273


open D0273
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0273
namespace Bench.D0274
namespace D0274
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 19), (1, 2), (1, 17), (1, 19), (2, 3), (2, 17), (3, 4), (3, 13), (3, 16), (3, 17), (4, 5), (4, 11), (4, 13), (5, 6), (5, 11), (6, 7), (6, 11), (6, 12), (7, 8), (7, 12), (7, 15), (7, 16), (8, 9), (8, 15), (9, 10), (9, 14), (9, 15), (9, 18), (10, 18), (10, 19), (11, 12), (11, 13), (12, 13), (12, 16), (13, 16), (14, 15), (14, 16), (14, 17), (14, 18), (15, 16), (16, 17), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [39, 40, 43], [[39, 40, 43]]⟩,
  ⟨[(1, 2)], 1, [27, 29], [[27, 29, 40]]⟩,
  ⟨[(0, 3)], 1, [38, 42], [[38, 39, 42]]⟩,
  ⟨[(2, 4)], 2, [28, 41], [[37, 38, 41], [27, 28, 37]]⟩,
  ⟨[(0, 4)], 1, [26, 30], [[26, 29, 30]]⟩,
  ⟨[(1, 4)], 2, [31, 44], [[43, 44, 45], [30, 31, 45]]⟩,
  ⟨[(4, 5)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[], 2, [0, 4], [[0, 2, 5], [4, 5, 44]]⟩,
  ⟨[(3, 5)], 1, [24, 25], [[24, 25, 28]]⟩,
  ⟨[(0, 5)], 2, [20, 23], [[22, 23, 41], [20, 22, 25]]⟩,
  ⟨[(2, 6)], 1, [10, 11], [[10, 11, 42]]⟩,
  ⟨[(6, 7)], 1, [9, 36], [[9, 10, 36]]⟩,
  ⟨[(2, 7)], 2, [21, 34], [[34, 35, 36], [21, 23, 35]]⟩,
  ⟨[(3, 7), (6, 8)], 2, [3, 6], [[6, 7, 11], [3, 4, 7]]⟩,
  ⟨[(2, 8)], 1, [8, 14], [[8, 9, 14]]⟩,
  ⟨[(6, 8)], 2, [13, 32], [[13, 14, 33], [32, 33, 34]]⟩,
  ⟨[(3, 8)], 2, [17, 18], [[17, 19, 21], [18, 19, 32]]⟩,
  ⟨[(3, 8)], 2, [12, 15], [[15, 16, 18], [12, 13, 16]]⟩,
  ⟨[(0, 4), (1, 7), (3, 6), (4, 8), (5, 9), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[8521, 561481, 585, 152211785, 4362569, 1097, 17, 554864969, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [], [16], [], [8], [], [], [], [7, 8], [], [], [6], [], [1], [], [0, 1], [], [], [2], [], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11], [], [14], [], [], [14, 15], [], [21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 3], [4, 6], [0, 1, 3, 4, 5, 6], [0, 1, 3, 4, 5, 6, 9, 11], [11], [14, 15, 23], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 13, 14, 15, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 22, 23, 24], [25], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 13], [7, 8, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 22, 23, 24, 25, 26], [16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 22, 23, 24, 25, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0274


open D0274
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0274
namespace Bench.D0282
namespace D0282
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 17), (1, 18), (2, 3), (2, 17), (3, 4), (3, 16), (3, 17), (4, 5), (4, 16), (5, 6), (5, 15), (5, 16), (6, 7), (6, 14), (6, 15), (7, 8), (7, 14), (8, 9), (8, 12), (8, 13), (8, 14), (9, 10), (9, 12), (10, 11), (10, 12), (10, 18), (11, 12), (11, 13), (11, 15), (11, 17), (11, 18), (12, 13), (13, 14), (13, 15), (14, 15), (15, 16), (15, 17), (16, 17), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 29], [[1, 2, 29]]⟩,
  ⟨[], 1, [27, 34], [[27, 29, 34]]⟩,
  ⟨[], 1, [33, 42], [[33, 34, 42]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[4, 5, 42], [0, 2, 5]]⟩,
  ⟨[(0, 3)], 1, [32, 40], [[32, 33, 40]]⟩,
  ⟨[(3, 4)], 1, [31, 37], [[31, 32, 37]]⟩,
  ⟨[(1, 5)], 2, [28, 35], [[30, 31, 35], [27, 28, 30]]⟩,
  ⟨[(4, 5)], 1, [25, 26], [[25, 26, 28]]⟩,
  ⟨[(4, 5)], 2, [21, 23], [[21, 22, 26], [22, 23, 35]]⟩,
  ⟨[(1, 5)], 2, [24, 38], [[36, 37, 38], [23, 24, 36]]⟩,
  ⟨[], 1, [17, 18], [[17, 18, 38]]⟩,
  ⟨[(5, 7)], 2, [16, 19], [[19, 20, 24], [16, 17, 20]]⟩,
  ⟨[(5, 7)], 1, [13, 14], [[13, 14, 18]]⟩,
  ⟨[(3, 7)], 2, [15, 41], [[14, 15, 39], [39, 40, 41]]⟩,
  ⟨[(0, 8)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(0, 8)], 2, [6, 9], [[6, 7, 10], [9, 10, 41]]⟩,
  ⟨[(7, 8)], 2, [8, 11], [[8, 9, 12], [11, 12, 15]]⟩,
  ⟨[(0, 2), (1, 2), (2, 7), (3, 8), (4, 9), (5, 8), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[170469705, 4794697, 8989001, 141641, 18761, 585, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [21], [], [4], [], [], [2, 4], [], [0], [], [], [0, 1], [], [], [7], [], [9], [], [], [], [8, 9], [], [13], [], [13, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [13, 15, 17], [13, 14, 15, 16, 17], [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [14], [8, 9, 12], [7, 8, 9, 10, 11, 12], [7, 10], [0, 1, 5], [0, 1, 2, 3, 4, 5, 6], [2, 3, 4], [20, 21]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0282


open D0282
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0282
namespace Bench.D0283
namespace D0283
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 16), (1, 2), (1, 15), (1, 16), (1, 17), (2, 3), (2, 17), (3, 4), (3, 14), (3, 17), (3, 18), (4, 5), (4, 14), (5, 6), (5, 13), (5, 14), (6, 7), (6, 13), (7, 8), (7, 12), (7, 13), (8, 9), (8, 11), (8, 12), (9, 10), (9, 11), (10, 11), (10, 16), (11, 12), (11, 15), (11, 16), (12, 13), (12, 15), (13, 14), (13, 15), (13, 18), (14, 18), (15, 16), (15, 17), (15, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 29], [[1, 2, 29]]⟩,
  ⟨[], 1, [28, 32], [[28, 29, 32]]⟩,
  ⟨[(0, 2)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 2)], 2, [4, 31], [[4, 5, 39], [31, 32, 39]]⟩,
  ⟨[], 1, [30, 34], [[30, 31, 34]]⟩,
  ⟨[(3, 4)], 1, [24, 25], [[24, 25, 30]]⟩,
  ⟨[(1, 5)], 2, [23, 26], [[23, 24, 27], [26, 27, 28]]⟩,
  ⟨[(1, 5)], 1, [20, 21], [[20, 21, 25]]⟩,
  ⟨[(3, 5)], 2, [22, 36], [[21, 22, 33], [33, 34, 36]]⟩,
  ⟨[], 1, [37, 41], [[36, 37, 41]]⟩,
  ⟨[(2, 6)], 2, [6, 42], [[4, 6, 40], [40, 41, 42]]⟩,
  ⟨[], 1, [11, 12], [[11, 12, 42]]⟩,
  ⟨[(6, 8)], 2, [3, 7], [[3, 6, 8], [7, 8, 11]]⟩,
  ⟨[(2, 7), (6, 8)], 2, [10, 35], [[10, 12, 38], [35, 37, 38]]⟩,
  ⟨[], 1, [16, 17], [[16, 17, 35]]⟩,
  ⟨[(7, 8)], 2, [9, 13], [[13, 14, 17], [9, 10, 14]]⟩,
  ⟨[(5, 8), (7, 9)], 2, [15, 18], [[15, 16, 19], [18, 19, 22]]⟩,
  ⟨[(1, 2), (2, 6), (3, 5), (4, 7), (5, 8), (6, 9), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18129545, 2400905, 74377, 1161, 17, 4, 65, 4233],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [22], [], [], [7], [], [], [7, 8], [], [], [3], [], [], [2, 3], [], [0], [], [], [0, 1], [], [], [15], [], [16], [16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [15, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22], [0, 1, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [2, 3, 4], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [2, 3, 4, 5, 6], [5], [20, 22], [10], [7, 8, 9, 10, 11], [7, 8, 9]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0283


open D0283
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0283
namespace Bench.D0295
namespace D0295
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 13), (1, 2), (1, 12), (1, 13), (2, 3), (2, 12), (2, 14), (3, 4), (3, 14), (3, 16), (4, 5), (4, 16), (5, 6), (5, 16), (5, 18), (6, 7), (6, 15), (6, 18), (7, 8), (7, 11), (7, 15), (8, 9), (8, 11), (8, 17), (9, 10), (9, 17), (10, 13), (10, 17), (11, 13), (11, 15), (11, 17), (12, 13), (12, 14), (12, 15), (13, 15), (13, 17), (14, 15), (14, 16), (14, 18), (15, 18), (16, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [23, 25, 27], [[23, 25, 27]]⟩,
  ⟨[(1, 2)], 1, [24, 32], [[24, 25, 32]]⟩,
  ⟨[], 1, [30, 37], [[30, 32, 37]]⟩,
  ⟨[(1, 3)], 2, [26, 28], [[28, 29, 37], [26, 27, 29]]⟩,
  ⟨[], 1, [2], [[1, 2, 28]]⟩,
  ⟨[(1, 4)], 1, [31, 36], [[30, 31, 36]]⟩,
  ⟨[(1, 5)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(1, 5)], 2, [4, 35], [[33, 35, 36], [4, 5, 33]]⟩,
  ⟨[(2, 5), (4, 6)], 2, [20, 22], [[21, 22, 31], [20, 21, 24]]⟩,
  ⟨[(4, 6)], 1, [34, 38], [[34, 35, 38]]⟩,
  ⟨[], 1, [40, 41], [[38, 40, 41]]⟩,
  ⟨[(4, 7)], 2, [17, 19], [[18, 19, 41], [17, 18, 22]]⟩,
  ⟨[(2, 7), (6, 8)], 2, [3, 8], [[7, 8, 34], [3, 4, 7]]⟩,
  ⟨[(4, 8)], 1, [39, 42], [[39, 40, 42]]⟩,
  ⟨[(4, 9)], 2, [6, 11], [[10, 11, 39], [6, 8, 10]]⟩,
  ⟨[(4, 8), (6, 9)], 2, [14, 15], [[14, 16, 19], [15, 16, 42]]⟩,
  ⟨[(6, 8)], 2, [9, 12], [[9, 11, 13], [12, 13, 15]]⟩,
  ⟨[(0, 1), (1, 7), (2, 4), (3, 8), (4, 9), (5, 6), (6, 9), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2249289, 17, 4, 265, 283209, 2121, 34755145, 70217],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [17], [], [8], [], [], [5], [], [], [0], [], [0, 1], [], [], [], [2], [], [], [10], [], [14], [], [], [24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24], [21, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18], [10, 13], [14, 23], [16, 17], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 15, 16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23], [0, 1, 2, 3, 4, 5, 6, 9, 11], [4, 5], [0, 1, 3, 4, 5, 6], [2, 9], [0, 1, 3]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0295


open D0295
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0295
noncomputable def D0109seed1_0 := weave 16 Bench.D0109.init Bench.D0115.init
noncomputable def D0109seed1_1 := weave 16 Bench.D0118.init Bench.D0273.init
noncomputable def D0109seed1_2 := weave 16 Bench.D0274.init Bench.D0282.init
noncomputable def D0109seed1_3 := weave 16 Bench.D0283.init Bench.D0295.init
noncomputable def D0109seed2_0 := weave 17 D0109seed1_0 D0109seed1_1
noncomputable def D0109seed2_1 := weave 17 D0109seed1_2 D0109seed1_3
noncomputable def D0109seed3_0 := weave 18 D0109seed2_0 D0109seed2_1
theorem D0109v0 : Verified Wide11x3.dims Wide11x3.wires D0109seed3_0 0 D0109seed3_0 := start _ _ _
theorem D0109ck8 : checkChunk Wide11x3.dims Wide11x3.wires (validMask Wide11x3.dims) 8 D0109seed3_0 = true := by decide +kernel
theorem D0109v8 : Verified Wide11x3.dims Wide11x3.wires D0109seed3_0 8 (validMask Wide11x3.dims) := chunk_verified (n:=8) Wide11x3.good Wide11x3.perm D0109v0 D0109ck8
theorem D0109split3_0 : Full Wide11x2.dims Wide11x2.wires D0109seed2_0 8 ∧ Full Wide11x2.dims Wide11x2.wires D0109seed2_1 8 :=
  split_batch (n:=18) Wide11x2.good Wide11x3.good Wide11x3.mapped rfl D0109v8
theorem D0109split2_0 : Full Wide11x1.dims Wide11x1.wires D0109seed1_0 8 ∧ Full Wide11x1.dims Wide11x1.wires D0109seed1_1 8 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D0109split3_0.1
theorem D0109split2_1 : Full Wide11x1.dims Wide11x1.wires D0109seed1_2 8 ∧ Full Wide11x1.dims Wide11x1.wires D0109seed1_3 8 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D0109split3_0.2
theorem D0109split1_0 : Full gs net Bench.D0109.init 8 ∧ Full gs net Bench.D0115.init 8 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0109split2_0.1
theorem D0109split1_1 : Full gs net Bench.D0118.init 8 ∧ Full gs net Bench.D0273.init 8 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0109split2_0.2
theorem D0109split1_2 : Full gs net Bench.D0274.init 8 ∧ Full gs net Bench.D0282.init 8 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0109split2_1.1
theorem D0109split1_3 : Full gs net Bench.D0283.init 8 ∧ Full gs net Bench.D0295.init 8 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0109split2_1.2
theorem Bench.D0109.result : Certified Bench.D0109.D0109.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0109.program_ok routing D0109split1_0.1
#print axioms Bench.D0109.result
theorem Bench.D0115.result : Certified Bench.D0115.D0115.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0115.program_ok routing D0109split1_0.2
#print axioms Bench.D0115.result
theorem Bench.D0118.result : Certified Bench.D0118.D0118.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0118.program_ok routing D0109split1_1.1
#print axioms Bench.D0118.result
theorem Bench.D0273.result : Certified Bench.D0273.D0273.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0273.program_ok routing D0109split1_1.2
#print axioms Bench.D0273.result
theorem Bench.D0274.result : Certified Bench.D0274.D0274.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0274.program_ok routing D0109split1_2.1
#print axioms Bench.D0274.result
theorem Bench.D0282.result : Certified Bench.D0282.D0282.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0282.program_ok routing D0109split1_2.2
#print axioms Bench.D0282.result
theorem Bench.D0283.result : Certified Bench.D0283.D0283.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0283.program_ok routing D0109split1_3.1
#print axioms Bench.D0283.result
theorem Bench.D0295.result : Certified Bench.D0295.D0295.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0295.program_ok routing D0109split1_3.2
#print axioms Bench.D0295.result
