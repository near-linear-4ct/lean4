import Wide11x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires11 Routes11
namespace Bench.D1579
namespace D1579
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 16), (1, 2), (1, 15), (1, 16), (2, 3), (2, 15), (3, 4), (3, 13), (3, 15), (3, 18), (4, 5), (4, 18), (4, 19), (5, 6), (5, 19), (6, 7), (6, 17), (6, 19), (7, 8), (7, 13), (7, 14), (7, 17), (8, 9), (8, 11), (8, 14), (9, 10), (9, 11), (9, 12), (10, 12), (10, 16), (11, 12), (11, 14), (11, 15), (12, 15), (12, 16), (13, 14), (13, 15), (13, 17), (13, 18), (14, 15), (15, 16), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [28, 29, 32], [[28, 29, 32]]⟩,
  ⟨[(1, 2)], 1, [27, 30], [[27, 29, 30]]⟩,
  ⟨[], 1, [31, 36], [[30, 31, 36]]⟩,
  ⟨[(1, 3)], 2, [34, 42], [[35, 36, 42], [32, 34, 35]]⟩,
  ⟨[(1, 4)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(1, 3)], 2, [0, 4], [[4, 5, 42], [0, 2, 5]]⟩,
  ⟨[], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(1, 6)], 1, [33, 41], [[33, 34, 41]]⟩,
  ⟨[(1, 6)], 2, [9, 37], [[37, 38, 41], [9, 10, 38]]⟩,
  ⟨[(1, 7)], 1, [25, 26], [[25, 26, 33]]⟩,
  ⟨[(1, 7)], 2, [20, 21], [[20, 22, 26], [21, 22, 37]]⟩,
  ⟨[(0, 7), (1, 8)], 2, [24], [[24, 25, 28]]⟩,
  ⟨[(6, 7)], 1, [11, 40], [[9, 11, 40]]⟩,
  ⟨[(1, 7)], 2, [23, 43], [[21, 23, 39], [39, 40, 43]]⟩,
  ⟨[(1, 8)], 1, [8, 13], [[8, 11, 13]]⟩,
  ⟨[(1, 8)], 2, [14, 44], [[43, 44, 45], [13, 14, 45]]⟩,
  ⟨[(7, 8)], 2, [17, 19], [[18, 19, 44], [17, 18, 23]]⟩,
  ⟨[(7, 8)], 2, [12, 15], [[15, 16, 19], [12, 14, 16]]⟩,
  ⟨[(0, 3), (1, 4), (2, 5), (3, 4), (4, 8), (5, 9), (6, 7), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[34771273, 554864969, 585, 4362569, 17, 4, 299337, 2121, 16713],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [], [20], [], [18], [], [], [17, 18], [], [], [6], [], [], [1], [], [], [0, 1], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [], [3], [], [], [11], [], [10], [], [25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26], [10, 26], [11, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 23, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12], [15, 17, 18], [0, 1, 2, 4, 5, 6, 8, 9], [9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 14, 15, 17, 18], [19, 20], [0, 1, 2, 4, 5, 6], [0, 1, 2], [5, 6]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1579


open D1579
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1579
namespace Bench.D1582
namespace D1582
noncomputable def patch : Patch := ⟨11, 7, [(0, 1), (0, 10), (0, 17), (1, 2), (1, 16), (1, 17), (2, 3), (2, 15), (2, 16), (3, 4), (3, 14), (3, 15), (4, 5), (4, 12), (4, 14), (5, 6), (5, 12), (6, 7), (6, 11), (6, 12), (7, 8), (7, 11), (8, 9), (8, 11), (8, 13), (9, 10), (9, 13), (10, 13), (10, 17), (11, 12), (11, 13), (11, 14), (12, 14), (13, 14), (13, 15), (13, 16), (13, 17), (14, 15), (15, 16), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 28], [[1, 2, 28]]⟩,
  ⟨[], 1, [27, 36], [[27, 28, 36]]⟩,
  ⟨[], 1, [35, 39], [[35, 36, 39]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[4, 5, 39], [0, 2, 5]]⟩,
  ⟨[], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(0, 3)], 2, [7, 34], [[34, 35, 38], [7, 8, 38]]⟩,
  ⟨[(3, 4)], 1, [6, 11], [[6, 7, 11]]⟩,
  ⟨[(3, 4)], 2, [10, 33], [[10, 11, 37], [33, 34, 37]]⟩,
  ⟨[(4, 5)], 1, [9, 14], [[9, 10, 14]]⟩,
  ⟨[], 1, [13, 32], [[13, 14, 32]]⟩,
  ⟨[(4, 6)], 2, [29, 30], [[30, 31, 33], [29, 31, 32]]⟩,
  ⟨[(4, 7)], 1, [12, 16], [[12, 13, 16]]⟩,
  ⟨[(6, 7)], 2, [15, 18], [[15, 16, 19], [18, 19, 29]]⟩,
  ⟨[], 1, [17, 21], [[17, 18, 21]]⟩,
  ⟨[(4, 8)], 2, [20, 24], [[23, 24, 30], [20, 21, 23]]⟩,
  ⟨[(1, 8)], 2, [22, 25], [[25, 26, 27], [22, 24, 26]]⟩,
  ⟨[(0, 2), (1, 2), (2, 3), (3, 5), (4, 6), (5, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[299593, 8777, 17994313, 1097, 137, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [], [], [], [19], [], [], [17], [], [], [14], [], [], [11], [], [7], [], [], [5, 7], [], [4], [], [3, 4], [], [], [1], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [5, 6, 7], [2, 3, 4], [5, 6, 7, 9, 10, 11], [10, 11], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [12, 14], [16, 17], [18, 19]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1582


open D1582
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1582
namespace Bench.D1583
namespace D1583
noncomputable def patch : Patch := ⟨11, 7, [(0, 1), (0, 10), (0, 15), (1, 2), (1, 15), (1, 16), (2, 3), (2, 16), (3, 4), (3, 13), (3, 16), (4, 5), (4, 13), (5, 6), (5, 13), (5, 14), (6, 7), (6, 11), (6, 14), (7, 8), (7, 11), (8, 9), (8, 11), (8, 12), (9, 10), (9, 12), (9, 17), (10, 15), (10, 17), (11, 12), (11, 14), (12, 14), (12, 17), (13, 14), (13, 16), (14, 15), (14, 16), (14, 17), (15, 16), (15, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [27, 28, 39], [[27, 28, 39]]⟩,
  ⟨[], 1, [35, 37], [[35, 37, 39]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 37]]⟩,
  ⟨[(1, 3)], 2, [24, 25], [[25, 26, 32], [24, 26, 28]]⟩,
  ⟨[(1, 4)], 1, [29, 30], [[29, 30, 31]]⟩,
  ⟨[(1, 5)], 2, [21, 22], [[22, 23, 29], [21, 23, 25]]⟩,
  ⟨[(0, 5)], 1, [2], [[1, 2, 27]]⟩,
  ⟨[], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[(2, 5)], 2, [5, 36], [[4, 5, 38], [35, 36, 38]]⟩,
  ⟨[(0, 6)], 1, [19, 20], [[19, 20, 22]]⟩,
  ⟨[(1, 6)], 2, [16, 18], [[16, 17, 20], [17, 18, 30]]⟩,
  ⟨[(5, 7)], 1, [3, 7], [[3, 5, 7]]⟩,
  ⟨[], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(0, 8)], 2, [9, 33], [[9, 10, 34], [33, 34, 36]]⟩,
  ⟨[(5, 8)], 2, [13, 14], [[14, 15, 33], [13, 15, 18]]⟩,
  ⟨[(5, 8)], 2, [8, 11], [[8, 9, 12], [11, 12, 14]]⟩,
  ⟨[(0, 2), (1, 7), (3, 8), (4, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[141641, 8989001, 585, 35145, 4, 33, 69806409],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [], [], [13], [], [], [7], [], [], [6, 7], [], [0], [], [0, 1], [], [], [], [3], [], [8], [], [8, 10], [], [], [16], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22], [19], [8, 10, 15], [3, 9], [3, 8, 9, 10, 15, 17], [16, 18], [0, 1, 2], [4, 6, 7], [0, 1, 2, 4, 5, 6, 7, 11, 12, 13], [0, 1, 2, 4, 5, 6, 7], [3, 8, 9, 10, 15, 16, 17, 18, 20], [11, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1583


open D1583
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1583
namespace Bench.D1584
namespace D1584
noncomputable def patch : Patch := ⟨11, 7, [(0, 1), (0, 10), (0, 17), (1, 2), (1, 13), (1, 17), (2, 3), (2, 13), (3, 4), (3, 13), (3, 15), (4, 5), (4, 15), (5, 6), (5, 15), (5, 16), (6, 7), (6, 14), (6, 16), (7, 8), (7, 11), (7, 14), (8, 9), (8, 11), (9, 10), (9, 11), (9, 12), (10, 12), (10, 17), (11, 12), (11, 14), (12, 13), (12, 14), (12, 17), (13, 14), (13, 15), (13, 16), (13, 17), (14, 16), (15, 16)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [25, 26, 29], [[25, 26, 29]]⟩,
  ⟨[], 1, [30, 32], [[29, 30, 32]]⟩,
  ⟨[(0, 3)], 1, [22, 23], [[22, 23, 25]]⟩,
  ⟨[(2, 3)], 2, [19, 21], [[20, 21, 30], [19, 20, 23]]⟩,
  ⟨[(0, 4)], 1, [31, 34], [[31, 32, 34]]⟩,
  ⟨[], 1, [36, 38], [[34, 36, 38]]⟩,
  ⟨[(0, 5)], 2, [16, 18], [[16, 17, 21], [17, 18, 38]]⟩,
  ⟨[], 1, [13, 15], [[13, 15, 18]]⟩,
  ⟨[(0, 6)], 2, [14, 35], [[35, 36, 39], [14, 15, 39]]⟩,
  ⟨[(1, 7)], 1, [24, 27], [[24, 26, 27]]⟩,
  ⟨[(4, 7)], 2, [28, 37], [[27, 28, 33], [31, 33, 37]]⟩,
  ⟨[(6, 8)], 1, [11, 12], [[11, 12, 14]]⟩,
  ⟨[(1, 8)], 2, [8, 9], [[8, 10, 12], [9, 10, 35]]⟩,
  ⟨[(7, 9)], 1, [2], [[1, 2, 28]]⟩,
  ⟨[(6, 8)], 2, [0, 4], [[0, 2, 5], [4, 5, 37]]⟩,
  ⟨[(7, 8)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(0, 7), (1, 8), (2, 9), (3, 6), (4, 8), (5, 7), (6, 7), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1124681, 71903561, 17, 141641, 1097, 35145, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [], [], [], [2], [], [0], [], [0, 1], [], [], [5], [], [5, 7], [], [], [], [13], [], [], [14], [], [19], [], [19, 20], [], [10], [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [19, 20, 22], [14, 18], [0, 1, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [14, 18, 19, 20, 21, 22], [0, 1, 2, 3, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [0, 1, 5, 6, 7, 11, 12, 13, 15, 16], [0, 1, 6], [0, 1, 5, 6, 7, 11, 12], [2, 3], [13, 15], [5, 7, 12]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1584


open D1584
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1584
namespace Bench.D1597
namespace D1597
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 17), (1, 18), (2, 3), (2, 15), (2, 17), (3, 4), (3, 13), (3, 15), (4, 5), (4, 13), (5, 6), (5, 13), (5, 14), (5, 16), (6, 7), (6, 16), (7, 8), (7, 11), (7, 16), (8, 9), (8, 11), (9, 10), (9, 11), (9, 12), (10, 12), (10, 18), (11, 12), (11, 16), (12, 16), (12, 18), (13, 14), (13, 15), (14, 15), (14, 16), (14, 17), (15, 17), (16, 17), (16, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [36, 38, 39], [[36, 38, 39]]⟩,
  ⟨[(0, 2)], 1, [34, 35], [[34, 35, 36]]⟩,
  ⟨[(0, 3)], 1, [7, 8], [[7, 8, 39]]⟩,
  ⟨[(0, 4)], 2, [6, 10], [[6, 7, 11], [10, 11, 35]]⟩,
  ⟨[(0, 4)], 1, [3, 4], [[3, 4, 8]]⟩,
  ⟨[], 1, [5, 42], [[4, 5, 42]]⟩,
  ⟨[(1, 5)], 2, [37, 41], [[40, 41, 42], [37, 38, 40]]⟩,
  ⟨[(2, 6)], 2, [15, 17], [[16, 17, 37], [15, 16, 34]]⟩,
  ⟨[(1, 6)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [29], [[1, 2, 29]]⟩,
  ⟨[(2, 6)], 2, [28, 32], [[28, 29, 33], [32, 33, 41]]⟩,
  ⟨[(0, 6), (5, 7)], 2, [9, 12], [[9, 10, 13], [12, 13, 15]]⟩,
  ⟨[(5, 7)], 1, [30, 31], [[30, 31, 32]]⟩,
  ⟨[(0, 8)], 2, [25, 26], [[26, 27, 30], [25, 27, 28]]⟩,
  ⟨[(0, 8)], 1, [21, 22], [[21, 22, 31]]⟩,
  ⟨[(0, 9)], 2, [20, 23], [[20, 21, 24], [23, 24, 26]]⟩,
  ⟨[(0, 8), (1, 9)], 2, [14, 18], [[18, 19, 22], [14, 17, 19]]⟩,
  ⟨[(0, 2), (1, 4), (2, 3), (3, 6), (4, 5), (5, 8), (6, 9), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2380361, 143938121, 1097, 70217, 137, 135753, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [13], [], [], [19], [], [], [20], [], [8], [], [8, 9], [], [], [], [1], [], [], [0, 1], [], [2], [], [2, 3], [], [6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [2, 3, 5], [0, 1, 4], [0, 1, 2, 3, 4, 5, 7], [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [8, 9, 15], [20, 21], [8, 9, 15, 20, 21, 23], [14], [8, 9, 15, 19, 20, 21, 22, 23, 24], [19, 22], [8, 9, 14, 15, 17, 19, 20, 21, 22, 23, 24], [8, 9, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [13, 18]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1597


open D1597
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1597
namespace Bench.D1784
namespace D1784
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 14), (1, 2), (1, 14), (1, 18), (2, 3), (2, 15), (2, 18), (3, 4), (3, 15), (3, 17), (4, 5), (4, 17), (5, 6), (5, 11), (5, 17), (6, 7), (6, 11), (7, 8), (7, 11), (7, 16), (8, 9), (8, 13), (8, 16), (9, 10), (9, 13), (10, 13), (10, 14), (11, 16), (11, 17), (12, 13), (12, 14), (12, 15), (12, 17), (12, 18), (13, 14), (13, 16), (13, 17), (14, 18), (15, 17), (15, 18), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 28], [[1, 2, 28]]⟩,
  ⟨[], 1, [27, 36], [[27, 28, 36]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 36]]⟩,
  ⟨[], 1, [35, 39], [[32, 35, 39]]⟩,
  ⟨[(0, 3)], 2, [0, 5], [[0, 2, 4], [4, 5, 39]]⟩,
  ⟨[], 1, [3, 8], [[3, 5, 8]]⟩,
  ⟨[(0, 4)], 2, [7, 33], [[33, 35, 41], [7, 8, 41]]⟩,
  ⟨[(2, 4)], 2, [38, 40], [[31, 34, 38], [33, 34, 40]]⟩,
  ⟨[(2, 4)], 2, [6, 11], [[10, 11, 40], [6, 7, 10]]⟩,
  ⟨[(2, 5)], 1, [37, 42], [[37, 38, 42]]⟩,
  ⟨[(1, 6)], 1, [25, 26], [[25, 26, 27]]⟩,
  ⟨[(5, 6)], 2, [22, 24], [[23, 24, 37], [22, 23, 26]]⟩,
  ⟨[], 1, [19, 21], [[19, 21, 24]]⟩,
  ⟨[(1, 7)], 2, [20, 30], [[20, 21, 29], [29, 30, 42]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 30]]⟩,
  ⟨[(7, 9)], 2, [14, 17], [[14, 15, 18], [17, 18, 20]]⟩,
  ⟨[(2, 8), (7, 9)], 2, [9, 12], [[9, 11, 13], [12, 13, 16]]⟩,
  ⟨[(0, 3), (1, 3), (2, 4), (3, 8), (4, 9), (5, 9), (6, 7), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[37449, 2156548681, 9065033, 4, 137, 2249289, 2121, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [19], [], [], [], [18], [], [13], [], [], [0], [], [], [0, 1], [], [2], [], [2, 3], [], [], [], [7], [], [9], [9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [2, 3, 5], [0, 1, 4], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11], [19, 20], [12, 13], [17, 18], [0, 1, 2, 3, 4, 5, 6]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1784


open D1784
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1784
namespace Bench.D2835
namespace D2835
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 13), (0, 17), (1, 2), (1, 13), (2, 3), (2, 12), (2, 13), (3, 4), (3, 11), (3, 12), (3, 18), (4, 5), (4, 15), (4, 18), (5, 6), (5, 15), (5, 16), (6, 7), (6, 16), (7, 8), (7, 14), (7, 16), (8, 9), (8, 14), (9, 10), (9, 11), (9, 14), (9, 17), (10, 17), (11, 12), (11, 14), (11, 17), (11, 18), (12, 13), (12, 17), (13, 17), (14, 15), (14, 16), (14, 18), (15, 16), (15, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [7, 8, 35], [[7, 8, 35]]⟩,
  ⟨[], 1, [36, 37], [[35, 36, 37]]⟩,
  ⟨[(1, 3)], 1, [4, 5], [[4, 5, 8]]⟩,
  ⟨[(1, 3)], 2, [0, 3], [[2, 3, 37], [0, 2, 5]]⟩,
  ⟨[], 1, [30], [[1, 3, 30]]⟩,
  ⟨[(2, 4)], 1, [31, 33], [[31, 33, 36]]⟩,
  ⟨[(2, 4)], 2, [26, 27], [[27, 29, 33], [26, 29, 30]]⟩,
  ⟨[(2, 5)], 1, [10, 11], [[10, 11, 31]]⟩,
  ⟨[(5, 6)], 1, [12, 34], [[10, 12, 34]]⟩,
  ⟨[(2, 6)], 2, [28, 40], [[32, 34, 40], [27, 28, 32]]⟩,
  ⟨[], 1, [38, 42], [[38, 40, 42]]⟩,
  ⟨[(2, 7)], 2, [9, 14], [[9, 12, 15], [14, 15, 42]]⟩,
  ⟨[(0, 7), (5, 8)], 2, [6], [[6, 7, 11]]⟩,
  ⟨[(2, 7)], 1, [39, 41], [[38, 39, 41]]⟩,
  ⟨[(5, 7)], 2, [13, 18], [[13, 14, 17], [17, 18, 41]]⟩,
  ⟨[(6, 8)], 1, [24, 25], [[24, 25, 28]]⟩,
  ⟨[(5, 8)], 2, [21, 23], [[21, 22, 25], [22, 23, 39]]⟩,
  ⟨[(6, 8)], 2, [16, 19], [[16, 18, 20], [19, 20, 23]]⟩,
  ⟨[(0, 3), (4, 7), (5, 8), (6, 9), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1105, 145, 4, 4792913, 16977, 270929, 8, 4177],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [21], [], [], [21, 22], [], [], [8], [], [], [], [9], [], [5], [], [], [0], [], [], [0, 1], [], [2], [], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14], [2, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24], [8, 15], [0, 1, 3, 5, 6, 7, 9, 10, 11, 12, 14], [8, 15, 18, 20, 21, 22, 23, 24], [14], [21, 22, 24], [20, 21, 22, 23, 24], [20], [0, 1, 3, 5, 6, 7], [0, 1, 3], [0, 1, 3, 5, 6, 7, 9, 10, 11], [5, 6], [9, 10]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2835


open D2835
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2835
namespace Bench.D2836
namespace D2836
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 13), (0, 14), (0, 15), (1, 2), (1, 14), (2, 3), (2, 11), (2, 14), (2, 16), (3, 4), (3, 16), (3, 18), (4, 5), (4, 18), (5, 6), (5, 17), (5, 18), (6, 7), (6, 17), (7, 8), (7, 11), (7, 12), (7, 17), (8, 9), (8, 12), (9, 10), (9, 12), (9, 15), (10, 15), (11, 12), (11, 13), (11, 14), (11, 16), (11, 17), (12, 13), (12, 15), (13, 14), (13, 15), (16, 17), (16, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [4, 30], [[1, 4, 30]]⟩,
  ⟨[(0, 1)], 1, [2, 39], [[2, 4, 39]]⟩,
  ⟨[], 1, [36, 37], [[36, 37, 39]]⟩,
  ⟨[(0, 2)], 2, [27, 28], [[27, 29, 30], [28, 29, 37]]⟩,
  ⟨[(0, 3)], 1, [31, 32], [[31, 32, 36]]⟩,
  ⟨[(1, 3)], 2, [3, 33], [[32, 33, 38], [2, 3, 38]]⟩,
  ⟨[], 1, [8, 9], [[8, 9, 33]]⟩,
  ⟨[(3, 4)], 2, [0, 5], [[0, 3, 6], [5, 6, 9]]⟩,
  ⟨[(1, 5)], 1, [22, 23], [[22, 23, 31]]⟩,
  ⟨[(0, 5)], 2, [21, 25], [[21, 23, 26], [25, 26, 28]]⟩,
  ⟨[(0, 6)], 1, [24, 35], [[22, 24, 35]]⟩,
  ⟨[(3, 6)], 2, [10, 40], [[34, 35, 40], [8, 10, 34]]⟩,
  ⟨[(6, 7)], 1, [7, 12], [[7, 10, 12]]⟩,
  ⟨[(6, 7)], 2, [13, 42], [[12, 13, 41], [40, 41, 42]]⟩,
  ⟨[], 1, [17, 18], [[17, 18, 42]]⟩,
  ⟨[(3, 9)], 2, [16, 19], [[16, 17, 20], [19, 20, 24]]⟩,
  ⟨[(3, 8), (7, 9)], 2, [11, 14], [[11, 13, 15], [14, 15, 18]]⟩,
  ⟨[(0, 4), (2, 6), (3, 8), (4, 9), (5, 8), (6, 7), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[289, 8997025, 4, 8, 16, 1057, 149665, 8353],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [], [14], [], [], [14, 15], [], [], [7], [], [], [0], [], [], [0, 1], [], [2], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [], [2, 3], [], [11], [], [11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13], [14, 15, 16, 17, 18], [14, 15, 16], [9], [0, 1, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 22, 23], [18], [23], [0, 1, 4, 5, 6, 7], [5, 7], [0, 1, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2836


open D2836
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2836
noncomputable def D1579seed1_0 := weave 16 Bench.D1579.init Bench.D1582.init
noncomputable def D1579seed1_1 := weave 16 Bench.D1583.init Bench.D1584.init
noncomputable def D1579seed1_2 := weave 16 Bench.D1597.init Bench.D1784.init
noncomputable def D1579seed1_3 := weave 16 Bench.D2835.init Bench.D2836.init
noncomputable def D1579seed2_0 := weave 17 D1579seed1_0 D1579seed1_1
noncomputable def D1579seed2_1 := weave 17 D1579seed1_2 D1579seed1_3
noncomputable def D1579seed3_0 := weave 18 D1579seed2_0 D1579seed2_1
theorem D1579v0 : Verified Wide11x3.dims Wide11x3.wires D1579seed3_0 0 D1579seed3_0 := start _ _ _
theorem D1579ck10 : checkChunk Wide11x3.dims Wide11x3.wires (validMask Wide11x3.dims) 10 D1579seed3_0 = true := by decide +kernel
theorem D1579v10 : Verified Wide11x3.dims Wide11x3.wires D1579seed3_0 10 (validMask Wide11x3.dims) := chunk_verified (n:=10) Wide11x3.good Wide11x3.perm D1579v0 D1579ck10
theorem D1579split3_0 : Full Wide11x2.dims Wide11x2.wires D1579seed2_0 10 ∧ Full Wide11x2.dims Wide11x2.wires D1579seed2_1 10 :=
  split_batch (n:=18) Wide11x2.good Wide11x3.good Wide11x3.mapped rfl D1579v10
theorem D1579split2_0 : Full Wide11x1.dims Wide11x1.wires D1579seed1_0 10 ∧ Full Wide11x1.dims Wide11x1.wires D1579seed1_1 10 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D1579split3_0.1
theorem D1579split2_1 : Full Wide11x1.dims Wide11x1.wires D1579seed1_2 10 ∧ Full Wide11x1.dims Wide11x1.wires D1579seed1_3 10 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D1579split3_0.2
theorem D1579split1_0 : Full gs net Bench.D1579.init 10 ∧ Full gs net Bench.D1582.init 10 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D1579split2_0.1
theorem D1579split1_1 : Full gs net Bench.D1583.init 10 ∧ Full gs net Bench.D1584.init 10 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D1579split2_0.2
theorem D1579split1_2 : Full gs net Bench.D1597.init 10 ∧ Full gs net Bench.D1784.init 10 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D1579split2_1.1
theorem D1579split1_3 : Full gs net Bench.D2835.init 10 ∧ Full gs net Bench.D2836.init 10 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D1579split2_1.2
theorem Bench.D1579.result : Certified Bench.D1579.D1579.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1579.program_ok routing D1579split1_0.1
#print axioms Bench.D1579.result
theorem Bench.D1582.result : Certified Bench.D1582.D1582.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1582.program_ok routing D1579split1_0.2
#print axioms Bench.D1582.result
theorem Bench.D1583.result : Certified Bench.D1583.D1583.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1583.program_ok routing D1579split1_1.1
#print axioms Bench.D1583.result
theorem Bench.D1584.result : Certified Bench.D1584.D1584.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1584.program_ok routing D1579split1_1.2
#print axioms Bench.D1584.result
theorem Bench.D1597.result : Certified Bench.D1597.D1597.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1597.program_ok routing D1579split1_2.1
#print axioms Bench.D1597.result
theorem Bench.D1784.result : Certified Bench.D1784.D1784.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1784.program_ok routing D1579split1_2.2
#print axioms Bench.D1784.result
theorem Bench.D2835.result : Certified Bench.D2835.D2835.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2835.program_ok routing D1579split1_3.1
#print axioms Bench.D2835.result
theorem Bench.D2836.result : Certified Bench.D2836.D2836.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2836.program_ok routing D1579split1_3.2
#print axioms Bench.D2836.result
