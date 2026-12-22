import Wide11x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires11 Routes11
namespace Bench.D0152
namespace D0152
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 16), (1, 18), (2, 3), (2, 16), (3, 4), (3, 12), (3, 15), (3, 16), (4, 5), (4, 12), (5, 6), (5, 11), (5, 12), (6, 7), (6, 11), (7, 8), (7, 11), (7, 13), (8, 9), (8, 13), (9, 10), (9, 13), (9, 17), (10, 17), (10, 18), (11, 12), (11, 13), (11, 14), (12, 14), (12, 15), (13, 14), (13, 17), (14, 15), (14, 17), (15, 16), (15, 17), (16, 17), (16, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 28], [[1, 2, 28]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 41], [[4, 5, 41]]⟩,
  ⟨[(0, 2)], 2, [27, 40], [[40, 41, 42], [27, 28, 42]]⟩,
  ⟨[], 1, [38, 39], [[38, 39, 40]]⟩,
  ⟨[(3, 4)], 1, [10, 11], [[10, 11, 38]]⟩,
  ⟨[(0, 4)], 2, [3, 6], [[6, 7, 11], [3, 4, 7]]⟩,
  ⟨[(3, 5)], 1, [36, 37], [[36, 37, 39]]⟩,
  ⟨[(0, 6)], 2, [9, 32], [[9, 10, 33], [32, 33, 36]]⟩,
  ⟨[(2, 6)], 1, [24, 26], [[24, 26, 27]]⟩,
  ⟨[(0, 6)], 2, [25, 34], [[25, 26, 35], [34, 35, 37]]⟩,
  ⟨[(2, 6)], 2, [29, 30], [[30, 31, 34], [29, 31, 32]]⟩,
  ⟨[], 1, [20, 21], [[20, 21, 30]]⟩,
  ⟨[(2, 7)], 2, [19, 22], [[19, 21, 23], [22, 23, 25]]⟩,
  ⟨[(6, 8)], 1, [15, 16], [[15, 16, 29]]⟩,
  ⟨[(2, 9)], 2, [14, 17], [[14, 15, 18], [17, 18, 20]]⟩,
  ⟨[(2, 8), (5, 9)], 2, [8, 12], [[12, 13, 16], [8, 9, 13]]⟩,
  ⟨[(0, 1), (1, 4), (2, 3), (3, 8), (4, 9), (5, 8), (6, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[37193, 585, 2249033, 2147520841, 1097, 17, 71979337, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [23], [], [17], [], [], [], [16, 17], [], [1], [], [], [0, 1], [], [2], [], [2, 3], [], [], [5], [], [5, 6], [], [12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [0, 1, 4], [2, 3, 7], [], [0, 1, 4, 9], [13], [2, 3, 7, 8], [5, 6, 10], [0, 1, 4, 9, 13, 14], [2, 3, 5, 6, 7, 8, 10, 11], [16, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19], [22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0152


open D0152
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0152
namespace Bench.D0308
namespace D0308
noncomputable def patch : Patch := ⟨11, 10, [(0, 1), (0, 10), (0, 16), (1, 2), (1, 16), (1, 17), (2, 3), (2, 17), (3, 4), (3, 17), (3, 18), (3, 20), (4, 5), (4, 15), (4, 20), (5, 6), (5, 15), (6, 7), (6, 12), (6, 14), (6, 15), (7, 8), (7, 11), (7, 14), (8, 9), (8, 11), (9, 10), (9, 11), (9, 13), (10, 12), (10, 13), (10, 16), (11, 13), (11, 14), (12, 13), (12, 14), (12, 15), (12, 16), (12, 19), (13, 14), (15, 19), (15, 20), (16, 17), (16, 18), (16, 19), (17, 18), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [43, 44, 46], [[43, 44, 46]]⟩,
  ⟨[(1, 2)], 1, [37, 38], [[37, 38, 44]]⟩,
  ⟨[], 1, [36, 40], [[36, 38, 40]]⟩,
  ⟨[(1, 3)], 2, [41, 47], [[40, 41, 48], [46, 47, 48]]⟩,
  ⟨[(2, 4)], 1, [29, 31], [[29, 31, 37]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[(0, 5)], 2, [5, 45], [[42, 43, 45], [4, 5, 42]]⟩,
  ⟨[(5, 6)], 1, [3, 7], [[3, 5, 7]]⟩,
  ⟨[(5, 6)], 2, [6, 10], [[6, 7, 9], [9, 10, 45]]⟩,
  ⟨[(2, 6)], 2, [11], [[10, 11, 47]]⟩,
  ⟨[(4, 6)], 1, [30, 34], [[29, 30, 34]]⟩,
  ⟨[(1, 7)], 1, [18, 20], [[18, 20, 36]]⟩,
  ⟨[(1, 8)], 2, [19, 39], [[18, 19, 35], [34, 35, 39]]⟩,
  ⟨[], 1, [32, 33], [[32, 33, 39]]⟩,
  ⟨[(7, 8)], 2, [17, 22], [[17, 19, 23], [22, 23, 33]]⟩,
  ⟨[(3, 8), (4, 9)], 2, [8, 13], [[13, 14, 41], [8, 11, 14]]⟩,
  ⟨[(6, 8), (7, 9)], 2, [26, 27], [[26, 28, 30], [27, 28, 32]]⟩,
  ⟨[(1, 8), (7, 9)], 2, [12, 15], [[15, 16, 20], [12, 13, 16]]⟩,
  ⟨[(4, 8), (7, 9)], 2, [21, 24], [[21, 22, 25], [24, 25, 27]]⟩,
  ⟨[(1, 5), (3, 6), (5, 7), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4362569, 299337, 287478089, 561481, 8521, 4, 33, 1097, 274878206281, 2121],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [], [], [21], [], [], [18], [], [16, 18], [], [], [], [], [7], [], [3], [], [], [], [2, 3], [], [], [8], [], [0], [], [0, 1], [], [0, 1, 4, 5, 8, 9, 10, 11, 12, 14], [4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28], [0, 1, 5], [8, 9], [0, 1, 5, 8, 9, 10, 11, 12], [11], [2, 3, 13], [2, 3, 6, 7, 13, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28], [], [0, 1, 5, 8, 9, 10], [2, 3, 13, 26], [6, 7], [20, 21], [16, 17, 18, 19, 20, 21], [2, 3, 6, 7, 13, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 28], [16, 17, 18], [2, 3, 6, 7, 13, 15, 24, 25, 26], [15], [2, 3, 6, 7, 13, 24, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0308


open D0308
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0308
namespace Bench.D0311
namespace D0311
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 17), (1, 18), (2, 3), (2, 17), (3, 4), (3, 14), (3, 17), (4, 5), (4, 14), (5, 6), (5, 14), (5, 16), (6, 7), (6, 16), (7, 8), (7, 12), (7, 16), (8, 9), (8, 12), (8, 13), (9, 10), (9, 13), (9, 15), (10, 15), (10, 18), (11, 12), (11, 13), (11, 14), (11, 15), (11, 17), (12, 13), (12, 14), (12, 16), (13, 15), (14, 16), (14, 17), (15, 17), (15, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 28], [[1, 2, 28]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 42], [[4, 5, 42]]⟩,
  ⟨[(0, 2)], 2, [27, 40], [[40, 41, 42], [27, 28, 41]]⟩,
  ⟨[(2, 3)], 1, [24, 26], [[24, 26, 27]]⟩,
  ⟨[], 1, [25, 37], [[25, 26, 37]]⟩,
  ⟨[(2, 4)], 2, [30, 33], [[30, 32, 37], [32, 33, 40]]⟩,
  ⟨[(2, 5)], 1, [21, 23], [[21, 23, 25]]⟩,
  ⟨[(4, 5)], 2, [22, 29], [[22, 23, 34], [29, 30, 34]]⟩,
  ⟨[(5, 6)], 1, [18, 19], [[18, 19, 22]]⟩,
  ⟨[(5, 7)], 1, [31, 35], [[29, 31, 35]]⟩,
  ⟨[(5, 7)], 2, [20, 38], [[35, 36, 38], [19, 20, 36]]⟩,
  ⟨[(2, 7), (5, 8)], 2, [39], [[31, 33, 39]]⟩,
  ⟨[(5, 7)], 1, [14, 15], [[14, 15, 38]]⟩,
  ⟨[(2, 7)], 2, [13, 16], [[16, 17, 20], [13, 15, 17]]⟩,
  ⟨[(5, 8)], 1, [9, 10], [[9, 10, 39]]⟩,
  ⟨[(0, 8)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(0, 8), (2, 9)], 2, [8, 11], [[8, 9, 12], [11, 12, 14]]⟩,
  ⟨[(0, 1), (3, 8), (4, 9), (5, 7), (6, 7), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[537471305, 600393, 8726857, 585, 69544265, 35145, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [23], [], [3], [], [], [2, 3], [], [0], [], [0, 1], [], [], [6], [], [], [5, 6], [], [12], [], [], [15], [], [19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [], [12, 13, 14], [0, 1, 5, 6, 7, 9, 10, 11], [12, 13, 14, 15, 16, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13], [0, 1, 5, 6, 7, 9, 10], [5, 6, 10], [15, 18], [0, 1, 7], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23], [22, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0311


open D0311
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0311
namespace Bench.D0312
namespace D0312
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 15), (1, 18), (2, 3), (2, 13), (2, 15), (3, 4), (3, 13), (4, 5), (4, 12), (4, 13), (5, 6), (5, 12), (5, 16), (6, 7), (6, 16), (6, 17), (7, 8), (7, 17), (8, 9), (8, 14), (8, 17), (9, 10), (9, 14), (10, 14), (10, 18), (11, 12), (11, 14), (11, 15), (11, 16), (11, 17), (12, 13), (12, 15), (12, 16), (13, 15), (14, 15), (14, 17), (14, 18), (15, 18), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [34, 35, 37], [[34, 35, 37]]⟩,
  ⟨[(0, 2)], 1, [12, 13], [[12, 13, 34]]⟩,
  ⟨[(0, 3)], 1, [7, 8], [[7, 8, 37]]⟩,
  ⟨[(0, 4)], 2, [6, 9], [[6, 7, 10], [9, 10, 13]]⟩,
  ⟨[(2, 4)], 1, [11, 15], [[11, 12, 15]]⟩,
  ⟨[], 1, [16, 36], [[15, 16, 36]]⟩,
  ⟨[(1, 5)], 2, [31, 32], [[29, 32, 36], [29, 31, 35]]⟩,
  ⟨[], 1, [33, 42], [[32, 33, 42]]⟩,
  ⟨[(5, 7)], 2, [38, 39], [[30, 33, 39], [30, 31, 38]]⟩,
  ⟨[(6, 7)], 1, [40, 41], [[38, 40, 41]]⟩,
  ⟨[(0, 7)], 2, [3, 5], [[4, 5, 41], [3, 4, 8]]⟩,
  ⟨[(0, 8)], 1, [27, 28], [[27, 28, 40]]⟩,
  ⟨[], 1, [2], [[1, 2, 28]]⟩,
  ⟨[(0, 8)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(1, 7), (5, 8)], 2, [14, 19], [[18, 19, 42], [14, 16, 18]]⟩,
  ⟨[(6, 8)], 1, [23, 24], [[23, 24, 39]]⟩,
  ⟨[(0, 9)], 2, [22, 25], [[22, 23, 26], [25, 26, 27]]⟩,
  ⟨[(0, 8), (6, 9)], 2, [17, 20], [[20, 21, 24], [17, 19, 21]]⟩,
  ⟨[(0, 5), (2, 3), (5, 7), (6, 8), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[536875593, 4681, 137, 9587273, 17, 68169, 543305, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [7], [], [], [11], [], [20], [], [], [20, 21], [], [19], [], [], [6], [], [], [1], [], [], [0, 1], [], [2], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [0, 1, 4, 5, 6, 13, 15, 16, 18, 19], [11, 17, 20, 21, 22, 23, 24], [16, 18, 19], [5, 6, 15, 16, 18, 19], [20, 21, 23], [11, 20, 21, 22, 23, 24], [18, 19], [11, 22], [0, 1, 4, 5, 6, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 4], [0, 1, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [7, 10], [5, 6]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0312


open D0312
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0312
namespace Bench.D0313
namespace D0313
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 17), (1, 18), (2, 3), (2, 13), (2, 17), (3, 4), (3, 13), (4, 5), (4, 13), (4, 14), (5, 6), (5, 14), (5, 15), (6, 7), (6, 15), (7, 8), (7, 15), (7, 16), (8, 9), (8, 16), (9, 10), (9, 12), (9, 16), (10, 12), (10, 18), (11, 12), (11, 13), (11, 14), (11, 15), (11, 17), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 17), (14, 15), (15, 16), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [31, 32, 40], [[31, 32, 40]]⟩,
  ⟨[(0, 2)], 1, [30, 38], [[30, 31, 38]]⟩,
  ⟨[(1, 3)], 1, [29, 34], [[29, 32, 34]]⟩,
  ⟨[(2, 4)], 2, [36, 39], [[29, 33, 36], [30, 33, 39]]⟩,
  ⟨[(0, 4)], 1, [15, 16], [[15, 16, 40]]⟩,
  ⟨[(1, 5)], 2, [11, 12], [[11, 13, 15], [12, 13, 38]]⟩,
  ⟨[(0, 5)], 1, [7, 8], [[7, 8, 39]]⟩,
  ⟨[], 1, [3, 4], [[3, 4, 8]]⟩,
  ⟨[(3, 6)], 2, [5, 37], [[4, 5, 42], [36, 37, 42]]⟩,
  ⟨[(0, 6), (5, 7)], 2, [6, 9], [[6, 7, 10], [9, 10, 12]]⟩,
  ⟨[(5, 7)], 1, [27, 28], [[27, 28, 37]]⟩,
  ⟨[], 1, [2], [[1, 2, 28]]⟩,
  ⟨[(0, 7)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(2, 7)], 1, [35, 41], [[34, 35, 41]]⟩,
  ⟨[(0, 8)], 2, [24, 26], [[25, 26, 35], [24, 25, 27]]⟩,
  ⟨[], 1, [22, 23], [[22, 23, 26]]⟩,
  ⟨[(0, 8)], 2, [19, 20], [[20, 21, 41], [19, 21, 23]]⟩,
  ⟨[(1, 8)], 2, [14, 17], [[14, 16, 18], [17, 18, 20]]⟩,
  ⟨[(0, 2), (1, 3), (2, 6), (3, 5), (5, 8), (6, 9), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[575294025, 38423113, 137, 8777, 68169, 2247241, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [8], [], [], [15], [], [11], [], [11, 12], [], [], [17], [], [], [0], [], [0, 1], [], [], [3], [], [], [3, 4], [6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [0, 1, 2, 3, 4, 5, 7, 11, 12, 17, 18, 19, 22, 23, 24], [0, 1, 2, 3, 4, 5, 7, 17, 19, 22, 24], [0, 1, 2, 3, 4, 5, 7, 22], [0, 1, 2, 3, 4, 5, 7, 11, 12, 15, 16, 17, 18, 19, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 7], [3, 4, 5], [0, 1, 2, 3, 4, 5, 7, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [11, 12, 18], [15, 16], [17, 19], [0, 1, 2], [8, 13]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0313


open D0313
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0313
namespace Bench.D0349
namespace D0349
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 19), (1, 2), (1, 13), (1, 14), (1, 19), (2, 3), (2, 14), (2, 16), (3, 4), (3, 12), (3, 16), (4, 5), (4, 12), (5, 6), (5, 12), (5, 17), (6, 7), (6, 17), (7, 8), (7, 11), (7, 17), (8, 9), (8, 11), (8, 18), (9, 10), (9, 18), (10, 18), (10, 19), (11, 12), (11, 13), (11, 15), (11, 17), (11, 18), (12, 15), (12, 16), (12, 17), (13, 14), (13, 15), (13, 18), (13, 19), (14, 15), (14, 16), (15, 16), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 29], [[1, 2, 29]]⟩,
  ⟨[(0, 1)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[], 1, [4, 41], [[4, 6, 41]]⟩,
  ⟨[(0, 2)], 2, [28, 40], [[28, 29, 45], [40, 41, 45]]⟩,
  ⟨[(0, 3)], 1, [5, 38], [[4, 5, 38]]⟩,
  ⟨[(0, 4)], 1, [31, 34], [[31, 34, 40]]⟩,
  ⟨[(0, 5)], 2, [32, 42], [[31, 32, 39], [38, 39, 42]]⟩,
  ⟨[], 1, [43, 44], [[42, 43, 44]]⟩,
  ⟨[(3, 6)], 2, [3, 9], [[8, 9, 43], [3, 5, 8]]⟩,
  ⟨[], 1, [7, 12], [[7, 9, 12]]⟩,
  ⟨[(3, 6)], 2, [11, 35], [[11, 12, 36], [35, 36, 44]]⟩,
  ⟨[(2, 7)], 1, [26, 27], [[26, 27, 28]]⟩,
  ⟨[(0, 7)], 2, [23, 24], [[23, 25, 27], [24, 25, 34]]⟩,
  ⟨[(2, 7), (4, 8)], 2, [30], [[30, 32, 35]]⟩,
  ⟨[], 1, [33, 37], [[30, 33, 37]]⟩,
  ⟨[(4, 8)], 2, [20, 22], [[21, 22, 33], [20, 21, 24]]⟩,
  ⟨[(6, 8)], 1, [10, 14], [[10, 11, 14]]⟩,
  ⟨[(4, 8)], 2, [13, 17], [[16, 17, 37], [13, 14, 16]]⟩,
  ⟨[(6, 8)], 2, [15, 18], [[15, 17, 19], [18, 19, 22]]⟩,
  ⟨[(0, 1), (1, 5), (2, 3), (3, 4), (4, 6), (5, 8), (6, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2401417, 2185, 17, 33, 4297368713, 521, 140425, 34907273, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [], [], [25], [], [16], [], [], [], [14], [], [4], [], [3, 4], [], [], [0], [], [], [0, 1], [], [6], [], [], [9], [9, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5, 7], [0, 1, 2, 3, 4, 5, 7, 8, 12, 13, 14, 15, 16, 17, 18, 19, 21], [], [0, 1, 5], [6, 10], [0, 1, 2, 3, 4, 5, 7, 8], [12, 14], [2, 3, 4], [21], [0, 1, 2, 3, 4, 5, 7, 8, 12, 13, 14, 15, 16, 17, 19, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [24, 25], [0, 1, 2, 3, 4, 5, 7, 8, 12, 13, 14, 15, 16, 17], [15, 16], [0, 1, 2, 3, 4, 5, 7, 8, 12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0349


open D0349
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0349
namespace Bench.D0350
namespace D0350
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 12), (1, 2), (1, 12), (1, 16), (2, 3), (2, 16), (3, 4), (3, 14), (3, 16), (3, 17), (4, 5), (4, 14), (5, 6), (5, 14), (5, 15), (6, 7), (6, 15), (7, 8), (7, 13), (7, 15), (7, 19), (8, 9), (8, 11), (8, 13), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12), (11, 13), (11, 18), (12, 16), (12, 17), (12, 18), (13, 18), (13, 19), (14, 15), (14, 17), (15, 17), (15, 19), (16, 17), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 29], [[1, 2, 29]]⟩,
  ⟨[], 1, [28, 30], [[28, 29, 30]]⟩,
  ⟨[], 1, [32, 35], [[30, 32, 35]]⟩,
  ⟨[], 1, [34, 43], [[34, 35, 43]]⟩,
  ⟨[(3, 4)], 1, [33, 42], [[33, 34, 42]]⟩,
  ⟨[(0, 5)], 2, [0, 5], [[4, 5, 33], [0, 2, 4]]⟩,
  ⟨[(2, 5)], 1, [31, 36], [[31, 32, 36]]⟩,
  ⟨[(3, 5)], 2, [37, 44], [[36, 37, 45], [43, 44, 45]]⟩,
  ⟨[(3, 6)], 1, [24, 25], [[24, 25, 31]]⟩,
  ⟨[(5, 6)], 2, [19, 22], [[19, 20, 25], [20, 22, 37]]⟩,
  ⟨[(3, 6)], 2, [21, 40], [[40, 41, 44], [21, 22, 41]]⟩,
  ⟨[(1, 6), (5, 7)], 2, [23, 26], [[23, 24, 27], [26, 27, 28]]⟩,
  ⟨[(0, 7)], 1, [10, 11], [[10, 11, 42]]⟩,
  ⟨[(5, 7)], 2, [9, 38], [[38, 39, 40], [9, 11, 39]]⟩,
  ⟨[(2, 7), (5, 8)], 2, [3, 6], [[3, 5, 7], [6, 7, 10]]⟩,
  ⟨[(5, 8)], 1, [15, 16], [[15, 16, 38]]⟩,
  ⟨[(2, 9)], 2, [8, 12], [[12, 13, 15], [8, 9, 13]]⟩,
  ⟨[(1, 8), (2, 9)], 2, [14, 17], [[17, 18, 21], [14, 16, 18]]⟩,
  ⟨[(0, 4), (1, 7), (2, 5), (3, 7), (4, 5), (5, 8), (6, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17453385, 4, 1200457, 585, 69961, 33, 2121, 4312420681, 4346185],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [21], [], [], [5], [], [], [5, 6], [], [], [3], [], [2, 3], [], [], [1], [], [], [0, 1], [], [], [], [14], [], [10], [10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [14, 16], [], [20, 21], [5, 6, 9, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [14, 16, 19], [15], [2, 3, 4], [8], [2, 3, 4, 7, 8], [0, 1, 13], [5, 6, 9], [0, 1, 2, 3, 4, 7, 8, 12, 13, 14, 15, 16, 17, 18, 19], [0, 1, 2, 3, 4, 7, 8, 12, 13], [14, 15, 16, 17, 19]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0350


open D0350
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0350
namespace Bench.D0351
namespace D0351
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 15), (1, 2), (1, 15), (1, 19), (2, 3), (2, 17), (2, 19), (3, 4), (3, 16), (3, 17), (4, 5), (4, 16), (5, 6), (5, 12), (5, 13), (5, 16), (6, 7), (6, 12), (7, 8), (7, 11), (7, 12), (8, 9), (8, 11), (9, 10), (9, 11), (9, 14), (10, 14), (10, 15), (11, 12), (11, 13), (11, 14), (12, 13), (13, 14), (13, 15), (13, 16), (13, 18), (14, 15), (15, 18), (15, 19), (16, 17), (16, 18), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [39, 40, 45], [[39, 40, 45]]⟩,
  ⟨[(1, 2)], 1, [4, 5], [[4, 5, 40]]⟩,
  ⟨[(1, 3)], 1, [43, 44], [[43, 44, 45]]⟩,
  ⟨[(1, 3)], 2, [3, 7], [[7, 8, 44], [3, 5, 8]]⟩,
  ⟨[(1, 4)], 1, [41, 42], [[41, 42, 43]]⟩,
  ⟨[(0, 4)], 2, [35, 36], [[36, 37, 42], [35, 37, 39]]⟩,
  ⟨[(4, 5)], 1, [34, 38], [[34, 35, 38]]⟩,
  ⟨[], 1, [28, 29], [[28, 29, 38]]⟩,
  ⟨[], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(2, 6)], 2, [0], [[0, 2, 4]]⟩,
  ⟨[(0, 5), (1, 6)], 2, [6, 10], [[10, 11, 41], [6, 7, 11]]⟩,
  ⟨[(0, 6)], 1, [31, 32], [[31, 32, 34]]⟩,
  ⟨[(2, 6)], 2, [25, 26], [[26, 27, 32], [25, 27, 28]]⟩,
  ⟨[(4, 7)], 1, [16, 17], [[16, 17, 36]]⟩,
  ⟨[(0, 7)], 2, [9, 12], [[12, 13, 17], [9, 10, 13]]⟩,
  ⟨[(0, 7), (2, 8)], 2, [15, 30], [[30, 31, 33], [15, 16, 33]]⟩,
  ⟨[], 1, [21, 22], [[21, 22, 30]]⟩,
  ⟨[(4, 9)], 2, [20, 23], [[20, 21, 24], [23, 24, 26]]⟩,
  ⟨[(4, 8), (7, 9)], 2, [14, 18], [[18, 19, 22], [14, 15, 19]]⟩,
  ⟨[(0, 1), (1, 3), (2, 5), (4, 5), (5, 8), (6, 9), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2380361, 37449, 70217, 143938121, 4, 1097, 137, 137439023689, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [15], [], [], [], [23], [], [], [14], [], [8], [], [], [], [7, 8], [], [1], [], [], [0, 1], [], [2], [], [2, 3], [], [11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 4], [0, 1, 4, 5, 6], [2, 3, 10], [6], [0, 1, 2, 3, 4, 5, 6, 10, 12], [7, 8, 9, 13, 14, 15, 19, 20, 21, 22, 23, 24, 25, 26], [7, 8, 9], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26], [7, 8, 9, 13, 14, 15, 19, 21, 22, 23, 24, 25, 26], [15, 25], [13, 14], [7, 8, 9, 19], [7, 8, 9, 13, 14, 19, 21], [22, 23], [7, 8, 9, 13, 14, 19, 21, 22, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0351


open D0351
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0351
noncomputable def D0152seed1_0 := weave 16 Bench.D0152.init Bench.D0308.init
noncomputable def D0152seed1_1 := weave 16 Bench.D0311.init Bench.D0312.init
noncomputable def D0152seed1_2 := weave 16 Bench.D0313.init Bench.D0349.init
noncomputable def D0152seed1_3 := weave 16 Bench.D0350.init Bench.D0351.init
noncomputable def D0152seed2_0 := weave 17 D0152seed1_0 D0152seed1_1
noncomputable def D0152seed2_1 := weave 17 D0152seed1_2 D0152seed1_3
noncomputable def D0152seed3_0 := weave 18 D0152seed2_0 D0152seed2_1
theorem D0152v0 : Verified Wide11x3.dims Wide11x3.wires D0152seed3_0 0 D0152seed3_0 := start _ _ _
theorem D0152ck6 : checkChunk Wide11x3.dims Wide11x3.wires (validMask Wide11x3.dims) 6 D0152seed3_0 = true := by decide +kernel
theorem D0152v6 : Verified Wide11x3.dims Wide11x3.wires D0152seed3_0 6 (validMask Wide11x3.dims) := chunk_verified (n:=6) Wide11x3.good Wide11x3.perm D0152v0 D0152ck6
theorem D0152split3_0 : Full Wide11x2.dims Wide11x2.wires D0152seed2_0 6 ∧ Full Wide11x2.dims Wide11x2.wires D0152seed2_1 6 :=
  split_batch (n:=18) Wide11x2.good Wide11x3.good Wide11x3.mapped rfl D0152v6
theorem D0152split2_0 : Full Wide11x1.dims Wide11x1.wires D0152seed1_0 6 ∧ Full Wide11x1.dims Wide11x1.wires D0152seed1_1 6 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D0152split3_0.1
theorem D0152split2_1 : Full Wide11x1.dims Wide11x1.wires D0152seed1_2 6 ∧ Full Wide11x1.dims Wide11x1.wires D0152seed1_3 6 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D0152split3_0.2
theorem D0152split1_0 : Full gs net Bench.D0152.init 6 ∧ Full gs net Bench.D0308.init 6 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0152split2_0.1
theorem D0152split1_1 : Full gs net Bench.D0311.init 6 ∧ Full gs net Bench.D0312.init 6 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0152split2_0.2
theorem D0152split1_2 : Full gs net Bench.D0313.init 6 ∧ Full gs net Bench.D0349.init 6 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0152split2_1.1
theorem D0152split1_3 : Full gs net Bench.D0350.init 6 ∧ Full gs net Bench.D0351.init 6 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0152split2_1.2
theorem Bench.D0152.result : Certified Bench.D0152.D0152.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0152.program_ok routing D0152split1_0.1
#print axioms Bench.D0152.result
theorem Bench.D0308.result : Certified Bench.D0308.D0308.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0308.program_ok routing D0152split1_0.2
#print axioms Bench.D0308.result
theorem Bench.D0311.result : Certified Bench.D0311.D0311.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0311.program_ok routing D0152split1_1.1
#print axioms Bench.D0311.result
theorem Bench.D0312.result : Certified Bench.D0312.D0312.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0312.program_ok routing D0152split1_1.2
#print axioms Bench.D0312.result
theorem Bench.D0313.result : Certified Bench.D0313.D0313.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0313.program_ok routing D0152split1_2.1
#print axioms Bench.D0313.result
theorem Bench.D0349.result : Certified Bench.D0349.D0349.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0349.program_ok routing D0152split1_2.2
#print axioms Bench.D0349.result
theorem Bench.D0350.result : Certified Bench.D0350.D0350.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0350.program_ok routing D0152split1_3.1
#print axioms Bench.D0350.result
theorem Bench.D0351.result : Certified Bench.D0351.D0351.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0351.program_ok routing D0152split1_3.2
#print axioms Bench.D0351.result
