import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D3133
namespace D3133
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 19), (0, 20), (1, 2), (1, 20), (2, 3), (2, 12), (2, 14), (2, 20), (3, 4), (3, 14), (3, 16), (4, 5), (4, 16), (5, 6), (5, 15), (5, 16), (6, 7), (6, 13), (6, 15), (7, 8), (7, 13), (8, 9), (8, 13), (8, 17), (9, 10), (9, 17), (10, 11), (10, 17), (10, 18), (11, 18), (11, 19), (12, 13), (12, 14), (12, 17), (12, 18), (12, 19), (12, 20), (13, 14), (13, 15), (13, 17), (14, 15), (14, 16), (15, 16), (17, 18), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[], 1, [31, 46], [[31, 32, 46]]⟩,
  ⟨[], 1, [36, 37], [[36, 37, 46]]⟩,
  ⟨[(0, 2)], 2, [3, 38], [[37, 38, 47], [2, 3, 47]]⟩,
  ⟨[], 1, [7, 9], [[7, 9, 38]]⟩,
  ⟨[(2, 3)], 2, [0, 4], [[0, 3, 5], [4, 5, 9]]⟩,
  ⟨[(2, 4)], 1, [8, 34], [[7, 8, 34]]⟩,
  ⟨[(0, 5)], 1, [35, 45], [[35, 36, 45]]⟩,
  ⟨[(0, 6)], 2, [39, 41], [[33, 34, 39], [33, 35, 41]]⟩,
  ⟨[(0, 5), (1, 6)], 2, [28, 29], [[28, 30, 31], [29, 30, 45]]⟩,
  ⟨[(0, 6)], 1, [40, 42], [[39, 40, 42]]⟩,
  ⟨[(6, 7)], 1, [19, 20], [[19, 20, 40]]⟩,
  ⟨[(6, 8)], 1, [43, 44], [[42, 43, 44]]⟩,
  ⟨[(6, 8)], 2, [15, 17], [[15, 16, 20], [16, 17, 44]]⟩,
  ⟨[(4, 8), (6, 9)], 2, [6, 12], [[11, 12, 43], [6, 8, 11]]⟩,
  ⟨[(7, 9)], 1, [18, 22], [[18, 19, 22]]⟩,
  ⟨[(1, 9)], 2, [21, 25], [[24, 25, 41], [21, 22, 24]]⟩,
  ⟨[(0, 9)], 2, [23, 26], [[23, 25, 27], [26, 27, 29]]⟩,
  ⟨[(6, 9), (7, 10)], 2, [10, 13], [[10, 12, 14], [13, 14, 17]]⟩,
  ⟨[(0, 3), (1, 2), (2, 8), (3, 9), (4, 10), (5, 10), (6, 8), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[145, 566353, 273, 74833, 4177, 35955793, 1151640657, 4, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [20], [], [], [], [20, 21], [], [8], [], [], [0], [], [], [0, 1], [], [], [9], [], [6], [], [5, 6], [], [], [2], [], [2, 3], [], [14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 7, 8, 9, 10, 11, 12, 13, 16, 19], [19], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19], [20, 21, 22, 23, 24], [20, 21, 22], [0, 1, 7, 8, 9, 10, 11, 12, 13], [9, 12], [4, 5, 6], [0, 1, 7, 8, 10, 11], [7, 8], [0, 1, 10], [2, 3, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3133


open D3133
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3133
namespace Bench.D3134
namespace D3134
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 17), (0, 19), (1, 2), (1, 12), (1, 17), (2, 3), (2, 12), (2, 16), (3, 4), (3, 16), (4, 5), (4, 13), (4, 16), (5, 6), (5, 13), (6, 7), (6, 13), (6, 15), (7, 8), (7, 15), (8, 9), (8, 14), (8, 15), (8, 18), (8, 20), (9, 10), (9, 20), (10, 11), (10, 19), (10, 20), (11, 19), (12, 13), (12, 14), (12, 16), (12, 17), (12, 18), (13, 14), (13, 15), (13, 16), (14, 15), (14, 18), (17, 18), (17, 19), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 32], [[1, 3, 32]]⟩,
  ⟨[(0, 1)], 1, [2, 44], [[2, 3, 44]]⟩,
  ⟨[(0, 2)], 1, [29, 30], [[29, 30, 32]]⟩,
  ⟨[(0, 3)], 1, [43, 45], [[43, 44, 45]]⟩,
  ⟨[(0, 3)], 2, [31, 46], [[30, 31, 47], [45, 46, 47]]⟩,
  ⟨[], 1, [25, 26], [[25, 26, 46]]⟩,
  ⟨[(4, 5)], 1, [23, 42], [[23, 25, 42]]⟩,
  ⟨[(0, 5)], 2, [34, 36], [[34, 37, 42], [36, 37, 43]]⟩,
  ⟨[(1, 5)], 2, [0, 5], [[5, 6, 36], [0, 2, 6]]⟩,
  ⟨[(3, 5), (4, 6)], 2, [22, 27], [[22, 26, 28], [27, 28, 31]]⟩,
  ⟨[(0, 6)], 1, [24, 41], [[23, 24, 41]]⟩,
  ⟨[(1, 6)], 2, [33, 39], [[38, 39, 41], [33, 34, 38]]⟩,
  ⟨[(4, 7)], 1, [4, 8], [[4, 5, 8]]⟩,
  ⟨[(6, 7)], 2, [9, 40], [[33, 35, 40], [8, 9, 35]]⟩,
  ⟨[(7, 8)], 1, [7, 11], [[7, 9, 11]]⟩,
  ⟨[(7, 8)], 2, [10, 13], [[10, 11, 14], [13, 14, 40]]⟩,
  ⟨[(4, 9)], 1, [18, 19], [[18, 19, 39]]⟩,
  ⟨[(4, 10)], 2, [12, 15], [[12, 13, 16], [15, 16, 18]]⟩,
  ⟨[(1, 9), (4, 10)], 2, [17, 20], [[20, 21, 24], [17, 19, 21]]⟩,
  ⟨[(0, 3), (1, 6), (2, 7), (3, 8), (4, 6), (5, 6), (6, 9), (7, 10), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[33, 9361, 9606289, 562321, 529, 4, 34772113, 8, 68326545],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [17], [], [10], [], [], [7], [], [], [5, 7], [], [2], [], [2, 3], [], [], [1], [], [], [0, 1], [], [], [], [14], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26], [14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [5, 6, 7, 8, 9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [9, 10], [16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 20], [0, 1, 2, 3, 4, 11, 13], [2, 3, 4], [5, 6, 7], [0, 1, 13], [20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20], [26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 24, 26], [21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 23, 24, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3134


open D3134
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3134
namespace Bench.D3189
namespace D3189
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 15), (0, 17), (1, 2), (1, 12), (1, 15), (2, 3), (2, 12), (3, 4), (3, 12), (3, 18), (4, 5), (4, 18), (5, 6), (5, 18), (5, 19), (6, 7), (6, 19), (7, 8), (7, 19), (7, 20), (8, 9), (8, 20), (9, 10), (9, 13), (9, 16), (9, 20), (10, 11), (10, 16), (11, 16), (11, 17), (12, 13), (12, 14), (12, 15), (12, 18), (13, 14), (13, 16), (13, 18), (13, 19), (13, 20), (14, 15), (14, 16), (14, 17), (15, 17), (16, 17), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [36, 37, 42], [[36, 37, 42]]⟩,
  ⟨[(0, 2)], 1, [32, 33], [[32, 33, 36]]⟩,
  ⟨[], 1, [34, 41], [[33, 34, 41]]⟩,
  ⟨[(0, 3)], 2, [44, 45], [[42, 43, 45], [41, 43, 44]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 45]]⟩,
  ⟨[], 1, [3], [[1, 3, 31]]⟩,
  ⟨[(3, 4)], 2, [2], [[2, 3, 44]]⟩,
  ⟨[(0, 3)], 2, [0, 5], [[5, 6, 34], [0, 2, 6]]⟩,
  ⟨[(1, 4)], 1, [25, 26], [[25, 26, 37]]⟩,
  ⟨[(0, 4)], 2, [24, 28], [[24, 26, 29], [28, 29, 30]]⟩,
  ⟨[(2, 5)], 1, [35, 38], [[32, 35, 38]]⟩,
  ⟨[], 1, [39, 46], [[38, 39, 46]]⟩,
  ⟨[(0, 7)], 2, [27, 47], [[25, 27, 40], [39, 40, 47]]⟩,
  ⟨[(1, 7)], 1, [4, 8], [[4, 5, 8]]⟩,
  ⟨[(5, 7)], 2, [7, 11], [[7, 8, 10], [10, 11, 35]]⟩,
  ⟨[], 1, [9, 13], [[9, 11, 13]]⟩,
  ⟨[(0, 8)], 2, [12, 16], [[15, 16, 46], [12, 13, 15]]⟩,
  ⟨[(1, 9)], 1, [20, 21], [[20, 21, 47]]⟩,
  ⟨[(6, 9)], 2, [19, 22], [[19, 21, 23], [22, 23, 27]]⟩,
  ⟨[(1, 9), (6, 10)], 2, [14, 17], [[17, 18, 20], [14, 16, 18]]⟩,
  ⟨[(0, 3), (1, 5), (2, 7), (4, 8), (5, 9), (6, 10), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[33, 38425233, 8589934625, 4, 71979665, 8, 2193, 70289, 2249361],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [19], [], [10], [], [8, 10], [], [], [7], [], [6, 7], [], [], [1], [], [0, 1], [], [], [2], [], [], [], [2, 3], [], [15], [15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [], [18, 19], [8, 9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 26], [17], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13], [0, 1, 2, 3, 4, 11, 12], [2, 3, 11], [18, 19, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 26, 27], [18, 19, 20, 24, 25], [20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 23, 24, 25, 26, 27], [5, 6, 7], [0, 1, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3189


open D3189
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3189
namespace Bench.D3888
namespace D3888
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 13), (0, 19), (1, 2), (1, 19), (2, 3), (2, 19), (2, 20), (3, 4), (3, 20), (4, 5), (4, 12), (4, 20), (5, 6), (5, 12), (5, 16), (6, 7), (6, 16), (6, 17), (6, 18), (7, 8), (7, 18), (8, 9), (8, 14), (8, 18), (9, 10), (9, 14), (10, 11), (10, 13), (10, 14), (11, 13), (12, 13), (12, 15), (12, 16), (12, 19), (12, 20), (13, 14), (13, 15), (13, 19), (14, 15), (14, 17), (14, 18), (15, 16), (15, 17), (16, 17), (17, 18), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [3, 39], [[2, 3, 39]]⟩,
  ⟨[], 1, [32, 35], [[32, 35, 39]]⟩,
  ⟨[(2, 3)], 1, [33, 38], [[32, 33, 38]]⟩,
  ⟨[], 1, [37, 40], [[37, 38, 40]]⟩,
  ⟨[(0, 5)], 2, [28, 30], [[28, 29, 31], [29, 30, 37]]⟩,
  ⟨[(3, 5)], 1, [34, 43], [[33, 34, 43]]⟩,
  ⟨[(0, 5)], 2, [41, 45], [[43, 44, 45], [40, 41, 44]]⟩,
  ⟨[], 1, [18, 19], [[18, 19, 45]]⟩,
  ⟨[(5, 6)], 2, [20, 42], [[19, 20, 46], [41, 42, 46]]⟩,
  ⟨[(0, 6), (5, 7)], 2, [14, 15], [[15, 16, 34], [14, 16, 18]]⟩,
  ⟨[], 1, [11, 12], [[11, 12, 15]]⟩,
  ⟨[(2, 7)], 2, [13, 47], [[35, 36, 47], [12, 13, 36]]⟩,
  ⟨[(0, 8)], 1, [17, 22], [[17, 20, 22]]⟩,
  ⟨[(5, 8)], 2, [21, 24], [[21, 22, 25], [24, 25, 42]]⟩,
  ⟨[(3, 8)], 2, [23, 26], [[26, 27, 30], [23, 24, 27]]⟩,
  ⟨[(0, 9)], 1, [7, 8], [[7, 8, 47]]⟩,
  ⟨[(7, 9)], 2, [6, 9], [[6, 8, 10], [9, 10, 13]]⟩,
  ⟨[(1, 9), (7, 10)], 2, [0, 4], [[4, 5, 7], [0, 3, 5]]⟩,
  ⟨[(0, 9), (1, 10), (2, 10), (3, 7), (4, 10), (5, 6)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4689, 4, 19024465, 8589939281, 68177, 543313, 1067601, 8, 273],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [1], [], [0, 1], [], [], [2], [], [], [2, 3], [], [12], [], [], [14], [], [], [], [9], [], [], [7, 9], [], [6], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 10, 11, 25, 26], [], [12, 13], [0, 1, 2, 3, 4, 10, 11], [2, 3, 11], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26], [0, 1, 2, 3, 4, 10, 11, 24, 25, 26], [26], [7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20], [7, 8, 9, 15, 16], [7, 8, 9], [12, 13, 20], [12, 13, 14, 17, 18, 20], [14, 17], [15], [0, 1, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3888


open D3888
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3888
namespace Bench.D3889
namespace D3889
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 14), (0, 16), (1, 2), (1, 14), (2, 3), (2, 13), (2, 14), (3, 4), (3, 13), (4, 5), (4, 13), (4, 20), (5, 6), (5, 20), (6, 7), (6, 18), (6, 20), (7, 8), (7, 12), (7, 18), (8, 9), (8, 12), (8, 19), (9, 10), (9, 19), (10, 11), (10, 17), (10, 19), (11, 16), (11, 17), (12, 13), (12, 14), (12, 15), (12, 18), (12, 19), (13, 14), (13, 18), (13, 20), (14, 15), (14, 16), (15, 16), (15, 17), (15, 19), (16, 17), (17, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 34, 40], [[33, 34, 40]]⟩,
  ⟨[(1, 2)], 1, [36, 44], [[34, 36, 44]]⟩,
  ⟨[(1, 3)], 1, [41, 42], [[40, 41, 42]]⟩,
  ⟨[(1, 3)], 2, [45, 46], [[42, 43, 45], [43, 44, 46]]⟩,
  ⟨[(2, 4)], 1, [23, 24], [[23, 24, 36]]⟩,
  ⟨[(4, 5)], 1, [19, 20], [[19, 20, 23]]⟩,
  ⟨[], 1, [21, 35], [[20, 21, 35]]⟩,
  ⟨[(0, 6)], 2, [37, 38], [[32, 35, 38], [32, 33, 37]]⟩,
  ⟨[(3, 7)], 1, [30, 31], [[30, 31, 45]]⟩,
  ⟨[(7, 8)], 1, [3], [[1, 3, 30]]⟩,
  ⟨[(1, 7)], 2, [2], [[2, 3, 41]]⟩,
  ⟨[(1, 6), (2, 7)], 2, [27, 29], [[28, 29, 46], [27, 28, 31]]⟩,
  ⟨[(3, 7)], 1, [39, 47], [[38, 39, 47]]⟩,
  ⟨[(0, 7)], 2, [16, 18], [[17, 18, 47], [16, 17, 21]]⟩,
  ⟨[(3, 7), (4, 8)], 2, [22, 25], [[22, 24, 26], [25, 26, 29]]⟩,
  ⟨[(2, 8)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(1, 8)], 2, [4, 7], [[4, 5, 8], [7, 8, 37]]⟩,
  ⟨[(4, 9)], 1, [14, 15], [[14, 15, 18]]⟩,
  ⟨[(0, 9)], 2, [11, 12], [[11, 13, 15], [12, 13, 39]]⟩,
  ⟨[(4, 9)], 2, [6, 9], [[9, 10, 12], [6, 7, 10]]⟩,
  ⟨[(0, 1), (1, 8), (2, 9), (3, 10), (5, 8), (6, 10), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1133137, 145, 4, 17181002321, 8, 306793041, 150097, 17386065, 8785],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [7], [], [], [5, 7], [], [1], [], [0, 1], [], [], [2], [], [], [2, 4], [], [], [11], [], [21], [], [], [8], [], [], [8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [14], [0, 1, 2, 3, 4, 10, 11, 12, 18, 20], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 18, 19, 20], [], [11, 20], [21, 22], [5, 6, 7], [0, 1, 2, 3, 4, 10, 12], [0, 1, 3], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 18, 19, 20, 27], [15], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 15, 18, 19, 20, 25, 27], [8, 9, 13, 21, 22, 24, 26], [21, 22, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [8, 9, 13], [2, 4, 10]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3889


open D3889
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3889
namespace Bench.D3890
namespace D3890
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 12), (0, 16), (1, 2), (1, 12), (2, 3), (2, 12), (2, 19), (3, 4), (3, 19), (4, 5), (4, 19), (4, 20), (5, 6), (5, 20), (6, 7), (6, 13), (6, 20), (7, 8), (7, 13), (7, 14), (8, 9), (8, 14), (9, 10), (9, 14), (9, 18), (10, 11), (10, 18), (11, 16), (11, 17), (11, 18), (12, 13), (12, 15), (12, 16), (12, 19), (13, 14), (13, 15), (13, 19), (13, 20), (14, 15), (14, 17), (14, 18), (15, 16), (15, 17), (16, 17), (17, 18), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 29], [[1, 3, 29]]⟩,
  ⟨[(0, 1)], 1, [2, 34], [[2, 3, 34]]⟩,
  ⟨[], 1, [33, 43], [[33, 34, 43]]⟩,
  ⟨[(0, 2)], 2, [30, 44], [[29, 30, 45], [43, 44, 45]]⟩,
  ⟨[], 1, [40, 41], [[40, 41, 44]]⟩,
  ⟨[(0, 4)], 2, [32, 36], [[32, 33, 37], [36, 37, 40]]⟩,
  ⟨[(0, 4)], 1, [42, 46], [[41, 42, 46]]⟩,
  ⟨[(4, 5)], 1, [25, 26], [[25, 26, 42]]⟩,
  ⟨[(0, 6)], 1, [20, 21], [[20, 21, 36]]⟩,
  ⟨[(5, 6)], 2, [19, 22], [[22, 23, 25], [19, 21, 23]]⟩,
  ⟨[(2, 6), (4, 7)], 2, [31], [[30, 31, 46]]⟩,
  ⟨[(0, 5)], 2, [24, 27], [[24, 26, 28], [27, 28, 31]]⟩,
  ⟨[(0, 6)], 1, [16, 17], [[16, 17, 20]]⟩,
  ⟨[], 1, [18, 39], [[17, 18, 39]]⟩,
  ⟨[(3, 7)], 2, [35, 47], [[38, 39, 47], [32, 35, 38]]⟩,
  ⟨[(3, 8)], 1, [14, 15], [[14, 15, 18]]⟩,
  ⟨[(3, 8)], 2, [11, 12], [[12, 13, 47], [11, 13, 15]]⟩,
  ⟨[(1, 9)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(7, 9)], 2, [4, 8], [[7, 8, 35], [4, 5, 7]]⟩,
  ⟨[(1, 9)], 2, [6, 9], [[9, 10, 12], [6, 8, 10]]⟩,
  ⟨[(0, 7), (2, 9), (3, 10), (4, 8), (5, 10), (7, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 150097, 2181713, 8589934596, 8, 1229539921, 71912017, 273, 8785],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [4], [], [3, 4], [], [], [1], [], [0, 1], [], [], [6], [], [], [6, 7], [], [11], [], [], [16], [], [15, 16], [], [], [12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [], [26], [2, 3, 4], [11, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 20], [0, 1, 5, 6, 7, 8, 10], [6, 7, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 20, 21], [12, 13, 14, 15, 16, 18, 19], [15, 16, 18], [25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26], [12, 13, 14], [0, 1, 5]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3890


open D3890
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3890
namespace Bench.D5071
namespace D5071
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 17), (1, 18), (1, 19), (2, 3), (2, 18), (3, 4), (3, 12), (3, 13), (3, 18), (4, 5), (4, 13), (5, 6), (5, 13), (5, 14), (6, 7), (6, 14), (6, 15), (7, 8), (7, 15), (8, 9), (8, 12), (8, 15), (8, 16), (9, 10), (9, 16), (9, 20), (10, 11), (10, 20), (11, 19), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (14, 15), (16, 17), (16, 19), (16, 20), (17, 18), (17, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [4, 6, 46], [[4, 6, 46]]⟩,
  ⟨[], 1, [42, 43], [[42, 43, 46]]⟩,
  ⟨[(0, 3)], 1, [5, 45], [[4, 5, 45]]⟩,
  ⟨[(2, 3)], 2, [37, 39], [[38, 39, 45], [37, 38, 42]]⟩,
  ⟨[(0, 4)], 1, [44, 47], [[43, 44, 47]]⟩,
  ⟨[(4, 5)], 1, [28, 29], [[28, 29, 44]]⟩,
  ⟨[], 1, [27, 31], [[27, 29, 31]]⟩,
  ⟨[(4, 6)], 2, [30, 32], [[30, 31, 33], [32, 33, 47]]⟩,
  ⟨[(0, 7)], 1, [10, 12], [[10, 12, 39]]⟩,
  ⟨[(2, 7)], 2, [3, 7], [[7, 8, 12], [3, 5, 8]]⟩,
  ⟨[(0, 8)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(1, 7)], 2, [0], [[0, 2, 6]]⟩,
  ⟨[(3, 6), (5, 7)], 2, [23, 24], [[23, 26, 28], [24, 26, 37]]⟩,
  ⟨[], 1, [25, 36], [[24, 25, 36]]⟩,
  ⟨[], 1, [35, 41], [[35, 36, 41]]⟩,
  ⟨[(2, 9)], 2, [11, 40], [[34, 35, 40], [10, 11, 34]]⟩,
  ⟨[], 1, [16, 17], [[16, 17, 40]]⟩,
  ⟨[(8, 10)], 2, [9, 13], [[9, 11, 14], [13, 14, 16]]⟩,
  ⟨[(2, 9), (8, 10)], 2, [15, 20], [[15, 17, 19], [19, 20, 41]]⟩,
  ⟨[(7, 9)], 2, [18, 21], [[18, 20, 22], [21, 22, 25]]⟩,
  ⟨[(0, 5), (2, 5), (3, 5), (4, 8), (5, 7), (6, 9), (7, 10), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1161, 2185, 139913, 1090185, 69509769, 17, 33, 4, 547660425],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [13], [], [16], [], [], [], [15, 16], [], [4], [], [4, 5], [], [], [2], [], [], [0], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 1], [], [], [11], [], [], [20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [18, 20], [8], [4, 5, 6, 7, 8], [2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12], [15, 16, 17, 23, 25], [15, 16, 17], [4, 5, 6], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 16, 17, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 23, 24, 25, 26, 27], [11, 21], [25], [13, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5071


open D5071
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5071
namespace Bench.D5072
namespace D5072
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 14), (0, 17), (0, 20), (1, 2), (1, 17), (2, 3), (2, 15), (2, 17), (3, 4), (3, 15), (4, 5), (4, 12), (4, 13), (4, 15), (5, 6), (5, 13), (5, 16), (6, 7), (6, 16), (7, 8), (7, 16), (7, 18), (8, 9), (8, 18), (8, 19), (9, 10), (9, 19), (10, 11), (10, 12), (10, 14), (10, 19), (11, 14), (12, 13), (12, 14), (12, 15), (12, 18), (12, 19), (12, 20), (13, 16), (13, 18), (14, 20), (15, 17), (15, 20), (16, 18), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 33], [[1, 2, 33]]⟩,
  ⟨[(0, 1)], 1, [4, 42], [[2, 4, 42]]⟩,
  ⟨[], 1, [35, 39], [[35, 39, 42]]⟩,
  ⟨[(0, 3)], 2, [29, 30], [[29, 31, 33], [30, 31, 35]]⟩,
  ⟨[(0, 3)], 1, [36, 44], [[36, 39, 44]]⟩,
  ⟨[(1, 3)], 2, [3, 43], [[43, 44, 46], [3, 4, 46]]⟩,
  ⟨[(0, 4)], 1, [32, 38], [[30, 32, 38]]⟩,
  ⟨[], 1, [37, 47], [[37, 38, 47]]⟩,
  ⟨[(5, 6)], 1, [34, 41], [[34, 37, 41]]⟩,
  ⟨[(1, 7)], 2, [14, 15], [[13, 14, 34], [13, 15, 36]]⟩,
  ⟨[(0, 7)], 1, [8, 9], [[8, 9, 43]]⟩,
  ⟨[(3, 7)], 2, [0, 5], [[5, 6, 9], [0, 3, 6]]⟩,
  ⟨[(0, 7), (3, 8)], 2, [7, 10], [[10, 11, 15], [7, 8, 11]]⟩,
  ⟨[(1, 8)], 1, [40, 45], [[40, 41, 45]]⟩,
  ⟨[(6, 9)], 2, [12, 18], [[17, 18, 40], [12, 14, 17]]⟩,
  ⟨[(5, 9)], 1, [25, 26], [[25, 26, 47]]⟩,
  ⟨[(4, 9)], 2, [24, 27], [[27, 28, 32], [24, 26, 28]]⟩,
  ⟨[(4, 9), (6, 10)], 2, [21, 22], [[21, 23, 25], [22, 23, 45]]⟩,
  ⟨[(5, 9)], 2, [16, 19], [[16, 18, 20], [19, 20, 22]]⟩,
  ⟨[(1, 3), (2, 7), (4, 8), (5, 9), (6, 10), (7, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9377, 17569, 4, 289, 267425, 8, 8983713, 69801121, 16],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [13], [], [], [12, 13], [], [11], [], [], [], [10, 11], [], [8], [], [], [0], [], [0, 1], [], [], [2], [], [], [5], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26], [4, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [15], [10, 11, 12, 13, 14, 16, 20, 21, 22, 25, 26], [10, 11, 16], [0, 1, 3, 7, 8, 9, 15, 17], [0, 1, 2, 3, 6, 7, 8, 9, 15, 17, 18], [10, 11, 12, 13, 14, 16, 20, 21, 22], [7, 8], [0, 1, 3, 7, 8, 9], [26], [12, 13, 14], [12, 13, 14, 20, 21], [0, 1, 3], [21], [2, 6]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5072


open D5072
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5072
noncomputable def D3133seed1_0 := weave 18 Bench.D3133.init Bench.D3134.init
noncomputable def D3133seed1_1 := weave 18 Bench.D3189.init Bench.D3888.init
noncomputable def D3133seed1_2 := weave 18 Bench.D3889.init Bench.D3890.init
noncomputable def D3133seed1_3 := weave 18 Bench.D5071.init Bench.D5072.init
noncomputable def D3133seed2_0 := weave 19 D3133seed1_0 D3133seed1_1
noncomputable def D3133seed2_1 := weave 19 D3133seed1_2 D3133seed1_3
noncomputable def D3133seed3_0 := weave 20 D3133seed2_0 D3133seed2_1
theorem D3133v0 : Verified Wide12x3.dims Wide12x3.wires D3133seed3_0 0 D3133seed3_0 := start _ _ _
theorem D3133ck9 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 9 D3133seed3_0 = true := by decide +kernel
theorem D3133v9 : Verified Wide12x3.dims Wide12x3.wires D3133seed3_0 9 (validMask Wide12x3.dims) := chunk_verified (n:=9) Wide12x3.good Wide12x3.perm D3133v0 D3133ck9
theorem D3133split3_0 : Full Wide12x2.dims Wide12x2.wires D3133seed2_0 9 ∧ Full Wide12x2.dims Wide12x2.wires D3133seed2_1 9 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D3133v9
theorem D3133split2_0 : Full Wide12x1.dims Wide12x1.wires D3133seed1_0 9 ∧ Full Wide12x1.dims Wide12x1.wires D3133seed1_1 9 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D3133split3_0.1
theorem D3133split2_1 : Full Wide12x1.dims Wide12x1.wires D3133seed1_2 9 ∧ Full Wide12x1.dims Wide12x1.wires D3133seed1_3 9 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D3133split3_0.2
theorem D3133split1_0 : Full gs net Bench.D3133.init 9 ∧ Full gs net Bench.D3134.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D3133split2_0.1
theorem D3133split1_1 : Full gs net Bench.D3189.init 9 ∧ Full gs net Bench.D3888.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D3133split2_0.2
theorem D3133split1_2 : Full gs net Bench.D3889.init 9 ∧ Full gs net Bench.D3890.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D3133split2_1.1
theorem D3133split1_3 : Full gs net Bench.D5071.init 9 ∧ Full gs net Bench.D5072.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D3133split2_1.2
theorem Bench.D3133.result : Certified Bench.D3133.D3133.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3133.program_ok routing D3133split1_0.1
#print axioms Bench.D3133.result
theorem Bench.D3134.result : Certified Bench.D3134.D3134.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3134.program_ok routing D3133split1_0.2
#print axioms Bench.D3134.result
theorem Bench.D3189.result : Certified Bench.D3189.D3189.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3189.program_ok routing D3133split1_1.1
#print axioms Bench.D3189.result
theorem Bench.D3888.result : Certified Bench.D3888.D3888.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3888.program_ok routing D3133split1_1.2
#print axioms Bench.D3888.result
theorem Bench.D3889.result : Certified Bench.D3889.D3889.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3889.program_ok routing D3133split1_2.1
#print axioms Bench.D3889.result
theorem Bench.D3890.result : Certified Bench.D3890.D3890.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3890.program_ok routing D3133split1_2.2
#print axioms Bench.D3890.result
theorem Bench.D5071.result : Certified Bench.D5071.D5071.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5071.program_ok routing D3133split1_3.1
#print axioms Bench.D5071.result
theorem Bench.D5072.result : Certified Bench.D5072.D5072.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5072.program_ok routing D3133split1_3.2
#print axioms Bench.D5072.result
