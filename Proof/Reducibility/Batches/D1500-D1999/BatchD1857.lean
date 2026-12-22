import Wide12x2
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D1857
namespace D1857
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 16), (1, 19), (2, 3), (2, 15), (2, 16), (3, 4), (3, 15), (4, 5), (4, 15), (4, 18), (5, 6), (5, 18), (6, 7), (6, 13), (6, 18), (7, 8), (7, 13), (7, 17), (8, 9), (8, 17), (9, 10), (9, 14), (9, 17), (10, 11), (10, 14), (11, 14), (11, 19), (12, 13), (12, 14), (12, 15), (12, 17), (12, 18), (13, 17), (13, 18), (14, 15), (14, 16), (14, 17), (14, 19), (15, 16), (15, 18), (16, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [38, 39, 42], [[38, 39, 42]]⟩,
  ⟨[], 1, [7, 8], [[7, 8, 42]]⟩,
  ⟨[(1, 3)], 1, [41, 44], [[39, 41, 44]]⟩,
  ⟨[(1, 3)], 2, [3, 5], [[4, 5, 44], [3, 4, 8]]⟩,
  ⟨[(0, 4)], 1, [32, 33], [[32, 33, 38]]⟩,
  ⟨[(4, 5)], 1, [34, 40], [[32, 34, 40]]⟩,
  ⟨[(5, 6)], 1, [31, 36], [[31, 34, 36]]⟩,
  ⟨[(4, 7)], 2, [37, 43], [[33, 35, 43], [31, 35, 37]]⟩,
  ⟨[], 1, [12, 13], [[12, 13, 43]]⟩,
  ⟨[(2, 8)], 2, [6, 9], [[9, 10, 12], [6, 7, 10]]⟩,
  ⟨[(1, 8)], 1, [29, 30], [[29, 30, 41]]⟩,
  ⟨[], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(0, 8)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(6, 8)], 1, [17, 18], [[17, 18, 37]]⟩,
  ⟨[(4, 9)], 2, [16, 21], [[16, 17, 20], [20, 21, 36]]⟩,
  ⟨[], 1, [19, 23], [[19, 21, 23]]⟩,
  ⟨[(5, 9)], 2, [22, 25], [[22, 23, 26], [25, 26, 40]]⟩,
  ⟨[(0, 9)], 2, [24, 27], [[27, 28, 29], [24, 25, 28]]⟩,
  ⟨[(2, 9), (4, 10)], 2, [11, 14], [[11, 13, 15], [14, 15, 18]]⟩,
  ⟨[(0, 6), (1, 3), (2, 7), (4, 9), (5, 10), (6, 8), (7, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2147633737, 150089, 38357577, 137, 17, 2181705, 8777, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [10], [], [], [22], [], [14], [], [13, 14], [], [], [0], [], [], [0, 1], [], [7], [], [], [6], [], [], [4, 6], [], [3], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [4, 5, 6, 7, 8, 18, 19], [0, 1, 9, 13, 14, 15, 16, 17], [7, 8, 18], [0, 1, 9, 17], [7, 8], [0, 1, 9], [0, 1, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 19, 20], [0, 1, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25], [4, 5, 6], [0, 1, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [22, 24], [13, 14, 15], [10, 21]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1857


open D1857
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1857
namespace Bench.D2588
namespace D2588
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 16), (1, 19), (2, 3), (2, 15), (2, 16), (3, 4), (3, 15), (3, 18), (4, 5), (4, 18), (5, 6), (5, 12), (5, 18), (6, 7), (6, 12), (7, 8), (7, 12), (7, 17), (8, 9), (8, 14), (8, 17), (9, 10), (9, 13), (9, 14), (10, 11), (10, 13), (11, 13), (11, 19), (12, 17), (12, 18), (13, 14), (13, 15), (13, 16), (13, 18), (13, 19), (14, 17), (14, 18), (15, 16), (15, 18), (16, 19), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [4, 5, 43], [[4, 5, 43]]⟩,
  ⟨[(0, 2)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[], 1, [7, 41], [[7, 8, 41]]⟩,
  ⟨[(0, 3)], 2, [35, 38], [[36, 38, 43], [35, 36, 41]]⟩,
  ⟨[(1, 4)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(1, 4)], 2, [30], [[30, 31, 38]]⟩,
  ⟨[(0, 4)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(3, 4)], 2, [11, 37], [[10, 11, 42], [35, 37, 42]]⟩,
  ⟨[], 1, [34, 40], [[34, 37, 40]]⟩,
  ⟨[], 1, [39, 44], [[39, 40, 44]]⟩,
  ⟨[(6, 7)], 1, [23, 24], [[23, 24, 39]]⟩,
  ⟨[(5, 8)], 2, [22, 26], [[22, 23, 27], [26, 27, 34]]⟩,
  ⟨[(0, 7)], 2, [25, 28], [[25, 26, 29], [28, 29, 30]]⟩,
  ⟨[(5, 8)], 1, [19, 21], [[19, 21, 24]]⟩,
  ⟨[(6, 8)], 2, [20, 33], [[20, 21, 32], [32, 33, 44]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 33]]⟩,
  ⟨[(4, 9)], 2, [9, 12], [[12, 13, 16], [9, 11, 13]]⟩,
  ⟨[(4, 9), (8, 10)], 2, [14, 17], [[17, 18, 20], [14, 15, 18]]⟩,
  ⟨[(0, 1), (1, 2), (2, 3), (3, 4), (4, 8), (5, 9), (6, 10), (7, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[37449, 71979593, 9065033, 137, 17, 2249289, 2121, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [20], [], [], [24], [], [17], [], [], [3], [], [], [2, 3], [], [1], [], [0, 1], [], [], [], [7], [], [], [10], [], [8], [8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25], [0, 1, 5], [2, 3, 4], [10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25], [7, 12], [0, 1, 2, 3, 4, 5, 6, 7, 12, 13], [23, 24], [15, 17], [20, 25], [0, 1, 2, 3, 4, 5, 6]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2588


open D2588
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2588
namespace Bench.D2688
namespace D2688
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 16), (1, 19), (2, 3), (2, 16), (3, 4), (3, 16), (3, 17), (4, 5), (4, 17), (5, 6), (5, 15), (5, 17), (6, 7), (6, 13), (6, 15), (7, 8), (7, 13), (8, 9), (8, 12), (8, 13), (9, 10), (9, 12), (10, 11), (10, 12), (10, 14), (10, 18), (11, 18), (11, 19), (12, 13), (12, 14), (13, 14), (13, 15), (13, 16), (14, 16), (14, 18), (15, 16), (15, 17), (16, 17), (16, 18), (16, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [28, 29, 38], [[28, 29, 38]]⟩,
  ⟨[], 1, [37, 42], [[37, 38, 42]]⟩,
  ⟨[(0, 3)], 1, [27, 33], [[27, 28, 33]]⟩,
  ⟨[(2, 3)], 2, [32, 36], [[34, 36, 37], [32, 33, 34]]⟩,
  ⟨[(0, 4)], 1, [43, 44], [[42, 43, 44]]⟩,
  ⟨[(1, 4)], 2, [26, 31], [[30, 31, 44], [26, 29, 30]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(1, 4)], 2, [0, 4], [[4, 5, 43], [0, 2, 5]]⟩,
  ⟨[(0, 5)], 1, [35, 39], [[35, 36, 39]]⟩,
  ⟨[(5, 6)], 1, [17, 18], [[17, 18, 35]]⟩,
  ⟨[(6, 7)], 1, [16, 20], [[16, 17, 20]]⟩,
  ⟨[(3, 7)], 2, [19, 22], [[22, 23, 32], [19, 20, 23]]⟩,
  ⟨[(2, 7)], 2, [21, 24], [[24, 25, 27], [21, 22, 25]]⟩,
  ⟨[(6, 8)], 1, [13, 14], [[13, 14, 18]]⟩,
  ⟨[(5, 8)], 2, [15, 41], [[39, 40, 41], [14, 15, 40]]⟩,
  ⟨[(8, 9)], 1, [11, 12], [[11, 12, 15]]⟩,
  ⟨[(8, 9)], 2, [8, 9], [[8, 10, 12], [9, 10, 41]]⟩,
  ⟨[(0, 9)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(0, 4), (1, 9), (2, 10), (3, 4), (4, 8), (6, 8), (7, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4794697, 141641, 287910217, 18761, 17, 1097, 556345673, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [16], [], [1], [], [0, 1], [], [], [2], [], [], [2, 4], [], [], [7], [], [12], [], [], [11, 12], [], [9], [], [8, 9], [], [], [19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25], [10, 11, 12], [8, 9, 23], [8, 9, 10, 11, 12, 22, 23], [7, 13], [0, 1, 2, 3, 4, 5, 6, 7, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 21, 22, 23], [25], [0, 1, 2, 3, 4, 5, 6], [2, 4, 6], [0, 1, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 21, 22, 23, 24, 25], [15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2688


open D2688
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2688
namespace Bench.D5471
namespace D5471
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 13), (0, 15), (0, 18), (1, 2), (1, 13), (2, 3), (2, 12), (2, 13), (3, 4), (3, 12), (4, 5), (4, 12), (4, 14), (5, 6), (5, 14), (6, 7), (6, 14), (6, 16), (7, 8), (7, 16), (7, 19), (8, 9), (8, 19), (9, 10), (9, 17), (9, 19), (10, 11), (10, 17), (10, 18), (11, 18), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 15), (14, 16), (15, 17), (15, 18), (16, 17), (16, 19), (17, 18), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [21, 22, 42], [[21, 22, 42]]⟩,
  ⟨[(0, 2)], 1, [17, 19], [[17, 19, 21]]⟩,
  ⟨[(0, 3)], 1, [41, 44], [[41, 42, 44]]⟩,
  ⟨[(0, 4)], 1, [18, 38], [[18, 19, 38]]⟩,
  ⟨[(3, 4)], 2, [33, 36], [[33, 35, 38], [35, 36, 41]]⟩,
  ⟨[], 1, [34, 39], [[34, 36, 39]]⟩,
  ⟨[(0, 6)], 1, [26, 27], [[26, 27, 44]]⟩,
  ⟨[(0, 7)], 1, [40, 43], [[39, 40, 43]]⟩,
  ⟨[(6, 7)], 2, [25, 30], [[29, 30, 43], [25, 26, 29]]⟩,
  ⟨[(0, 7), (1, 8)], 2, [20, 23], [[23, 24, 27], [20, 22, 24]]⟩,
  ⟨[(6, 8)], 1, [3, 4], [[3, 4, 40]]⟩,
  ⟨[], 1, [31], [[1, 4, 31]]⟩,
  ⟨[(1, 8)], 2, [28], [[28, 30, 31]]⟩,
  ⟨[(4, 8)], 1, [13, 14], [[13, 14, 33]]⟩,
  ⟨[(3, 8)], 2, [12, 15], [[15, 16, 18], [12, 14, 16]]⟩,
  ⟨[(1, 8), (5, 9)], 2, [2, 32], [[2, 3, 37], [32, 34, 37]]⟩,
  ⟨[], 1, [8, 9], [[8, 9, 32]]⟩,
  ⟨[(3, 10)], 2, [7, 10], [[7, 8, 11], [10, 11, 13]]⟩,
  ⟨[(3, 9), (8, 10)], 2, [0, 5], [[5, 6, 9], [0, 2, 6]]⟩,
  ⟨[(0, 9), (1, 10), (2, 3), (3, 8), (4, 10), (6, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[289, 4, 17569, 8, 562337, 76715169, 16, 4363425],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [], [1], [], [], [0, 1], [], [2], [], [2, 3], [], [], [8], [], [7, 8], [], [], [24], [], [], [14], [], [], [13, 14], [], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 4], [2, 3, 9], [0, 1, 4, 5, 6], [2, 3, 7, 8, 9, 20, 22], [2, 3, 7, 8, 9, 13, 14, 18, 20, 21, 22, 23, 24, 25], [5], [7, 8, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 18, 19, 20, 21, 22, 23, 24, 25], [12], [13, 14, 18, 23, 24, 25], [24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25], [13, 14, 18]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5471


open D5471
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5471
noncomputable def D1857seed1_0 := weave 18 Bench.D1857.init Bench.D2588.init
noncomputable def D1857seed1_1 := weave 18 Bench.D2688.init Bench.D5471.init
noncomputable def D1857seed2_0 := weave 19 D1857seed1_0 D1857seed1_1
theorem D1857v0 : Verified Wide12x2.dims Wide12x2.wires D1857seed2_0 0 D1857seed2_0 := start _ _ _
theorem D1857ck13 : checkChunk Wide12x2.dims Wide12x2.wires (validMask Wide12x2.dims) 13 D1857seed2_0 = true := by decide +kernel
theorem D1857v13 : Verified Wide12x2.dims Wide12x2.wires D1857seed2_0 13 (validMask Wide12x2.dims) := chunk_verified (n:=13) Wide12x2.good Wide12x2.perm D1857v0 D1857ck13
theorem D1857split2_0 : Full Wide12x1.dims Wide12x1.wires D1857seed1_0 13 ∧ Full Wide12x1.dims Wide12x1.wires D1857seed1_1 13 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D1857v13
theorem D1857split1_0 : Full gs net Bench.D1857.init 13 ∧ Full gs net Bench.D2588.init 13 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1857split2_0.1
theorem D1857split1_1 : Full gs net Bench.D2688.init 13 ∧ Full gs net Bench.D5471.init 13 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1857split2_0.2
theorem Bench.D1857.result : Certified Bench.D1857.D1857.patch 13 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1857.program_ok routing D1857split1_0.1
#print axioms Bench.D1857.result
theorem Bench.D2588.result : Certified Bench.D2588.D2588.patch 13 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2588.program_ok routing D1857split1_0.2
#print axioms Bench.D2588.result
theorem Bench.D2688.result : Certified Bench.D2688.D2688.patch 13 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2688.program_ok routing D1857split1_1.1
#print axioms Bench.D2688.result
theorem Bench.D5471.result : Certified Bench.D5471.D5471.patch 13 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5471.program_ok routing D1857split1_1.2
#print axioms Bench.D5471.result
