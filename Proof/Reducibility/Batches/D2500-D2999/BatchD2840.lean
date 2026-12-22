import Wide11x2
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires11 Routes11
namespace Bench.D2840
namespace D2840
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 11), (0, 12), (1, 2), (1, 12), (2, 3), (2, 12), (2, 13), (2, 14), (2, 15), (3, 4), (3, 15), (4, 5), (4, 15), (4, 16), (5, 6), (5, 16), (6, 7), (6, 16), (6, 17), (7, 8), (7, 17), (8, 9), (8, 17), (8, 18), (9, 10), (9, 11), (9, 18), (10, 11), (11, 12), (11, 18), (12, 13), (12, 18), (13, 14), (13, 17), (13, 18), (14, 15), (14, 16), (14, 17), (15, 16), (16, 17), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [32, 33, 36], [[32, 33, 36]]⟩,
  ⟨[], 1, [35, 42], [[35, 36, 42]]⟩,
  ⟨[(0, 3)], 1, [7, 8], [[7, 8, 32]]⟩,
  ⟨[(2, 3)], 2, [9, 39], [[34, 35, 39], [8, 9, 34]]⟩,
  ⟨[(0, 4)], 1, [24, 25], [[24, 25, 42]]⟩,
  ⟨[], 1, [23, 28], [[23, 25, 28]]⟩,
  ⟨[(1, 5)], 2, [27, 30], [[27, 28, 31], [30, 31, 33]]⟩,
  ⟨[], 1, [2, 3], [[2, 3, 30]]⟩,
  ⟨[(6, 7)], 1, [29], [[1, 2, 29]]⟩,
  ⟨[(5, 6)], 2, [26], [[26, 27, 29]]⟩,
  ⟨[(3, 6)], 1, [10, 37], [[9, 10, 37]]⟩,
  ⟨[(0, 6)], 2, [40, 41], [[37, 38, 40], [38, 39, 41]]⟩,
  ⟨[(6, 7)], 1, [14, 15], [[14, 15, 40]]⟩,
  ⟨[(0, 8)], 2, [6, 11], [[6, 10, 12], [11, 12, 14]]⟩,
  ⟨[(2, 7), (5, 8)], 2, [0, 4], [[4, 5, 7], [0, 3, 5]]⟩,
  ⟨[(6, 8)], 1, [19, 20], [[19, 20, 41]]⟩,
  ⟨[(0, 9)], 2, [13, 16], [[16, 17, 19], [13, 15, 17]]⟩,
  ⟨[(0, 8), (4, 9)], 2, [18, 21], [[21, 22, 24], [18, 20, 22]]⟩,
  ⟨[(0, 7), (1, 6), (3, 5), (4, 7), (5, 7), (6, 8), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 8, 273, 529, 1041, 34897, 1124433, 35989585],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [6], [], [5, 6], [], [], [], [], [7], [], [7, 8], [], [], [3], [], [2, 3], [], [], [1], [], [0, 1], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 17, 19, 20, 21, 22, 23, 24], [5, 6, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 19, 20, 21, 22, 23, 24], [21], [2, 3, 4, 7, 8, 9, 10, 11, 12, 20, 21], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 19, 20, 21, 23], [12], [7, 8, 9, 10, 12], [2, 3, 4, 7, 8, 9, 10, 11, 12], [7, 8, 9], [2, 3, 4], [0, 1, 19]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2840


open D2840
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2840
namespace Bench.D3110
namespace D3110
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 12), (0, 15), (0, 18), (1, 2), (1, 15), (2, 3), (2, 11), (2, 15), (3, 4), (3, 11), (4, 5), (4, 11), (4, 17), (5, 6), (5, 17), (6, 7), (6, 16), (6, 17), (7, 8), (7, 16), (8, 9), (8, 14), (8, 16), (9, 10), (9, 14), (9, 18), (10, 18), (11, 12), (11, 13), (11, 15), (11, 17), (12, 13), (12, 15), (12, 18), (13, 14), (13, 17), (13, 18), (14, 16), (14, 17), (14, 18), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [29, 30, 33], [[29, 30, 33]]⟩,
  ⟨[(0, 2)], 1, [31, 34], [[29, 31, 34]]⟩,
  ⟨[(0, 3)], 1, [35, 38], [[33, 35, 38]]⟩,
  ⟨[(0, 4)], 2, [3, 4], [[2, 3, 34], [2, 4, 35]]⟩,
  ⟨[], 1, [28], [[1, 4, 28]]⟩,
  ⟨[(0, 4)], 1, [36, 41], [[36, 38, 41]]⟩,
  ⟨[(0, 4)], 2, [25, 26], [[26, 27, 41], [25, 27, 28]]⟩,
  ⟨[(0, 4), (1, 5)], 2, [32, 40], [[30, 32, 37], [36, 37, 40]]⟩,
  ⟨[], 1, [39, 42], [[39, 40, 42]]⟩,
  ⟨[(1, 6)], 2, [22, 24], [[22, 23, 26], [23, 24, 39]]⟩,
  ⟨[(2, 6)], 1, [8, 9], [[8, 9, 31]]⟩,
  ⟨[(3, 6)], 2, [0, 5], [[0, 3, 6], [5, 6, 9]]⟩,
  ⟨[(1, 7)], 1, [18, 19], [[18, 19, 42]]⟩,
  ⟨[(2, 8)], 2, [17, 20], [[17, 18, 21], [20, 21, 24]]⟩,
  ⟨[(3, 8)], 1, [7, 11], [[7, 8, 11]]⟩,
  ⟨[(4, 8)], 2, [10, 14], [[10, 11, 13], [13, 14, 32]]⟩,
  ⟨[(2, 8)], 2, [12, 15], [[12, 14, 16], [15, 16, 19]]⟩,
  ⟨[(0, 6), (2, 4), (3, 4), (4, 8), (5, 9), (6, 7), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[289, 4, 1073742113, 9606305, 8, 300193, 17569, 16],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [], [8], [], [], [8, 9], [], [4], [], [2, 4], [], [], [0], [], [], [0, 1], [], [5], [], [], [5, 6], [], [11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24], [8, 9, 10, 20, 23], [], [8, 9, 10], [2, 3, 4], [8, 9, 10, 20, 23, 24], [20], [21], [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15], [2, 3, 4, 14], [8, 9, 10, 20, 21, 22, 23, 24], [5, 6, 12], [0, 1, 5, 6, 7, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 18, 20, 21, 22, 23, 24], [0, 1, 7]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3110


open D3110
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3110
namespace Bench.D3111
namespace D3111
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 11), (0, 12), (1, 2), (1, 11), (2, 3), (2, 11), (2, 18), (3, 4), (3, 18), (4, 5), (4, 17), (4, 18), (5, 6), (5, 16), (5, 17), (6, 7), (6, 13), (6, 16), (7, 8), (7, 13), (8, 9), (8, 13), (8, 14), (9, 10), (9, 14), (10, 12), (10, 14), (11, 12), (11, 15), (11, 17), (11, 18), (12, 13), (12, 14), (12, 15), (13, 14), (13, 15), (13, 16), (15, 16), (15, 17), (16, 17), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [15, 16, 41], [[15, 16, 41]]⟩,
  ⟨[(0, 2)], 1, [14, 19], [[14, 15, 19]]⟩,
  ⟨[], 1, [18, 38], [[18, 19, 38]]⟩,
  ⟨[(0, 3)], 2, [37, 40], [[39, 40, 41], [37, 38, 39]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 40]]⟩,
  ⟨[(3, 5)], 2, [29, 33], [[29, 30, 35], [33, 35, 37]]⟩,
  ⟨[], 1, [34, 36], [[33, 34, 36]]⟩,
  ⟨[(5, 6)], 1, [27, 28], [[27, 28, 34]]⟩,
  ⟨[(6, 7)], 1, [3], [[1, 3, 27]]⟩,
  ⟨[(4, 6)], 2, [2], [[2, 3, 29]]⟩,
  ⟨[(1, 6)], 1, [11, 12], [[11, 12, 16]]⟩,
  ⟨[(3, 6)], 2, [13, 32], [[31, 32, 42], [12, 13, 42]]⟩,
  ⟨[], 1, [7, 8], [[7, 8, 32]]⟩,
  ⟨[(1, 8)], 2, [0, 4], [[4, 5, 7], [0, 2, 5]]⟩,
  ⟨[(1, 7), (6, 8)], 2, [6, 9], [[9, 10, 13], [6, 8, 10]]⟩,
  ⟨[(4, 8)], 1, [25, 26], [[25, 26, 28]]⟩,
  ⟨[(5, 8)], 2, [22, 23], [[23, 24, 36], [22, 24, 26]]⟩,
  ⟨[(0, 8)], 2, [17, 20], [[17, 18, 21], [20, 21, 23]]⟩,
  ⟨[(0, 1), (1, 6), (2, 7), (3, 4), (5, 7), (6, 8), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 8, 281169, 17975889, 1073741828, 35409, 4689, 273],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [8], [], [7, 8], [], [], [6], [], [], [5, 6], [], [], [12], [], [], [23], [], [0], [], [0, 1], [], [], [3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [3, 4], [13], [], [5, 6, 7, 8, 9, 10, 11], [7, 8, 9], [5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24], [13, 17], [0, 1, 2], [5, 6, 7, 8, 9, 10, 11, 12, 19, 20, 21, 22, 23, 24], [22, 23], [5, 6, 7, 8, 9, 10, 11, 12, 19, 20, 24], [5, 6, 7, 8, 9, 10, 11, 19], [12, 24], [5, 6, 11]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3111


open D3111
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3111
namespace Bench.D5070
namespace D5070
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 15), (1, 2), (1, 11), (1, 15), (2, 3), (2, 11), (2, 16), (3, 4), (3, 16), (4, 5), (4, 16), (4, 17), (5, 6), (5, 17), (6, 7), (6, 12), (6, 17), (7, 8), (7, 12), (7, 13), (7, 18), (8, 9), (8, 18), (9, 10), (9, 14), (9, 18), (10, 14), (10, 15), (11, 12), (11, 13), (11, 14), (11, 15), (11, 16), (11, 17), (12, 13), (12, 17), (13, 14), (13, 18), (14, 15), (14, 18), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 29], [[1, 2, 29]]⟩,
  ⟨[], 1, [28, 40], [[28, 29, 40]]⟩,
  ⟨[], 1, [32, 33], [[32, 33, 40]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[4, 5, 33], [0, 2, 5]]⟩,
  ⟨[(0, 3)], 1, [31, 38], [[31, 32, 38]]⟩,
  ⟨[], 1, [39, 41], [[38, 39, 41]]⟩,
  ⟨[(1, 4)], 2, [25, 27], [[25, 26, 28], [26, 27, 41]]⟩,
  ⟨[(1, 5)], 1, [21, 22], [[21, 22, 39]]⟩,
  ⟨[(3, 6)], 2, [20, 30], [[20, 21, 36], [30, 31, 36]]⟩,
  ⟨[(1, 5), (3, 6)], 2, [19, 23], [[19, 22, 24], [23, 24, 27]]⟩,
  ⟨[(1, 6)], 1, [16, 17], [[16, 17, 20]]⟩,
  ⟨[(3, 6)], 2, [18, 35], [[17, 18, 37], [30, 35, 37]]⟩,
  ⟨[(0, 7)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(0, 7)], 2, [8, 42], [[7, 8, 34], [34, 35, 42]]⟩,
  ⟨[(6, 8)], 1, [14, 15], [[14, 15, 18]]⟩,
  ⟨[(6, 8)], 2, [11, 12], [[11, 13, 15], [12, 13, 42]]⟩,
  ⟨[(7, 8)], 2, [6, 9], [[9, 10, 12], [6, 8, 10]]⟩,
  ⟨[(0, 2), (1, 2), (2, 8), (3, 9), (4, 7), (5, 6), (6, 9), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 150089, 2181705, 76106313, 4, 265, 8777, 4278857],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [21], [], [7], [], [], [1], [], [0, 1], [], [], [2], [], [], [2, 4], [], [10], [], [], [], [11], [], [], [11, 12], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19], [20, 21], [5, 7], [0, 1, 3, 5, 6, 7], [10, 13], [2, 4, 8], [11, 12, 15, 17, 18], [15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22], [11, 12, 17], [0, 1, 3]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5070


open D5070
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5070
noncomputable def D2840seed1_0 := weave 16 Bench.D2840.init Bench.D3110.init
noncomputable def D2840seed1_1 := weave 16 Bench.D3111.init Bench.D5070.init
noncomputable def D2840seed2_0 := weave 17 D2840seed1_0 D2840seed1_1
theorem D2840v0 : Verified Wide11x2.dims Wide11x2.wires D2840seed2_0 0 D2840seed2_0 := start _ _ _
theorem D2840ck6 : checkChunk Wide11x2.dims Wide11x2.wires (validMask Wide11x2.dims) 6 D2840seed2_0 = true := by decide +kernel
theorem D2840v6 : Verified Wide11x2.dims Wide11x2.wires D2840seed2_0 6 (validMask Wide11x2.dims) := chunk_verified (n:=6) Wide11x2.good Wide11x2.perm D2840v0 D2840ck6
theorem D2840split2_0 : Full Wide11x1.dims Wide11x1.wires D2840seed1_0 6 ∧ Full Wide11x1.dims Wide11x1.wires D2840seed1_1 6 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D2840v6
theorem D2840split1_0 : Full gs net Bench.D2840.init 6 ∧ Full gs net Bench.D3110.init 6 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D2840split2_0.1
theorem D2840split1_1 : Full gs net Bench.D3111.init 6 ∧ Full gs net Bench.D5070.init 6 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D2840split2_0.2
theorem Bench.D2840.result : Certified Bench.D2840.D2840.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2840.program_ok routing D2840split1_0.1
#print axioms Bench.D2840.result
theorem Bench.D3110.result : Certified Bench.D3110.D3110.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3110.program_ok routing D2840split1_0.2
#print axioms Bench.D3110.result
theorem Bench.D3111.result : Certified Bench.D3111.D3111.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3111.program_ok routing D2840split1_1.1
#print axioms Bench.D3111.result
theorem Bench.D5070.result : Certified Bench.D5070.D5070.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5070.program_ok routing D2840split1_1.2
#print axioms Bench.D5070.result
