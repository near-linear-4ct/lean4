import Wide11x2
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires11 Routes11
namespace Bench.D1581
namespace D1581
noncomputable def patch : Patch := ⟨11, 7, [(0, 1), (0, 10), (0, 17), (1, 2), (1, 16), (1, 17), (2, 3), (2, 16), (3, 4), (3, 13), (3, 16), (4, 5), (4, 13), (5, 6), (5, 12), (5, 13), (6, 7), (6, 12), (7, 8), (7, 11), (7, 12), (7, 14), (8, 9), (8, 14), (9, 10), (9, 14), (9, 15), (10, 15), (10, 17), (11, 12), (11, 13), (11, 14), (11, 16), (12, 13), (13, 16), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 28], [[1, 2, 28]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 39], [[4, 5, 39]]⟩,
  ⟨[(0, 2)], 2, [27, 37], [[37, 38, 39], [27, 28, 38]]⟩,
  ⟨[], 1, [35, 36], [[35, 36, 37]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 36]]⟩,
  ⟨[(4, 5)], 1, [19, 21], [[19, 21, 31]]⟩,
  ⟨[(5, 6)], 1, [20, 29], [[19, 20, 29]]⟩,
  ⟨[(4, 6)], 2, [33, 34], [[29, 30, 33], [30, 32, 34]]⟩,
  ⟨[(2, 6), (3, 7)], 2, [24, 25], [[24, 26, 27], [25, 26, 35]]⟩,
  ⟨[(5, 6)], 2, [18, 22], [[18, 21, 23], [22, 23, 25]]⟩,
  ⟨[(4, 7)], 1, [16, 17], [[16, 17, 20]]⟩,
  ⟨[(2, 7)], 2, [13, 15], [[13, 14, 17], [14, 15, 33]]⟩,
  ⟨[(3, 8)], 1, [9, 10], [[9, 10, 34]]⟩,
  ⟨[(3, 9)], 2, [8, 11], [[8, 9, 12], [11, 12, 15]]⟩,
  ⟨[(0, 8), (3, 9)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(0, 1), (1, 8), (2, 9), (3, 8), (4, 8), (5, 7), (6, 9), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[600393, 18761, 585, 2173257, 71641417, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [], [], [], [21], [], [1], [], [], [0, 1], [], [2], [], [], [2, 3], [], [5], [], [], [5, 7], [], [], [8], [], [8, 9], [], [10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [5, 7, 14], [2, 3, 5, 6, 7, 12, 14], [15], [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14], [2, 3, 6], [0, 1, 4], [8, 9, 11], [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21], [20, 21]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1581


open D1581
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1581
namespace Bench.D1774
namespace D1774
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 13), (1, 16), (1, 18), (2, 3), (2, 13), (3, 4), (3, 13), (3, 14), (4, 5), (4, 14), (5, 6), (5, 12), (5, 14), (5, 17), (6, 7), (6, 12), (7, 8), (7, 12), (7, 15), (8, 9), (8, 11), (8, 15), (9, 10), (9, 11), (10, 11), (10, 18), (11, 14), (11, 15), (11, 16), (11, 17), (11, 18), (12, 15), (12, 17), (13, 14), (13, 16), (14, 16), (14, 17), (15, 17), (16, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 29], [[1, 2, 29]]⟩,
  ⟨[(0, 1)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[(0, 2)], 1, [28, 34], [[28, 29, 34]]⟩,
  ⟨[(0, 2)], 2, [5, 32], [[5, 6, 42], [32, 34, 42]]⟩,
  ⟨[(2, 3)], 1, [4, 38], [[4, 5, 38]]⟩,
  ⟨[(2, 3)], 2, [30, 37], [[37, 38, 39], [30, 32, 39]]⟩,
  ⟨[(0, 4)], 1, [26, 27], [[26, 27, 28]]⟩,
  ⟨[], 1, [23, 24], [[23, 24, 27]]⟩,
  ⟨[], 1, [25, 31], [[24, 25, 31]]⟩,
  ⟨[(3, 6)], 2, [40, 41], [[31, 33, 41], [30, 33, 40]]⟩,
  ⟨[], 1, [35, 36], [[35, 36, 41]]⟩,
  ⟨[(3, 8)], 2, [20, 21], [[20, 22, 25], [21, 22, 35]]⟩,
  ⟨[(3, 7), (6, 8)], 2, [15, 16], [[15, 17, 36], [16, 17, 40]]⟩,
  ⟨[], 1, [12, 13], [[12, 13, 16]]⟩,
  ⟨[(0, 8)], 2, [9, 10], [[9, 11, 13], [10, 11, 37]]⟩,
  ⟨[(2, 8)], 2, [3, 7], [[3, 4, 8], [7, 8, 10]]⟩,
  ⟨[(6, 8), (7, 9)], 2, [14, 18], [[18, 19, 21], [14, 15, 19]]⟩,
  ⟨[(0, 1), (1, 6), (2, 7), (3, 7), (4, 6), (5, 8), (6, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18109065, 37513, 17, 2185, 4477577, 33, 135817, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [], [23], [], [2], [], [2, 3], [], [], [4], [], [], [4, 6], [], [], [1], [], [0, 1], [], [], [], [9], [], [15], [15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [0, 1, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14], [9, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19], [0, 1, 7, 9, 10, 11, 12, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 23], [0, 1, 10], [7], [2, 3, 5], [19], [2, 3, 5, 17, 19], [4, 6, 8], [0, 1, 7, 10, 11], [20, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1774


open D1774
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1774
namespace Bench.D1775
namespace D1775
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 13), (1, 16), (1, 18), (2, 3), (2, 13), (3, 4), (3, 13), (3, 14), (4, 5), (4, 11), (4, 14), (5, 6), (5, 11), (6, 7), (6, 11), (6, 15), (6, 17), (7, 8), (7, 15), (8, 9), (8, 12), (8, 15), (9, 10), (9, 12), (10, 12), (10, 18), (11, 14), (11, 17), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 16), (14, 16), (14, 17), (15, 17), (16, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [34, 36, 42], [[34, 36, 42]]⟩,
  ⟨[(0, 2)], 1, [32, 39], [[32, 34, 39]]⟩,
  ⟨[], 1, [37, 38], [[37, 38, 39]]⟩,
  ⟨[(0, 3)], 2, [4, 6], [[4, 5, 38], [5, 6, 42]]⟩,
  ⟨[(0, 4)], 1, [10, 11], [[10, 11, 37]]⟩,
  ⟨[(3, 5)], 2, [3, 7], [[7, 8, 10], [3, 4, 8]]⟩,
  ⟨[(0, 5)], 1, [0, 2], [[0, 2, 6]]⟩,
  ⟨[], 1, [29], [[1, 2, 29]]⟩,
  ⟨[(1, 5)], 2, [28], [[28, 29, 36]]⟩,
  ⟨[(3, 5)], 1, [9, 14], [[9, 11, 14]]⟩,
  ⟨[], 1, [13, 30], [[13, 14, 30]]⟩,
  ⟨[(2, 6)], 2, [31, 35], [[30, 31, 40], [32, 35, 40]]⟩,
  ⟨[(6, 7)], 1, [18, 20], [[18, 20, 31]]⟩,
  ⟨[(6, 7)], 2, [19, 33], [[19, 20, 41], [33, 35, 41]]⟩,
  ⟨[(2, 7), (6, 8)], 2, [12, 15], [[12, 13, 16], [15, 16, 18]]⟩,
  ⟨[(6, 8)], 1, [24, 25], [[24, 25, 33]]⟩,
  ⟨[(2, 8)], 2, [17, 21], [[21, 22, 25], [17, 19, 22]]⟩,
  ⟨[(2, 8), (3, 9)], 2, [23, 26], [[26, 27, 28], [23, 24, 27]]⟩,
  ⟨[(0, 1), (1, 4), (2, 4), (3, 5), (4, 7), (5, 6), (6, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[8841, 19042953, 17, 2185, 561801, 33, 1086089, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [], [16], [], [18], [], [17, 18], [], [], [], [13], [], [5], [], [5, 6], [], [], [], [3], [], [], [2, 3], [], [1], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24], [12, 13], [5, 6, 9], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [2, 3, 4], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 22, 23], [2, 3, 4, 7, 8], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24], [17, 18, 19], [20], [17, 18, 19, 20, 22], [5, 6, 9, 10, 12, 13], [7], [16, 21]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1775


open D1775
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1775
namespace Bench.D2823
namespace D2823
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 15), (1, 2), (1, 11), (1, 15), (2, 3), (2, 11), (3, 4), (3, 11), (3, 12), (3, 13), (3, 14), (4, 5), (4, 14), (4, 18), (5, 6), (5, 18), (6, 7), (6, 17), (6, 18), (7, 8), (7, 17), (8, 9), (8, 13), (8, 16), (8, 17), (9, 10), (9, 16), (10, 15), (10, 16), (11, 12), (11, 15), (12, 13), (12, 15), (12, 16), (13, 14), (13, 16), (13, 17), (14, 17), (14, 18), (15, 16), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [24, 25, 37], [[24, 25, 37]]⟩,
  ⟨[], 1, [33, 35], [[33, 35, 37]]⟩,
  ⟨[(0, 3)], 1, [26, 38], [[24, 26, 38]]⟩,
  ⟨[], 1, [36, 39], [[36, 38, 39]]⟩,
  ⟨[(2, 5)], 2, [10, 12], [[11, 12, 36], [10, 11, 33]]⟩,
  ⟨[(0, 5)], 1, [34, 41], [[34, 35, 41]]⟩,
  ⟨[(4, 6)], 2, [9, 32], [[9, 10, 31], [31, 32, 34]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 32]]⟩,
  ⟨[(5, 7)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(2, 7)], 1, [40, 42], [[39, 40, 42]]⟩,
  ⟨[(0, 8)], 2, [8, 15], [[14, 15, 40], [8, 12, 14]]⟩,
  ⟨[(4, 8)], 1, [29, 30], [[29, 30, 41]]⟩,
  ⟨[(8, 9)], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(5, 8)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(1, 7), (5, 8)], 2, [23, 27], [[23, 25, 28], [27, 28, 30]]⟩,
  ⟨[(0, 8)], 1, [19, 20], [[19, 20, 42]]⟩,
  ⟨[(4, 8)], 2, [13, 16], [[13, 15, 17], [16, 17, 20]]⟩,
  ⟨[(3, 8), (4, 9)], 2, [18, 21], [[21, 22, 26], [18, 19, 22]]⟩,
  ⟨[(0, 5), (1, 6), (3, 6), (4, 6), (5, 6), (6, 8), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 1097, 2121, 4169, 4, 35987785, 598345, 33097],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [7], [], [13], [], [13, 14], [], [], [], [], [11], [], [], [2], [], [], [2, 3], [], [1], [], [0, 1, 2, 3, 4, 10, 11, 12, 19, 21, 22], [], [0, 1], [], [5], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [5, 6], [13, 14, 16], [7, 15], [20], [7, 13, 14, 15, 16, 17], [0, 1, 2, 3, 4, 10, 11, 12, 19, 20, 21, 22, 23, 24], [19], [0, 1, 2, 3, 4, 10, 11, 12, 19, 21, 22, 24], [2, 3, 4, 10, 11, 12, 19, 21], [2, 3, 4, 10, 11, 12], [10, 11], [0, 1, 2, 3, 4, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [2, 3, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2823


open D2823
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2823
noncomputable def D1581seed1_0 := weave 16 Bench.D1581.init Bench.D1774.init
noncomputable def D1581seed1_1 := weave 16 Bench.D1775.init Bench.D2823.init
noncomputable def D1581seed2_0 := weave 17 D1581seed1_0 D1581seed1_1
theorem D1581v0 : Verified Wide11x2.dims Wide11x2.wires D1581seed2_0 0 D1581seed2_0 := start _ _ _
theorem D1581ck11 : checkChunk Wide11x2.dims Wide11x2.wires (validMask Wide11x2.dims) 11 D1581seed2_0 = true := by decide +kernel
theorem D1581v11 : Verified Wide11x2.dims Wide11x2.wires D1581seed2_0 11 (validMask Wide11x2.dims) := chunk_verified (n:=11) Wide11x2.good Wide11x2.perm D1581v0 D1581ck11
theorem D1581split2_0 : Full Wide11x1.dims Wide11x1.wires D1581seed1_0 11 ∧ Full Wide11x1.dims Wide11x1.wires D1581seed1_1 11 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D1581v11
theorem D1581split1_0 : Full gs net Bench.D1581.init 11 ∧ Full gs net Bench.D1774.init 11 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D1581split2_0.1
theorem D1581split1_1 : Full gs net Bench.D1775.init 11 ∧ Full gs net Bench.D2823.init 11 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D1581split2_0.2
theorem Bench.D1581.result : Certified Bench.D1581.D1581.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1581.program_ok routing D1581split1_0.1
#print axioms Bench.D1581.result
theorem Bench.D1774.result : Certified Bench.D1774.D1774.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1774.program_ok routing D1581split1_0.2
#print axioms Bench.D1774.result
theorem Bench.D1775.result : Certified Bench.D1775.D1775.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1775.program_ok routing D1581split1_1.1
#print axioms Bench.D1775.result
theorem Bench.D2823.result : Certified Bench.D2823.D2823.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2823.program_ok routing D1581split1_1.2
#print axioms Bench.D2823.result
