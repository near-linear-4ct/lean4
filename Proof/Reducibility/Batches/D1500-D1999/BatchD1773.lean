import Wide11x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires11 Routes11
namespace Bench.D1773
namespace D1773
noncomputable def patch : Patch := ⟨11, 7, [(0, 1), (0, 10), (0, 17), (1, 2), (1, 14), (1, 17), (2, 3), (2, 14), (2, 16), (3, 4), (3, 16), (4, 5), (4, 15), (4, 16), (5, 6), (5, 15), (6, 7), (6, 11), (6, 15), (7, 8), (7, 11), (7, 13), (8, 9), (8, 12), (8, 13), (9, 10), (9, 12), (10, 12), (10, 17), (11, 13), (11, 15), (11, 16), (12, 13), (12, 14), (12, 16), (12, 17), (13, 16), (14, 16), (14, 17), (15, 16)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [4, 5, 38], [[4, 5, 38]]⟩,
  ⟨[(0, 2)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(0, 3)], 1, [33, 35], [[33, 35, 38]]⟩,
  ⟨[(0, 4)], 2, [8, 34], [[7, 8, 37], [33, 34, 37]]⟩,
  ⟨[(0, 4)], 1, [27, 28], [[27, 28, 35]]⟩,
  ⟨[(4, 5)], 1, [25, 26], [[25, 26, 27]]⟩,
  ⟨[(0, 6)], 1, [32, 36], [[32, 34, 36]]⟩,
  ⟨[(0, 7)], 2, [22, 24], [[23, 24, 32], [22, 23, 26]]⟩,
  ⟨[(4, 7)], 1, [2], [[1, 2, 28]]⟩,
  ⟨[(1, 6)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(0, 6)], 1, [29, 31], [[29, 31, 36]]⟩,
  ⟨[(4, 7)], 2, [19, 20], [[19, 21, 24], [20, 21, 29]]⟩,
  ⟨[(4, 7)], 1, [30, 39], [[30, 31, 39]]⟩,
  ⟨[(4, 8)], 2, [16, 18], [[17, 18, 30], [16, 17, 20]]⟩,
  ⟨[(4, 8)], 1, [12, 13], [[12, 13, 39]]⟩,
  ⟨[(4, 9)], 2, [11, 14], [[14, 15, 18], [11, 12, 15]]⟩,
  ⟨[(3, 8), (4, 9)], 2, [6, 9], [[9, 10, 13], [6, 8, 10]]⟩,
  ⟨[(1, 2), (2, 8), (3, 9), (4, 9), (5, 9), (6, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[150089, 8997449, 2181705, 17, 4681, 265, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [], [], [], [11], [], [21], [], [], [1], [], [], [0, 1], [], [3], [], [], [2, 3], [], [6], [], [], [], [8], [], [14], [14, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [6, 9], [2, 3, 5], [0, 1, 2, 3, 4, 5, 7], [8, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 15, 18, 19, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 18, 19, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10], [18, 21], [11, 22], [0, 1, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1773


open D1773
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1773
namespace Bench.D2627
namespace D2627
noncomputable def patch : Patch := ⟨11, 7, [(0, 1), (0, 10), (0, 11), (1, 2), (1, 11), (1, 12), (2, 3), (2, 12), (2, 17), (3, 4), (3, 13), (3, 17), (4, 5), (4, 13), (5, 6), (5, 13), (5, 16), (6, 7), (6, 15), (6, 16), (7, 8), (7, 15), (8, 9), (8, 14), (8, 15), (9, 10), (9, 14), (10, 11), (10, 14), (11, 12), (11, 14), (12, 14), (12, 17), (13, 14), (13, 16), (13, 17), (14, 15), (14, 16), (14, 17), (15, 16)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [31, 32, 38], [[31, 32, 38]]⟩,
  ⟨[(1, 2)], 1, [7, 8], [[7, 8, 32]]⟩,
  ⟨[], 1, [6, 11], [[6, 8, 11]]⟩,
  ⟨[(1, 3)], 2, [10, 33], [[10, 11, 35], [33, 35, 38]]⟩,
  ⟨[(0, 4)], 1, [29, 30], [[29, 30, 31]]⟩,
  ⟨[(2, 5)], 2, [3, 4], [[4, 5, 29], [3, 5, 7]]⟩,
  ⟨[(0, 5)], 1, [34, 37], [[33, 34, 37]]⟩,
  ⟨[(5, 6)], 1, [15, 16], [[15, 16, 34]]⟩,
  ⟨[(3, 7)], 2, [9, 12], [[12, 13, 15], [9, 10, 13]]⟩,
  ⟨[(2, 7)], 1, [27, 28], [[27, 28, 30]]⟩,
  ⟨[(7, 8)], 1, [2], [[1, 2, 27]]⟩,
  ⟨[(0, 7)], 2, [0], [[0, 2, 4]]⟩,
  ⟨[(3, 7)], 1, [14, 19], [[14, 16, 19]]⟩,
  ⟨[(5, 7)], 2, [18, 36], [[18, 19, 39], [36, 37, 39]]⟩,
  ⟨[(0, 8)], 1, [25, 26], [[25, 26, 28]]⟩,
  ⟨[(0, 8)], 2, [22, 24], [[22, 23, 26], [23, 24, 36]]⟩,
  ⟨[(7, 8)], 2, [17, 20], [[17, 18, 21], [20, 21, 24]]⟩,
  ⟨[(0, 3), (1, 4), (2, 4), (3, 6), (6, 8), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 33, 1097, 9589321, 283209, 70217, 265],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [], [], [8], [], [], [16], [], [], [], [20], [], [12], [], [11, 12], [], [], [], [7], [], [0], [], [], [0, 1], [], [2], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [2, 4], [8, 15], [0, 1, 3, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [0, 1, 3, 5, 6, 7, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22], [16, 21], [0, 1, 3, 5, 6, 7, 11, 12, 13, 14], [11, 12, 13], [18, 20], [0, 1, 3], [0, 1, 3, 5, 6, 7], [0, 1, 3, 5, 6, 7, 11, 12, 13, 14, 18, 19, 20], [5, 7]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2627


open D2627
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2627
noncomputable def D1773seed1_0 := weave 16 Bench.D1773.init Bench.D2627.init
theorem D1773v0 : Verified Wide11x1.dims Wide11x1.wires D1773seed1_0 0 D1773seed1_0 := start _ _ _
theorem D1773ck12 : checkChunk Wide11x1.dims Wide11x1.wires (validMask Wide11x1.dims) 12 D1773seed1_0 = true := by decide +kernel
theorem D1773v12 : Verified Wide11x1.dims Wide11x1.wires D1773seed1_0 12 (validMask Wide11x1.dims) := chunk_verified (n:=12) Wide11x1.good Wide11x1.perm D1773v0 D1773ck12
theorem D1773split1_0 : Full gs net Bench.D1773.init 12 ∧ Full gs net Bench.D2627.init 12 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D1773v12
theorem Bench.D1773.result : Certified Bench.D1773.D1773.patch 12 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1773.program_ok routing D1773split1_0.1
#print axioms Bench.D1773.result
theorem Bench.D2627.result : Certified Bench.D2627.D2627.patch 12 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2627.program_ok routing D1773split1_0.2
#print axioms Bench.D2627.result
