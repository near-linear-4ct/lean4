import Wide13x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires13 Routes13
namespace Bench.D8133
namespace D8133
noncomputable def patch : Patch := ⟨13, 9, [(0, 1), (0, 12), (0, 13), (0, 20), (1, 2), (1, 13), (2, 3), (2, 13), (2, 14), (3, 4), (3, 14), (4, 5), (4, 14), (4, 15), (5, 6), (5, 15), (5, 16), (6, 7), (6, 16), (6, 17), (6, 21), (7, 8), (7, 21), (8, 9), (8, 18), (8, 21), (9, 10), (9, 18), (10, 11), (10, 18), (10, 19), (11, 12), (11, 19), (11, 20), (12, 20), (13, 14), (13, 15), (13, 16), (13, 17), (13, 18), (13, 19), (13, 20), (14, 15), (15, 16), (16, 17), (17, 18), (17, 21), (18, 19), (18, 21), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 34], [[1, 3, 34]]⟩,
  ⟨[], 1, [31, 33], [[31, 33, 34]]⟩,
  ⟨[], 1, [32, 49], [[32, 33, 49]]⟩,
  ⟨[(0, 2)], 2, [2, 40], [[40, 41, 49], [2, 3, 41]]⟩,
  ⟨[(0, 3)], 1, [28, 30], [[28, 30, 32]]⟩,
  ⟨[(0, 3)], 2, [29, 39], [[29, 30, 47], [39, 40, 47]]⟩,
  ⟨[], 1, [38, 45], [[38, 39, 45]]⟩,
  ⟨[(4, 5)], 1, [37, 44], [[37, 38, 44]]⟩,
  ⟨[], 1, [18, 19], [[18, 19, 44]]⟩,
  ⟨[(6, 7)], 1, [14, 16], [[14, 16, 18]]⟩,
  ⟨[(5, 7)], 2, [15, 36], [[15, 16, 43], [36, 37, 43]]⟩,
  ⟨[(7, 8)], 1, [11, 13], [[11, 13, 15]]⟩,
  ⟨[(7, 8)], 2, [12, 35], [[12, 13, 42], [35, 36, 42]]⟩,
  ⟨[(4, 8), (6, 9)], 2, [20, 48], [[19, 20, 46], [45, 46, 48]]⟩,
  ⟨[], 1, [24, 25], [[24, 25, 48]]⟩,
  ⟨[(3, 10)], 2, [23, 26], [[23, 24, 27], [26, 27, 29]]⟩,
  ⟨[(3, 9), (8, 10)], 2, [17, 21], [[21, 22, 25], [17, 20, 22]]⟩,
  ⟨[(6, 10)], 1, [7, 8], [[7, 8, 35]]⟩,
  ⟨[(2, 11)], 2, [0, 4], [[4, 5, 7], [0, 2, 5]]⟩,
  ⟨[(2, 10), (4, 11)], 2, [6, 9], [[9, 10, 12], [6, 8, 10]]⟩,
  ⟨[(0, 2), (1, 4), (2, 10), (3, 11), (4, 7), (6, 9), (7, 9), (8, 11), (9, 11)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 273, 8785, 68177, 543313, 19024465, 1151486545, 8, 1067601],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [], [], [], [3], [], [2, 3], [], [], [1], [], [0, 1], [], [], [14], [], [], [17], [], [], [], [6], [], [], [5, 6], [], [7], [], [7, 8], [], [], [23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 4], [0, 1, 2, 3, 4, 12, 13], [0, 1, 2, 3, 4, 12, 13, 14, 15, 16], [0, 1, 2, 3, 4, 12, 13, 14, 15, 16, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [25], [0, 1, 12], [14, 15], [17, 18], [5, 6, 9, 10, 11], [10], [7, 8, 21], [5, 6, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D8133


open D8133
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D8133
namespace Bench.D8194
namespace D8194
noncomputable def patch : Patch := ⟨13, 9, [(0, 1), (0, 12), (0, 13), (0, 18), (1, 2), (1, 13), (2, 3), (2, 13), (2, 15), (3, 4), (3, 15), (3, 16), (4, 5), (4, 16), (4, 17), (5, 6), (5, 17), (6, 7), (6, 14), (6, 17), (7, 8), (7, 14), (8, 9), (8, 14), (8, 21), (9, 10), (9, 21), (10, 11), (10, 20), (10, 21), (11, 12), (11, 19), (11, 20), (12, 18), (12, 19), (13, 14), (13, 15), (13, 18), (14, 15), (14, 16), (14, 17), (14, 18), (14, 19), (14, 20), (14, 21), (15, 16), (16, 17), (18, 19), (19, 20), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [6, 8, 10], [[6, 8, 10]]⟩,
  ⟨[], 1, [11, 45], [[10, 11, 45]]⟩,
  ⟨[], 1, [38, 39], [[38, 39, 45]]⟩,
  ⟨[(1, 4)], 2, [7, 35], [[7, 8, 36], [35, 36, 38]]⟩,
  ⟨[], 0, [33, 34, 47], [[33, 34, 47]]⟩,
  ⟨[(6, 7)], 1, [30, 31], [[30, 31, 34]]⟩,
  ⟨[(6, 8)], 1, [41, 42], [[41, 42, 47]]⟩,
  ⟨[(6, 8)], 2, [32, 43], [[31, 32, 48], [42, 43, 48]]⟩,
  ⟨[(4, 8), (6, 9)], 2, [37], [[35, 37, 41]]⟩,
  ⟨[(5, 8)], 1, [3], [[1, 3, 33]]⟩,
  ⟨[(5, 7)], 2, [2], [[2, 3, 37]]⟩,
  ⟨[(3, 6)], 2, [0, 4], [[0, 2, 5], [4, 5, 7]]⟩,
  ⟨[(3, 7)], 1, [44, 49], [[43, 44, 49]]⟩,
  ⟨[(4, 7)], 2, [27, 29], [[28, 29, 49], [27, 28, 32]]⟩,
  ⟨[(1, 8)], 1, [40, 46], [[39, 40, 46]]⟩,
  ⟨[(2, 8)], 2, [9, 14], [[13, 14, 46], [9, 11, 13]]⟩,
  ⟨[(2, 9)], 1, [18, 19], [[18, 19, 40]]⟩,
  ⟨[(2, 9)], 2, [12, 15], [[12, 14, 16], [15, 16, 19]]⟩,
  ⟨[(2, 10)], 1, [17, 21], [[17, 18, 21]]⟩,
  ⟨[(4, 10)], 2, [20, 24], [[23, 24, 44], [20, 21, 23]]⟩,
  ⟨[(1, 10)], 2, [22, 25], [[22, 24, 26], [25, 26, 29]]⟩,
  ⟨[(0, 6), (1, 3), (2, 6), (3, 8), (4, 9), (5, 6), (6, 9), (7, 8), (8, 10), (9, 11)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 299601, 273, 2129, 16977, 8, 2320667217, 307401297, 17994321],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [], [], [], [14], [], [14, 15], [], [], [28], [], [], [9], [], [], [5], [], [], [5, 6], [], [4], [], [3, 4], [], [], [0], [], [], [0, 1], [], [], [12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [22], [5, 6, 7, 8, 9, 10, 14, 15, 24, 25, 26, 27, 28], [14, 15, 24], [16], [5, 6, 7, 8, 9, 10, 26, 27, 28], [5, 6, 7, 8, 9, 10], [5, 6, 7], [5, 6, 7, 8, 9, 10, 14, 15, 16, 18, 24, 25, 26, 27, 28], [0, 1, 2, 3, 4, 11, 12, 13, 19, 20], [0, 1, 2, 3, 4, 11, 13], [2, 3, 4], [27, 28], [8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 24, 25, 26, 27, 28], [12, 19], [0, 1, 11]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D8194


open D8194
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D8194
noncomputable def D8133seed1_0 := weave 19 Bench.D8133.init Bench.D8194.init
theorem D8133v0 : Verified Wide13x1.dims Wide13x1.wires D8133seed1_0 0 D8133seed1_0 := start _ _ _
def D8133x7 := expandRows Wide13x1.dims (snapshot% (compressRows Wide13x1.dims (Probe.Feasible.step Wide13x1.dims Wide13x1.wires (Probe.Feasible.step Wide13x1.dims Wide13x1.wires (Probe.Feasible.step Wide13x1.dims Wide13x1.wires (Probe.Feasible.step Wide13x1.dims Wide13x1.wires (Probe.Feasible.step Wide13x1.dims Wide13x1.wires (Probe.Feasible.step Wide13x1.dims Wide13x1.wires (Probe.Feasible.step Wide13x1.dims Wide13x1.wires (weave 19 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [3, 34], [[1, 3, 34]]⟩,
  ⟨[], 1, [31, 33], [[31, 33, 34]]⟩,
  ⟨[], 1, [32, 49], [[32, 33, 49]]⟩,
  ⟨[(0, 2)], 2, [2, 40], [[40, 41, 49], [2, 3, 41]]⟩,
  ⟨[(0, 3)], 1, [28, 30], [[28, 30, 32]]⟩,
  ⟨[(0, 3)], 2, [29, 39], [[29, 30, 47], [39, 40, 47]]⟩,
  ⟨[], 1, [38, 45], [[38, 39, 45]]⟩,
  ⟨[(4, 5)], 1, [37, 44], [[37, 38, 44]]⟩,
  ⟨[], 1, [18, 19], [[18, 19, 44]]⟩,
  ⟨[(6, 7)], 1, [14, 16], [[14, 16, 18]]⟩,
  ⟨[(5, 7)], 2, [15, 36], [[15, 16, 43], [36, 37, 43]]⟩,
  ⟨[(7, 8)], 1, [11, 13], [[11, 13, 15]]⟩,
  ⟨[(7, 8)], 2, [12, 35], [[12, 13, 42], [35, 36, 42]]⟩,
  ⟨[(4, 8), (6, 9)], 2, [20, 48], [[19, 20, 46], [45, 46, 48]]⟩,
  ⟨[], 1, [24, 25], [[24, 25, 48]]⟩,
  ⟨[(3, 10)], 2, [23, 26], [[23, 24, 27], [26, 27, 29]]⟩,
  ⟨[(3, 9), (8, 10)], 2, [17, 21], [[21, 22, 25], [17, 20, 22]]⟩,
  ⟨[(6, 10)], 1, [7, 8], [[7, 8, 35]]⟩,
  ⟨[(2, 11)], 2, [0, 4], [[4, 5, 7], [0, 2, 5]]⟩,
  ⟨[(2, 10), (4, 11)], 2, [6, 9], [[9, 10, 12], [6, 8, 10]]⟩,
  ⟨[(0, 2), (1, 4), (2, 10), (3, 11), (4, 7), (6, 9), (7, 9), (8, 11), (9, 11)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [6, 8, 10], [[6, 8, 10]]⟩,
  ⟨[], 1, [11, 45], [[10, 11, 45]]⟩,
  ⟨[], 1, [38, 39], [[38, 39, 45]]⟩,
  ⟨[(1, 4)], 2, [7, 35], [[7, 8, 36], [35, 36, 38]]⟩,
  ⟨[], 0, [33, 34, 47], [[33, 34, 47]]⟩,
  ⟨[(6, 7)], 1, [30, 31], [[30, 31, 34]]⟩,
  ⟨[(6, 8)], 1, [41, 42], [[41, 42, 47]]⟩,
  ⟨[(6, 8)], 2, [32, 43], [[31, 32, 48], [42, 43, 48]]⟩,
  ⟨[(4, 8), (6, 9)], 2, [37], [[35, 37, 41]]⟩,
  ⟨[(5, 8)], 1, [3], [[1, 3, 33]]⟩,
  ⟨[(5, 7)], 2, [2], [[2, 3, 37]]⟩,
  ⟨[(3, 6)], 2, [0, 4], [[0, 2, 5], [4, 5, 7]]⟩,
  ⟨[(3, 7)], 1, [44, 49], [[43, 44, 49]]⟩,
  ⟨[(4, 7)], 2, [27, 29], [[28, 29, 49], [27, 28, 32]]⟩,
  ⟨[(1, 8)], 1, [40, 46], [[39, 40, 46]]⟩,
  ⟨[(2, 8)], 2, [9, 14], [[13, 14, 46], [9, 11, 13]]⟩,
  ⟨[(2, 9)], 1, [18, 19], [[18, 19, 40]]⟩,
  ⟨[(2, 9)], 2, [12, 15], [[12, 14, 16], [15, 16, 19]]⟩,
  ⟨[(2, 10)], 1, [17, 21], [[17, 18, 21]]⟩,
  ⟨[(4, 10)], 2, [20, 24], [[23, 24, 44], [20, 21, 23]]⟩,
  ⟨[(1, 10)], 2, [22, 25], [[22, 24, 26], [25, 26, 29]]⟩,
  ⟨[(0, 6), (1, 3), (2, 6), (3, 8), (4, 9), (5, 6), (6, 9), (7, 8), (8, 10), (9, 11)], 0, [], []⟩] cnv)))))))))))
theorem D8133ck7 : checkChunk Wide13x1.dims Wide13x1.wires D8133x7 7 D8133seed1_0 = true := by decide +kernel
theorem D8133v7 : Verified Wide13x1.dims Wide13x1.wires D8133seed1_0 7 D8133x7 := chunk_verified (n:=7) Wide13x1.good Wide13x1.perm D8133v0 D8133ck7
theorem D8133ck13 : checkChunk Wide13x1.dims Wide13x1.wires (validMask Wide13x1.dims) 6 D8133x7 = true := by decide +kernel
theorem D8133v13 : Verified Wide13x1.dims Wide13x1.wires D8133seed1_0 13 (validMask Wide13x1.dims) := chunk_verified (n:=6) Wide13x1.good Wide13x1.perm D8133v7 D8133ck13
theorem D8133split1_0 : Full gs net Bench.D8133.init 13 ∧ Full gs net Bench.D8194.init 13 :=
  split_batch (n:=19) routing.layout Wide13x1.good Wide13x1.mapped rfl D8133v13
theorem Bench.D8133.result : Certified Bench.D8133.D8133.patch 13 :=
  DFlat.Cache.certify LocalDB.valid Bench.D8133.program_ok routing D8133split1_0.1
#print axioms Bench.D8133.result
theorem Bench.D8194.result : Certified Bench.D8194.D8194.patch 13 :=
  DFlat.Cache.certify LocalDB.valid Bench.D8194.program_ok routing D8133split1_0.2
#print axioms Bench.D8194.result
