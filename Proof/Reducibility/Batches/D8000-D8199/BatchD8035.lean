import Wide13x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires13 Routes13
namespace Bench.D8035
namespace D8035
noncomputable def patch : Patch := ⟨13, 9, [(0, 1), (0, 12), (0, 20), (1, 2), (1, 13), (1, 20), (2, 3), (2, 13), (3, 4), (3, 13), (3, 14), (4, 5), (4, 14), (5, 6), (5, 14), (5, 15), (6, 7), (6, 15), (6, 16), (7, 8), (7, 16), (7, 17), (8, 9), (8, 17), (8, 18), (9, 10), (9, 18), (9, 19), (10, 11), (10, 19), (10, 21), (11, 12), (11, 21), (12, 20), (12, 21), (13, 14), (13, 15), (13, 16), (13, 17), (13, 18), (13, 19), (13, 20), (14, 15), (15, 16), (16, 17), (17, 18), (18, 19), (19, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [20, 21, 44], [[20, 21, 44]]⟩,
  ⟨[(0, 2)], 1, [16, 18], [[16, 18, 20]]⟩,
  ⟨[(0, 3)], 1, [37, 38], [[37, 38, 44]]⟩,
  ⟨[(0, 4)], 2, [17, 36], [[36, 37, 43], [17, 18, 43]]⟩,
  ⟨[(1, 4)], 1, [19, 23], [[19, 21, 23]]⟩,
  ⟨[(0, 4)], 2, [24, 39], [[23, 24, 45], [38, 39, 45]]⟩,
  ⟨[], 1, [40, 46], [[39, 40, 46]]⟩,
  ⟨[], 1, [26, 27], [[26, 27, 46]]⟩,
  ⟨[], 1, [25, 29], [[25, 27, 29]]⟩,
  ⟨[], 1, [30, 48], [[29, 30, 48]]⟩,
  ⟨[(5, 8)], 2, [41, 49], [[40, 41, 47], [47, 48, 49]]⟩,
  ⟨[(4, 8), (6, 9)], 2, [22], [[22, 24, 26]]⟩,
  ⟨[(1, 8)], 1, [35, 42], [[35, 36, 42]]⟩,
  ⟨[(3, 8)], 2, [13, 14], [[14, 15, 42], [13, 15, 17]]⟩,
  ⟨[(5, 9)], 1, [28, 32], [[28, 30, 32]]⟩,
  ⟨[(6, 9)], 2, [31, 33], [[31, 32, 34], [33, 34, 49]]⟩,
  ⟨[], 1, [2], [[1, 2, 33]]⟩,
  ⟨[(4, 9)], 2, [0, 4], [[0, 2, 5], [4, 5, 41]]⟩,
  ⟨[], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(3, 10)], 2, [6, 10], [[9, 10, 35], [6, 7, 9]]⟩,
  ⟨[(5, 10)], 2, [8, 11], [[11, 12, 14], [8, 10, 12]]⟩,
  ⟨[(0, 9), (1, 3), (2, 5), (3, 10), (4, 11), (5, 8), (6, 8), (7, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 1097, 35145, 272713, 2173257, 17377609, 139012425, 4, 1112090953],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [], [], [], [5], [], [4], [], [3, 4], [], [], [1], [], [0, 1], [], [], [12], [], [], [27], [], [], [23], [], [], [14], [], [], [18], [], [], [10], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [8, 10], [2, 3, 4], [0, 1, 2, 3, 4, 11, 13], [0, 1, 2, 3, 4, 11, 12, 13, 24, 25], [0, 1, 2, 3, 4, 11, 12, 13, 24, 25, 26, 27, 28], [0, 1, 2, 3, 4, 11, 12, 13, 21, 22, 23, 24, 25, 26, 27, 28], [0, 1, 2, 3, 4, 11, 12, 13, 14, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [5, 6], [0, 1, 11], [12, 25], [27, 28], [21, 23], [14, 19], [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [17, 18], [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D8035


open D8035
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D8035
namespace Bench.D8037
namespace D8037
noncomputable def patch : Patch := ⟨13, 9, [(0, 1), (0, 12), (0, 19), (0, 21), (1, 2), (1, 21), (2, 3), (2, 13), (2, 21), (3, 4), (3, 13), (3, 20), (4, 5), (4, 20), (5, 6), (5, 18), (5, 20), (6, 7), (6, 16), (6, 18), (7, 8), (7, 14), (7, 16), (8, 9), (8, 14), (9, 10), (9, 14), (9, 15), (10, 11), (10, 15), (11, 12), (11, 15), (11, 17), (12, 17), (12, 19), (13, 14), (13, 15), (13, 16), (13, 17), (13, 18), (13, 19), (13, 20), (13, 21), (14, 15), (14, 16), (15, 17), (16, 18), (17, 19), (18, 20), (19, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 34], [[1, 2, 34]]⟩,
  ⟨[], 1, [33, 47], [[33, 34, 47]]⟩,
  ⟨[(0, 2)], 1, [3, 49], [[2, 3, 49]]⟩,
  ⟨[(0, 2)], 2, [38, 42], [[40, 42, 49], [38, 40, 47]]⟩,
  ⟨[(1, 3)], 1, [30, 32], [[30, 32, 33]]⟩,
  ⟨[(2, 3)], 2, [31, 36], [[31, 32, 45], [36, 38, 45]]⟩,
  ⟨[], 1, [35, 43], [[35, 36, 43]]⟩,
  ⟨[(4, 5)], 1, [37, 44], [[35, 37, 44]]⟩,
  ⟨[(5, 6)], 1, [39, 46], [[37, 39, 46]]⟩,
  ⟨[(6, 7)], 1, [41, 48], [[39, 41, 48]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 48]]⟩,
  ⟨[(6, 9)], 2, [14, 18], [[18, 19, 46], [14, 15, 19]]⟩,
  ⟨[(7, 9)], 1, [10, 11], [[10, 11, 41]]⟩,
  ⟨[(1, 10)], 2, [6, 8], [[6, 7, 10], [7, 8, 42]]⟩,
  ⟨[(5, 9), (7, 10)], 2, [17, 21], [[21, 22, 44], [17, 18, 22]]⟩,
  ⟨[(1, 9), (6, 10)], 2, [9, 12], [[12, 13, 16], [9, 11, 13]]⟩,
  ⟨[(4, 10)], 1, [26, 27], [[26, 27, 43]]⟩,
  ⟨[(6, 11)], 2, [20, 23], [[23, 24, 26], [20, 21, 24]]⟩,
  ⟨[(3, 10), (6, 11)], 2, [25, 28], [[28, 29, 31], [25, 27, 29]]⟩,
  ⟨[(0, 10), (7, 11)], 2, [0, 4], [[0, 3, 5], [4, 5, 8]]⟩,
  ⟨[(0, 10), (1, 11), (2, 5), (3, 9), (5, 8), (6, 11), (7, 9), (8, 11), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[145, 2249297, 143807057, 283217, 4606546513, 37457, 4, 2129, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [], [], [], [0], [], [], [0, 1], [], [11], [], [], [8], [], [], [7, 8], [], [], [15], [], [], [10], [], [5], [], [4, 5], [], [], [3], [], [2, 3], [], [23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19], [4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20], [7, 8, 11, 13, 14, 15, 16, 17, 18], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [7, 8, 11, 13, 16, 17], [0, 1, 12, 24, 26], [11, 13], [0, 1, 12], [4, 5, 6], [9, 10], [2, 3, 21], [14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26], [7, 8, 16], [26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D8037


open D8037
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D8037
noncomputable def D8035seed1_0 := weave 19 Bench.D8035.init Bench.D8037.init
theorem D8035v0 : Verified Wide13x1.dims Wide13x1.wires D8035seed1_0 0 D8035seed1_0 := start _ _ _
def D8035x7 := expandRows Wide13x1.dims (snapshot% (compressRows Wide13x1.dims (Probe.Feasible.step Wide13x1.dims Wide13x1.wires (Probe.Feasible.step Wide13x1.dims Wide13x1.wires (Probe.Feasible.step Wide13x1.dims Wide13x1.wires (Probe.Feasible.step Wide13x1.dims Wide13x1.wires (Probe.Feasible.step Wide13x1.dims Wide13x1.wires (Probe.Feasible.step Wide13x1.dims Wide13x1.wires (Probe.Feasible.step Wide13x1.dims Wide13x1.wires (weave 19 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [20, 21, 44], [[20, 21, 44]]⟩,
  ⟨[(0, 2)], 1, [16, 18], [[16, 18, 20]]⟩,
  ⟨[(0, 3)], 1, [37, 38], [[37, 38, 44]]⟩,
  ⟨[(0, 4)], 2, [17, 36], [[36, 37, 43], [17, 18, 43]]⟩,
  ⟨[(1, 4)], 1, [19, 23], [[19, 21, 23]]⟩,
  ⟨[(0, 4)], 2, [24, 39], [[23, 24, 45], [38, 39, 45]]⟩,
  ⟨[], 1, [40, 46], [[39, 40, 46]]⟩,
  ⟨[], 1, [26, 27], [[26, 27, 46]]⟩,
  ⟨[], 1, [25, 29], [[25, 27, 29]]⟩,
  ⟨[], 1, [30, 48], [[29, 30, 48]]⟩,
  ⟨[(5, 8)], 2, [41, 49], [[40, 41, 47], [47, 48, 49]]⟩,
  ⟨[(4, 8), (6, 9)], 2, [22], [[22, 24, 26]]⟩,
  ⟨[(1, 8)], 1, [35, 42], [[35, 36, 42]]⟩,
  ⟨[(3, 8)], 2, [13, 14], [[14, 15, 42], [13, 15, 17]]⟩,
  ⟨[(5, 9)], 1, [28, 32], [[28, 30, 32]]⟩,
  ⟨[(6, 9)], 2, [31, 33], [[31, 32, 34], [33, 34, 49]]⟩,
  ⟨[], 1, [2], [[1, 2, 33]]⟩,
  ⟨[(4, 9)], 2, [0, 4], [[0, 2, 5], [4, 5, 41]]⟩,
  ⟨[], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(3, 10)], 2, [6, 10], [[9, 10, 35], [6, 7, 9]]⟩,
  ⟨[(5, 10)], 2, [8, 11], [[11, 12, 14], [8, 10, 12]]⟩,
  ⟨[(0, 9), (1, 3), (2, 5), (3, 10), (4, 11), (5, 8), (6, 8), (7, 9), (8, 10)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [2, 34], [[1, 2, 34]]⟩,
  ⟨[], 1, [33, 47], [[33, 34, 47]]⟩,
  ⟨[(0, 2)], 1, [3, 49], [[2, 3, 49]]⟩,
  ⟨[(0, 2)], 2, [38, 42], [[40, 42, 49], [38, 40, 47]]⟩,
  ⟨[(1, 3)], 1, [30, 32], [[30, 32, 33]]⟩,
  ⟨[(2, 3)], 2, [31, 36], [[31, 32, 45], [36, 38, 45]]⟩,
  ⟨[], 1, [35, 43], [[35, 36, 43]]⟩,
  ⟨[(4, 5)], 1, [37, 44], [[35, 37, 44]]⟩,
  ⟨[(5, 6)], 1, [39, 46], [[37, 39, 46]]⟩,
  ⟨[(6, 7)], 1, [41, 48], [[39, 41, 48]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 48]]⟩,
  ⟨[(6, 9)], 2, [14, 18], [[18, 19, 46], [14, 15, 19]]⟩,
  ⟨[(7, 9)], 1, [10, 11], [[10, 11, 41]]⟩,
  ⟨[(1, 10)], 2, [6, 8], [[6, 7, 10], [7, 8, 42]]⟩,
  ⟨[(5, 9), (7, 10)], 2, [17, 21], [[21, 22, 44], [17, 18, 22]]⟩,
  ⟨[(1, 9), (6, 10)], 2, [9, 12], [[12, 13, 16], [9, 11, 13]]⟩,
  ⟨[(4, 10)], 1, [26, 27], [[26, 27, 43]]⟩,
  ⟨[(6, 11)], 2, [20, 23], [[23, 24, 26], [20, 21, 24]]⟩,
  ⟨[(3, 10), (6, 11)], 2, [25, 28], [[28, 29, 31], [25, 27, 29]]⟩,
  ⟨[(0, 10), (7, 11)], 2, [0, 4], [[0, 3, 5], [4, 5, 8]]⟩,
  ⟨[(0, 10), (1, 11), (2, 5), (3, 9), (5, 8), (6, 11), (7, 9), (8, 11), (9, 10)], 0, [], []⟩] cnv)))))))))))
theorem D8035ck7 : checkChunk Wide13x1.dims Wide13x1.wires D8035x7 7 D8035seed1_0 = true := by decide +kernel
theorem D8035v7 : Verified Wide13x1.dims Wide13x1.wires D8035seed1_0 7 D8035x7 := chunk_verified (n:=7) Wide13x1.good Wide13x1.perm D8035v0 D8035ck7
theorem D8035ck11 : checkChunk Wide13x1.dims Wide13x1.wires (validMask Wide13x1.dims) 4 D8035x7 = true := by decide +kernel
theorem D8035v11 : Verified Wide13x1.dims Wide13x1.wires D8035seed1_0 11 (validMask Wide13x1.dims) := chunk_verified (n:=4) Wide13x1.good Wide13x1.perm D8035v7 D8035ck11
theorem D8035split1_0 : Full gs net Bench.D8035.init 11 ∧ Full gs net Bench.D8037.init 11 :=
  split_batch (n:=19) routing.layout Wide13x1.good Wide13x1.mapped rfl D8035v11
theorem Bench.D8035.result : Certified Bench.D8035.D8035.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D8035.program_ok routing D8035split1_0.1
#print axioms Bench.D8035.result
theorem Bench.D8037.result : Certified Bench.D8037.D8037.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D8037.program_ok routing D8035split1_0.2
#print axioms Bench.D8037.result
