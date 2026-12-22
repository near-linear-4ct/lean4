import Wide13x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires13 Routes13
namespace Bench.D0424
namespace D0424
noncomputable def patch : Patch := ⟨13, 8, [(0, 1), (0, 12), (0, 20), (1, 2), (1, 18), (1, 20), (2, 3), (2, 18), (3, 4), (3, 16), (3, 18), (4, 5), (4, 16), (5, 6), (5, 16), (5, 17), (6, 7), (6, 17), (7, 8), (7, 17), (7, 19), (8, 9), (8, 13), (8, 15), (8, 19), (9, 10), (9, 15), (10, 11), (10, 14), (10, 15), (11, 12), (11, 14), (12, 14), (12, 20), (13, 14), (13, 15), (13, 16), (13, 18), (13, 19), (13, 20), (14, 15), (14, 20), (16, 17), (16, 18), (16, 19), (17, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 33], [[1, 2, 33]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 46], [[4, 5, 46]]⟩,
  ⟨[], 1, [37, 39], [[37, 39, 46]]⟩,
  ⟨[(0, 3)], 2, [32, 34], [[34, 39, 41], [32, 33, 41]]⟩,
  ⟨[(0, 4)], 1, [36, 43], [[36, 37, 43]]⟩,
  ⟨[], 1, [9, 10], [[9, 10, 43]]⟩,
  ⟨[(2, 5)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(0, 6)], 1, [35, 40], [[34, 35, 40]]⟩,
  ⟨[], 1, [28, 29], [[28, 29, 40]]⟩,
  ⟨[(6, 8)], 1, [22, 23], [[22, 23, 35]]⟩,
  ⟨[(6, 8)], 2, [21, 25], [[25, 26, 29], [21, 23, 26]]⟩,
  ⟨[(3, 8), (7, 9)], 2, [27, 30], [[30, 31, 32], [27, 28, 31]]⟩,
  ⟨[(4, 8), (6, 9)], 2, [24, 44], [[22, 24, 38], [36, 38, 44]]⟩,
  ⟨[(8, 9)], 1, [18, 20], [[18, 20, 24]]⟩,
  ⟨[(8, 9)], 2, [19, 42], [[42, 44, 45], [19, 20, 45]]⟩,
  ⟨[(2, 10)], 1, [8, 12], [[8, 9, 12]]⟩,
  ⟨[(2, 10)], 2, [11, 15], [[11, 12, 14], [14, 15, 42]]⟩,
  ⟨[(9, 10)], 2, [13, 16], [[16, 17, 19], [13, 15, 17]]⟩,
  ⟨[(0, 1), (1, 5), (2, 5), (3, 5), (4, 9), (5, 10), (6, 11), (7, 8), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4532553, 304425289, 8726857, 585, 35145, 17, 1124681, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [], [25], [], [18], [], [], [17, 18], [], [4], [], [2, 4], [], [], [1], [], [0, 1], [], [], [], [], [7], [], [13], [], [], [12, 13], [], [11], [10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [12, 13, 14, 15, 16], [14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 17, 18, 19, 20], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 17, 18, 19, 20, 23, 24, 25], [12, 13, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25], [2, 3, 4], [17, 18, 19], [0, 1, 2, 3, 4, 5, 6], [0, 1, 6], [24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0424


open D0424
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0424
namespace Bench.D1836
namespace D1836
noncomputable def patch : Patch := ⟨13, 9, [(0, 1), (0, 12), (0, 21), (1, 2), (1, 20), (1, 21), (2, 3), (2, 20), (3, 4), (3, 18), (3, 20), (4, 5), (4, 16), (4, 18), (5, 6), (5, 16), (6, 7), (6, 14), (6, 16), (6, 17), (7, 8), (7, 14), (8, 9), (8, 14), (8, 15), (9, 10), (9, 15), (10, 11), (10, 13), (10, 15), (11, 12), (11, 13), (11, 17), (11, 19), (12, 19), (12, 21), (13, 14), (13, 15), (13, 17), (14, 15), (14, 17), (16, 17), (16, 18), (17, 18), (17, 19), (17, 20), (18, 20), (19, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 4, 7], [[3, 4, 7]]⟩,
  ⟨[(1, 2)], 1, [5, 49], [[4, 5, 49]]⟩,
  ⟨[], 1, [47, 48], [[47, 48, 49]]⟩,
  ⟨[(3, 4)], 1, [44, 45], [[44, 45, 47]]⟩,
  ⟨[(1, 5)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(1, 5)], 2, [9, 43], [[43, 45, 46], [9, 10, 46]]⟩,
  ⟨[], 1, [41, 42], [[41, 42, 43]]⟩,
  ⟨[(5, 6)], 2, [8, 12], [[8, 9, 13], [12, 13, 42]]⟩,
  ⟨[(4, 7)], 1, [32, 33], [[32, 33, 44]]⟩,
  ⟨[(3, 7)], 2, [30, 35], [[30, 33, 34], [34, 35, 48]]⟩,
  ⟨[], 1, [2], [[1, 2, 35]]⟩,
  ⟨[(2, 7)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(5, 7)], 1, [18, 19], [[18, 19, 41]]⟩,
  ⟨[(3, 8)], 1, [31, 38], [[31, 32, 38]]⟩,
  ⟨[(3, 8)], 2, [17, 36], [[17, 19, 40], [36, 38, 40]]⟩,
  ⟨[], 1, [37, 39], [[36, 37, 39]]⟩,
  ⟨[(3, 10)], 2, [27, 29], [[28, 29, 37], [27, 28, 31]]⟩,
  ⟨[(4, 9), (7, 10)], 2, [11, 14], [[14, 15, 18], [11, 12, 15]]⟩,
  ⟨[(3, 10)], 1, [23, 24], [[23, 24, 39]]⟩,
  ⟨[(7, 10)], 2, [22, 25], [[22, 24, 26], [25, 26, 29]]⟩,
  ⟨[(7, 10), (8, 11)], 2, [16, 20], [[16, 17, 21], [20, 21, 23]]⟩,
  ⟨[(0, 5), (1, 5), (2, 5), (3, 6), (4, 9), (5, 6), (6, 10), (7, 11), (8, 11), (9, 11), (10, 11)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[307317065, 149833, 17910089, 4425, 543049, 585, 8763033929, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [], [], [], [14], [], [28], [], [], [24, 28], [], [], [19], [], [6], [], [], [5, 6], [], [], [0], [], [0, 1], [], [], [2], [], [], [2, 3], [], [8], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12], [], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [0, 1, 2, 3, 4, 7, 9], [2, 3, 7], [0, 1, 2, 3, 4, 7, 9, 10, 11], [0, 1, 4], [10], [5, 6, 13], [19, 20], [5, 6, 13, 19, 20, 21], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 18], [5, 6, 13, 19, 20, 21, 22, 23, 24, 28], [23, 24, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 19, 20, 21, 22, 23, 24, 25, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [14, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1836


open D1836
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1836
noncomputable def D0424seed1_0 := weave 19 Bench.D0424.init Bench.D1836.init
theorem D0424v0 : Verified Wide13x1.dims Wide13x1.wires D0424seed1_0 0 D0424seed1_0 := start _ _ _
def D0424x7 := expandRows Wide13x1.dims (snapshot% (compressRows Wide13x1.dims (Probe.Feasible.step Wide13x1.dims Wide13x1.wires (Probe.Feasible.step Wide13x1.dims Wide13x1.wires (Probe.Feasible.step Wide13x1.dims Wide13x1.wires (Probe.Feasible.step Wide13x1.dims Wide13x1.wires (Probe.Feasible.step Wide13x1.dims Wide13x1.wires (Probe.Feasible.step Wide13x1.dims Wide13x1.wires (Probe.Feasible.step Wide13x1.dims Wide13x1.wires (weave 19 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [2, 33], [[1, 2, 33]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 46], [[4, 5, 46]]⟩,
  ⟨[], 1, [37, 39], [[37, 39, 46]]⟩,
  ⟨[(0, 3)], 2, [32, 34], [[34, 39, 41], [32, 33, 41]]⟩,
  ⟨[(0, 4)], 1, [36, 43], [[36, 37, 43]]⟩,
  ⟨[], 1, [9, 10], [[9, 10, 43]]⟩,
  ⟨[(2, 5)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(0, 6)], 1, [35, 40], [[34, 35, 40]]⟩,
  ⟨[], 1, [28, 29], [[28, 29, 40]]⟩,
  ⟨[(6, 8)], 1, [22, 23], [[22, 23, 35]]⟩,
  ⟨[(6, 8)], 2, [21, 25], [[25, 26, 29], [21, 23, 26]]⟩,
  ⟨[(3, 8), (7, 9)], 2, [27, 30], [[30, 31, 32], [27, 28, 31]]⟩,
  ⟨[(4, 8), (6, 9)], 2, [24, 44], [[22, 24, 38], [36, 38, 44]]⟩,
  ⟨[(8, 9)], 1, [18, 20], [[18, 20, 24]]⟩,
  ⟨[(8, 9)], 2, [19, 42], [[42, 44, 45], [19, 20, 45]]⟩,
  ⟨[(2, 10)], 1, [8, 12], [[8, 9, 12]]⟩,
  ⟨[(2, 10)], 2, [11, 15], [[11, 12, 14], [14, 15, 42]]⟩,
  ⟨[(9, 10)], 2, [13, 16], [[16, 17, 19], [13, 15, 17]]⟩,
  ⟨[(0, 1), (1, 5), (2, 5), (3, 5), (4, 9), (5, 10), (6, 11), (7, 8), (8, 10), (9, 10)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [3, 4, 7], [[3, 4, 7]]⟩,
  ⟨[(1, 2)], 1, [5, 49], [[4, 5, 49]]⟩,
  ⟨[], 1, [47, 48], [[47, 48, 49]]⟩,
  ⟨[(3, 4)], 1, [44, 45], [[44, 45, 47]]⟩,
  ⟨[(1, 5)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(1, 5)], 2, [9, 43], [[43, 45, 46], [9, 10, 46]]⟩,
  ⟨[], 1, [41, 42], [[41, 42, 43]]⟩,
  ⟨[(5, 6)], 2, [8, 12], [[8, 9, 13], [12, 13, 42]]⟩,
  ⟨[(4, 7)], 1, [32, 33], [[32, 33, 44]]⟩,
  ⟨[(3, 7)], 2, [30, 35], [[30, 33, 34], [34, 35, 48]]⟩,
  ⟨[], 1, [2], [[1, 2, 35]]⟩,
  ⟨[(2, 7)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(5, 7)], 1, [18, 19], [[18, 19, 41]]⟩,
  ⟨[(3, 8)], 1, [31, 38], [[31, 32, 38]]⟩,
  ⟨[(3, 8)], 2, [17, 36], [[17, 19, 40], [36, 38, 40]]⟩,
  ⟨[], 1, [37, 39], [[36, 37, 39]]⟩,
  ⟨[(3, 10)], 2, [27, 29], [[28, 29, 37], [27, 28, 31]]⟩,
  ⟨[(4, 9), (7, 10)], 2, [11, 14], [[14, 15, 18], [11, 12, 15]]⟩,
  ⟨[(3, 10)], 1, [23, 24], [[23, 24, 39]]⟩,
  ⟨[(7, 10)], 2, [22, 25], [[22, 24, 26], [25, 26, 29]]⟩,
  ⟨[(7, 10), (8, 11)], 2, [16, 20], [[16, 17, 21], [20, 21, 23]]⟩,
  ⟨[(0, 5), (1, 5), (2, 5), (3, 6), (4, 9), (5, 6), (6, 10), (7, 11), (8, 11), (9, 11), (10, 11)], 0, [], []⟩] cnv)))))))))))
theorem D0424ck7 : checkChunk Wide13x1.dims Wide13x1.wires D0424x7 7 D0424seed1_0 = true := by decide +kernel
theorem D0424v7 : Verified Wide13x1.dims Wide13x1.wires D0424seed1_0 7 D0424x7 := chunk_verified (n:=7) Wide13x1.good Wide13x1.perm D0424v0 D0424ck7
def D0424x14 := expandRows Wide13x1.dims (snapshot% (compressRows Wide13x1.dims (Probe.Feasible.step Wide13x1.dims Wide13x1.wires (Probe.Feasible.step Wide13x1.dims Wide13x1.wires (Probe.Feasible.step Wide13x1.dims Wide13x1.wires (Probe.Feasible.step Wide13x1.dims Wide13x1.wires (Probe.Feasible.step Wide13x1.dims Wide13x1.wires (Probe.Feasible.step Wide13x1.dims Wide13x1.wires (Probe.Feasible.step Wide13x1.dims Wide13x1.wires D0424x7)))))))))
theorem D0424ck14 : checkChunk Wide13x1.dims Wide13x1.wires D0424x14 7 D0424x7 = true := by decide +kernel
theorem D0424v14 : Verified Wide13x1.dims Wide13x1.wires D0424seed1_0 14 D0424x14 := chunk_verified (n:=7) Wide13x1.good Wide13x1.perm D0424v7 D0424ck14
theorem D0424ck16 : checkChunk Wide13x1.dims Wide13x1.wires (validMask Wide13x1.dims) 2 D0424x14 = true := by decide +kernel
theorem D0424v16 : Verified Wide13x1.dims Wide13x1.wires D0424seed1_0 16 (validMask Wide13x1.dims) := chunk_verified (n:=2) Wide13x1.good Wide13x1.perm D0424v14 D0424ck16
theorem D0424split1_0 : Full gs net Bench.D0424.init 16 ∧ Full gs net Bench.D1836.init 16 :=
  split_batch (n:=19) routing.layout Wide13x1.good Wide13x1.mapped rfl D0424v16
theorem Bench.D0424.result : Certified Bench.D0424.D0424.patch 16 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0424.program_ok routing D0424split1_0.1
#print axioms Bench.D0424.result
theorem Bench.D1836.result : Certified Bench.D1836.D1836.patch 16 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1836.program_ok routing D0424split1_0.2
#print axioms Bench.D1836.result
