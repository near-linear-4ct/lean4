import Wide14x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires14 Routes14
namespace Bench.D2042
namespace D2042
noncomputable def patch : Patch := ⟨14, 9, [(0, 1), (0, 13), (0, 22), (1, 2), (1, 15), (1, 22), (2, 3), (2, 14), (2, 15), (3, 4), (3, 14), (3, 17), (4, 5), (4, 17), (5, 6), (5, 17), (5, 19), (6, 7), (6, 19), (7, 8), (7, 16), (7, 18), (7, 19), (8, 9), (8, 18), (9, 10), (9, 18), (9, 21), (10, 11), (10, 21), (11, 12), (11, 20), (11, 21), (12, 13), (12, 20), (13, 20), (13, 22), (14, 15), (14, 16), (14, 17), (14, 20), (15, 20), (15, 22), (16, 17), (16, 18), (16, 19), (16, 20), (16, 21), (17, 19), (18, 21), (20, 21), (20, 22)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [43, 45, 48], [[43, 45, 48]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 48]]⟩,
  ⟨[(0, 3)], 1, [38, 39], [[38, 39, 43]]⟩,
  ⟨[(2, 4)], 1, [12, 13], [[12, 13, 15]]⟩,
  ⟨[(2, 4)], 2, [9, 10], [[10, 11, 39], [9, 11, 13]]⟩,
  ⟨[(1, 5)], 1, [20, 22], [[20, 22, 45]]⟩,
  ⟨[(0, 5)], 2, [14, 17], [[14, 16, 18], [17, 18, 22]]⟩,
  ⟨[(1, 6)], 1, [6, 7], [[6, 7, 10]]⟩,
  ⟨[(3, 7)], 1, [40, 46], [[38, 40, 46]]⟩,
  ⟨[(3, 8)], 2, [8, 41], [[37, 40, 41], [7, 8, 37]]⟩,
  ⟨[(3, 8)], 1, [47, 50], [[46, 47, 50]]⟩,
  ⟨[(0, 9)], 2, [21, 49], [[44, 47, 49], [20, 21, 44]]⟩,
  ⟨[(3, 9)], 1, [42, 51], [[41, 42, 51]]⟩,
  ⟨[(7, 10)], 2, [3, 5], [[3, 4, 8], [4, 5, 42]]⟩,
  ⟨[(7, 10)], 1, [35, 36], [[35, 36, 51]]⟩,
  ⟨[], 1, [2], [[1, 2, 36]]⟩,
  ⟨[(7, 10)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(3, 10)], 1, [26, 27], [[26, 27, 49]]⟩,
  ⟨[(8, 11)], 2, [19, 23], [[23, 24, 26], [19, 21, 24]]⟩,
  ⟨[(0, 11)], 1, [31, 32], [[31, 32, 50]]⟩,
  ⟨[(7, 12)], 2, [30, 33], [[30, 31, 34], [33, 34, 35]]⟩,
  ⟨[(7, 11), (8, 12)], 2, [25, 28], [[28, 29, 32], [25, 27, 29]]⟩,
  ⟨[(0, 3), (1, 9), (2, 6), (3, 4), (4, 6), (6, 9), (7, 10), (8, 9), (9, 11), (10, 12), (11, 12)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 17, 1200713, 2121, 2249289, 70217, 2458538569, 143282761, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [8], [], [], [11], [], [20], [], [], [25], [], [25, 26], [], [], [21], [], [], [], [21, 22], [], [6], [], [5, 6], [], [], [1], [], [], [0, 1], [], [2], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [11, 18], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [20, 24], [0, 1, 4, 5, 6, 7, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 4, 5, 6, 7, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [8, 12], [21, 22, 23, 25, 26, 28, 29], [15], [21, 22, 23], [0, 1, 4, 5, 6, 7, 14, 15, 16], [5, 6, 7, 14, 15], [25, 26, 28], [5, 6, 7], [0, 1, 4], [0, 1, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2042


open D2042
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2042
namespace Bench.D2044
namespace D2044
noncomputable def patch : Patch := ⟨14, 9, [(0, 1), (0, 13), (0, 22), (1, 2), (1, 19), (1, 22), (2, 3), (2, 19), (3, 4), (3, 14), (3, 19), (4, 5), (4, 14), (5, 6), (5, 14), (5, 16), (6, 7), (6, 16), (7, 8), (7, 16), (7, 17), (8, 9), (8, 17), (8, 20), (9, 10), (9, 20), (10, 11), (10, 15), (10, 20), (11, 12), (11, 15), (11, 21), (12, 13), (12, 21), (13, 18), (13, 21), (13, 22), (14, 15), (14, 16), (14, 17), (14, 18), (14, 19), (15, 17), (15, 18), (15, 20), (15, 21), (16, 17), (17, 20), (18, 19), (18, 21), (18, 22), (19, 22)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 36], [[1, 2, 36]]⟩,
  ⟨[], 1, [34, 50], [[34, 36, 50]]⟩,
  ⟨[], 1, [48, 51], [[48, 50, 51]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[0, 2, 5], [4, 5, 51]]⟩,
  ⟨[(0, 3)], 1, [40, 41], [[40, 41, 48]]⟩,
  ⟨[(3, 4)], 1, [37, 43], [[37, 40, 43]]⟩,
  ⟨[(1, 4)], 2, [35, 45], [[43, 45, 49], [34, 35, 49]]⟩,
  ⟨[(1, 5)], 1, [39, 42], [[37, 39, 42]]⟩,
  ⟨[], 1, [44, 47], [[42, 44, 47]]⟩,
  ⟨[(6, 7)], 1, [27, 28], [[27, 28, 44]]⟩,
  ⟨[(1, 8)], 2, [26, 31], [[26, 27, 30], [30, 31, 45]]⟩,
  ⟨[(4, 7)], 2, [29, 32], [[29, 31, 33], [32, 33, 35]]⟩,
  ⟨[(0, 8)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(3, 8)], 2, [6, 9], [[6, 7, 10], [9, 10, 41]]⟩,
  ⟨[(1, 9)], 1, [24, 25], [[24, 25, 28]]⟩,
  ⟨[(6, 9)], 2, [21, 22], [[22, 23, 47], [21, 23, 25]]⟩,
  ⟨[], 1, [18, 20], [[18, 20, 22]]⟩,
  ⟨[(5, 10)], 2, [19, 38], [[19, 20, 46], [38, 39, 46]]⟩,
  ⟨[(1, 11)], 1, [8, 12], [[8, 9, 12]]⟩,
  ⟨[(1, 11)], 2, [11, 15], [[11, 12, 14], [14, 15, 38]]⟩,
  ⟨[(10, 11)], 2, [13, 16], [[16, 17, 19], [13, 15, 17]]⟩,
  ⟨[(0, 2), (1, 3), (2, 8), (4, 10), (5, 11), (6, 12), (7, 11), (8, 9), (9, 12)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 153430345, 35145, 1124681, 22098028873, 17, 8726857, 2233805129, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [25], [], [13], [], [], [11, 13], [], [4], [], [2, 4], [], [], [1], [], [0, 1], [], [], [7], [], [], [9], [], [], [9, 10], [], [16], [], [], [14], [], [14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 18, 19, 20], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [11, 12, 13], [7, 8, 9, 10, 18, 19], [14, 15, 16, 17, 21, 22], [9, 10, 18], [16, 17], [0, 1, 5], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [14, 15, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [25, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2044


open D2044
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2044
noncomputable def D2042seed1_0 := weave 21 Bench.D2042.init Bench.D2044.init
theorem D2042v0 : Verified Wide14x1.dims Wide14x1.wires D2042seed1_0 0 D2042seed1_0 := start _ _ _
def D2042x6 := expandRows Wide14x1.dims (snapshot% (compressRows Wide14x1.dims (Probe.Feasible.step Wide14x1.dims Wide14x1.wires (Probe.Feasible.step Wide14x1.dims Wide14x1.wires (Probe.Feasible.step Wide14x1.dims Wide14x1.wires (Probe.Feasible.step Wide14x1.dims Wide14x1.wires (Probe.Feasible.step Wide14x1.dims Wide14x1.wires (Probe.Feasible.step Wide14x1.dims Wide14x1.wires (weave 21 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [43, 45, 48], [[43, 45, 48]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 48]]⟩,
  ⟨[(0, 3)], 1, [38, 39], [[38, 39, 43]]⟩,
  ⟨[(2, 4)], 1, [12, 13], [[12, 13, 15]]⟩,
  ⟨[(2, 4)], 2, [9, 10], [[10, 11, 39], [9, 11, 13]]⟩,
  ⟨[(1, 5)], 1, [20, 22], [[20, 22, 45]]⟩,
  ⟨[(0, 5)], 2, [14, 17], [[14, 16, 18], [17, 18, 22]]⟩,
  ⟨[(1, 6)], 1, [6, 7], [[6, 7, 10]]⟩,
  ⟨[(3, 7)], 1, [40, 46], [[38, 40, 46]]⟩,
  ⟨[(3, 8)], 2, [8, 41], [[37, 40, 41], [7, 8, 37]]⟩,
  ⟨[(3, 8)], 1, [47, 50], [[46, 47, 50]]⟩,
  ⟨[(0, 9)], 2, [21, 49], [[44, 47, 49], [20, 21, 44]]⟩,
  ⟨[(3, 9)], 1, [42, 51], [[41, 42, 51]]⟩,
  ⟨[(7, 10)], 2, [3, 5], [[3, 4, 8], [4, 5, 42]]⟩,
  ⟨[(7, 10)], 1, [35, 36], [[35, 36, 51]]⟩,
  ⟨[], 1, [2], [[1, 2, 36]]⟩,
  ⟨[(7, 10)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(3, 10)], 1, [26, 27], [[26, 27, 49]]⟩,
  ⟨[(8, 11)], 2, [19, 23], [[23, 24, 26], [19, 21, 24]]⟩,
  ⟨[(0, 11)], 1, [31, 32], [[31, 32, 50]]⟩,
  ⟨[(7, 12)], 2, [30, 33], [[30, 31, 34], [33, 34, 35]]⟩,
  ⟨[(7, 11), (8, 12)], 2, [25, 28], [[28, 29, 32], [25, 27, 29]]⟩,
  ⟨[(0, 3), (1, 9), (2, 6), (3, 4), (4, 6), (6, 9), (7, 10), (8, 9), (9, 11), (10, 12), (11, 12)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [2, 36], [[1, 2, 36]]⟩,
  ⟨[], 1, [34, 50], [[34, 36, 50]]⟩,
  ⟨[], 1, [48, 51], [[48, 50, 51]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[0, 2, 5], [4, 5, 51]]⟩,
  ⟨[(0, 3)], 1, [40, 41], [[40, 41, 48]]⟩,
  ⟨[(3, 4)], 1, [37, 43], [[37, 40, 43]]⟩,
  ⟨[(1, 4)], 2, [35, 45], [[43, 45, 49], [34, 35, 49]]⟩,
  ⟨[(1, 5)], 1, [39, 42], [[37, 39, 42]]⟩,
  ⟨[], 1, [44, 47], [[42, 44, 47]]⟩,
  ⟨[(6, 7)], 1, [27, 28], [[27, 28, 44]]⟩,
  ⟨[(1, 8)], 2, [26, 31], [[26, 27, 30], [30, 31, 45]]⟩,
  ⟨[(4, 7)], 2, [29, 32], [[29, 31, 33], [32, 33, 35]]⟩,
  ⟨[(0, 8)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(3, 8)], 2, [6, 9], [[6, 7, 10], [9, 10, 41]]⟩,
  ⟨[(1, 9)], 1, [24, 25], [[24, 25, 28]]⟩,
  ⟨[(6, 9)], 2, [21, 22], [[22, 23, 47], [21, 23, 25]]⟩,
  ⟨[], 1, [18, 20], [[18, 20, 22]]⟩,
  ⟨[(5, 10)], 2, [19, 38], [[19, 20, 46], [38, 39, 46]]⟩,
  ⟨[(1, 11)], 1, [8, 12], [[8, 9, 12]]⟩,
  ⟨[(1, 11)], 2, [11, 15], [[11, 12, 14], [14, 15, 38]]⟩,
  ⟨[(10, 11)], 2, [13, 16], [[16, 17, 19], [13, 15, 17]]⟩,
  ⟨[(0, 2), (1, 3), (2, 8), (4, 10), (5, 11), (6, 12), (7, 11), (8, 9), (9, 12)], 0, [], []⟩] cnv))))))))))
theorem D2042ck6 : checkChunk Wide14x1.dims Wide14x1.wires D2042x6 6 D2042seed1_0 = true := by decide +kernel
theorem D2042v6 : Verified Wide14x1.dims Wide14x1.wires D2042seed1_0 6 D2042x6 := chunk_verified (n:=6) Wide14x1.good Wide14x1.perm D2042v0 D2042ck6
def D2042x12 := expandRows Wide14x1.dims (snapshot% (compressRows Wide14x1.dims (Probe.Feasible.step Wide14x1.dims Wide14x1.wires (Probe.Feasible.step Wide14x1.dims Wide14x1.wires (Probe.Feasible.step Wide14x1.dims Wide14x1.wires (Probe.Feasible.step Wide14x1.dims Wide14x1.wires (Probe.Feasible.step Wide14x1.dims Wide14x1.wires (Probe.Feasible.step Wide14x1.dims Wide14x1.wires D2042x6))))))))
theorem D2042ck12 : checkChunk Wide14x1.dims Wide14x1.wires D2042x12 6 D2042x6 = true := by decide +kernel
theorem D2042v12 : Verified Wide14x1.dims Wide14x1.wires D2042seed1_0 12 D2042x12 := chunk_verified (n:=6) Wide14x1.good Wide14x1.perm D2042v6 D2042ck12
def D2042x18 := expandRows Wide14x1.dims (snapshot% (compressRows Wide14x1.dims (Probe.Feasible.step Wide14x1.dims Wide14x1.wires (Probe.Feasible.step Wide14x1.dims Wide14x1.wires (Probe.Feasible.step Wide14x1.dims Wide14x1.wires (Probe.Feasible.step Wide14x1.dims Wide14x1.wires (Probe.Feasible.step Wide14x1.dims Wide14x1.wires (Probe.Feasible.step Wide14x1.dims Wide14x1.wires D2042x12))))))))
theorem D2042ck18 : checkChunk Wide14x1.dims Wide14x1.wires D2042x18 6 D2042x12 = true := by decide +kernel
theorem D2042v18 : Verified Wide14x1.dims Wide14x1.wires D2042seed1_0 18 D2042x18 := chunk_verified (n:=6) Wide14x1.good Wide14x1.perm D2042v12 D2042ck18
theorem D2042ck20 : checkChunk Wide14x1.dims Wide14x1.wires (validMask Wide14x1.dims) 2 D2042x18 = true := by decide +kernel
theorem D2042v20 : Verified Wide14x1.dims Wide14x1.wires D2042seed1_0 20 (validMask Wide14x1.dims) := chunk_verified (n:=2) Wide14x1.good Wide14x1.perm D2042v18 D2042ck20
theorem D2042split1_0 : Full gs net Bench.D2042.init 20 ∧ Full gs net Bench.D2044.init 20 :=
  split_batch (n:=21) routing.layout Wide14x1.good Wide14x1.mapped rfl D2042v20
theorem Bench.D2042.result : Certified Bench.D2042.D2042.patch 20 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2042.program_ok routing D2042split1_0.1
#print axioms Bench.D2042.result
theorem Bench.D2044.result : Certified Bench.D2044.D2044.patch 20 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2044.program_ok routing D2042split1_0.2
#print axioms Bench.D2044.result
