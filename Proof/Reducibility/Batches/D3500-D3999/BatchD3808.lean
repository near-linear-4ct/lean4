import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D3808
namespace D3808
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 25), (0, 26), (1, 2), (1, 26), (2, 3), (2, 16), (2, 17), (2, 21), (2, 26), (3, 4), (3, 17), (4, 5), (4, 17), (4, 18), (5, 6), (5, 18), (5, 20), (6, 7), (6, 20), (7, 8), (7, 19), (7, 20), (8, 9), (8, 19), (9, 10), (9, 16), (9, 19), (9, 22), (10, 11), (10, 22), (11, 12), (11, 22), (11, 23), (12, 13), (12, 23), (13, 14), (13, 23), (13, 24), (14, 15), (14, 24), (15, 24), (15, 25), (16, 17), (16, 18), (16, 19), (16, 21), (16, 22), (17, 18), (18, 19), (18, 20), (19, 20), (21, 22), (21, 23), (21, 24), (21, 25), (21, 26), (22, 23), (23, 24), (24, 25), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 43], [[1, 2, 43]]⟩,
  ⟨[(0, 1)], 1, [3, 61], [[2, 3, 61]]⟩,
  ⟨[], 1, [56, 57], [[56, 57, 61]]⟩,
  ⟨[(0, 3)], 2, [42, 55], [[42, 43, 60], [55, 56, 60]]⟩,
  ⟨[(0, 3)], 1, [9, 10], [[9, 10, 57]]⟩,
  ⟨[(1, 3)], 2, [0, 4], [[4, 5, 10], [0, 3, 5]]⟩,
  ⟨[(0, 4)], 1, [54, 59], [[54, 55, 59]]⟩,
  ⟨[(4, 5)], 1, [53, 58], [[53, 54, 58]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 58]]⟩,
  ⟨[(5, 7)], 1, [47, 48], [[47, 48, 53]]⟩,
  ⟨[], 1, [27, 29], [[27, 29, 48]]⟩,
  ⟨[(6, 8)], 2, [26, 30], [[26, 29, 31], [30, 31, 33]]⟩,
  ⟨[(1, 8), (7, 9)], 2, [7], [[7, 9, 47]]⟩,
  ⟨[(5, 8)], 1, [32, 36], [[32, 34, 36]]⟩,
  ⟨[(4, 8)], 2, [35, 39], [[35, 36, 38], [38, 39, 59]]⟩,
  ⟨[(2, 8)], 2, [37, 40], [[37, 39, 41], [40, 41, 42]]⟩,
  ⟨[(6, 9)], 1, [28, 46], [[27, 28, 46]]⟩,
  ⟨[], 1, [45, 50], [[45, 46, 50]]⟩,
  ⟨[(5, 11)], 2, [8, 49], [[7, 8, 44], [44, 45, 49]]⟩,
  ⟨[(5, 11)], 1, [51, 52], [[50, 51, 52]]⟩,
  ⟨[(11, 12)], 1, [17, 18], [[17, 18, 51]]⟩,
  ⟨[(5, 13)], 2, [13, 14], [[14, 15, 49], [13, 15, 17]]⟩,
  ⟨[(10, 12)], 2, [6, 11], [[6, 8, 12], [11, 12, 14]]⟩,
  ⟨[(11, 13)], 1, [22, 23], [[22, 23, 52]]⟩,
  ⟨[(5, 13)], 2, [16, 19], [[19, 20, 23], [16, 18, 20]]⟩,
  ⟨[(5, 13), (9, 14)], 2, [21, 24], [[21, 22, 25], [24, 25, 28]]⟩,
  ⟨[(0, 3), (1, 3), (2, 12), (3, 11), (4, 10), (6, 9), (7, 13), (8, 14), (9, 11), (10, 13), (11, 13), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[145, 273, 34897, 4794449, 272465, 529, 556345425, 18340194385, 589570844753, 4, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [29], [], [], [], [], [28, 29], [], [5], [], [5, 6], [], [], [8], [], [], [3], [], [], [2, 3], [], [0], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [0, 1], [], [], [21], [], [21, 22], [], [], [19], [], [17, 19], [], [], [15], [15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [11], [5, 6, 7, 11, 12], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 23], [5, 6, 7], [2, 3, 4, 8, 9, 10], [8, 9], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 20, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 20, 21, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [28, 29, 30, 33, 34], [28, 29, 30], [21, 22, 25], [17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34], [34]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3808


open D3808
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3808
namespace Bench.D3809
namespace D3809
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 24), (1, 2), (1, 20), (1, 24), (2, 3), (2, 20), (3, 4), (3, 16), (3, 19), (3, 20), (4, 5), (4, 19), (5, 6), (5, 19), (5, 23), (6, 7), (6, 23), (7, 8), (7, 18), (7, 22), (7, 23), (8, 9), (8, 22), (9, 10), (9, 17), (9, 22), (10, 11), (10, 17), (11, 12), (11, 16), (11, 17), (11, 21), (12, 13), (12, 21), (12, 26), (13, 14), (13, 26), (14, 15), (14, 25), (14, 26), (15, 24), (15, 25), (16, 17), (16, 18), (16, 19), (16, 20), (16, 21), (17, 18), (17, 22), (18, 19), (18, 22), (18, 23), (19, 23), (20, 21), (20, 24), (21, 24), (21, 25), (21, 26), (24, 25), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [47, 48, 55], [[47, 48, 55]]⟩,
  ⟨[], 1, [56, 57], [[55, 56, 57]]⟩,
  ⟨[(1, 3)], 1, [31, 33], [[31, 33, 48]]⟩,
  ⟨[], 1, [30, 35], [[30, 33, 35]]⟩,
  ⟨[(1, 5)], 1, [58, 60], [[57, 58, 60]]⟩,
  ⟨[(1, 6)], 2, [36, 61], [[58, 59, 61], [35, 36, 59]]⟩,
  ⟨[(1, 6)], 1, [42, 43], [[42, 43, 60]]⟩,
  ⟨[(1, 6)], 2, [39, 41], [[39, 40, 43], [40, 41, 61]]⟩,
  ⟨[(5, 6)], 2, [34, 37], [[37, 38, 41], [34, 36, 38]]⟩,
  ⟨[(0, 7)], 1, [9, 11], [[9, 11, 47]]⟩,
  ⟨[], 1, [6, 7], [[6, 7, 11]]⟩,
  ⟨[(2, 8)], 2, [3, 5], [[4, 5, 56], [3, 4, 7]]⟩,
  ⟨[(1, 9)], 1, [2], [[1, 2, 42]]⟩,
  ⟨[(1, 8)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(7, 8)], 1, [10, 46], [[9, 10, 46]]⟩,
  ⟨[], 1, [45, 51], [[45, 46, 51]]⟩,
  ⟨[(3, 10)], 2, [32, 49], [[44, 45, 49], [31, 32, 44]]⟩,
  ⟨[], 1, [50, 52], [[49, 50, 52]]⟩,
  ⟨[(10, 11)], 1, [26, 27], [[26, 27, 50]]⟩,
  ⟨[], 1, [23, 24], [[23, 24, 27]]⟩,
  ⟨[(10, 12)], 2, [19, 20], [[19, 21, 24], [20, 21, 52]]⟩,
  ⟨[(3, 12)], 2, [22, 54], [[20, 22, 53], [51, 53, 54]]⟩,
  ⟨[(9, 12), (11, 13)], 2, [25, 28], [[25, 26, 29], [28, 29, 32]]⟩,
  ⟨[(11, 13)], 1, [15, 16], [[15, 16, 54]]⟩,
  ⟨[(8, 14)], 2, [8, 12], [[8, 10, 13], [12, 13, 15]]⟩,
  ⟨[(8, 13), (9, 14)], 2, [14, 17], [[17, 18, 22], [14, 16, 18]]⟩,
  ⟨[(0, 7), (3, 8), (4, 9), (5, 13), (6, 14), (7, 8), (8, 10), (9, 12), (10, 11), (11, 12), (12, 14), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 76173641, 1200457, 1097, 17, 8900989257, 2249033, 69961, 4, 1255515246921, 70104273225],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [18], [], [21], [], [], [], [21, 22], [], [2], [], [2, 3], [], [], [1], [], [], [], [0, 1], [], [9], [], [], [9, 11], [], [5], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [5, 6], [], [], [32], [], [], [25], [], [], [24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [26], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17], [0, 1, 2, 3, 4, 7, 8, 16, 17], [17], [21, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 33], [9, 10, 11, 12, 13], [9, 11, 12], [0, 1, 2, 3, 4, 7, 8], [10], [0, 1, 7], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 22, 23, 33, 35], [18, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 33, 34, 35], [24, 25, 27, 29, 30, 32], [30, 32], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 27, 29, 30, 31, 32, 33, 34, 35], [24, 25, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3809


open D3809
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3809
noncomputable def D3808seed1_0 := weave 24 Bench.D3808.init Bench.D3809.init
theorem D3808v0 : Verified Wide16x1.dims Wide16x1.wires D3808seed1_0 0 D3808seed1_0 := start _ _ _
def D3808x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [2, 43], [[1, 2, 43]]⟩,
  ⟨[(0, 1)], 1, [3, 61], [[2, 3, 61]]⟩,
  ⟨[], 1, [56, 57], [[56, 57, 61]]⟩,
  ⟨[(0, 3)], 2, [42, 55], [[42, 43, 60], [55, 56, 60]]⟩,
  ⟨[(0, 3)], 1, [9, 10], [[9, 10, 57]]⟩,
  ⟨[(1, 3)], 2, [0, 4], [[4, 5, 10], [0, 3, 5]]⟩,
  ⟨[(0, 4)], 1, [54, 59], [[54, 55, 59]]⟩,
  ⟨[(4, 5)], 1, [53, 58], [[53, 54, 58]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 58]]⟩,
  ⟨[(5, 7)], 1, [47, 48], [[47, 48, 53]]⟩,
  ⟨[], 1, [27, 29], [[27, 29, 48]]⟩,
  ⟨[(6, 8)], 2, [26, 30], [[26, 29, 31], [30, 31, 33]]⟩,
  ⟨[(1, 8), (7, 9)], 2, [7], [[7, 9, 47]]⟩,
  ⟨[(5, 8)], 1, [32, 36], [[32, 34, 36]]⟩,
  ⟨[(4, 8)], 2, [35, 39], [[35, 36, 38], [38, 39, 59]]⟩,
  ⟨[(2, 8)], 2, [37, 40], [[37, 39, 41], [40, 41, 42]]⟩,
  ⟨[(6, 9)], 1, [28, 46], [[27, 28, 46]]⟩,
  ⟨[], 1, [45, 50], [[45, 46, 50]]⟩,
  ⟨[(5, 11)], 2, [8, 49], [[7, 8, 44], [44, 45, 49]]⟩,
  ⟨[(5, 11)], 1, [51, 52], [[50, 51, 52]]⟩,
  ⟨[(11, 12)], 1, [17, 18], [[17, 18, 51]]⟩,
  ⟨[(5, 13)], 2, [13, 14], [[14, 15, 49], [13, 15, 17]]⟩,
  ⟨[(10, 12)], 2, [6, 11], [[6, 8, 12], [11, 12, 14]]⟩,
  ⟨[(11, 13)], 1, [22, 23], [[22, 23, 52]]⟩,
  ⟨[(5, 13)], 2, [16, 19], [[19, 20, 23], [16, 18, 20]]⟩,
  ⟨[(5, 13), (9, 14)], 2, [21, 24], [[21, 22, 25], [24, 25, 28]]⟩,
  ⟨[(0, 3), (1, 3), (2, 12), (3, 11), (4, 10), (6, 9), (7, 13), (8, 14), (9, 11), (10, 13), (11, 13), (13, 14)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [47, 48, 55], [[47, 48, 55]]⟩,
  ⟨[], 1, [56, 57], [[55, 56, 57]]⟩,
  ⟨[(1, 3)], 1, [31, 33], [[31, 33, 48]]⟩,
  ⟨[], 1, [30, 35], [[30, 33, 35]]⟩,
  ⟨[(1, 5)], 1, [58, 60], [[57, 58, 60]]⟩,
  ⟨[(1, 6)], 2, [36, 61], [[58, 59, 61], [35, 36, 59]]⟩,
  ⟨[(1, 6)], 1, [42, 43], [[42, 43, 60]]⟩,
  ⟨[(1, 6)], 2, [39, 41], [[39, 40, 43], [40, 41, 61]]⟩,
  ⟨[(5, 6)], 2, [34, 37], [[37, 38, 41], [34, 36, 38]]⟩,
  ⟨[(0, 7)], 1, [9, 11], [[9, 11, 47]]⟩,
  ⟨[], 1, [6, 7], [[6, 7, 11]]⟩,
  ⟨[(2, 8)], 2, [3, 5], [[4, 5, 56], [3, 4, 7]]⟩,
  ⟨[(1, 9)], 1, [2], [[1, 2, 42]]⟩,
  ⟨[(1, 8)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(7, 8)], 1, [10, 46], [[9, 10, 46]]⟩,
  ⟨[], 1, [45, 51], [[45, 46, 51]]⟩,
  ⟨[(3, 10)], 2, [32, 49], [[44, 45, 49], [31, 32, 44]]⟩,
  ⟨[], 1, [50, 52], [[49, 50, 52]]⟩,
  ⟨[(10, 11)], 1, [26, 27], [[26, 27, 50]]⟩,
  ⟨[], 1, [23, 24], [[23, 24, 27]]⟩,
  ⟨[(10, 12)], 2, [19, 20], [[19, 21, 24], [20, 21, 52]]⟩,
  ⟨[(3, 12)], 2, [22, 54], [[20, 22, 53], [51, 53, 54]]⟩,
  ⟨[(9, 12), (11, 13)], 2, [25, 28], [[25, 26, 29], [28, 29, 32]]⟩,
  ⟨[(11, 13)], 1, [15, 16], [[15, 16, 54]]⟩,
  ⟨[(8, 14)], 2, [8, 12], [[8, 10, 13], [12, 13, 15]]⟩,
  ⟨[(8, 13), (9, 14)], 2, [14, 17], [[17, 18, 22], [14, 16, 18]]⟩,
  ⟨[(0, 7), (3, 8), (4, 9), (5, 13), (6, 14), (7, 8), (8, 10), (9, 12), (10, 11), (11, 12), (12, 14), (13, 14)], 0, [], []⟩] cnv)))))))
theorem D3808ck3 : checkChunk Wide16x1.dims Wide16x1.wires D3808x3 3 D3808seed1_0 = true := by decide +kernel
theorem D3808v3 : Verified Wide16x1.dims Wide16x1.wires D3808seed1_0 3 D3808x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D3808v0 D3808ck3
def D3808x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D3808x3)))))
theorem D3808ck6 : checkChunk Wide16x1.dims Wide16x1.wires D3808x6 3 D3808x3 = true := by decide +kernel
theorem D3808v6 : Verified Wide16x1.dims Wide16x1.wires D3808seed1_0 6 D3808x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D3808v3 D3808ck6
def D3808x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D3808x6)))))
theorem D3808ck9 : checkChunk Wide16x1.dims Wide16x1.wires D3808x9 3 D3808x6 = true := by decide +kernel
theorem D3808v9 : Verified Wide16x1.dims Wide16x1.wires D3808seed1_0 9 D3808x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D3808v6 D3808ck9
def D3808x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D3808x9)))))
theorem D3808ck12 : checkChunk Wide16x1.dims Wide16x1.wires D3808x12 3 D3808x9 = true := by decide +kernel
theorem D3808v12 : Verified Wide16x1.dims Wide16x1.wires D3808seed1_0 12 D3808x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D3808v9 D3808ck12
def D3808x15 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D3808x12)))))
theorem D3808ck15 : checkChunk Wide16x1.dims Wide16x1.wires D3808x15 3 D3808x12 = true := by decide +kernel
theorem D3808v15 : Verified Wide16x1.dims Wide16x1.wires D3808seed1_0 15 D3808x15 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D3808v12 D3808ck15
theorem D3808ck18 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 3 D3808x15 = true := by decide +kernel
theorem D3808v18 : Verified Wide16x1.dims Wide16x1.wires D3808seed1_0 18 (validMask Wide16x1.dims) := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D3808v15 D3808ck18
theorem D3808split1_0 : Full gs net Bench.D3808.init 18 ∧ Full gs net Bench.D3809.init 18 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D3808v18
theorem Bench.D3808.result : Certified Bench.D3808.D3808.patch 18 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3808.program_ok routing D3808split1_0.1
#print axioms Bench.D3808.result
theorem Bench.D3809.result : Certified Bench.D3809.D3809.patch 18 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3809.program_ok routing D3808split1_0.2
#print axioms Bench.D3809.result
