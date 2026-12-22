import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D3801
namespace D3801
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 23), (1, 2), (1, 19), (1, 23), (2, 3), (2, 19), (3, 4), (3, 16), (3, 18), (3, 19), (4, 5), (4, 18), (5, 6), (5, 18), (5, 22), (6, 7), (6, 22), (7, 8), (7, 22), (7, 25), (8, 9), (8, 25), (9, 10), (9, 17), (9, 25), (10, 11), (10, 16), (10, 17), (10, 21), (11, 12), (11, 21), (12, 13), (12, 21), (12, 26), (13, 14), (13, 26), (14, 15), (14, 24), (14, 26), (15, 20), (15, 23), (15, 24), (16, 17), (16, 18), (16, 19), (16, 20), (16, 21), (17, 18), (17, 22), (17, 25), (18, 22), (19, 20), (19, 23), (20, 21), (20, 23), (20, 24), (21, 24), (21, 26), (22, 25), (24, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 42], [[1, 2, 42]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 2)], 1, [41, 56], [[41, 42, 56]]⟩,
  ⟨[(0, 2)], 2, [4, 53], [[4, 5, 54], [53, 54, 56]]⟩,
  ⟨[(0, 3)], 1, [43, 57], [[41, 43, 57]]⟩,
  ⟨[], 1, [55, 58], [[55, 57, 58]]⟩,
  ⟨[(0, 5)], 2, [46, 48], [[47, 48, 55], [46, 47, 53]]⟩,
  ⟨[(0, 5)], 1, [59, 61], [[58, 59, 61]]⟩,
  ⟨[(5, 6)], 1, [34, 35], [[34, 35, 59]]⟩,
  ⟨[(6, 7)], 1, [31, 32], [[31, 32, 34]]⟩,
  ⟨[(0, 7)], 2, [27, 28], [[28, 30, 48], [27, 30, 32]]⟩,
  ⟨[(2, 8)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(4, 8)], 2, [6, 9], [[9, 11, 46], [6, 7, 11]]⟩,
  ⟨[], 1, [10, 45], [[9, 10, 45]]⟩,
  ⟨[(2, 9)], 2, [29, 49], [[44, 45, 49], [28, 29, 44]]⟩,
  ⟨[(3, 9), (5, 10)], 2, [38, 40], [[39, 40, 61], [38, 39, 43]]⟩,
  ⟨[(3, 10)], 1, [24, 25], [[24, 25, 29]]⟩,
  ⟨[], 1, [26, 51], [[25, 26, 51]]⟩,
  ⟨[(5, 11)], 2, [52, 60], [[49, 50, 52], [50, 51, 60]]⟩,
  ⟨[(3, 11), (6, 12)], 2, [33, 36], [[36, 37, 40], [33, 35, 37]]⟩,
  ⟨[(6, 12)], 1, [20, 21], [[20, 21, 60]]⟩,
  ⟨[(5, 12)], 2, [19, 22], [[22, 23, 26], [19, 21, 23]]⟩,
  ⟨[(3, 13)], 1, [15, 16], [[15, 16, 52]]⟩,
  ⟨[(5, 13)], 2, [14, 17], [[14, 16, 18], [17, 18, 20]]⟩,
  ⟨[(2, 13), (5, 14)], 2, [8, 12], [[12, 13, 15], [8, 10, 13]]⟩,
  ⟨[(0, 1), (1, 4), (2, 8), (3, 13), (4, 14), (5, 8), (6, 8), (7, 12), (8, 13), (9, 10), (10, 12), (11, 14), (12, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 38424905, 1097, 17, 2553513922889, 1095389513, 69961, 4, 629368574281, 2249033, 36663087433],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [34], [], [21], [], [], [], [20, 21], [], [1], [], [0, 1], [], [], [2], [], [2, 3], [], [], [6], [], [], [5, 6], [], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 16, 17, 18], [13], [], [], [23], [], [23, 24], [], [], [9], [], [], [8, 9], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [15], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 16, 18], [18], [19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24, 25, 26, 27, 29, 30], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 16, 17, 18, 22], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12], [2, 3, 5, 6, 7, 11, 12], [5, 6, 12], [0, 1, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30], [31, 34], [8, 9, 14, 15, 23, 24, 25, 26, 29, 30], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34], [15, 30], [8, 9, 14, 23, 24, 25, 26], [23, 24, 25], [2, 3, 7], [8, 9, 14]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3801


open D3801
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3801
namespace Bench.D3803
namespace D3803
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 16), (0, 17), (0, 21), (0, 24), (1, 2), (1, 24), (2, 3), (2, 24), (2, 26), (3, 4), (3, 26), (4, 5), (4, 25), (4, 26), (5, 6), (5, 23), (5, 25), (6, 7), (6, 23), (7, 8), (7, 22), (7, 23), (8, 9), (8, 22), (9, 10), (9, 16), (9, 19), (9, 22), (10, 11), (10, 19), (11, 12), (11, 19), (11, 20), (12, 13), (12, 20), (13, 14), (13, 18), (13, 20), (14, 15), (14, 17), (14, 18), (15, 17), (16, 17), (16, 18), (16, 19), (16, 21), (16, 22), (17, 18), (18, 19), (18, 20), (19, 20), (21, 22), (21, 23), (21, 24), (21, 25), (21, 26), (22, 23), (23, 25), (24, 26), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 4, 47], [[2, 4, 47]]⟩,
  ⟨[(0, 2)], 1, [3, 44], [[2, 3, 44]]⟩,
  ⟨[(0, 3)], 1, [48, 53], [[47, 48, 53]]⟩,
  ⟨[(3, 4)], 1, [27, 29], [[27, 29, 48]]⟩,
  ⟨[(4, 5)], 1, [28, 46], [[27, 28, 46]]⟩,
  ⟨[(0, 5)], 2, [49, 50], [[45, 46, 50], [44, 45, 49]]⟩,
  ⟨[(2, 6)], 1, [43], [[1, 3, 43]]⟩,
  ⟨[], 2, [40, 42], [[40, 41, 43], [41, 42, 49]]⟩,
  ⟨[(2, 6)], 1, [51, 52], [[50, 51, 52]]⟩,
  ⟨[(2, 7)], 2, [37, 39], [[38, 39, 51], [37, 38, 42]]⟩,
  ⟨[(2, 7)], 1, [33, 34], [[33, 34, 52]]⟩,
  ⟨[(0, 8)], 2, [26, 30], [[30, 31, 33], [26, 28, 31]]⟩,
  ⟨[(1, 8)], 1, [5, 55], [[4, 5, 55]]⟩,
  ⟨[], 1, [57, 60], [[55, 57, 60]]⟩,
  ⟨[(9, 10)], 1, [56, 61], [[56, 57, 61]]⟩,
  ⟨[(3, 11)], 2, [58, 59], [[53, 54, 58], [54, 56, 59]]⟩,
  ⟨[(4, 11)], 1, [24, 25], [[24, 25, 29]]⟩,
  ⟨[(10, 11)], 2, [21, 23], [[21, 22, 25], [22, 23, 58]]⟩,
  ⟨[(3, 12)], 1, [14, 15], [[14, 15, 61]]⟩,
  ⟨[(4, 13)], 2, [13, 17], [[13, 14, 18], [17, 18, 59]]⟩,
  ⟨[(0, 12), (2, 13)], 2, [32, 35], [[35, 36, 39], [32, 34, 36]]⟩,
  ⟨[(2, 12), (3, 13)], 2, [16, 19], [[19, 20, 23], [16, 17, 20]]⟩,
  ⟨[(8, 13)], 1, [0, 7], [[0, 5, 7]]⟩,
  ⟨[(9, 13)], 2, [6, 10], [[9, 10, 60], [6, 7, 9]]⟩,
  ⟨[(4, 13)], 2, [8, 11], [[8, 10, 12], [11, 12, 15]]⟩,
  ⟨[(0, 9), (1, 4), (2, 13), (3, 14), (4, 9), (5, 12), (6, 8), (7, 11), (8, 10), (9, 11), (10, 11), (11, 13), (12, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 8, 314692938049, 287910209, 18340194625, 16, 4794689, 141633, 32, 18753, 1089],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [], [], [4], [], [3, 4], [], [], [0], [], [], [0, 1], [], [], [9], [], [6], [], [], [5, 6], [], [12], [], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 32, 33, 35], [], [12, 14], [], [21], [], [20, 21], [], [], [8], [], [], [7, 8], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 30, 31, 32, 33, 34, 35], [24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35], [34], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 29, 31, 32, 33, 35], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 31, 32, 33, 35], [35], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 13, 15, 16, 17, 18, 19, 33, 35], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 29, 30, 31, 32, 33, 34, 35], [7, 8, 20, 21, 22, 23, 25], [7, 8, 23], [20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 13, 15, 16, 17, 18, 19], [0, 1, 2, 3, 4, 9, 10, 11, 16, 17, 18, 19], [19], [0, 1, 2, 3, 4, 11, 17, 18, 19], [2, 3, 4, 18, 19], [5, 6, 13], [9, 10], [2, 3, 4], [0, 1, 11]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3803


open D3803
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3803
noncomputable def D3801seed1_0 := weave 24 Bench.D3801.init Bench.D3803.init
theorem D3801v0 : Verified Wide16x1.dims Wide16x1.wires D3801seed1_0 0 D3801seed1_0 := start _ _ _
def D3801x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [2, 42], [[1, 2, 42]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 2)], 1, [41, 56], [[41, 42, 56]]⟩,
  ⟨[(0, 2)], 2, [4, 53], [[4, 5, 54], [53, 54, 56]]⟩,
  ⟨[(0, 3)], 1, [43, 57], [[41, 43, 57]]⟩,
  ⟨[], 1, [55, 58], [[55, 57, 58]]⟩,
  ⟨[(0, 5)], 2, [46, 48], [[47, 48, 55], [46, 47, 53]]⟩,
  ⟨[(0, 5)], 1, [59, 61], [[58, 59, 61]]⟩,
  ⟨[(5, 6)], 1, [34, 35], [[34, 35, 59]]⟩,
  ⟨[(6, 7)], 1, [31, 32], [[31, 32, 34]]⟩,
  ⟨[(0, 7)], 2, [27, 28], [[28, 30, 48], [27, 30, 32]]⟩,
  ⟨[(2, 8)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(4, 8)], 2, [6, 9], [[9, 11, 46], [6, 7, 11]]⟩,
  ⟨[], 1, [10, 45], [[9, 10, 45]]⟩,
  ⟨[(2, 9)], 2, [29, 49], [[44, 45, 49], [28, 29, 44]]⟩,
  ⟨[(3, 9), (5, 10)], 2, [38, 40], [[39, 40, 61], [38, 39, 43]]⟩,
  ⟨[(3, 10)], 1, [24, 25], [[24, 25, 29]]⟩,
  ⟨[], 1, [26, 51], [[25, 26, 51]]⟩,
  ⟨[(5, 11)], 2, [52, 60], [[49, 50, 52], [50, 51, 60]]⟩,
  ⟨[(3, 11), (6, 12)], 2, [33, 36], [[36, 37, 40], [33, 35, 37]]⟩,
  ⟨[(6, 12)], 1, [20, 21], [[20, 21, 60]]⟩,
  ⟨[(5, 12)], 2, [19, 22], [[22, 23, 26], [19, 21, 23]]⟩,
  ⟨[(3, 13)], 1, [15, 16], [[15, 16, 52]]⟩,
  ⟨[(5, 13)], 2, [14, 17], [[14, 16, 18], [17, 18, 20]]⟩,
  ⟨[(2, 13), (5, 14)], 2, [8, 12], [[12, 13, 15], [8, 10, 13]]⟩,
  ⟨[(0, 1), (1, 4), (2, 8), (3, 13), (4, 14), (5, 8), (6, 8), (7, 12), (8, 13), (9, 10), (10, 12), (11, 14), (12, 14)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [2, 4, 47], [[2, 4, 47]]⟩,
  ⟨[(0, 2)], 1, [3, 44], [[2, 3, 44]]⟩,
  ⟨[(0, 3)], 1, [48, 53], [[47, 48, 53]]⟩,
  ⟨[(3, 4)], 1, [27, 29], [[27, 29, 48]]⟩,
  ⟨[(4, 5)], 1, [28, 46], [[27, 28, 46]]⟩,
  ⟨[(0, 5)], 2, [49, 50], [[45, 46, 50], [44, 45, 49]]⟩,
  ⟨[(2, 6)], 1, [43], [[1, 3, 43]]⟩,
  ⟨[], 2, [40, 42], [[40, 41, 43], [41, 42, 49]]⟩,
  ⟨[(2, 6)], 1, [51, 52], [[50, 51, 52]]⟩,
  ⟨[(2, 7)], 2, [37, 39], [[38, 39, 51], [37, 38, 42]]⟩,
  ⟨[(2, 7)], 1, [33, 34], [[33, 34, 52]]⟩,
  ⟨[(0, 8)], 2, [26, 30], [[30, 31, 33], [26, 28, 31]]⟩,
  ⟨[(1, 8)], 1, [5, 55], [[4, 5, 55]]⟩,
  ⟨[], 1, [57, 60], [[55, 57, 60]]⟩,
  ⟨[(9, 10)], 1, [56, 61], [[56, 57, 61]]⟩,
  ⟨[(3, 11)], 2, [58, 59], [[53, 54, 58], [54, 56, 59]]⟩,
  ⟨[(4, 11)], 1, [24, 25], [[24, 25, 29]]⟩,
  ⟨[(10, 11)], 2, [21, 23], [[21, 22, 25], [22, 23, 58]]⟩,
  ⟨[(3, 12)], 1, [14, 15], [[14, 15, 61]]⟩,
  ⟨[(4, 13)], 2, [13, 17], [[13, 14, 18], [17, 18, 59]]⟩,
  ⟨[(0, 12), (2, 13)], 2, [32, 35], [[35, 36, 39], [32, 34, 36]]⟩,
  ⟨[(2, 12), (3, 13)], 2, [16, 19], [[19, 20, 23], [16, 17, 20]]⟩,
  ⟨[(8, 13)], 1, [0, 7], [[0, 5, 7]]⟩,
  ⟨[(9, 13)], 2, [6, 10], [[9, 10, 60], [6, 7, 9]]⟩,
  ⟨[(4, 13)], 2, [8, 11], [[8, 10, 12], [11, 12, 15]]⟩,
  ⟨[(0, 9), (1, 4), (2, 13), (3, 14), (4, 9), (5, 12), (6, 8), (7, 11), (8, 10), (9, 11), (10, 11), (11, 13), (12, 14)], 0, [], []⟩] cnv)))))))
theorem D3801ck3 : checkChunk Wide16x1.dims Wide16x1.wires D3801x3 3 D3801seed1_0 = true := by decide +kernel
theorem D3801v3 : Verified Wide16x1.dims Wide16x1.wires D3801seed1_0 3 D3801x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D3801v0 D3801ck3
def D3801x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D3801x3)))))
theorem D3801ck6 : checkChunk Wide16x1.dims Wide16x1.wires D3801x6 3 D3801x3 = true := by decide +kernel
theorem D3801v6 : Verified Wide16x1.dims Wide16x1.wires D3801seed1_0 6 D3801x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D3801v3 D3801ck6
def D3801x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D3801x6)))))
theorem D3801ck9 : checkChunk Wide16x1.dims Wide16x1.wires D3801x9 3 D3801x6 = true := by decide +kernel
theorem D3801v9 : Verified Wide16x1.dims Wide16x1.wires D3801seed1_0 9 D3801x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D3801v6 D3801ck9
def D3801x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D3801x9)))))
theorem D3801ck12 : checkChunk Wide16x1.dims Wide16x1.wires D3801x12 3 D3801x9 = true := by decide +kernel
theorem D3801v12 : Verified Wide16x1.dims Wide16x1.wires D3801seed1_0 12 D3801x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D3801v9 D3801ck12
def D3801x15 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D3801x12)))))
theorem D3801ck15 : checkChunk Wide16x1.dims Wide16x1.wires D3801x15 3 D3801x12 = true := by decide +kernel
theorem D3801v15 : Verified Wide16x1.dims Wide16x1.wires D3801seed1_0 15 D3801x15 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D3801v12 D3801ck15
theorem D3801ck18 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 3 D3801x15 = true := by decide +kernel
theorem D3801v18 : Verified Wide16x1.dims Wide16x1.wires D3801seed1_0 18 (validMask Wide16x1.dims) := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D3801v15 D3801ck18
theorem D3801split1_0 : Full gs net Bench.D3801.init 18 ∧ Full gs net Bench.D3803.init 18 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D3801v18
theorem Bench.D3801.result : Certified Bench.D3801.D3801.patch 18 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3801.program_ok routing D3801split1_0.1
#print axioms Bench.D3801.result
theorem Bench.D3803.result : Certified Bench.D3803.D3803.patch 18 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3803.program_ok routing D3801split1_0.2
#print axioms Bench.D3803.result
