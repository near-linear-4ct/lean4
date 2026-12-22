import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D4401
namespace D4401
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 24), (0, 25), (1, 2), (1, 25), (1, 26), (2, 3), (2, 26), (3, 4), (3, 22), (3, 26), (4, 5), (4, 22), (4, 23), (5, 6), (5, 23), (6, 7), (6, 16), (6, 18), (6, 23), (7, 8), (7, 18), (8, 9), (8, 18), (8, 19), (9, 10), (9, 19), (10, 11), (10, 19), (10, 20), (11, 12), (11, 20), (11, 21), (12, 13), (12, 21), (13, 14), (13, 17), (13, 21), (14, 15), (14, 16), (14, 17), (14, 24), (15, 24), (16, 17), (16, 18), (16, 22), (16, 23), (16, 24), (17, 18), (17, 19), (17, 20), (17, 21), (18, 19), (19, 20), (20, 21), (22, 23), (22, 24), (22, 25), (22, 26), (24, 25), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [40, 41, 44], [[40, 41, 44]]⟩,
  ⟨[(0, 2)], 1, [42, 48], [[40, 42, 48]]⟩,
  ⟨[], 1, [46, 57], [[46, 48, 57]]⟩,
  ⟨[(3, 4)], 1, [47, 56], [[46, 47, 56]]⟩,
  ⟨[(0, 5)], 1, [45, 49], [[44, 45, 49]]⟩,
  ⟨[(4, 6)], 2, [19, 20], [[18, 19, 45], [18, 20, 47]]⟩,
  ⟨[(0, 6)], 1, [13, 14], [[13, 14, 56]]⟩,
  ⟨[(0, 6)], 2, [12, 15], [[15, 16, 20], [12, 14, 16]]⟩,
  ⟨[(4, 7)], 1, [50, 53], [[49, 50, 53]]⟩,
  ⟨[(7, 8)], 1, [51, 54], [[50, 51, 54]]⟩,
  ⟨[(8, 9)], 1, [52, 55], [[51, 52, 55]]⟩,
  ⟨[(1, 10)], 2, [36, 38], [[37, 38, 52], [36, 37, 41]]⟩,
  ⟨[], 1, [34, 35], [[34, 35, 38]]⟩,
  ⟨[(1, 10)], 2, [31, 32], [[31, 33, 35], [32, 33, 55]]⟩,
  ⟨[(0, 11)], 1, [9, 10], [[9, 10, 13]]⟩,
  ⟨[(3, 12)], 1, [58, 60], [[57, 58, 60]]⟩,
  ⟨[(3, 13)], 2, [11, 61], [[58, 59, 61], [10, 11, 59]]⟩,
  ⟨[(3, 13)], 1, [2, 3], [[2, 3, 60]]⟩,
  ⟨[(13, 14)], 1, [43], [[1, 2, 43]]⟩,
  ⟨[(2, 13)], 2, [39], [[39, 42, 43]]⟩,
  ⟨[(2, 12), (3, 13)], 2, [0, 6], [[0, 3, 5], [5, 6, 61]]⟩,
  ⟨[(2, 12)], 2, [4, 7], [[4, 6, 8], [7, 8, 11]]⟩,
  ⟨[(0, 12), (8, 13)], 2, [28, 29], [[29, 30, 54], [28, 30, 32]]⟩,
  ⟨[(7, 13)], 1, [24, 25], [[24, 25, 53]]⟩,
  ⟨[(7, 13)], 2, [23, 26], [[23, 25, 27], [26, 27, 29]]⟩,
  ⟨[(5, 13), (7, 14)], 2, [17, 21], [[21, 22, 24], [17, 19, 22]]⟩,
  ⟨[(0, 2), (1, 2), (2, 8), (3, 11), (4, 6), (5, 6), (6, 13), (7, 14), (8, 13), (9, 14), (10, 12), (11, 12), (12, 13), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[299665, 157112504977, 561809, 35820177, 1151505041, 8936133265, 1169, 17041, 4, 8, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [9], [], [], [7], [], [], [7, 8], [], [17], [], [], [27], [], [], [], [26, 27], [], [1], [], [0, 1], [], [], [2], [], [2, 3], [], [], [6], [], [], [18], [], [], [18, 20], [], [0, 1, 2, 3, 4, 5, 6, 18, 19, 20, 21, 22, 23, 24, 25, 29, 31, 35], [22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [0, 1, 2, 3, 4, 5, 6, 18, 19, 20, 21, 23, 24, 25, 29, 31], [29], [17, 26, 27, 28, 30, 32], [26, 27, 30], [7, 8, 9, 10, 13, 14, 15, 16, 17, 26, 27, 28, 30, 32, 33], [0, 1, 2, 3, 4, 5, 6, 18, 19, 20, 21, 23, 24, 25], [2, 3, 5, 6, 18, 19, 20, 21, 23, 24], [6, 18, 19, 20, 21, 23], [18, 20, 21], [0, 1, 4], [2, 3, 5], [6, 19], [17, 28], [7, 8, 9, 10, 13, 14, 15, 16], [7, 8, 9, 10, 14, 15], [7, 8, 15], [13], [9, 10]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4401


open D4401
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D4401
namespace Bench.D4565
namespace D4565
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 25), (1, 2), (1, 23), (1, 25), (2, 3), (2, 23), (3, 4), (3, 20), (3, 23), (4, 5), (4, 20), (5, 6), (5, 16), (5, 20), (6, 7), (6, 16), (6, 19), (7, 8), (7, 19), (7, 22), (8, 9), (8, 22), (9, 10), (9, 22), (9, 24), (10, 11), (10, 24), (11, 12), (11, 18), (11, 24), (12, 13), (12, 17), (12, 18), (13, 14), (13, 17), (13, 21), (13, 26), (14, 15), (14, 26), (15, 25), (15, 26), (16, 17), (16, 18), (16, 19), (16, 20), (16, 21), (17, 18), (17, 21), (18, 19), (18, 22), (18, 24), (19, 22), (20, 21), (20, 23), (21, 23), (21, 25), (21, 26), (22, 24), (23, 25), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [37, 38, 58], [[37, 38, 58]]⟩,
  ⟨[(0, 2)], 1, [36, 49], [[36, 37, 49]]⟩,
  ⟨[], 1, [43, 47], [[43, 47, 49]]⟩,
  ⟨[], 1, [46, 54], [[46, 47, 54]]⟩,
  ⟨[], 1, [55, 56], [[54, 55, 56]]⟩,
  ⟨[(0, 5)], 2, [60, 61], [[57, 58, 61], [56, 57, 60]]⟩,
  ⟨[(1, 6)], 1, [35, 40], [[35, 38, 40]]⟩,
  ⟨[(1, 6)], 2, [39, 41], [[39, 40, 42], [41, 42, 61]]⟩,
  ⟨[(3, 7)], 1, [44, 48], [[43, 44, 48]]⟩,
  ⟨[(7, 8)], 1, [45, 50], [[44, 45, 50]]⟩,
  ⟨[(8, 9)], 1, [17, 18], [[17, 18, 45]]⟩,
  ⟨[(8, 10)], 1, [51, 53], [[50, 51, 53]]⟩,
  ⟨[(8, 10)], 2, [16, 21], [[16, 18, 20], [20, 21, 53]]⟩,
  ⟨[(2, 10), (7, 11)], 2, [32, 34], [[33, 34, 48], [32, 33, 36]]⟩,
  ⟨[(3, 11)], 1, [2], [[1, 2, 41]]⟩,
  ⟨[(5, 10)], 2, [0, 4], [[4, 5, 60], [0, 2, 5]]⟩,
  ⟨[(3, 11)], 1, [29, 30], [[29, 30, 34]]⟩,
  ⟨[(8, 11)], 2, [31, 59], [[30, 31, 52], [51, 52, 59]]⟩,
  ⟨[(4, 11), (9, 12)], 2, [13, 15], [[13, 14, 17], [14, 15, 46]]⟩,
  ⟨[], 1, [11, 12], [[11, 12, 15]]⟩,
  ⟨[(0, 12)], 2, [8, 10], [[8, 9, 12], [9, 10, 55]]⟩,
  ⟨[(7, 13)], 1, [19, 23], [[19, 21, 23]]⟩,
  ⟨[(9, 13)], 2, [22, 26], [[22, 23, 25], [25, 26, 59]]⟩,
  ⟨[(3, 13), (7, 14)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(4, 13), (7, 14)], 2, [24, 27], [[24, 26, 28], [27, 28, 31]]⟩,
  ⟨[(0, 10), (1, 4), (2, 7), (3, 12), (4, 10), (5, 11), (6, 7), (7, 9), (8, 12), (9, 13), (10, 14), (11, 12), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18761, 9282595145, 1229531465, 272713, 585, 142426581321, 2173257, 17, 71903561, 4, 279865534793],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [16], [], [2], [], [], [2, 3], [], [7], [], [], [7, 9], [], [10], [], [], [20], [], [], [6], [], [4, 6], [], [], [0], [], [], [0, 1], [], [], [14], [], [19], [], [], [], [28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [26, 28], [0, 1, 4, 5, 6, 10, 12, 13, 14, 18, 20, 21, 22, 23, 24, 25], [0, 1, 4, 5, 6, 10, 12, 13, 20, 21, 22, 23, 24], [10, 23], [7, 9, 11], [0, 1, 4, 5, 6, 10, 12, 13, 14, 18, 19, 20, 21, 22, 23, 24, 25, 33, 34], [14, 18], [19, 34], [0, 1, 4, 5, 6, 12, 13, 20, 21, 22], [0, 1, 4, 5, 6, 12, 13], [0, 1, 12], [20, 21], [0, 1, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 18, 19, 20, 21, 22, 23, 24, 25, 32, 33, 34], [2, 3, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20, 21, 22, 23, 24, 25, 31, 32, 33, 34], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 30, 31, 32, 33, 34], [35], [4, 5, 6], [15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 29, 30, 31, 32, 33, 34, 35]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4565


open D4565
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D4565
noncomputable def D4401seed1_0 := weave 24 Bench.D4401.init Bench.D4565.init
theorem D4401v0 : Verified Wide16x1.dims Wide16x1.wires D4401seed1_0 0 D4401seed1_0 := start _ _ _
def D4401x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [40, 41, 44], [[40, 41, 44]]⟩,
  ⟨[(0, 2)], 1, [42, 48], [[40, 42, 48]]⟩,
  ⟨[], 1, [46, 57], [[46, 48, 57]]⟩,
  ⟨[(3, 4)], 1, [47, 56], [[46, 47, 56]]⟩,
  ⟨[(0, 5)], 1, [45, 49], [[44, 45, 49]]⟩,
  ⟨[(4, 6)], 2, [19, 20], [[18, 19, 45], [18, 20, 47]]⟩,
  ⟨[(0, 6)], 1, [13, 14], [[13, 14, 56]]⟩,
  ⟨[(0, 6)], 2, [12, 15], [[15, 16, 20], [12, 14, 16]]⟩,
  ⟨[(4, 7)], 1, [50, 53], [[49, 50, 53]]⟩,
  ⟨[(7, 8)], 1, [51, 54], [[50, 51, 54]]⟩,
  ⟨[(8, 9)], 1, [52, 55], [[51, 52, 55]]⟩,
  ⟨[(1, 10)], 2, [36, 38], [[37, 38, 52], [36, 37, 41]]⟩,
  ⟨[], 1, [34, 35], [[34, 35, 38]]⟩,
  ⟨[(1, 10)], 2, [31, 32], [[31, 33, 35], [32, 33, 55]]⟩,
  ⟨[(0, 11)], 1, [9, 10], [[9, 10, 13]]⟩,
  ⟨[(3, 12)], 1, [58, 60], [[57, 58, 60]]⟩,
  ⟨[(3, 13)], 2, [11, 61], [[58, 59, 61], [10, 11, 59]]⟩,
  ⟨[(3, 13)], 1, [2, 3], [[2, 3, 60]]⟩,
  ⟨[(13, 14)], 1, [43], [[1, 2, 43]]⟩,
  ⟨[(2, 13)], 2, [39], [[39, 42, 43]]⟩,
  ⟨[(2, 12), (3, 13)], 2, [0, 6], [[0, 3, 5], [5, 6, 61]]⟩,
  ⟨[(2, 12)], 2, [4, 7], [[4, 6, 8], [7, 8, 11]]⟩,
  ⟨[(0, 12), (8, 13)], 2, [28, 29], [[29, 30, 54], [28, 30, 32]]⟩,
  ⟨[(7, 13)], 1, [24, 25], [[24, 25, 53]]⟩,
  ⟨[(7, 13)], 2, [23, 26], [[23, 25, 27], [26, 27, 29]]⟩,
  ⟨[(5, 13), (7, 14)], 2, [17, 21], [[21, 22, 24], [17, 19, 22]]⟩,
  ⟨[(0, 2), (1, 2), (2, 8), (3, 11), (4, 6), (5, 6), (6, 13), (7, 14), (8, 13), (9, 14), (10, 12), (11, 12), (12, 13), (13, 14)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [37, 38, 58], [[37, 38, 58]]⟩,
  ⟨[(0, 2)], 1, [36, 49], [[36, 37, 49]]⟩,
  ⟨[], 1, [43, 47], [[43, 47, 49]]⟩,
  ⟨[], 1, [46, 54], [[46, 47, 54]]⟩,
  ⟨[], 1, [55, 56], [[54, 55, 56]]⟩,
  ⟨[(0, 5)], 2, [60, 61], [[57, 58, 61], [56, 57, 60]]⟩,
  ⟨[(1, 6)], 1, [35, 40], [[35, 38, 40]]⟩,
  ⟨[(1, 6)], 2, [39, 41], [[39, 40, 42], [41, 42, 61]]⟩,
  ⟨[(3, 7)], 1, [44, 48], [[43, 44, 48]]⟩,
  ⟨[(7, 8)], 1, [45, 50], [[44, 45, 50]]⟩,
  ⟨[(8, 9)], 1, [17, 18], [[17, 18, 45]]⟩,
  ⟨[(8, 10)], 1, [51, 53], [[50, 51, 53]]⟩,
  ⟨[(8, 10)], 2, [16, 21], [[16, 18, 20], [20, 21, 53]]⟩,
  ⟨[(2, 10), (7, 11)], 2, [32, 34], [[33, 34, 48], [32, 33, 36]]⟩,
  ⟨[(3, 11)], 1, [2], [[1, 2, 41]]⟩,
  ⟨[(5, 10)], 2, [0, 4], [[4, 5, 60], [0, 2, 5]]⟩,
  ⟨[(3, 11)], 1, [29, 30], [[29, 30, 34]]⟩,
  ⟨[(8, 11)], 2, [31, 59], [[30, 31, 52], [51, 52, 59]]⟩,
  ⟨[(4, 11), (9, 12)], 2, [13, 15], [[13, 14, 17], [14, 15, 46]]⟩,
  ⟨[], 1, [11, 12], [[11, 12, 15]]⟩,
  ⟨[(0, 12)], 2, [8, 10], [[8, 9, 12], [9, 10, 55]]⟩,
  ⟨[(7, 13)], 1, [19, 23], [[19, 21, 23]]⟩,
  ⟨[(9, 13)], 2, [22, 26], [[22, 23, 25], [25, 26, 59]]⟩,
  ⟨[(3, 13), (7, 14)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(4, 13), (7, 14)], 2, [24, 27], [[24, 26, 28], [27, 28, 31]]⟩,
  ⟨[(0, 10), (1, 4), (2, 7), (3, 12), (4, 10), (5, 11), (6, 7), (7, 9), (8, 12), (9, 13), (10, 14), (11, 12), (13, 14)], 0, [], []⟩] cnv)))))))
theorem D4401ck3 : checkChunk Wide16x1.dims Wide16x1.wires D4401x3 3 D4401seed1_0 = true := by decide +kernel
theorem D4401v3 : Verified Wide16x1.dims Wide16x1.wires D4401seed1_0 3 D4401x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4401v0 D4401ck3
def D4401x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D4401x3)))))
theorem D4401ck6 : checkChunk Wide16x1.dims Wide16x1.wires D4401x6 3 D4401x3 = true := by decide +kernel
theorem D4401v6 : Verified Wide16x1.dims Wide16x1.wires D4401seed1_0 6 D4401x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4401v3 D4401ck6
def D4401x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D4401x6)))))
theorem D4401ck9 : checkChunk Wide16x1.dims Wide16x1.wires D4401x9 3 D4401x6 = true := by decide +kernel
theorem D4401v9 : Verified Wide16x1.dims Wide16x1.wires D4401seed1_0 9 D4401x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4401v6 D4401ck9
def D4401x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D4401x9)))))
theorem D4401ck12 : checkChunk Wide16x1.dims Wide16x1.wires D4401x12 3 D4401x9 = true := by decide +kernel
theorem D4401v12 : Verified Wide16x1.dims Wide16x1.wires D4401seed1_0 12 D4401x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4401v9 D4401ck12
def D4401x15 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D4401x12)))))
theorem D4401ck15 : checkChunk Wide16x1.dims Wide16x1.wires D4401x15 3 D4401x12 = true := by decide +kernel
theorem D4401v15 : Verified Wide16x1.dims Wide16x1.wires D4401seed1_0 15 D4401x15 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4401v12 D4401ck15
theorem D4401ck18 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 3 D4401x15 = true := by decide +kernel
theorem D4401v18 : Verified Wide16x1.dims Wide16x1.wires D4401seed1_0 18 (validMask Wide16x1.dims) := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D4401v15 D4401ck18
theorem D4401split1_0 : Full gs net Bench.D4401.init 18 ∧ Full gs net Bench.D4565.init 18 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D4401v18
theorem Bench.D4401.result : Certified Bench.D4401.D4401.patch 18 :=
  DFlat.Cache.certify LocalDB.valid Bench.D4401.program_ok routing D4401split1_0.1
#print axioms Bench.D4401.result
theorem Bench.D4565.result : Certified Bench.D4565.D4565.patch 18 :=
  DFlat.Cache.certify LocalDB.valid Bench.D4565.program_ok routing D4401split1_0.2
#print axioms Bench.D4565.result
