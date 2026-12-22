import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D3802
namespace D3802
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 23), (1, 2), (1, 20), (1, 23), (2, 3), (2, 20), (3, 4), (3, 16), (3, 19), (3, 20), (4, 5), (4, 19), (5, 6), (5, 18), (5, 19), (5, 25), (6, 7), (6, 25), (7, 8), (7, 24), (7, 25), (8, 9), (8, 24), (9, 10), (9, 22), (9, 24), (10, 11), (10, 22), (11, 12), (11, 17), (11, 22), (12, 13), (12, 16), (12, 17), (12, 21), (13, 14), (13, 21), (13, 26), (14, 15), (14, 26), (15, 23), (15, 26), (16, 17), (16, 18), (16, 19), (16, 20), (16, 21), (17, 18), (17, 22), (18, 19), (18, 22), (18, 24), (18, 25), (20, 21), (20, 23), (21, 23), (21, 26), (22, 24), (23, 26), (24, 25)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [30, 31, 35], [[30, 31, 35]]⟩,
  ⟨[], 1, [34, 44], [[34, 35, 44]]⟩,
  ⟨[(1, 3)], 1, [32, 50], [[31, 32, 50]]⟩,
  ⟨[(1, 3)], 2, [45, 52], [[49, 50, 52], [44, 45, 49]]⟩,
  ⟨[(2, 4)], 1, [36, 48], [[34, 36, 48]]⟩,
  ⟨[], 1, [47, 55], [[47, 48, 55]]⟩,
  ⟨[(5, 6)], 1, [9, 11], [[9, 11, 47]]⟩,
  ⟨[(3, 7)], 2, [10, 51], [[45, 46, 51], [9, 10, 46]]⟩,
  ⟨[(5, 7)], 1, [56, 57], [[55, 56, 57]]⟩,
  ⟨[], 1, [58, 60], [[57, 58, 60]]⟩,
  ⟨[], 1, [42, 43], [[42, 43, 60]]⟩,
  ⟨[(9, 10)], 1, [2], [[1, 2, 42]]⟩,
  ⟨[(7, 9)], 2, [0, 4], [[4, 5, 56], [0, 2, 5]]⟩,
  ⟨[(5, 10)], 1, [15, 16], [[15, 16, 51]]⟩,
  ⟨[(6, 10)], 2, [8, 12], [[12, 13, 16], [8, 10, 13]]⟩,
  ⟨[(3, 10), (5, 11)], 2, [3, 6], [[6, 7, 11], [3, 4, 7]]⟩,
  ⟨[(4, 10), (8, 11)], 2, [33, 39], [[33, 36, 38], [38, 39, 58]]⟩,
  ⟨[(7, 10)], 2, [37, 40], [[37, 39, 41], [40, 41, 43]]⟩,
  ⟨[(2, 11)], 1, [53, 59], [[52, 53, 59]]⟩,
  ⟨[(6, 12)], 2, [17, 61], [[53, 54, 61], [15, 17, 54]]⟩,
  ⟨[(1, 12)], 1, [28, 29], [[28, 29, 32]]⟩,
  ⟨[(6, 12)], 2, [25, 27], [[25, 26, 29], [26, 27, 59]]⟩,
  ⟨[], 1, [23, 24], [[23, 24, 27]]⟩,
  ⟨[(1, 13)], 2, [20, 22], [[21, 22, 61], [20, 21, 24]]⟩,
  ⟨[(11, 13)], 2, [14, 18], [[14, 17, 19], [18, 19, 22]]⟩,
  ⟨[(0, 9), (1, 4), (2, 8), (4, 5), (5, 13), (6, 14), (7, 11), (8, 13), (9, 12), (10, 14), (11, 12), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 2459193673, 37193, 1097, 17, 70104928585, 76829001, 4, 2380105, 135497, 559731200329],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [21], [], [16], [], [], [], [15, 16], [], [18], [], [], [17, 18], [], [], [0], [], [], [0, 1], [], [3], [], [], [3, 4], [], [5], [], [], [5, 7], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 18, 19, 26, 27, 31, 32, 33, 34, 35], [35], [], [], [13], [], [], [11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 18, 19, 26, 27, 31, 32, 33], [17, 18, 19, 26, 27], [27], [15, 16, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 18, 19, 26, 27, 30, 31, 32, 33, 34, 35], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 31, 33], [5, 7, 33], [17, 18, 19], [0, 1, 2, 3, 4, 6, 8, 9, 10], [0, 1, 2, 8, 9], [9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17, 18, 19, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17, 18, 19, 20, 21, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [13, 14], [3, 4, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [0, 1, 2]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3802


open D3802
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3802
namespace Bench.D3804
namespace D3804
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 16), (0, 19), (0, 25), (1, 2), (1, 19), (1, 21), (2, 3), (2, 21), (3, 4), (3, 21), (3, 24), (4, 5), (4, 22), (4, 24), (5, 6), (5, 22), (6, 7), (6, 20), (6, 22), (7, 8), (7, 20), (8, 9), (8, 16), (8, 17), (8, 20), (9, 10), (9, 17), (10, 11), (10, 17), (10, 26), (11, 12), (11, 26), (12, 13), (12, 23), (12, 26), (13, 14), (13, 18), (13, 23), (14, 15), (14, 18), (15, 18), (15, 25), (16, 17), (16, 19), (16, 20), (16, 25), (17, 25), (17, 26), (18, 23), (18, 25), (19, 20), (19, 21), (19, 22), (19, 24), (20, 22), (21, 24), (22, 24), (23, 25), (23, 26), (25, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [4, 43], [[1, 4, 43]]⟩,
  ⟨[(0, 1)], 1, [2, 47], [[2, 4, 47]]⟩,
  ⟨[], 1, [44, 48], [[44, 47, 48]]⟩,
  ⟨[], 1, [49, 61], [[48, 49, 61]]⟩,
  ⟨[], 1, [59, 60], [[59, 60, 61]]⟩,
  ⟨[(0, 5)], 2, [42, 50], [[50, 51, 59], [42, 43, 51]]⟩,
  ⟨[], 0, [10, 12, 15], [[10, 12, 15]]⟩,
  ⟨[(7, 8)], 1, [11, 57], [[11, 12, 57]]⟩,
  ⟨[(7, 9)], 1, [14, 58], [[14, 15, 58]]⟩,
  ⟨[(7, 9)], 2, [53, 54], [[54, 55, 58], [53, 55, 57]]⟩,
  ⟨[(1, 10)], 1, [3, 45], [[2, 3, 45]]⟩,
  ⟨[(9, 11)], 2, [0, 7], [[6, 7, 53], [0, 3, 6]]⟩,
  ⟨[(1, 10), (9, 11)], 2, [46, 56], [[52, 54, 56], [45, 46, 52]]⟩,
  ⟨[(2, 11)], 2, [25, 26], [[24, 26, 46], [24, 25, 44]]⟩,
  ⟨[(8, 10), (9, 11)], 2, [5, 8], [[8, 9, 11], [5, 7, 9]]⟩,
  ⟨[(3, 11)], 1, [30, 31], [[30, 31, 49]]⟩,
  ⟨[(8, 12)], 2, [23, 27], [[27, 28, 30], [23, 25, 28]]⟩,
  ⟨[(2, 12)], 1, [19, 20], [[19, 20, 56]]⟩,
  ⟨[(9, 13)], 2, [18, 21], [[18, 19, 22], [21, 22, 26]]⟩,
  ⟨[(7, 12), (9, 13)], 2, [13, 16], [[16, 17, 20], [13, 14, 17]]⟩,
  ⟨[(8, 13)], 1, [29, 33], [[29, 31, 33]]⟩,
  ⟨[(0, 13)], 2, [32, 35], [[35, 36, 60], [32, 33, 36]]⟩,
  ⟨[(5, 13)], 2, [34, 38], [[34, 35, 39], [38, 39, 50]]⟩,
  ⟨[(4, 13)], 2, [37, 40], [[40, 41, 42], [37, 38, 41]]⟩,
  ⟨[(0, 1), (1, 10), (2, 3), (3, 6), (4, 12), (5, 8), (6, 7), (7, 9), (8, 11)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 35988769, 297034655009, 8, 599329, 129, 17697, 39336617249, 4385, 16, 2292524321],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [], [22], [], [], [16], [], [15, 16], [], [], [], [28], [], [8], [], [], [7, 8], [], [9], [], [7, 8, 9, 10, 11, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [], [9, 10], [], [13], [], [12, 13], [], [], [6], [], [], [5, 6], [], [], [2], [], [1], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [7, 8, 9, 10, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [23], [7, 8, 11, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [34], [7, 8, 9, 10, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 33, 34], [12, 13, 14], [2, 3], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34], [7, 8, 11, 15, 16, 19, 21, 22, 24, 25, 26, 27, 28], [21, 22], [15, 16, 21, 22, 24, 25, 26, 27, 28], [15, 16, 21, 22, 25, 27], [7, 8, 11], [15, 16, 27], [26, 28], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 33, 34], [4, 5, 6], [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 32, 33, 34]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3804


open D3804
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3804
noncomputable def D3802seed1_0 := weave 24 Bench.D3802.init Bench.D3804.init
theorem D3802v0 : Verified Wide16x1.dims Wide16x1.wires D3802seed1_0 0 D3802seed1_0 := start _ _ _
def D3802x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [30, 31, 35], [[30, 31, 35]]⟩,
  ⟨[], 1, [34, 44], [[34, 35, 44]]⟩,
  ⟨[(1, 3)], 1, [32, 50], [[31, 32, 50]]⟩,
  ⟨[(1, 3)], 2, [45, 52], [[49, 50, 52], [44, 45, 49]]⟩,
  ⟨[(2, 4)], 1, [36, 48], [[34, 36, 48]]⟩,
  ⟨[], 1, [47, 55], [[47, 48, 55]]⟩,
  ⟨[(5, 6)], 1, [9, 11], [[9, 11, 47]]⟩,
  ⟨[(3, 7)], 2, [10, 51], [[45, 46, 51], [9, 10, 46]]⟩,
  ⟨[(5, 7)], 1, [56, 57], [[55, 56, 57]]⟩,
  ⟨[], 1, [58, 60], [[57, 58, 60]]⟩,
  ⟨[], 1, [42, 43], [[42, 43, 60]]⟩,
  ⟨[(9, 10)], 1, [2], [[1, 2, 42]]⟩,
  ⟨[(7, 9)], 2, [0, 4], [[4, 5, 56], [0, 2, 5]]⟩,
  ⟨[(5, 10)], 1, [15, 16], [[15, 16, 51]]⟩,
  ⟨[(6, 10)], 2, [8, 12], [[12, 13, 16], [8, 10, 13]]⟩,
  ⟨[(3, 10), (5, 11)], 2, [3, 6], [[6, 7, 11], [3, 4, 7]]⟩,
  ⟨[(4, 10), (8, 11)], 2, [33, 39], [[33, 36, 38], [38, 39, 58]]⟩,
  ⟨[(7, 10)], 2, [37, 40], [[37, 39, 41], [40, 41, 43]]⟩,
  ⟨[(2, 11)], 1, [53, 59], [[52, 53, 59]]⟩,
  ⟨[(6, 12)], 2, [17, 61], [[53, 54, 61], [15, 17, 54]]⟩,
  ⟨[(1, 12)], 1, [28, 29], [[28, 29, 32]]⟩,
  ⟨[(6, 12)], 2, [25, 27], [[25, 26, 29], [26, 27, 59]]⟩,
  ⟨[], 1, [23, 24], [[23, 24, 27]]⟩,
  ⟨[(1, 13)], 2, [20, 22], [[21, 22, 61], [20, 21, 24]]⟩,
  ⟨[(11, 13)], 2, [14, 18], [[14, 17, 19], [18, 19, 22]]⟩,
  ⟨[(0, 9), (1, 4), (2, 8), (4, 5), (5, 13), (6, 14), (7, 11), (8, 13), (9, 12), (10, 14), (11, 12), (13, 14)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [4, 43], [[1, 4, 43]]⟩,
  ⟨[(0, 1)], 1, [2, 47], [[2, 4, 47]]⟩,
  ⟨[], 1, [44, 48], [[44, 47, 48]]⟩,
  ⟨[], 1, [49, 61], [[48, 49, 61]]⟩,
  ⟨[], 1, [59, 60], [[59, 60, 61]]⟩,
  ⟨[(0, 5)], 2, [42, 50], [[50, 51, 59], [42, 43, 51]]⟩,
  ⟨[], 0, [10, 12, 15], [[10, 12, 15]]⟩,
  ⟨[(7, 8)], 1, [11, 57], [[11, 12, 57]]⟩,
  ⟨[(7, 9)], 1, [14, 58], [[14, 15, 58]]⟩,
  ⟨[(7, 9)], 2, [53, 54], [[54, 55, 58], [53, 55, 57]]⟩,
  ⟨[(1, 10)], 1, [3, 45], [[2, 3, 45]]⟩,
  ⟨[(9, 11)], 2, [0, 7], [[6, 7, 53], [0, 3, 6]]⟩,
  ⟨[(1, 10), (9, 11)], 2, [46, 56], [[52, 54, 56], [45, 46, 52]]⟩,
  ⟨[(2, 11)], 2, [25, 26], [[24, 26, 46], [24, 25, 44]]⟩,
  ⟨[(8, 10), (9, 11)], 2, [5, 8], [[8, 9, 11], [5, 7, 9]]⟩,
  ⟨[(3, 11)], 1, [30, 31], [[30, 31, 49]]⟩,
  ⟨[(8, 12)], 2, [23, 27], [[27, 28, 30], [23, 25, 28]]⟩,
  ⟨[(2, 12)], 1, [19, 20], [[19, 20, 56]]⟩,
  ⟨[(9, 13)], 2, [18, 21], [[18, 19, 22], [21, 22, 26]]⟩,
  ⟨[(7, 12), (9, 13)], 2, [13, 16], [[16, 17, 20], [13, 14, 17]]⟩,
  ⟨[(8, 13)], 1, [29, 33], [[29, 31, 33]]⟩,
  ⟨[(0, 13)], 2, [32, 35], [[35, 36, 60], [32, 33, 36]]⟩,
  ⟨[(5, 13)], 2, [34, 38], [[34, 35, 39], [38, 39, 50]]⟩,
  ⟨[(4, 13)], 2, [37, 40], [[40, 41, 42], [37, 38, 41]]⟩,
  ⟨[(0, 1), (1, 10), (2, 3), (3, 6), (4, 12), (5, 8), (6, 7), (7, 9), (8, 11)], 0, [], []⟩] cnv)))))))
theorem D3802ck3 : checkChunk Wide16x1.dims Wide16x1.wires D3802x3 3 D3802seed1_0 = true := by decide +kernel
theorem D3802v3 : Verified Wide16x1.dims Wide16x1.wires D3802seed1_0 3 D3802x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D3802v0 D3802ck3
def D3802x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D3802x3)))))
theorem D3802ck6 : checkChunk Wide16x1.dims Wide16x1.wires D3802x6 3 D3802x3 = true := by decide +kernel
theorem D3802v6 : Verified Wide16x1.dims Wide16x1.wires D3802seed1_0 6 D3802x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D3802v3 D3802ck6
def D3802x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D3802x6)))))
theorem D3802ck9 : checkChunk Wide16x1.dims Wide16x1.wires D3802x9 3 D3802x6 = true := by decide +kernel
theorem D3802v9 : Verified Wide16x1.dims Wide16x1.wires D3802seed1_0 9 D3802x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D3802v6 D3802ck9
def D3802x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D3802x9)))))
theorem D3802ck12 : checkChunk Wide16x1.dims Wide16x1.wires D3802x12 3 D3802x9 = true := by decide +kernel
theorem D3802v12 : Verified Wide16x1.dims Wide16x1.wires D3802seed1_0 12 D3802x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D3802v9 D3802ck12
def D3802x15 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D3802x12)))))
theorem D3802ck15 : checkChunk Wide16x1.dims Wide16x1.wires D3802x15 3 D3802x12 = true := by decide +kernel
theorem D3802v15 : Verified Wide16x1.dims Wide16x1.wires D3802seed1_0 15 D3802x15 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D3802v12 D3802ck15
def D3802x18 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D3802x15)))))
theorem D3802ck18 : checkChunk Wide16x1.dims Wide16x1.wires D3802x18 3 D3802x15 = true := by decide +kernel
theorem D3802v18 : Verified Wide16x1.dims Wide16x1.wires D3802seed1_0 18 D3802x18 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D3802v15 D3802ck18
theorem D3802ck19 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 1 D3802x18 = true := by decide +kernel
theorem D3802v19 : Verified Wide16x1.dims Wide16x1.wires D3802seed1_0 19 (validMask Wide16x1.dims) := chunk_verified (n:=1) Wide16x1.good Wide16x1.perm D3802v18 D3802ck19
theorem D3802split1_0 : Full gs net Bench.D3802.init 19 ∧ Full gs net Bench.D3804.init 19 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D3802v19
theorem Bench.D3802.result : Certified Bench.D3802.D3802.patch 19 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3802.program_ok routing D3802split1_0.1
#print axioms Bench.D3802.result
theorem Bench.D3804.result : Certified Bench.D3804.D3804.patch 19 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3804.program_ok routing D3802split1_0.2
#print axioms Bench.D3804.result
