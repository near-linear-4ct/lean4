import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D2574
namespace D2574
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 19), (1, 2), (1, 19), (1, 22), (2, 3), (2, 22), (2, 23), (3, 4), (3, 23), (4, 5), (4, 18), (4, 23), (5, 6), (5, 18), (6, 7), (6, 16), (6, 18), (6, 25), (7, 8), (7, 16), (8, 9), (8, 16), (8, 26), (9, 10), (9, 26), (10, 11), (10, 17), (10, 26), (11, 12), (11, 17), (11, 24), (12, 13), (12, 21), (12, 24), (13, 14), (13, 21), (14, 15), (14, 20), (14, 21), (15, 19), (15, 20), (16, 17), (16, 24), (16, 25), (16, 26), (17, 24), (17, 26), (18, 23), (18, 25), (19, 20), (19, 22), (20, 21), (20, 22), (21, 22), (21, 24), (22, 23), (22, 24), (23, 24), (23, 25), (24, 25)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 41], [[1, 2, 41]]⟩,
  ⟨[], 1, [42, 51], [[41, 42, 51]]⟩,
  ⟨[(0, 2)], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[(0, 2)], 2, [5, 54], [[4, 5, 52], [51, 52, 54]]⟩,
  ⟨[(1, 3)], 1, [38, 39], [[38, 39, 42]]⟩,
  ⟨[(1, 3)], 2, [40, 55], [[39, 40, 53], [53, 54, 55]]⟩,
  ⟨[(2, 4)], 1, [3, 7], [[3, 5, 7]]⟩,
  ⟨[], 1, [8, 57], [[7, 8, 57]]⟩,
  ⟨[], 1, [58, 59], [[57, 58, 59]]⟩,
  ⟨[], 1, [60, 61], [[59, 60, 61]]⟩,
  ⟨[(7, 8)], 1, [49, 50], [[49, 50, 60]]⟩,
  ⟨[(8, 9)], 1, [12, 13], [[12, 13, 49]]⟩,
  ⟨[(9, 10)], 1, [11, 15], [[11, 12, 15]]⟩,
  ⟨[(8, 10)], 2, [14, 19], [[14, 15, 18], [18, 19, 50]]⟩,
  ⟨[(2, 10), (6, 11)], 2, [56], [[55, 56, 58]]⟩,
  ⟨[(6, 9), (7, 10)], 2, [17, 44], [[17, 19, 45], [44, 45, 61]]⟩,
  ⟨[(5, 9), (6, 10)], 2, [6, 9], [[9, 10, 13], [6, 8, 10]]⟩,
  ⟨[(6, 10)], 1, [43, 47], [[43, 44, 47]]⟩,
  ⟨[(7, 11)], 1, [34, 35], [[34, 35, 56]]⟩,
  ⟨[(7, 11)], 2, [30, 31], [[31, 32, 47], [30, 32, 35]]⟩,
  ⟨[], 1, [27, 28], [[27, 28, 31]]⟩,
  ⟨[(10, 12)], 2, [29, 46], [[28, 29, 48], [43, 46, 48]]⟩,
  ⟨[], 1, [23, 24], [[23, 24, 46]]⟩,
  ⟨[(5, 14)], 2, [16, 20], [[16, 17, 21], [20, 21, 23]]⟩,
  ⟨[(5, 13), (12, 14)], 2, [22, 25], [[25, 26, 29], [22, 24, 26]]⟩,
  ⟨[(3, 13), (7, 14)], 2, [33, 36], [[33, 34, 37], [36, 37, 40]]⟩,
  ⟨[(1, 4), (2, 9), (3, 6), (4, 8), (5, 9), (6, 9), (7, 12), (8, 9), (9, 12), (12, 13), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[150089, 307317321, 4681, 4, 628312066633, 18426710601, 33, 265, 4468066889, 543305, 17910345],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [33], [], [], [27], [], [], [15], [], [], [14, 15], [], [21], [], [], [19, 21], [], [], [4], [], [4, 5], [], [], [3], [], [], [2, 3], [], [9], [], [], [], [11], [], [0], [], [], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [30], [2, 3, 4, 5, 6, 7, 8], [2, 3, 4, 5, 6, 7, 8, 9, 10, 13], [16], [4, 5, 6], [9, 10], [2, 3, 7], [14, 15, 22], [19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33], [31, 33], [0, 1, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [11, 12], [26, 27], [2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24], [14, 15, 19, 20, 21, 22, 23], [2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 16, 17]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2574


open D2574
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2574
namespace Bench.D3805
namespace D3805
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 23), (1, 2), (1, 20), (1, 23), (2, 3), (2, 20), (3, 4), (3, 16), (3, 19), (3, 20), (4, 5), (4, 19), (5, 6), (5, 19), (5, 22), (6, 7), (6, 22), (7, 8), (7, 22), (7, 25), (8, 9), (8, 25), (9, 10), (9, 18), (9, 25), (10, 11), (10, 16), (10, 17), (10, 18), (11, 12), (11, 17), (11, 24), (12, 13), (12, 24), (13, 14), (13, 21), (13, 24), (13, 26), (14, 15), (14, 26), (15, 23), (15, 26), (16, 17), (16, 18), (16, 19), (16, 20), (16, 21), (17, 21), (17, 24), (18, 19), (18, 22), (18, 25), (19, 22), (20, 21), (20, 23), (21, 23), (21, 24), (21, 26), (22, 25), (23, 26)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [55, 56, 57], [[55, 56, 57]]⟩,
  ⟨[(0, 2)], 1, [47, 48], [[47, 48, 55]]⟩,
  ⟨[(0, 3)], 1, [59, 61], [[57, 59, 61]]⟩,
  ⟨[(0, 4)], 1, [44, 49], [[44, 48, 49]]⟩,
  ⟨[(3, 5)], 1, [37, 39], [[37, 39, 59]]⟩,
  ⟨[(3, 6)], 2, [38, 50], [[49, 50, 58], [37, 38, 58]]⟩,
  ⟨[(1, 6)], 1, [4, 5], [[4, 5, 56]]⟩,
  ⟨[(6, 7)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(2, 7)], 2, [6, 9], [[9, 11, 47], [6, 7, 11]]⟩,
  ⟨[(1, 8)], 1, [32, 33], [[32, 33, 50]]⟩,
  ⟨[(4, 9)], 2, [27, 28], [[28, 29, 44], [27, 29, 32]]⟩,
  ⟨[(1, 9)], 1, [10, 46], [[9, 10, 46]]⟩,
  ⟨[(1, 9)], 2, [30, 51], [[45, 46, 51], [28, 30, 45]]⟩,
  ⟨[(6, 10)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [42], [[1, 2, 42]]⟩,
  ⟨[(0, 10)], 2, [43], [[42, 43, 61]]⟩,
  ⟨[(3, 9)], 2, [36, 40], [[40, 41, 43], [36, 39, 41]]⟩,
  ⟨[(4, 9), (5, 10)], 2, [31, 34], [[31, 33, 35], [34, 35, 38]]⟩,
  ⟨[(6, 10)], 1, [52, 54], [[51, 52, 54]]⟩,
  ⟨[(3, 11)], 1, [24, 25], [[24, 25, 30]]⟩,
  ⟨[(10, 11)], 2, [26, 60], [[25, 26, 53], [52, 53, 60]]⟩,
  ⟨[(3, 12)], 1, [15, 16], [[15, 16, 54]]⟩,
  ⟨[(1, 13)], 2, [8, 12], [[12, 13, 15], [8, 10, 13]]⟩,
  ⟨[(3, 13)], 1, [20, 21], [[20, 21, 60]]⟩,
  ⟨[(1, 14)], 2, [14, 17], [[14, 16, 18], [17, 18, 20]]⟩,
  ⟨[(1, 13), (11, 14)], 2, [19, 22], [[19, 21, 23], [22, 23, 26]]⟩,
  ⟨[(1, 2), (2, 7), (3, 12), (4, 12), (5, 7), (6, 11), (7, 13), (8, 14), (9, 10), (10, 14), (11, 14), (12, 14), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 558518601, 38424905, 1097, 17, 156922171721, 69961, 4, 8745800009, 2249033, 569239032137],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [18], [], [27], [], [], [], [26, 27], [], [6], [], [5, 6], [], [], [2], [], [2, 3], [], [], [0], [], [], [0, 1], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 19, 20, 21], [], [10], [], [23], [], [], [12], [], [], [12, 13], [], [], [15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 19, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 19, 21], [21], [25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 19, 20, 21, 22, 23, 24, 29, 30, 32], [12, 13, 23, 24, 29, 30], [23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11], [0, 1, 2, 3, 4, 8, 9], [0, 1, 8], [5, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 32, 34], [18, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 34, 35], [12, 13, 30], [31], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3805


open D3805
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3805
noncomputable def D2574seed1_0 := weave 24 Bench.D2574.init Bench.D3805.init
theorem D2574v0 : Verified Wide16x1.dims Wide16x1.wires D2574seed1_0 0 D2574seed1_0 := start _ _ _
def D2574x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [2, 41], [[1, 2, 41]]⟩,
  ⟨[], 1, [42, 51], [[41, 42, 51]]⟩,
  ⟨[(0, 2)], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[(0, 2)], 2, [5, 54], [[4, 5, 52], [51, 52, 54]]⟩,
  ⟨[(1, 3)], 1, [38, 39], [[38, 39, 42]]⟩,
  ⟨[(1, 3)], 2, [40, 55], [[39, 40, 53], [53, 54, 55]]⟩,
  ⟨[(2, 4)], 1, [3, 7], [[3, 5, 7]]⟩,
  ⟨[], 1, [8, 57], [[7, 8, 57]]⟩,
  ⟨[], 1, [58, 59], [[57, 58, 59]]⟩,
  ⟨[], 1, [60, 61], [[59, 60, 61]]⟩,
  ⟨[(7, 8)], 1, [49, 50], [[49, 50, 60]]⟩,
  ⟨[(8, 9)], 1, [12, 13], [[12, 13, 49]]⟩,
  ⟨[(9, 10)], 1, [11, 15], [[11, 12, 15]]⟩,
  ⟨[(8, 10)], 2, [14, 19], [[14, 15, 18], [18, 19, 50]]⟩,
  ⟨[(2, 10), (6, 11)], 2, [56], [[55, 56, 58]]⟩,
  ⟨[(6, 9), (7, 10)], 2, [17, 44], [[17, 19, 45], [44, 45, 61]]⟩,
  ⟨[(5, 9), (6, 10)], 2, [6, 9], [[9, 10, 13], [6, 8, 10]]⟩,
  ⟨[(6, 10)], 1, [43, 47], [[43, 44, 47]]⟩,
  ⟨[(7, 11)], 1, [34, 35], [[34, 35, 56]]⟩,
  ⟨[(7, 11)], 2, [30, 31], [[31, 32, 47], [30, 32, 35]]⟩,
  ⟨[], 1, [27, 28], [[27, 28, 31]]⟩,
  ⟨[(10, 12)], 2, [29, 46], [[28, 29, 48], [43, 46, 48]]⟩,
  ⟨[], 1, [23, 24], [[23, 24, 46]]⟩,
  ⟨[(5, 14)], 2, [16, 20], [[16, 17, 21], [20, 21, 23]]⟩,
  ⟨[(5, 13), (12, 14)], 2, [22, 25], [[25, 26, 29], [22, 24, 26]]⟩,
  ⟨[(3, 13), (7, 14)], 2, [33, 36], [[33, 34, 37], [36, 37, 40]]⟩,
  ⟨[(1, 4), (2, 9), (3, 6), (4, 8), (5, 9), (6, 9), (7, 12), (8, 9), (9, 12), (12, 13), (13, 14)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [55, 56, 57], [[55, 56, 57]]⟩,
  ⟨[(0, 2)], 1, [47, 48], [[47, 48, 55]]⟩,
  ⟨[(0, 3)], 1, [59, 61], [[57, 59, 61]]⟩,
  ⟨[(0, 4)], 1, [44, 49], [[44, 48, 49]]⟩,
  ⟨[(3, 5)], 1, [37, 39], [[37, 39, 59]]⟩,
  ⟨[(3, 6)], 2, [38, 50], [[49, 50, 58], [37, 38, 58]]⟩,
  ⟨[(1, 6)], 1, [4, 5], [[4, 5, 56]]⟩,
  ⟨[(6, 7)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(2, 7)], 2, [6, 9], [[9, 11, 47], [6, 7, 11]]⟩,
  ⟨[(1, 8)], 1, [32, 33], [[32, 33, 50]]⟩,
  ⟨[(4, 9)], 2, [27, 28], [[28, 29, 44], [27, 29, 32]]⟩,
  ⟨[(1, 9)], 1, [10, 46], [[9, 10, 46]]⟩,
  ⟨[(1, 9)], 2, [30, 51], [[45, 46, 51], [28, 30, 45]]⟩,
  ⟨[(6, 10)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [42], [[1, 2, 42]]⟩,
  ⟨[(0, 10)], 2, [43], [[42, 43, 61]]⟩,
  ⟨[(3, 9)], 2, [36, 40], [[40, 41, 43], [36, 39, 41]]⟩,
  ⟨[(4, 9), (5, 10)], 2, [31, 34], [[31, 33, 35], [34, 35, 38]]⟩,
  ⟨[(6, 10)], 1, [52, 54], [[51, 52, 54]]⟩,
  ⟨[(3, 11)], 1, [24, 25], [[24, 25, 30]]⟩,
  ⟨[(10, 11)], 2, [26, 60], [[25, 26, 53], [52, 53, 60]]⟩,
  ⟨[(3, 12)], 1, [15, 16], [[15, 16, 54]]⟩,
  ⟨[(1, 13)], 2, [8, 12], [[12, 13, 15], [8, 10, 13]]⟩,
  ⟨[(3, 13)], 1, [20, 21], [[20, 21, 60]]⟩,
  ⟨[(1, 14)], 2, [14, 17], [[14, 16, 18], [17, 18, 20]]⟩,
  ⟨[(1, 13), (11, 14)], 2, [19, 22], [[19, 21, 23], [22, 23, 26]]⟩,
  ⟨[(1, 2), (2, 7), (3, 12), (4, 12), (5, 7), (6, 11), (7, 13), (8, 14), (9, 10), (10, 14), (11, 14), (12, 14), (13, 14)], 0, [], []⟩] cnv)))))))
theorem D2574ck3 : checkChunk Wide16x1.dims Wide16x1.wires D2574x3 3 D2574seed1_0 = true := by decide +kernel
theorem D2574v3 : Verified Wide16x1.dims Wide16x1.wires D2574seed1_0 3 D2574x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D2574v0 D2574ck3
def D2574x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D2574x3)))))
theorem D2574ck6 : checkChunk Wide16x1.dims Wide16x1.wires D2574x6 3 D2574x3 = true := by decide +kernel
theorem D2574v6 : Verified Wide16x1.dims Wide16x1.wires D2574seed1_0 6 D2574x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D2574v3 D2574ck6
def D2574x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D2574x6)))))
theorem D2574ck9 : checkChunk Wide16x1.dims Wide16x1.wires D2574x9 3 D2574x6 = true := by decide +kernel
theorem D2574v9 : Verified Wide16x1.dims Wide16x1.wires D2574seed1_0 9 D2574x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D2574v6 D2574ck9
def D2574x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D2574x9)))))
theorem D2574ck12 : checkChunk Wide16x1.dims Wide16x1.wires D2574x12 3 D2574x9 = true := by decide +kernel
theorem D2574v12 : Verified Wide16x1.dims Wide16x1.wires D2574seed1_0 12 D2574x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D2574v9 D2574ck12
def D2574x15 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D2574x12)))))
theorem D2574ck15 : checkChunk Wide16x1.dims Wide16x1.wires D2574x15 3 D2574x12 = true := by decide +kernel
theorem D2574v15 : Verified Wide16x1.dims Wide16x1.wires D2574seed1_0 15 D2574x15 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D2574v12 D2574ck15
def D2574x18 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D2574x15)))))
theorem D2574ck18 : checkChunk Wide16x1.dims Wide16x1.wires D2574x18 3 D2574x15 = true := by decide +kernel
theorem D2574v18 : Verified Wide16x1.dims Wide16x1.wires D2574seed1_0 18 D2574x18 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D2574v15 D2574ck18
theorem D2574ck20 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 2 D2574x18 = true := by decide +kernel
theorem D2574v20 : Verified Wide16x1.dims Wide16x1.wires D2574seed1_0 20 (validMask Wide16x1.dims) := chunk_verified (n:=2) Wide16x1.good Wide16x1.perm D2574v18 D2574ck20
theorem D2574split1_0 : Full gs net Bench.D2574.init 20 ∧ Full gs net Bench.D3805.init 20 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D2574v20
theorem Bench.D2574.result : Certified Bench.D2574.D2574.patch 20 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2574.program_ok routing D2574split1_0.1
#print axioms Bench.D2574.result
theorem Bench.D3805.result : Certified Bench.D3805.D3805.patch 20 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3805.program_ok routing D2574split1_0.2
#print axioms Bench.D3805.result
