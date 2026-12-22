import Routes16
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D7999
namespace D7999
noncomputable def patch : Patch := ⟨16, 14, [(0, 1), (0, 15), (0, 22), (0, 23), (1, 2), (1, 23), (2, 3), (2, 17), (2, 23), (3, 4), (3, 17), (3, 20), (4, 5), (4, 20), (4, 21), (5, 6), (5, 18), (5, 21), (6, 7), (6, 18), (6, 27), (7, 8), (7, 27), (8, 9), (8, 25), (8, 27), (9, 10), (9, 25), (9, 26), (9, 29), (10, 11), (10, 29), (11, 12), (11, 28), (11, 29), (12, 13), (12, 28), (13, 14), (13, 16), (13, 28), (14, 15), (14, 16), (14, 22), (15, 22), (16, 17), (16, 18), (16, 19), (16, 22), (16, 24), (16, 26), (16, 28), (17, 19), (17, 20), (17, 22), (17, 23), (18, 19), (18, 21), (18, 24), (18, 27), (19, 20), (19, 21), (20, 21), (22, 23), (24, 25), (24, 26), (24, 27), (25, 26), (25, 27), (26, 28), (26, 29), (28, 29)]⟩
def events : List Event := [
  ⟨[], 0, [63, 65, 67], [[63, 65, 67]]⟩,
  ⟨[], 1, [24, 25], [[24, 25, 67]]⟩,
  ⟨[(2, 3)], 1, [23, 27], [[23, 24, 27]]⟩,
  ⟨[(0, 3)], 2, [28, 64], [[63, 64, 66], [27, 28, 66]]⟩,
  ⟨[], 0, [51, 52, 59], [[51, 52, 59]]⟩,
  ⟨[], 1, [60, 61], [[59, 60, 61]]⟩,
  ⟨[(7, 8)], 1, [55, 56], [[55, 56, 60]]⟩,
  ⟨[(5, 9)], 2, [44, 45], [[44, 46, 51], [45, 46, 55]]⟩,
  ⟨[(1, 8)], 2, [48, 58], [[57, 58, 65], [45, 48, 57]]⟩,
  ⟨[(5, 9)], 1, [16, 17], [[16, 17, 56]]⟩,
  ⟨[(5, 10)], 2, [15, 20], [[15, 16, 19], [19, 20, 58]]⟩,
  ⟨[(4, 9), (8, 10)], 2, [49], [[48, 49, 64]]⟩,
  ⟨[(5, 8), (7, 9)], 2, [12, 13], [[12, 14, 17], [13, 14, 61]]⟩,
  ⟨[(1, 9)], 1, [47, 53], [[44, 47, 53]]⟩,
  ⟨[(9, 10)], 1, [41, 42], [[41, 42, 47]]⟩,
  ⟨[(10, 11)], 1, [37, 38], [[37, 38, 41]]⟩,
  ⟨[(7, 11)], 2, [39, 68], [[38, 39, 50], [49, 50, 68]]⟩,
  ⟨[(3, 11)], 2, [29, 70], [[68, 69, 70], [28, 29, 69]]⟩,
  ⟨[(9, 12)], 1, [54, 62], [[53, 54, 62]]⟩,
  ⟨[], 1, [2, 3], [[2, 3, 62]]⟩,
  ⟨[(13, 14)], 1, [43], [[1, 2, 43]]⟩,
  ⟨[(10, 13)], 2, [40], [[40, 42, 43]]⟩,
  ⟨[(12, 13)], 1, [7, 8], [[7, 8, 54]]⟩,
  ⟨[(10, 13)], 2, [0, 4], [[0, 3, 5], [4, 5, 8]]⟩,
  ⟨[(2, 13), (5, 14)], 2, [18, 21], [[18, 20, 22], [21, 22, 25]]⟩,
  ⟨[(6, 13), (10, 14)], 2, [6, 11], [[10, 11, 52], [6, 7, 10]]⟩,
  ⟨[(1, 13)], 2, [9], [[9, 11, 13]]⟩,
  ⟨[(11, 13)], 1, [26, 31], [[26, 29, 31]]⟩,
  ⟨[(9, 13)], 2, [30, 33], [[30, 31, 34], [33, 34, 70]]⟩,
  ⟨[(3, 13)], 2, [32, 35], [[35, 36, 39], [32, 33, 36]]⟩,
  ⟨[(0, 2), (1, 5), (2, 5), (3, 11), (4, 8), (5, 8), (7, 10), (10, 11), (11, 13), (12, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[314684248657, 145, 70225, 70683428426321, 2129, 16977, 4, 8, 281789660959313, 19173969, 279220817, 1086033, 9741570641, 547656273],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41], [], [], [], [10], [], [], [10, 11], [], [7], [], [], [5], [], [], [], [24], [], [27], [], [], [8], [], [], [8, 9], [], [39], [], [], [], [4], [], [], [2, 4], [], [1], [], [], [0, 1], [], [21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 17, 18, 19, 20, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41], [0, 1, 2, 3, 4, 8, 9, 17, 18, 19, 20, 26, 27, 28, 30, 31, 37, 38, 39, 40, 41], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41], [], [0, 1, 2, 3, 4, 17, 18, 19, 20], [0, 1, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 17, 18, 19, 20, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41], [6, 7], [10, 11, 12, 15, 16], [10, 11, 12], [0, 1, 2, 3, 4, 8, 9, 17, 18, 19, 20, 26, 27, 28, 30, 31, 33, 37, 38, 39, 40, 41], [24, 29], [0, 1, 2, 3, 4, 8, 9, 17, 18, 19, 20, 26, 27, 28, 30, 37, 38, 39, 40, 41], [27, 28], [0, 1, 2, 3, 4, 5, 8, 9, 17, 18, 19, 20, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 40, 41], [0, 1, 2, 3, 4, 8, 9, 17, 18, 19, 20, 24, 26, 27, 28, 29, 30, 31, 33, 34, 37, 38, 39, 40, 41], [5, 25], [15], [0, 1, 2, 3, 4, 17, 18, 19, 20, 26, 37, 38, 39], [0, 1, 2, 3, 4, 17, 18, 19, 20, 26], [0, 1, 2, 3, 4, 8, 9, 17, 18, 19, 20, 26, 37, 38, 39, 40, 41], [38, 39], [8, 9, 40], [2, 3, 4, 17, 18], [18], [2, 3, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7999


open D7999
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
def x6 : Nat := expandRows gs (snapshot% (compressRows gs (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net init))))))))
theorem step6 : checkChunk gs net x6 6 init = true := by decide +kernel
theorem v6 : Verified gs net init 6 x6 :=
  chunk_verified (n:=6) good perm v0 step6
theorem step8 : checkChunk gs net (validMask gs) 2 x6 = true := by decide +kernel
theorem v8 : Verified gs net init 8 (validMask gs) :=
  chunk_verified (n:=2) good perm v6 step8
theorem result : Certified patch 8 := DFlat.Cache.certify LocalDB.valid program_ok routing v8
#print axioms result
end Bench.D7999
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D7990
namespace D7990
noncomputable def patch : Patch := ⟨16, 13, [(0, 1), (0, 15), (0, 16), (0, 23), (1, 2), (1, 16), (1, 28), (2, 3), (2, 28), (3, 4), (3, 25), (3, 28), (4, 5), (4, 25), (4, 26), (5, 6), (5, 26), (6, 7), (6, 26), (6, 27), (7, 8), (7, 27), (8, 9), (8, 17), (8, 19), (8, 27), (9, 10), (9, 19), (9, 21), (10, 11), (10, 20), (10, 21), (11, 12), (11, 20), (11, 22), (12, 13), (12, 22), (13, 14), (13, 22), (13, 24), (14, 15), (14, 24), (15, 23), (15, 24), (16, 17), (16, 18), (16, 20), (16, 22), (16, 23), (16, 25), (16, 28), (17, 18), (17, 19), (17, 25), (17, 26), (17, 27), (18, 19), (18, 20), (18, 21), (19, 21), (20, 21), (20, 22), (22, 23), (22, 24), (23, 24), (25, 26), (25, 28), (26, 27)]⟩
def events : List Event := [
  ⟨[], 0, [5, 6, 50], [[5, 6, 50]]⟩,
  ⟨[(1, 2)], 1, [4, 8], [[4, 6, 8]]⟩,
  ⟨[], 1, [7, 11], [[7, 8, 11]]⟩,
  ⟨[(1, 3)], 2, [10, 49], [[49, 50, 66], [10, 11, 66]]⟩,
  ⟨[], 0, [57, 58, 60], [[57, 58, 60]]⟩,
  ⟨[(5, 7)], 1, [45, 46], [[45, 46, 57]]⟩,
  ⟨[(6, 8)], 1, [56, 59], [[56, 58, 59]]⟩,
  ⟨[(7, 9)], 2, [44, 52], [[44, 45, 51], [51, 52, 56]]⟩,
  ⟨[(4, 9)], 2, [53], [[44, 49, 53]]⟩,
  ⟨[(7, 8)], 1, [27, 28], [[27, 28, 59]]⟩,
  ⟨[(5, 8)], 2, [26, 30], [[30, 31, 60], [26, 28, 31]]⟩,
  ⟨[(4, 8), (5, 9)], 2, [22, 23], [[22, 24, 27], [23, 24, 52]]⟩,
  ⟨[(6, 9)], 1, [47, 61], [[46, 47, 61]]⟩,
  ⟨[(5, 9)], 2, [29, 34], [[33, 34, 61], [29, 30, 33]]⟩,
  ⟨[(7, 10)], 1, [54, 65], [[53, 54, 65]]⟩,
  ⟨[(6, 11)], 2, [25, 67], [[54, 55, 67], [23, 25, 55]]⟩,
  ⟨[(5, 11)], 1, [48, 62], [[47, 48, 62]]⟩,
  ⟨[(0, 12)], 2, [0, 3], [[0, 2, 5], [2, 3, 48]]⟩,
  ⟨[], 1, [42], [[1, 3, 42]]⟩,
  ⟨[(0, 11)], 2, [43, 63], [[42, 43, 64], [62, 63, 64]]⟩,
  ⟨[(3, 11), (6, 12)], 2, [9, 14], [[13, 14, 65], [9, 10, 13]]⟩,
  ⟨[(10, 12)], 1, [20, 21], [[20, 21, 25]]⟩,
  ⟨[(5, 12)], 2, [17, 18], [[18, 19, 67], [17, 19, 21]]⟩,
  ⟨[(10, 12)], 2, [12, 15], [[15, 16, 18], [12, 14, 16]]⟩,
  ⟨[(7, 13)], 1, [32, 36], [[32, 34, 36]]⟩,
  ⟨[(6, 13)], 2, [35, 39], [[38, 39, 63], [35, 36, 38]]⟩,
  ⟨[(3, 13)], 2, [37, 40], [[40, 41, 43], [37, 39, 41]]⟩,
  ⟨[(1, 2), (3, 11), (4, 12), (5, 7), (6, 10), (9, 12), (10, 12), (11, 12)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 9605777, 35184372088836, 17994385, 1146262161, 273846929, 17789260433, 8, 589019910801, 1169, 17041, 561809, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39], [], [], [], [15], [], [], [38], [], [], [37, 38], [], [11], [], [], [6], [], [5, 6], [], [], [8], [], [], [], [8, 9], [], [24], [], [], [], [27], [], [22], [], [], [4], [], [3, 4], [], [], [1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39], [0, 1], [5, 6, 7, 8, 9, 10, 11, 15, 18, 19, 20, 29, 35, 36, 37, 38, 39], [], [5, 6, 7, 8, 9, 10, 11, 15, 18, 19, 20, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39], [5, 6, 7, 8, 9, 10, 11, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39], [16], [15, 35, 36, 37, 38, 39], [15, 39], [5, 6, 7, 8, 9, 10, 11, 15, 18, 19, 20, 29, 30, 35, 36, 37, 38, 39], [25], [5, 6, 7, 8, 9, 10, 11, 18, 19, 20], [5, 6, 7, 8, 9, 18, 19], [8, 9, 19], [5, 6, 7, 8, 9, 10, 11, 15, 18, 19, 20, 25, 29, 30, 31, 35, 36, 37, 38, 39], [5, 6, 7, 8, 9, 10, 11, 15, 18, 19, 20, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39], [5, 6, 7, 8, 9, 10, 11, 15, 18, 19, 20, 24, 25, 28, 29, 30, 31, 32, 35, 36, 37, 38, 39], [24, 28], [26, 27], [21, 22], [5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39], [2, 3, 4], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39], [10, 11], [36, 37, 38], [5, 6, 7]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7990


open D7990
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
def x6 : Nat := expandRows gs (snapshot% (compressRows gs (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net init))))))))
theorem step6 : checkChunk gs net x6 6 init = true := by decide +kernel
theorem v6 : Verified gs net init 6 x6 :=
  chunk_verified (n:=6) good perm v0 step6
theorem step11 : checkChunk gs net (validMask gs) 5 x6 = true := by decide +kernel
theorem v11 : Verified gs net init 11 (validMask gs) :=
  chunk_verified (n:=5) good perm v6 step11
theorem result : Certified patch 11 := DFlat.Cache.certify LocalDB.valid program_ok routing v11
#print axioms result
end Bench.D7990
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D6838
namespace D6838
noncomputable def patch : Patch := ⟨16, 12, [(0, 1), (0, 15), (0, 17), (0, 27), (1, 2), (1, 27), (2, 3), (2, 26), (2, 27), (3, 4), (3, 19), (3, 26), (4, 5), (4, 19), (4, 20), (5, 6), (5, 20), (5, 23), (6, 7), (6, 23), (6, 25), (7, 8), (7, 25), (8, 9), (8, 24), (8, 25), (9, 10), (9, 24), (10, 11), (10, 18), (10, 22), (10, 24), (11, 12), (11, 22), (12, 13), (12, 16), (12, 22), (13, 14), (13, 16), (13, 21), (14, 15), (14, 21), (15, 17), (15, 21), (16, 17), (16, 18), (16, 19), (16, 20), (16, 21), (16, 22), (17, 19), (17, 21), (17, 26), (17, 27), (18, 20), (18, 22), (18, 23), (18, 24), (18, 25), (19, 20), (19, 26), (20, 23), (23, 25), (24, 25), (26, 27)]⟩
def events : List Event := [
  ⟨[], 0, [16, 17, 61], [[16, 17, 61]]⟩,
  ⟨[(0, 2)], 1, [12, 14], [[12, 14, 16]]⟩,
  ⟨[], 1, [13, 59], [[13, 14, 59]]⟩,
  ⟨[(0, 4)], 1, [54, 56], [[54, 56, 61]]⟩,
  ⟨[(0, 5)], 2, [45, 46], [[46, 47, 59], [45, 47, 54]]⟩,
  ⟨[(1, 5)], 1, [15, 19], [[15, 17, 19]]⟩,
  ⟨[(0, 5)], 2, [20, 58], [[19, 20, 62], [56, 58, 62]]⟩,
  ⟨[(1, 6)], 1, [44, 50], [[44, 46, 50]]⟩,
  ⟨[], 1, [52, 60], [[50, 52, 60]]⟩,
  ⟨[(7, 8)], 1, [53, 64], [[52, 53, 64]]⟩,
  ⟨[], 1, [7, 8], [[7, 8, 64]]⟩,
  ⟨[(7, 10)], 2, [6, 10], [[6, 7, 11], [10, 11, 60]]⟩,
  ⟨[(4, 10)], 1, [49, 55], [[45, 49, 55]]⟩,
  ⟨[], 1, [29, 30], [[29, 30, 55]]⟩,
  ⟨[(1, 12)], 2, [31, 63], [[57, 58, 63], [29, 31, 57]]⟩,
  ⟨[(8, 12)], 1, [2, 3], [[2, 3, 53]]⟩,
  ⟨[(7, 12)], 2, [0, 4], [[4, 5, 8], [0, 3, 5]]⟩,
  ⟨[(7, 13)], 1, [42], [[1, 2, 42]]⟩,
  ⟨[(6, 12)], 2, [43, 48], [[44, 48, 51], [42, 43, 51]]⟩,
  ⟨[(10, 13)], 1, [35, 36], [[35, 36, 49]]⟩,
  ⟨[(1, 13)], 2, [28, 32], [[28, 30, 33], [32, 33, 36]]⟩,
  ⟨[(3, 13), (4, 14)], 2, [9], [[9, 10, 13]]⟩,
  ⟨[(1, 12), (10, 13)], 2, [34, 39], [[38, 39, 48], [34, 35, 38]]⟩,
  ⟨[(1, 12)], 2, [37, 40], [[40, 41, 43], [37, 39, 41]]⟩,
  ⟨[(8, 13)], 1, [24, 25], [[24, 25, 63]]⟩,
  ⟨[(11, 14)], 2, [23, 26], [[23, 24, 27], [26, 27, 31]]⟩,
  ⟨[(5, 13), (11, 14)], 2, [18, 21], [[18, 20, 22], [21, 22, 25]]⟩,
  ⟨[(0, 6), (1, 7), (2, 9), (3, 10), (4, 9), (5, 6), (6, 13), (7, 14), (8, 13), (9, 11), (12, 14), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[39001035345, 4, 614765137, 1105, 16977, 571576980049, 1151636049, 135761, 19173969, 1086033, 145, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37], [], [], [], [17], [], [], [16, 17], [], [], [23], [], [9], [], [], [36], [], [], [31], [], [], [0], [], [], [0, 1], [], [2], [], [], [], [2, 3], [], [10], [], [], [10, 11], [], [8], [], [], [6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37], [5, 6], [0, 1, 2, 3, 4, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37], [10, 11, 12, 21, 22], [0, 1, 2, 3, 4, 9, 10, 11, 12, 19, 20, 21, 22, 29, 30, 31, 32, 33, 34, 35, 36, 37], [0, 1, 2, 3, 4, 10, 11, 12, 19, 20, 21, 22, 29, 30, 31, 33, 34, 36, 37], [7, 8], [10, 11, 12], [16, 17, 18, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37], [16, 17, 18, 25, 26], [18], [0, 1, 2, 3, 4, 19, 20, 29, 30, 31, 34, 36, 37], [21], [0, 1, 2, 3, 4, 19, 20, 29, 30, 31], [2, 3, 20], [0, 1, 2, 3, 4, 19, 20], [9, 35], [23, 24], [36, 37], [29, 31], [0, 1, 4], [16, 17, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D6838


open D6838
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
def x6 : Nat := expandRows gs (snapshot% (compressRows gs (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net init))))))))
theorem step6 : checkChunk gs net x6 6 init = true := by decide +kernel
theorem v6 : Verified gs net init 6 x6 :=
  chunk_verified (n:=6) good perm v0 step6
theorem step12 : checkChunk gs net (validMask gs) 6 x6 = true := by decide +kernel
theorem v12 : Verified gs net init 12 (validMask gs) :=
  chunk_verified (n:=6) good perm v6 step12
theorem result : Certified patch 12 := DFlat.Cache.certify LocalDB.valid program_ok routing v12
#print axioms result
end Bench.D6838
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D6200
namespace D6200
noncomputable def patch : Patch := ⟨16, 13, [(0, 1), (0, 15), (0, 26), (0, 27), (1, 2), (1, 27), (1, 28), (2, 3), (2, 28), (3, 4), (3, 17), (3, 19), (3, 24), (3, 28), (4, 5), (4, 19), (4, 21), (5, 6), (5, 21), (6, 7), (6, 16), (6, 18), (6, 21), (7, 8), (7, 16), (8, 9), (8, 16), (8, 23), (9, 10), (9, 23), (10, 11), (10, 22), (10, 23), (11, 12), (11, 22), (12, 13), (12, 17), (12, 20), (12, 22), (12, 25), (13, 14), (13, 25), (14, 15), (14, 25), (14, 26), (15, 26), (16, 17), (16, 18), (16, 20), (16, 23), (17, 18), (17, 19), (17, 20), (17, 24), (17, 25), (18, 19), (18, 21), (19, 21), (20, 22), (20, 23), (22, 23), (24, 25), (24, 26), (24, 27), (24, 28), (25, 26), (26, 27), (27, 28)]⟩
def events : List Event := [
  ⟨[], 0, [0, 3, 5], [[0, 3, 5]]⟩,
  ⟨[], 1, [6, 67], [[5, 6, 67]]⟩,
  ⟨[], 1, [63, 64], [[63, 64, 67]]⟩,
  ⟨[(1, 4)], 2, [2, 62], [[2, 3, 66], [62, 63, 66]]⟩,
  ⟨[(1, 4)], 1, [12, 13], [[12, 13, 64]]⟩,
  ⟨[(4, 5)], 1, [10, 53], [[10, 12, 53]]⟩,
  ⟨[(5, 6)], 1, [11, 51], [[10, 11, 51]]⟩,
  ⟨[], 1, [50, 55], [[50, 51, 55]]⟩,
  ⟨[(7, 8)], 1, [46, 47], [[46, 47, 50]]⟩,
  ⟨[(8, 9)], 1, [48, 52], [[46, 48, 52]]⟩,
  ⟨[], 1, [36, 37], [[36, 37, 52]]⟩,
  ⟨[(5, 11)], 2, [39, 61], [[36, 39, 54], [53, 54, 61]]⟩,
  ⟨[(2, 10), (4, 11)], 2, [4, 7], [[4, 6, 8], [7, 8, 13]]⟩,
  ⟨[(1, 10), (4, 11)], 2, [65], [[61, 62, 65]]⟩,
  ⟨[(3, 10)], 1, [45], [[1, 2, 45]]⟩,
  ⟨[(3, 9)], 2, [42, 43], [[42, 44, 45], [43, 44, 65]]⟩,
  ⟨[(2, 9)], 2, [35, 40], [[35, 39, 41], [40, 41, 43]]⟩,
  ⟨[(3, 10)], 1, [49, 59], [[48, 49, 59]]⟩,
  ⟨[(5, 10)], 2, [38, 60], [[37, 38, 58], [58, 59, 60]]⟩,
  ⟨[(7, 11)], 1, [56, 57], [[55, 56, 57]]⟩,
  ⟨[(8, 12)], 2, [20, 22], [[21, 22, 56], [20, 21, 47]]⟩,
  ⟨[(6, 11), (8, 12)], 2, [9, 16], [[15, 16, 57], [9, 11, 15]]⟩,
  ⟨[(10, 12)], 1, [33, 34], [[33, 34, 38]]⟩,
  ⟨[(7, 12)], 2, [30, 32], [[30, 31, 34], [31, 32, 60]]⟩,
  ⟨[(6, 13)], 1, [19, 24], [[19, 20, 24]]⟩,
  ⟨[(5, 13)], 2, [23, 27], [[23, 24, 26], [26, 27, 49]]⟩,
  ⟨[(6, 13)], 2, [25, 28], [[28, 29, 32], [25, 27, 29]]⟩,
  ⟨[(8, 13), (10, 14)], 2, [14, 17], [[14, 16, 18], [17, 18, 22]]⟩,
  ⟨[(2, 4), (3, 11), (4, 13), (5, 14), (6, 14), (7, 14), (9, 10), (10, 12), (11, 14), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1196689, 1169, 2245265, 2193, 147413680785, 66193, 2458534545, 143278737, 4241, 559730541201, 4, 8, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39], [], [], [], [39], [], [], [24], [], [], [], [], [24, 25], [], [11], [], [], [0], [], [], [], [0, 1], [], [6], [], [4, 6], [], [], [3], [], [], [2, 3], [], [7], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31, 32], [], [7, 9], [], [], [18], [], [18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39], [0, 1, 10, 11, 12, 13, 14, 30, 31, 32], [13], [2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17], [4, 5, 6], [0, 1, 10, 11, 12, 14, 31, 32], [32], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 29, 30, 31, 32], [33], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 26, 28, 29, 30, 31, 32], [0, 1, 10, 11, 12, 14], [0, 1, 12], [10, 11], [7, 9, 15], [2, 3, 7, 8, 9, 15, 16], [2, 3, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 26, 27, 28, 29, 30, 31, 32, 33], [24, 25, 34, 35, 36, 37, 38, 39], [24, 25, 34, 37, 38, 39], [24, 25, 34], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39], [35], [38, 39]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D6200


open D6200
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
def x6 : Nat := expandRows gs (snapshot% (compressRows gs (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net init))))))))
theorem step6 : checkChunk gs net x6 6 init = true := by decide +kernel
theorem v6 : Verified gs net init 6 x6 :=
  chunk_verified (n:=6) good perm v0 step6
theorem step13 : checkChunk gs net (validMask gs) 7 x6 = true := by decide +kernel
theorem v13 : Verified gs net init 13 (validMask gs) :=
  chunk_verified (n:=7) good perm v6 step13
theorem result : Certified patch 13 := DFlat.Cache.certify LocalDB.valid program_ok routing v13
#print axioms result
end Bench.D6200
end
