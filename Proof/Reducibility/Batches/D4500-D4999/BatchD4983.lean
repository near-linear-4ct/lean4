import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D4983
namespace D4983
noncomputable def patch : Patch := ⟨17, 14, [(0, 1), (0, 16), (0, 29), (1, 2), (1, 22), (1, 29), (2, 3), (2, 17), (2, 21), (2, 22), (3, 4), (3, 21), (3, 28), (4, 5), (4, 28), (5, 6), (5, 27), (5, 28), (6, 7), (6, 27), (7, 8), (7, 23), (7, 24), (7, 27), (8, 9), (8, 23), (8, 26), (9, 10), (9, 26), (10, 11), (10, 19), (10, 26), (11, 12), (11, 19), (12, 13), (12, 17), (12, 18), (12, 19), (13, 14), (13, 18), (13, 25), (14, 15), (14, 25), (14, 30), (15, 16), (15, 30), (16, 29), (16, 30), (17, 18), (17, 19), (17, 20), (17, 21), (17, 22), (18, 22), (18, 25), (19, 20), (19, 23), (19, 26), (20, 21), (20, 23), (20, 24), (21, 24), (21, 27), (21, 28), (22, 25), (22, 29), (22, 30), (23, 24), (23, 26), (24, 27), (25, 30), (27, 28), (29, 30)]⟩
def events : List Event := [
  ⟨[], 0, [38, 40, 42], [[38, 40, 42]]⟩,
  ⟨[(1, 2)], 1, [39, 54], [[39, 40, 54]]⟩,
  ⟨[(1, 3)], 1, [43, 70], [[42, 43, 70]]⟩,
  ⟨[(1, 3)], 2, [53, 66], [[53, 54, 64], [64, 66, 70]]⟩,
  ⟨[], 1, [65, 72], [[65, 66, 72]]⟩,
  ⟨[], 1, [46, 47], [[46, 47, 72]]⟩,
  ⟨[(1, 5)], 2, [41, 44], [[44, 45, 47], [41, 43, 45]]⟩,
  ⟨[], 0, [22, 23, 69], [[22, 23, 69]]⟩,
  ⟨[], 1, [61, 62], [[61, 62, 69]]⟩,
  ⟨[(7, 10)], 1, [21, 67], [[21, 22, 67]]⟩,
  ⟨[(9, 10)], 2, [58, 59], [[58, 60, 61], [59, 60, 67]]⟩,
  ⟨[], 1, [55, 56], [[55, 56, 59]]⟩,
  ⟨[(10, 12)], 2, [49, 51], [[49, 50, 55], [50, 51, 58]]⟩,
  ⟨[(1, 12)], 1, [2], [[1, 2, 46]]⟩,
  ⟨[(4, 11)], 2, [0, 4], [[0, 2, 5], [4, 5, 65]]⟩,
  ⟨[(9, 12)], 1, [20, 25], [[20, 21, 25]]⟩,
  ⟨[(10, 12)], 2, [26, 57], [[25, 26, 68], [56, 57, 68]]⟩,
  ⟨[(2, 13)], 1, [34, 36], [[34, 36, 39]]⟩,
  ⟨[(3, 13)], 2, [35, 52], [[48, 52, 53], [35, 36, 48]]⟩,
  ⟨[(9, 13)], 2, [3, 7], [[3, 4, 9], [7, 9, 52]]⟩,
  ⟨[(4, 13), (9, 14)], 2, [37], [[35, 37, 49]]⟩,
  ⟨[(2, 13)], 1, [30, 31], [[30, 31, 57]]⟩,
  ⟨[(2, 14)], 2, [29, 32], [[29, 30, 33], [32, 33, 37]]⟩,
  ⟨[(1, 13), (9, 14)], 2, [8], [[7, 8, 51]]⟩,
  ⟨[(2, 13)], 2, [24, 27], [[27, 28, 31], [24, 26, 28]]⟩,
  ⟨[(7, 13)], 1, [63, 71], [[62, 63, 71]]⟩,
  ⟨[(2, 14)], 2, [6, 12], [[6, 8, 11], [11, 12, 63]]⟩,
  ⟨[], 1, [10, 14], [[10, 12, 14]]⟩,
  ⟨[(2, 14)], 2, [13, 16], [[13, 14, 17], [16, 17, 71]]⟩,
  ⟨[(8, 14)], 2, [15, 18], [[15, 16, 19], [18, 19, 23]]⟩,
  ⟨[(0, 11), (1, 4), (2, 13), (3, 13), (4, 8), (5, 14), (6, 15), (7, 10), (8, 12), (9, 10), (10, 12), (11, 12), (12, 13)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 73703662665, 1226089545, 1125899906842761, 265, 17, 2401353, 4498505, 1121675682889, 68461641, 74825, 4169, 4, 9093134984265],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [], [], [], [23], [], [], [], [15], [], [5], [], [], [4], [], [], [2, 4], [], [0], [], [], [], [0, 1], [], [22], [], [], [9], [], [], [8, 9], [], [11], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 20, 21, 22, 26, 27, 28, 29, 30, 31, 32, 33], [], [11, 12], [], [19], [], [], [42], [], [], [35], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [34, 35], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 20, 21, 22, 26, 27, 28, 29, 30, 31, 32, 33], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 20, 21, 22, 26, 27, 28, 29, 30, 31, 32, 33], [], [10], [15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 26, 27, 28, 29, 30, 31, 32, 33], [19, 41], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 20, 21, 22, 27, 28, 29, 30, 31, 32, 33], [8, 9, 13, 20, 21, 22], [8, 9, 13], [10, 27], [0, 1, 2, 3, 4, 5, 6, 7, 10, 27, 29, 30, 31, 32, 33], [0, 1, 2, 3, 4, 5, 6, 7, 10, 27, 29, 32, 33], [0, 1, 2, 3, 4, 5, 6, 7, 32, 33], [2, 3, 4, 5, 6, 7], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 26, 27, 28, 29, 30, 31, 32, 33, 38, 41], [23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 26, 27, 28, 29, 30, 31, 32, 33, 38, 39, 40, 41, 42], [31], [20, 22], [0, 1, 33], [40, 42], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 37, 38, 39, 40, 41, 42]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4983


open D4983
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
def x2 : Nat := expandRows gs (snapshot% (compressRows gs (Probe.Feasible.step gs net (Probe.Feasible.step gs net init))))
theorem step2 : checkChunk gs net x2 2 init = true := by decide +kernel
theorem v2 : Verified gs net init 2 x2 :=
  chunk_verified (n:=2) good perm v0 step2
def x5 : Nat := expandRows gs (snapshot% (compressRows gs (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net x2)))))
theorem step5 : checkChunk gs net x5 3 x2 = true := by decide +kernel
theorem v5 : Verified gs net init 5 x5 :=
  chunk_verified (n:=3) good perm v2 step5
def x8 : Nat := expandRows gs (snapshot% (compressRows gs (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net x5)))))
theorem step8 : checkChunk gs net x8 3 x5 = true := by decide +kernel
theorem v8 : Verified gs net init 8 x8 :=
  chunk_verified (n:=3) good perm v5 step8
theorem step9 : checkChunk gs net (validMask gs) 1 x8 = true := by decide +kernel
theorem v9 : Verified gs net init 9 (validMask gs) :=
  chunk_verified (n:=1) good perm v8 step9
theorem result : Certified patch 9 := DFlat.Cache.certify LocalDB.valid program_ok routing v9
#print axioms result
end Bench.D4983
end
