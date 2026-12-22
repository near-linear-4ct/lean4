import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D5050
namespace D5050
noncomputable def patch : Patch := ⟨17, 14, [(0, 1), (0, 16), (0, 19), (0, 22), (1, 2), (1, 22), (2, 3), (2, 20), (2, 22), (3, 4), (3, 20), (4, 5), (4, 20), (4, 24), (5, 6), (5, 24), (6, 7), (6, 18), (6, 24), (6, 26), (7, 8), (7, 26), (7, 27), (8, 9), (8, 27), (8, 28), (9, 10), (9, 28), (9, 30), (10, 11), (10, 30), (11, 12), (11, 29), (11, 30), (12, 13), (12, 29), (13, 14), (13, 17), (13, 23), (13, 29), (14, 15), (14, 23), (15, 16), (15, 19), (15, 23), (16, 19), (17, 18), (17, 19), (17, 21), (17, 23), (17, 25), (17, 29), (18, 20), (18, 21), (18, 24), (18, 25), (18, 26), (19, 21), (19, 22), (19, 23), (20, 21), (20, 22), (20, 24), (21, 22), (25, 26), (25, 27), (25, 28), (25, 29), (25, 30), (26, 27), (27, 28), (28, 30), (29, 30)]⟩
def events : List Event := [
  ⟨[], 0, [57, 58, 63], [[57, 58, 63]]⟩,
  ⟨[], 1, [60, 61], [[60, 61, 63]]⟩,
  ⟨[(2, 3)], 1, [52, 53], [[52, 53, 60]]⟩,
  ⟨[(0, 3)], 2, [46, 47], [[47, 48, 57], [46, 48, 53]]⟩,
  ⟨[(3, 4)], 1, [50, 55], [[46, 50, 55]]⟩,
  ⟨[(0, 5)], 1, [54, 62], [[52, 54, 62]]⟩,
  ⟨[(5, 6)], 1, [17, 18], [[17, 18, 54]]⟩,
  ⟨[(0, 7)], 2, [19, 64], [[55, 56, 64], [17, 19, 56]]⟩,
  ⟨[], 1, [65, 69], [[64, 65, 69]]⟩,
  ⟨[(6, 7)], 2, [16, 22], [[16, 19, 21], [21, 22, 69]]⟩,
  ⟨[(4, 8)], 1, [51, 67], [[50, 51, 67]]⟩,
  ⟨[(8, 9)], 1, [37, 39], [[37, 39, 51]]⟩,
  ⟨[(3, 10)], 2, [38, 59], [[37, 38, 49], [47, 49, 59]]⟩,
  ⟨[(8, 10)], 1, [68, 72], [[67, 68, 72]]⟩,
  ⟨[(6, 11)], 2, [70, 71], [[66, 68, 71], [65, 66, 70]]⟩,
  ⟨[(8, 11)], 1, [43, 44], [[43, 44, 59]]⟩,
  ⟨[(9, 11)], 2, [36, 40], [[40, 41, 44], [36, 38, 41]]⟩,
  ⟨[(8, 12)], 1, [27, 28], [[27, 28, 71]]⟩,
  ⟨[(10, 13)], 2, [23, 24], [[23, 25, 27], [24, 25, 70]]⟩,
  ⟨[(4, 12)], 2, [20], [[20, 22, 24]]⟩,
  ⟨[(1, 12)], 1, [2, 3], [[2, 3, 58]]⟩,
  ⟨[(12, 13)], 1, [45], [[1, 2, 45]]⟩,
  ⟨[(9, 12)], 2, [42], [[42, 43, 45]]⟩,
  ⟨[(3, 12)], 1, [34, 35], [[34, 35, 39]]⟩,
  ⟨[(6, 12)], 2, [31, 33], [[31, 32, 35], [32, 33, 72]]⟩,
  ⟨[(5, 13)], 1, [12, 13], [[12, 13, 62]]⟩,
  ⟨[(0, 13)], 2, [11, 14], [[11, 13, 15], [14, 15, 18]]⟩,
  ⟨[(5, 13), (10, 14)], 2, [26, 29], [[26, 28, 30], [29, 30, 33]]⟩,
  ⟨[(2, 14)], 1, [7, 8], [[7, 8, 61]]⟩,
  ⟨[(0, 15)], 2, [6, 9], [[6, 7, 10], [9, 10, 12]]⟩,
  ⟨[(0, 14), (9, 15)], 2, [0, 4], [[4, 5, 8], [0, 3, 5]]⟩,
  ⟨[(0, 14), (1, 15), (2, 14), (3, 9), (4, 5), (5, 10), (6, 7), (7, 15), (8, 10), (9, 13), (10, 14), (11, 12), (12, 15), (13, 15)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[157379807825, 150097, 4, 145, 281632356518481, 8, 294818761297, 8785, 1126057286650449, 543313, 4278865, 34687569, 4908468817, 277957201],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [], [], [], [1], [], [], [0, 1], [], [2], [], [2, 3], [], [], [7], [], [], [7, 8], [], [], [30], [], [], [16], [], [], [17], [], [], [5], [], [], [5, 6], [], [10], [], [], [], [10, 12], [], [21], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [5, 6, 10, 11, 12, 16, 17, 18, 19, 23, 24, 25, 28, 29, 30, 31, 32, 33, 34, 37], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 23, 24, 25, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [], [26], [], [10, 12, 28], [2, 3, 7, 8, 9, 35, 36], [5, 6, 10, 11, 12, 16, 17, 18, 19, 23, 24, 25, 28, 29, 30, 31, 32, 33, 34, 37, 39], [7, 8, 35], [5, 6, 10, 11, 12, 16, 17, 18, 19, 23, 24, 25, 28, 29, 30, 31, 32, 33, 34], [34], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 23, 24, 25, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40, 41, 42], [15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 23, 24, 25, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40], [0, 1, 4], [2, 3, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 23, 24, 25, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40, 41], [5, 6, 10, 11, 12, 16, 17, 18, 19, 23, 24, 25, 28, 29, 30, 31, 32], [5, 6, 10, 11, 12, 16, 17, 18, 19, 23, 24, 25, 28, 29], [5, 6, 10, 11, 12, 17, 19, 23, 25, 28, 29], [10, 12, 28, 29], [5, 6, 10, 11, 12, 25, 28, 29], [30, 31], [16, 18], [17, 19], [5, 6, 11]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5050


open D5050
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
theorem step8 : checkChunk gs net (validMask gs) 3 x5 = true := by decide +kernel
theorem v8 : Verified gs net init 8 (validMask gs) :=
  chunk_verified (n:=3) good perm v5 step8
theorem result : Certified patch 8 := DFlat.Cache.certify LocalDB.valid program_ok routing v8
#print axioms result
end Bench.D5050
end
