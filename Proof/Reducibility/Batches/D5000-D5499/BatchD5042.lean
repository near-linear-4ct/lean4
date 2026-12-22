import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D5042
namespace D5042
noncomputable def patch : Patch := ⟨17, 14, [(0, 1), (0, 16), (0, 26), (1, 2), (1, 23), (1, 26), (2, 3), (2, 23), (2, 27), (3, 4), (3, 24), (3, 27), (4, 5), (4, 24), (5, 6), (5, 24), (5, 28), (6, 7), (6, 28), (7, 8), (7, 19), (7, 28), (8, 9), (8, 19), (8, 20), (8, 25), (9, 10), (9, 25), (9, 29), (10, 11), (10, 29), (11, 12), (11, 21), (11, 29), (12, 13), (12, 21), (13, 14), (13, 17), (13, 21), (13, 22), (14, 15), (14, 22), (14, 30), (15, 16), (15, 30), (16, 26), (16, 30), (17, 18), (17, 19), (17, 20), (17, 21), (17, 22), (17, 23), (18, 19), (18, 23), (18, 24), (18, 27), (19, 20), (19, 24), (19, 28), (20, 21), (20, 25), (21, 25), (21, 29), (22, 23), (22, 26), (22, 30), (23, 26), (23, 27), (24, 27), (24, 28), (25, 29), (26, 30)]⟩
def events : List Event := [
  ⟨[], 0, [55, 56, 69], [[55, 56, 69]]⟩,
  ⟨[(1, 2)], 1, [54, 68], [[54, 56, 68]]⟩,
  ⟨[(1, 3)], 1, [10, 11], [[10, 11, 69]]⟩,
  ⟨[(1, 3)], 2, [6, 7], [[6, 8, 11], [7, 8, 68]]⟩,
  ⟨[], 1, [3, 4], [[3, 4, 7]]⟩,
  ⟨[], 1, [5, 67], [[4, 5, 67]]⟩,
  ⟨[(2, 6)], 1, [47, 52], [[47, 52, 54]]⟩,
  ⟨[(2, 6)], 2, [51, 65], [[51, 52, 64], [64, 65, 67]]⟩,
  ⟨[(2, 7)], 1, [48, 53], [[47, 48, 53]]⟩,
  ⟨[(7, 8)], 1, [49, 57], [[48, 49, 57]]⟩,
  ⟨[], 1, [23, 24], [[23, 24, 57]]⟩,
  ⟨[], 1, [25, 61], [[24, 25, 61]]⟩,
  ⟨[(8, 10)], 2, [50, 62], [[60, 61, 62], [49, 50, 60]]⟩,
  ⟨[(6, 11)], 2, [38, 39], [[37, 39, 51], [37, 38, 50]]⟩,
  ⟨[(8, 11)], 1, [22, 27], [[22, 25, 27]]⟩,
  ⟨[(6, 11)], 2, [28, 63], [[62, 63, 71], [27, 28, 71]]⟩,
  ⟨[(2, 12)], 1, [66, 72], [[65, 66, 72]]⟩,
  ⟨[], 1, [45, 46], [[45, 46, 72]]⟩,
  ⟨[(13, 14)], 1, [2], [[1, 2, 45]]⟩,
  ⟨[(5, 13)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(0, 12), (7, 13)], 2, [58], [[53, 55, 58]]⟩,
  ⟨[(0, 11), (8, 12)], 2, [36, 42], [[36, 39, 41], [41, 42, 66]]⟩,
  ⟨[(2, 12)], 1, [32, 33], [[32, 33, 63]]⟩,
  ⟨[(0, 12)], 2, [26, 29], [[29, 30, 33], [26, 28, 30]]⟩,
  ⟨[(9, 13)], 1, [19, 20], [[19, 20, 23]]⟩,
  ⟨[(8, 13)], 2, [21, 70], [[20, 21, 59], [58, 59, 70]]⟩,
  ⟨[(0, 13), (10, 14)], 2, [31, 34], [[34, 35, 38], [31, 32, 35]]⟩,
  ⟨[(1, 14)], 1, [9, 13], [[9, 10, 13]]⟩,
  ⟨[(10, 14)], 2, [12, 16], [[15, 16, 70], [12, 13, 15]]⟩,
  ⟨[(0, 14)], 2, [14, 17], [[14, 16, 18], [17, 18, 21]]⟩,
  ⟨[(2, 14), (5, 15)], 2, [40, 43], [[40, 42, 44], [43, 44, 46]]⟩,
  ⟨[(0, 7), (1, 4), (2, 3), (3, 10), (4, 7), (5, 10), (6, 10), (7, 8), (8, 10), (9, 12), (10, 12), (11, 13)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[157375156809, 140894863512137, 1200713, 17453641, 4903817801, 569692017225, 17, 1097, 34230857, 4, 265, 70217, 273306185, 4486702191177],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [], [], [], [18], [], [37], [], [], [], [38], [], [6], [], [5, 6], [], [], [2], [], [], [2, 3], [], [11], [], [], [], [24], [], [], [13], [], [], [12, 13], [], [8], [], [], [7, 8], [], [], [15], [], [], [0], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [0, 1], [], [7, 8, 11, 12, 13, 14, 22, 23, 24, 26, 27, 28, 29, 30, 31], [7, 8, 12, 13, 14, 22, 23, 24, 26, 27, 28, 29], [7, 8, 26], [25], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 35, 37, 38, 39, 40, 41, 42], [7, 8, 11, 12, 13, 14, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 37, 38, 39, 40, 41, 42], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 38, 40, 42], [11, 30], [2, 3, 4, 5, 6, 9, 10], [2, 3, 9], [12, 13, 14, 22, 23, 24, 27, 29], [29], [12, 13, 14, 22, 23, 24], [12, 13, 14], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 37, 38, 39, 40, 41, 42], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [15, 16], [18, 36], [37, 39], [38, 40], [4, 5, 6], [23, 24], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5042


open D5042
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
end Bench.D5042
end
