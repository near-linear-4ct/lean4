import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D7229
namespace D7229
noncomputable def patch : Patch := ⟨17, 16, [(0, 1), (0, 16), (0, 29), (0, 31), (1, 2), (1, 31), (1, 32), (2, 3), (2, 32), (3, 4), (3, 19), (3, 21), (3, 32), (4, 5), (4, 21), (5, 6), (5, 18), (5, 20), (5, 21), (6, 7), (6, 18), (7, 8), (7, 18), (7, 24), (8, 9), (8, 24), (9, 10), (9, 23), (9, 24), (9, 26), (10, 11), (10, 26), (10, 27), (11, 12), (11, 27), (12, 13), (12, 25), (12, 27), (13, 14), (13, 25), (14, 15), (14, 17), (14, 25), (14, 28), (14, 30), (15, 16), (15, 30), (16, 29), (16, 30), (17, 18), (17, 19), (17, 20), (17, 22), (17, 25), (17, 28), (18, 20), (18, 22), (18, 24), (19, 20), (19, 21), (19, 28), (19, 29), (19, 31), (19, 32), (20, 21), (22, 23), (22, 24), (22, 25), (23, 24), (23, 25), (23, 26), (25, 26), (25, 27), (26, 27), (28, 29), (28, 30), (29, 30), (29, 31), (31, 32)]⟩
def events : List Event := [
  ⟨[], 0, [52, 53, 67], [[52, 53, 67]]⟩,
  ⟨[(0, 2)], 1, [49, 56], [[49, 52, 56]]⟩,
  ⟨[(0, 3)], 1, [65, 69], [[65, 67, 69]]⟩,
  ⟨[(0, 4)], 2, [57, 68], [[65, 66, 68], [56, 57, 66]]⟩,
  ⟨[(1, 4)], 1, [41, 42], [[41, 42, 53]]⟩,
  ⟨[(4, 5)], 1, [43, 54], [[41, 43, 54]]⟩,
  ⟨[(5, 6)], 1, [44, 75], [[43, 44, 75]]⟩,
  ⟨[], 1, [74, 76], [[74, 75, 76]]⟩,
  ⟨[], 1, [47, 48], [[47, 48, 76]]⟩,
  ⟨[(6, 8)], 2, [40, 45], [[45, 46, 48], [40, 44, 46]]⟩,
  ⟨[(5, 8), (7, 9)], 2, [50, 61], [[50, 54, 60], [60, 61, 74]]⟩,
  ⟨[(2, 9)], 2, [55, 58], [[49, 51, 55], [50, 51, 58]]⟩,
  ⟨[(0, 9)], 1, [70, 71], [[69, 70, 71]]⟩,
  ⟨[(1, 10)], 2, [28, 29], [[27, 29, 70], [27, 28, 68]]⟩,
  ⟨[(6, 10)], 1, [2], [[1, 2, 47]]⟩,
  ⟨[(2, 9)], 2, [3, 62], [[2, 3, 77], [61, 62, 77]]⟩,
  ⟨[(8, 10)], 1, [16, 17], [[16, 17, 55]]⟩,
  ⟨[(3, 11)], 1, [22, 23], [[22, 23, 57]]⟩,
  ⟨[(10, 12)], 2, [15, 19], [[19, 20, 22], [15, 16, 20]]⟩,
  ⟨[(0, 11), (3, 12)], 2, [18, 59], [[58, 59, 64], [17, 18, 64]]⟩,
  ⟨[(8, 12)], 1, [63, 78], [[62, 63, 78]]⟩,
  ⟨[(8, 13)], 2, [11, 12], [[10, 12, 63], [10, 11, 59]]⟩,
  ⟨[(2, 12), (10, 13)], 2, [21, 24], [[24, 25, 28], [21, 23, 25]]⟩,
  ⟨[(10, 13)], 1, [7, 8], [[7, 8, 12]]⟩,
  ⟨[(8, 13)], 2, [4, 5], [[4, 6, 8], [5, 6, 78]]⟩,
  ⟨[(9, 13)], 2, [0], [[0, 3, 5]]⟩,
  ⟨[(1, 13)], 1, [72, 73], [[71, 72, 73]]⟩,
  ⟨[(6, 13)], 2, [26, 32], [[31, 32, 73], [26, 29, 31]]⟩,
  ⟨[(2, 13), (11, 14)], 2, [9, 13], [[9, 11, 14], [13, 14, 18]]⟩,
  ⟨[(4, 14)], 1, [38, 39], [[38, 39, 42]]⟩,
  ⟨[(6, 14)], 2, [35, 37], [[35, 36, 39], [36, 37, 72]]⟩,
  ⟨[(11, 14)], 2, [30, 33], [[33, 34, 37], [30, 32, 34]]⟩,
  ⟨[(0, 1), (1, 9), (2, 8), (3, 13), (5, 9), (6, 13), (7, 12), (8, 10), (9, 10), (10, 14), (11, 15), (12, 15)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2518011126417, 74385, 1169, 139921, 2193, 4506117638496913, 153658001, 8954513, 78469702289, 556311185, 4381516433, 9115080893073, 4, 17911173915281, 8, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46], [], [], [], [10], [], [], [11], [], [], [], [11, 13], [], [5], [], [], [], [5, 6], [], [22], [], [21, 22], [], [], [15], [], [], [14, 15], [], [], [8], [], [], [1], [], [], [0, 1], [], [2], [], [], [2, 4], [], [], [], [36], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46], [35, 36], [0, 1, 2, 3, 4, 7, 8, 9, 14, 15, 21, 22, 23, 28, 29, 30, 41, 42, 43, 44, 45, 46], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 15, 17, 19, 20, 21, 22, 23, 24, 28, 29, 30, 31, 32, 41, 42, 43, 44, 45, 46], [0, 1, 2, 3, 4, 7, 8, 9, 14, 15, 21, 22, 23, 24, 28, 29, 30, 31, 41, 42, 43, 44, 45, 46], [], [2, 4, 41], [40], [24], [0, 1, 2, 3, 4, 7, 8, 9, 14, 15, 21, 22, 23, 28, 29, 30, 41, 42, 43, 44, 46], [21, 22, 23], [5, 6, 17, 19, 20], [17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 15, 17, 19, 20, 21, 22, 23, 24, 28, 29, 30, 31, 32, 33, 40, 41, 42, 43, 44, 45, 46], [10, 11, 12, 13, 16, 18, 25, 26], [10, 11, 12, 13, 16, 18], [11, 13, 16], [5, 6, 20], [0, 1, 2, 3, 4, 7, 8, 9, 28, 30, 41, 44, 46], [0, 1, 2, 3, 4, 7, 8, 9, 14, 15, 28, 29, 30, 41, 42, 44, 46], [2, 4, 41, 46], [14, 15, 29], [0, 1, 3, 7, 8, 9, 28, 30], [28], [0, 1, 3, 7, 8, 9], [0, 1, 3], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 40, 41, 42, 43, 44, 45, 46], [39], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 38, 39, 40, 41, 42, 43, 44, 45, 46], [25], [10, 12]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7229


open D7229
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
theorem step6 : checkChunk gs net (validMask gs) 1 x5 = true := by decide +kernel
theorem v6 : Verified gs net init 6 (validMask gs) :=
  chunk_verified (n:=1) good perm v5 step6
theorem result : Certified patch 6 := DFlat.Cache.certify LocalDB.valid program_ok routing v6
#print axioms result
end Bench.D7229
end
