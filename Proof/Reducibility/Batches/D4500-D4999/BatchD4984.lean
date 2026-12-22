import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D4984
namespace D4984
noncomputable def patch : Patch := ⟨17, 14, [(0, 1), (0, 16), (0, 27), (0, 28), (1, 2), (1, 28), (2, 3), (2, 28), (2, 29), (3, 4), (3, 29), (4, 5), (4, 18), (4, 20), (4, 23), (4, 29), (5, 6), (5, 23), (6, 7), (6, 22), (6, 23), (7, 8), (7, 22), (7, 30), (8, 9), (8, 30), (9, 10), (9, 17), (9, 21), (9, 30), (10, 11), (10, 17), (10, 25), (11, 12), (11, 25), (12, 13), (12, 24), (12, 25), (13, 14), (13, 19), (13, 24), (14, 15), (14, 19), (14, 26), (15, 16), (15, 26), (16, 26), (16, 27), (17, 18), (17, 19), (17, 21), (17, 24), (17, 25), (18, 19), (18, 20), (18, 21), (18, 22), (18, 23), (19, 20), (19, 24), (19, 26), (20, 26), (20, 27), (20, 28), (20, 29), (21, 22), (21, 30), (22, 23), (22, 30), (24, 25), (26, 27), (27, 28), (28, 29)]⟩
def events : List Event := [
  ⟨[], 0, [65, 66, 68], [[65, 66, 68]]⟩,
  ⟨[(0, 2)], 1, [55, 56], [[55, 56, 65]]⟩,
  ⟨[], 1, [57, 67], [[56, 57, 67]]⟩,
  ⟨[(0, 4)], 1, [22, 23], [[22, 23, 68]]⟩,
  ⟨[(0, 5)], 2, [18, 20], [[19, 20, 67], [18, 19, 22]]⟩,
  ⟨[], 1, [16, 17], [[16, 17, 20]]⟩,
  ⟨[(3, 5)], 2, [11, 12], [[11, 14, 17], [12, 14, 57]]⟩,
  ⟨[(2, 6)], 1, [48, 50], [[48, 50, 55]]⟩,
  ⟨[(6, 7)], 1, [49, 53], [[48, 49, 53]]⟩,
  ⟨[(7, 8)], 1, [51, 59], [[49, 51, 59]]⟩,
  ⟨[], 1, [39, 40], [[39, 40, 59]]⟩,
  ⟨[(8, 10)], 1, [52, 69], [[51, 52, 69]]⟩,
  ⟨[(8, 10)], 2, [35, 37], [[35, 36, 40], [36, 37, 69]]⟩,
  ⟨[(8, 11)], 1, [31, 32], [[31, 32, 52]]⟩,
  ⟨[(6, 12)], 2, [26, 28], [[26, 27, 31], [27, 28, 50]]⟩,
  ⟨[(1, 11)], 2, [29], [[28, 29, 66]]⟩,
  ⟨[(2, 10), (7, 11)], 2, [13, 58], [[12, 13, 54], [53, 54, 58]]⟩,
  ⟨[(0, 10), (7, 11)], 2, [21, 24], [[21, 23, 25], [24, 25, 29]]⟩,
  ⟨[(6, 10), (8, 11)], 2, [30, 33], [[33, 34, 37], [30, 32, 34]]⟩,
  ⟨[(0, 11)], 1, [15, 64], [[13, 15, 64]]⟩,
  ⟨[(7, 12)], 1, [60, 61], [[58, 60, 61]]⟩,
  ⟨[(7, 13)], 1, [63, 72], [[63, 64, 72]]⟩,
  ⟨[(7, 14)], 2, [70, 71], [[61, 62, 70], [62, 63, 71]]⟩,
  ⟨[(9, 13), (12, 14)], 2, [38, 43], [[42, 43, 60], [38, 39, 42]]⟩,
  ⟨[(9, 14)], 1, [46, 47], [[46, 47, 70]]⟩,
  ⟨[(9, 15)], 2, [41, 44], [[44, 45, 46], [41, 43, 45]]⟩,
  ⟨[(9, 15)], 1, [2], [[1, 2, 47]]⟩,
  ⟨[(12, 14)], 2, [3], [[2, 3, 71]]⟩,
  ⟨[(7, 14)], 1, [7, 8], [[7, 8, 72]]⟩,
  ⟨[(7, 15)], 2, [0, 4], [[0, 3, 5], [4, 5, 7]]⟩,
  ⟨[(7, 14), (11, 15)], 2, [6, 9], [[6, 8, 10], [9, 10, 15]]⟩,
  ⟨[(0, 7), (1, 11), (2, 14), (3, 15), (4, 5), (5, 15), (6, 15), (7, 15), (9, 11), (11, 15), (12, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[153422417, 4689, 593865542225, 8785, 287640145, 592465, 16977, 78469466705, 4381280849, 9115080657489, 4, 8, 273, 8718929],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [], [], [], [2], [], [2, 3], [], [], [0], [], [], [], [], [0, 1], [], [34], [], [], [34, 36], [], [38], [], [], [19], [], [], [], [19, 20], [], [24], [], [], [18], [], [], [17, 18], [], [], [27], [], [11], [], [], [8], [7, 8], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [19, 20, 23, 25, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [17, 18, 24, 26, 27, 28, 29, 30, 31], [25], [17, 18, 24, 26, 28, 29], [24, 26], [17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [21], [19, 20, 23, 34, 35, 36, 37, 38, 39, 40, 41, 42], [34, 35, 36, 37, 40], [35], [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [27, 30], [10, 11], [10, 11, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [0, 1, 2, 3, 4, 5, 13, 14, 16], [0, 1, 2, 3, 4, 14, 16], [0, 1, 16], [19, 20, 23, 38, 39, 42], [19, 20, 23], [34, 36, 37], [38, 39], [17, 18, 28], [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [5], [2, 3, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4984


open D4984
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
theorem step10 : checkChunk gs net (validMask gs) 2 x8 = true := by decide +kernel
theorem v10 : Verified gs net init 10 (validMask gs) :=
  chunk_verified (n:=2) good perm v8 step10
theorem result : Certified patch 10 := DFlat.Cache.certify LocalDB.valid program_ok routing v10
#print axioms result
end Bench.D4984
end
