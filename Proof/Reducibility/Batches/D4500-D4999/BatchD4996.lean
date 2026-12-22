import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D4996
namespace D4996
noncomputable def patch : Patch := ⟨17, 14, [(0, 1), (0, 16), (0, 21), (0, 22), (1, 2), (1, 22), (1, 30), (2, 3), (2, 30), (3, 4), (3, 20), (3, 30), (4, 5), (4, 20), (4, 28), (5, 6), (5, 28), (6, 7), (6, 24), (6, 26), (6, 28), (7, 8), (7, 26), (8, 9), (8, 19), (8, 26), (9, 10), (9, 19), (9, 25), (10, 11), (10, 25), (11, 12), (11, 23), (11, 25), (11, 27), (12, 13), (12, 27), (13, 14), (13, 18), (13, 27), (14, 15), (14, 18), (14, 29), (15, 16), (15, 29), (16, 21), (16, 29), (17, 18), (17, 19), (17, 20), (17, 21), (17, 22), (17, 23), (17, 24), (18, 21), (18, 23), (18, 27), (18, 29), (19, 23), (19, 24), (19, 25), (19, 26), (20, 22), (20, 24), (20, 28), (20, 30), (21, 22), (21, 29), (22, 30), (23, 25), (23, 27), (24, 26), (24, 28)]⟩
def events : List Event := [
  ⟨[], 0, [18, 20, 72], [[18, 20, 72]]⟩,
  ⟨[(0, 2)], 1, [19, 71], [[18, 19, 71]]⟩,
  ⟨[], 1, [59, 61], [[59, 61, 71]]⟩,
  ⟨[(3, 4)], 1, [48, 53], [[48, 53, 59]]⟩,
  ⟨[(0, 4)], 2, [49, 64], [[49, 53, 63], [63, 64, 72]]⟩,
  ⟨[(4, 5)], 1, [51, 62], [[49, 51, 62]]⟩,
  ⟨[(5, 6)], 1, [50, 66], [[50, 51, 66]]⟩,
  ⟨[], 1, [2, 3], [[2, 3, 66]]⟩,
  ⟨[(7, 8)], 1, [45], [[1, 2, 45]]⟩,
  ⟨[(6, 8)], 1, [47, 54], [[47, 50, 54]]⟩,
  ⟨[(6, 8)], 2, [46, 57], [[54, 57, 67], [45, 46, 67]]⟩,
  ⟨[(4, 9)], 1, [13, 14], [[13, 14, 64]]⟩,
  ⟨[(1, 9)], 2, [12, 15], [[12, 14, 16], [15, 16, 20]]⟩,
  ⟨[(8, 10)], 1, [43, 44], [[43, 44, 46]]⟩,
  ⟨[(4, 10)], 2, [40, 41], [[40, 42, 44], [41, 42, 57]]⟩,
  ⟨[(5, 11)], 1, [65, 68], [[62, 65, 68]]⟩,
  ⟨[(1, 12)], 2, [9, 11], [[9, 10, 13], [10, 11, 65]]⟩,
  ⟨[], 1, [7, 8], [[7, 8, 11]]⟩,
  ⟨[(1, 12)], 2, [4, 5], [[4, 6, 8], [5, 6, 68]]⟩,
  ⟨[(0, 12), (6, 13)], 2, [55, 58], [[48, 52, 58], [47, 52, 55]]⟩,
  ⟨[(6, 12), (7, 13)], 2, [0], [[0, 3, 5]]⟩,
  ⟨[(7, 12)], 1, [60, 69], [[58, 60, 69]]⟩,
  ⟨[], 1, [32, 33], [[32, 33, 69]]⟩,
  ⟨[(6, 14)], 2, [34, 56], [[55, 56, 70], [32, 34, 70]]⟩,
  ⟨[(5, 13)], 2, [37, 39], [[37, 38, 41], [38, 39, 56]]⟩,
  ⟨[(3, 14)], 1, [24, 25], [[24, 25, 61]]⟩,
  ⟨[(12, 15)], 2, [23, 28], [[23, 24, 27], [27, 28, 60]]⟩,
  ⟨[(3, 14), (5, 15)], 2, [31, 35], [[31, 34, 36], [35, 36, 39]]⟩,
  ⟨[(2, 14), (12, 15)], 2, [17, 21], [[17, 19, 22], [21, 22, 25]]⟩,
  ⟨[(5, 14), (6, 15)], 2, [26, 29], [[29, 30, 33], [26, 28, 30]]⟩,
  ⟨[(0, 7), (1, 7), (2, 7), (3, 11), (4, 9), (5, 8), (6, 8), (7, 8), (8, 11), (9, 14), (10, 15), (14, 15)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[141049488118417, 311999763089, 19042961, 1169, 4, 8, 4909601425, 299665, 279089809, 561809, 17794503313, 17041, 4572607320721, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [], [], [], [15], [], [], [18], [], [], [18, 20], [], [21], [], [], [27], [], [], [], [27, 28], [], [2], [], [], [2, 3], [], [6], [], [], [1], [], [], [0, 1], [], [], [4], [], [], [4, 5], [], [9], [], [], [24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42], [24, 26], [], [0, 1, 4, 5, 6, 7, 10, 11, 12, 13, 14, 16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 21, 27, 28, 29, 37, 38, 39, 40, 41, 42], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29, 34, 35, 36, 37, 38, 39, 40, 41, 42], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29, 36, 37, 38, 39, 40, 41, 42], [4, 5, 10, 11, 12, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 39, 40, 41], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42], [4, 5, 10, 11, 12], [4, 5, 10], [9, 25], [0, 1, 6, 7, 13, 14], [2, 3, 8, 40, 41], [6, 7], [2, 3, 8], [15, 18, 19, 20, 22, 23], [21, 27, 28, 29, 38, 42], [21, 29], [18, 20, 22], [34], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 29, 30, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42], [15, 19], [0, 1, 13], [12], [41], [27, 28, 42]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4996


open D4996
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
end Bench.D4996
end
