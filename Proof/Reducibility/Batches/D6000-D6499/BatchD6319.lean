import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D6319
namespace D6319
noncomputable def patch : Patch := ⟨17, 13, [(0, 1), (0, 16), (0, 23), (0, 24), (1, 2), (1, 24), (1, 25), (2, 3), (2, 25), (3, 4), (3, 25), (3, 26), (4, 5), (4, 17), (4, 18), (4, 26), (5, 6), (5, 18), (6, 7), (6, 18), (6, 28), (7, 8), (7, 28), (8, 9), (8, 28), (8, 29), (9, 10), (9, 29), (10, 11), (10, 20), (10, 29), (11, 12), (11, 19), (11, 20), (12, 13), (12, 19), (13, 14), (13, 17), (13, 19), (13, 21), (14, 15), (14, 21), (14, 22), (15, 16), (15, 22), (16, 22), (16, 23), (17, 18), (17, 19), (17, 21), (17, 23), (17, 26), (17, 27), (18, 27), (18, 28), (19, 20), (19, 27), (20, 27), (20, 29), (21, 22), (21, 23), (22, 23), (23, 24), (23, 26), (24, 25), (24, 26), (25, 26), (27, 28), (27, 29), (28, 29)]⟩
def events : List Event := [
  ⟨[], 0, [7, 8, 10], [[7, 8, 10]]⟩,
  ⟨[], 1, [11, 66], [[10, 11, 66]]⟩,
  ⟨[], 1, [64, 65], [[64, 65, 66]]⟩,
  ⟨[(1, 4)], 2, [4, 5], [[4, 6, 8], [5, 6, 64]]⟩,
  ⟨[(2, 4)], 1, [9, 15], [[9, 11, 15]]⟩,
  ⟨[], 1, [13, 51], [[13, 15, 51]]⟩,
  ⟨[(1, 5)], 2, [50, 62], [[62, 63, 65], [50, 51, 63]]⟩,
  ⟨[(2, 5)], 2, [0, 2], [[2, 3, 62], [0, 3, 5]]⟩,
  ⟨[], 1, [46], [[1, 2, 46]]⟩,
  ⟨[(2, 6)], 1, [49, 60], [[49, 50, 60]]⟩,
  ⟨[(2, 6)], 2, [45, 59], [[59, 60, 61], [45, 46, 61]]⟩,
  ⟨[(1, 7)], 1, [14, 47], [[13, 14, 47]]⟩,
  ⟨[(7, 8)], 1, [12, 17], [[12, 14, 17]]⟩,
  ⟨[(7, 9)], 1, [52, 53], [[47, 52, 53]]⟩,
  ⟨[(7, 10)], 1, [16, 19], [[16, 17, 19]]⟩,
  ⟨[(7, 10)], 2, [20, 67], [[53, 54, 67], [19, 20, 54]]⟩,
  ⟨[(1, 11)], 1, [41, 42], [[41, 42, 59]]⟩,
  ⟨[(6, 11)], 2, [40, 43], [[40, 42, 44], [43, 44, 45]]⟩,
  ⟨[(2, 11), (6, 12)], 2, [36, 37], [[37, 39, 49], [36, 39, 41]]⟩,
  ⟨[(9, 11)], 2, [38, 56], [[37, 38, 48], [48, 52, 56]]⟩,
  ⟨[], 1, [55, 57], [[55, 56, 57]]⟩,
  ⟨[(1, 12)], 2, [58, 69], [[67, 68, 69], [57, 58, 68]]⟩,
  ⟨[(10, 13)], 1, [18, 22], [[18, 20, 22]]⟩,
  ⟨[(10, 13)], 2, [21, 25], [[24, 25, 69], [21, 22, 24]]⟩,
  ⟨[(12, 14)], 1, [29, 30], [[29, 30, 58]]⟩,
  ⟨[(12, 14)], 2, [23, 26], [[26, 27, 30], [23, 25, 27]]⟩,
  ⟨[(1, 14), (12, 15)], 2, [28, 32], [[28, 29, 33], [32, 33, 55]]⟩,
  ⟨[(11, 14)], 2, [31, 34], [[34, 35, 38], [31, 32, 35]]⟩,
  ⟨[(0, 5), (1, 3), (2, 5), (3, 4), (4, 8), (5, 7), (6, 10), (7, 13), (9, 12), (10, 11), (11, 14), (12, 15), (13, 15), (14, 15)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[8849, 17041, 4641329809, 614797969, 569429529233, 4486439703185, 4, 8, 65, 2193, 4503599627379345, 1118865, 35984017],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [], [], [], [31], [], [], [36], [], [36, 40], [], [], [], [], [35], [], [24], [], [22, 24], [], [], [9], [], [8, 9], [], [], [5], [], [], [4, 5], [], [], [2], [], [1], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 20, 21, 22, 23, 24, 25], [0, 1], [], [], [16], [], [], [17], [17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [25], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 20, 21, 22, 23, 24, 25], [30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [34, 35], [], [23, 25], [21, 22, 24], [2, 3], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 20, 21, 22, 23, 24, 25], [4, 5, 6, 7, 8, 9, 10, 11, 20, 21, 22, 23, 24, 25], [4, 5, 6], [16, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 20, 21, 22, 23, 24, 25, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [30], [30, 31, 32, 36, 37, 38, 39, 40], [31, 37], [31, 36, 37, 38, 39, 40], [36, 39, 40], [20, 21, 22, 23, 24, 25], [7, 8, 9, 10, 20, 21, 22, 23, 24, 25], [7, 8, 9]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D6319


open D6319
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
def x11 : Nat := expandRows gs (snapshot% (compressRows gs (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net x8)))))
theorem step11 : checkChunk gs net x11 3 x8 = true := by decide +kernel
theorem v11 : Verified gs net init 11 x11 :=
  chunk_verified (n:=3) good perm v8 step11
theorem step12 : checkChunk gs net (validMask gs) 1 x11 = true := by decide +kernel
theorem v12 : Verified gs net init 12 (validMask gs) :=
  chunk_verified (n:=1) good perm v11 step12
theorem result : Certified patch 12 := DFlat.Cache.certify LocalDB.valid program_ok routing v12
#print axioms result
end Bench.D6319
end
