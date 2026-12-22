import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D6318
namespace D6318
noncomputable def patch : Patch := ⟨17, 13, [(0, 1), (0, 16), (0, 23), (0, 24), (1, 2), (1, 24), (1, 25), (2, 3), (2, 25), (3, 4), (3, 25), (3, 26), (4, 5), (4, 17), (4, 19), (4, 26), (5, 6), (5, 19), (6, 7), (6, 19), (6, 20), (7, 8), (7, 20), (7, 29), (8, 9), (8, 29), (9, 10), (9, 28), (9, 29), (10, 11), (10, 28), (11, 12), (11, 18), (11, 28), (12, 13), (12, 18), (13, 14), (13, 17), (13, 18), (13, 21), (14, 15), (14, 21), (14, 22), (15, 16), (15, 22), (16, 22), (16, 23), (17, 18), (17, 19), (17, 21), (17, 23), (17, 26), (17, 27), (18, 27), (18, 28), (19, 20), (19, 27), (20, 27), (20, 29), (21, 22), (21, 23), (22, 23), (23, 24), (23, 26), (24, 25), (24, 26), (25, 26), (27, 28), (27, 29), (28, 29)]⟩
def events : List Event := [
  ⟨[], 0, [2, 3, 62], [[2, 3, 62]]⟩,
  ⟨[], 1, [63, 65], [[62, 63, 65]]⟩,
  ⟨[], 1, [64, 66], [[64, 65, 66]]⟩,
  ⟨[(1, 4)], 2, [0, 6], [[0, 3, 5], [5, 6, 64]]⟩,
  ⟨[(0, 4)], 1, [46], [[1, 2, 46]]⟩,
  ⟨[], 1, [45, 61], [[45, 46, 61]]⟩,
  ⟨[], 1, [59, 60], [[59, 60, 61]]⟩,
  ⟨[(2, 5)], 2, [49, 51], [[49, 50, 60], [50, 51, 63]]⟩,
  ⟨[(5, 6)], 1, [37, 39], [[37, 39, 49]]⟩,
  ⟨[(2, 6)], 2, [36, 42], [[36, 39, 41], [41, 42, 59]]⟩,
  ⟨[(0, 7)], 1, [4, 8], [[4, 6, 8]]⟩,
  ⟨[(1, 7)], 2, [7, 11], [[10, 11, 66], [7, 8, 10]]⟩,
  ⟨[(0, 7), (4, 8)], 2, [40, 43], [[43, 44, 45], [40, 42, 44]]⟩,
  ⟨[(5, 8)], 1, [13, 15], [[13, 15, 51]]⟩,
  ⟨[(8, 9)], 1, [14, 48], [[13, 14, 48]]⟩,
  ⟨[], 1, [52, 56], [[48, 52, 56]]⟩,
  ⟨[], 1, [55, 57], [[55, 56, 57]]⟩,
  ⟨[(11, 12)], 1, [19, 20], [[19, 20, 55]]⟩,
  ⟨[(11, 13)], 1, [58, 68], [[57, 58, 68]]⟩,
  ⟨[(11, 14)], 2, [18, 23], [[22, 23, 58], [18, 20, 22]]⟩,
  ⟨[(2, 13), (10, 14)], 2, [38, 53], [[37, 38, 47], [47, 52, 53]]⟩,
  ⟨[(11, 13)], 2, [54, 69], [[53, 54, 67], [67, 68, 69]]⟩,
  ⟨[(4, 13), (8, 14)], 2, [9], [[9, 11, 15]]⟩,
  ⟨[(9, 13)], 2, [12, 16], [[12, 14, 17], [16, 17, 19]]⟩,
  ⟨[(8, 13)], 1, [27, 28], [[27, 28, 69]]⟩,
  ⟨[(10, 13)], 2, [21, 24], [[24, 25, 28], [21, 23, 25]]⟩,
  ⟨[(4, 14)], 1, [32, 33], [[32, 33, 54]]⟩,
  ⟨[(11, 15)], 2, [31, 34], [[34, 35, 38], [31, 32, 35]]⟩,
  ⟨[(10, 14), (11, 15)], 2, [26, 29], [[26, 27, 30], [29, 30, 33]]⟩,
  ⟨[(0, 3), (2, 3), (3, 9), (4, 12), (5, 8), (6, 9), (7, 13), (8, 12), (9, 14), (10, 15), (11, 15), (12, 15), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[8849, 4918153873, 17041, 1118865, 569706353297, 4486716527249, 4, 8, 65, 2193, 4503599627379345, 153424529, 8721041],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [], [], [], [36], [], [], [27], [], [26, 27], [], [], [], [], [10], [], [8], [], [8, 9], [], [], [16], [], [], [6], [], [], [5, 6], [], [0], [], [], [0, 1], [], [3], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [2, 3], [], [], [28], [], [], [24], [23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40], [0, 1, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21], [21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 30], [10, 22, 25, 26, 27, 32, 36, 37, 38, 39, 40], [10, 22], [], [0, 1, 4, 5, 6, 7, 8, 9, 11, 12, 15, 16, 17, 18, 19, 20, 21], [0, 1, 4], [8, 9, 18], [20, 21], [8, 9, 18, 19, 20, 21], [15, 16], [28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 30, 31, 32, 36, 37, 38, 39, 40], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 28, 29, 30, 31, 32, 33, 36, 37, 38, 39, 40], [40], [25, 26, 27, 36, 37, 38, 39, 40], [36, 37], [25, 26, 27, 36, 37, 38], [25, 26, 27], [5, 6, 7, 8, 9, 12, 15, 16, 17, 18, 19, 20, 21], [8, 9, 15, 16, 17, 18, 19, 20, 21], [5, 6, 7]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D6318


open D6318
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
end Bench.D6318
end
