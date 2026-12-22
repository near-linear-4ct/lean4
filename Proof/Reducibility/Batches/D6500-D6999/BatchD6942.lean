import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D6942
namespace D6942
noncomputable def patch : Patch := ⟨17, 14, [(0, 1), (0, 16), (0, 19), (0, 27), (1, 2), (1, 27), (1, 30), (2, 3), (2, 30), (3, 4), (3, 28), (3, 30), (4, 5), (4, 28), (4, 29), (5, 6), (5, 29), (6, 7), (6, 17), (6, 21), (6, 29), (7, 8), (7, 21), (7, 22), (8, 9), (8, 22), (9, 10), (9, 18), (9, 22), (9, 25), (10, 11), (10, 25), (11, 12), (11, 24), (11, 25), (12, 13), (12, 24), (13, 14), (13, 23), (13, 24), (14, 15), (14, 23), (14, 26), (15, 16), (15, 26), (16, 19), (16, 26), (17, 19), (17, 20), (17, 21), (17, 27), (17, 28), (17, 29), (18, 19), (18, 20), (18, 22), (18, 23), (18, 24), (18, 25), (19, 20), (19, 23), (19, 26), (19, 27), (20, 21), (20, 22), (21, 22), (23, 24), (23, 26), (24, 25), (27, 28), (27, 30), (28, 29), (28, 30)]⟩
def events : List Event := [
  ⟨[], 0, [48, 49, 63], [[48, 49, 63]]⟩,
  ⟨[], 1, [64, 65], [[63, 64, 65]]⟩,
  ⟨[(2, 3)], 1, [54, 55], [[54, 55, 64]]⟩,
  ⟨[(0, 4)], 2, [47, 53], [[53, 54, 59], [47, 48, 59]]⟩,
  ⟨[(3, 4)], 1, [50, 62], [[47, 50, 62]]⟩,
  ⟨[], 1, [2, 3], [[2, 3, 62]]⟩,
  ⟨[(5, 6)], 1, [45], [[1, 2, 45]]⟩,
  ⟨[(3, 6)], 1, [56, 60], [[53, 56, 60]]⟩,
  ⟨[(3, 6)], 2, [46, 67], [[45, 46, 61], [60, 61, 67]]⟩,
  ⟨[(4, 7)], 1, [51, 69], [[50, 51, 69]]⟩,
  ⟨[], 1, [70, 72], [[69, 70, 72]]⟩,
  ⟨[(5, 9)], 2, [0, 6], [[5, 6, 70], [0, 3, 5]]⟩,
  ⟨[(7, 9)], 1, [52, 71], [[51, 52, 71]]⟩,
  ⟨[(1, 10)], 2, [19, 20], [[18, 19, 49], [18, 20, 52]]⟩,
  ⟨[(3, 10)], 1, [57, 66], [[56, 57, 66]]⟩,
  ⟨[], 1, [38, 39], [[38, 39, 66]]⟩,
  ⟨[(4, 12)], 2, [37, 42], [[37, 38, 41], [41, 42, 67]]⟩,
  ⟨[(5, 12)], 1, [10, 11], [[10, 11, 72]]⟩,
  ⟨[(1, 13)], 2, [9, 14], [[9, 10, 13], [13, 14, 71]]⟩,
  ⟨[(1, 12), (7, 13)], 2, [4, 7], [[4, 6, 8], [7, 8, 11]]⟩,
  ⟨[(3, 12), (7, 13)], 2, [12, 15], [[15, 16, 20], [12, 14, 16]]⟩,
  ⟨[(0, 13)], 1, [27, 28], [[27, 28, 55]]⟩,
  ⟨[(10, 14)], 2, [29, 68], [[27, 29, 58], [57, 58, 68]]⟩,
  ⟨[(2, 13), (9, 14)], 2, [17, 23], [[17, 19, 22], [22, 23, 65]]⟩,
  ⟨[(9, 14)], 1, [33, 34], [[33, 34, 68]]⟩,
  ⟨[(4, 15)], 2, [32, 35], [[32, 33, 36], [35, 36, 39]]⟩,
  ⟨[(2, 14), (4, 15)], 2, [26, 30], [[26, 29, 31], [30, 31, 34]]⟩,
  ⟨[(9, 14), (10, 15)], 2, [21, 24], [[21, 23, 25], [24, 25, 28]]⟩,
  ⟨[(5, 14), (6, 15)], 2, [40, 43], [[40, 42, 44], [43, 44, 46]]⟩,
  ⟨[(0, 8), (1, 3), (2, 7), (4, 12), (5, 8), (6, 13), (7, 8), (8, 13), (11, 13)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[299665, 153260689, 4, 281474977010321, 561809, 8557201, 314692506257, 9749828241, 555913873, 4575300063889, 8, 1169, 17041, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [], [], [], [29], [], [], [16], [], [], [16, 17], [], [18], [], [], [15], [], [], [], [14, 15], [], [9], [], [], [2], [], [], [2, 3], [], [], [4], [], [], [4, 5], [], [6], [], [], [6, 7], [], [21], [], [], [0], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42], [0, 1], [14, 15, 16, 17, 18, 19, 20, 26, 27, 28, 29, 30, 31, 36, 37], [], [25], [14, 15, 16, 17, 18, 19, 20, 26, 27, 28, 29, 30, 31], [14, 15, 18, 19, 26, 27], [14, 15, 26], [2, 3, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 25, 26, 27, 28, 29, 30, 31, 36, 37, 38, 39, 40, 41, 42], [2, 3, 9, 10, 13, 25, 40, 41, 42], [2, 3, 13], [4, 5, 6, 7, 8, 11, 12, 23, 24], [4, 5, 8, 11, 12], [11], [14, 15, 16, 17, 18, 19, 20, 26, 27, 28, 29, 30, 31, 36, 37, 39], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 36, 37, 38, 39, 40, 41, 42], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 36, 37, 38, 39, 40, 41, 42], [36], [25, 42], [9, 10, 25, 41, 42], [9, 10], [6, 7, 23], [21, 22], [4, 5, 8], [16, 17, 20, 28, 29, 30], [28, 29], [18, 19], [16, 17, 20]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D6942


open D6942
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
end Bench.D6942
end
