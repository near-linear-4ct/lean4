import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D5006
namespace D5006
noncomputable def patch : Patch := ⟨17, 14, [(0, 1), (0, 16), (0, 17), (0, 18), (0, 22), (1, 2), (1, 18), (2, 3), (2, 18), (2, 28), (3, 4), (3, 28), (4, 5), (4, 27), (4, 28), (5, 6), (5, 27), (5, 30), (6, 7), (6, 30), (7, 8), (7, 29), (7, 30), (8, 9), (8, 29), (9, 10), (9, 21), (9, 25), (9, 29), (10, 11), (10, 25), (11, 12), (11, 24), (11, 25), (12, 13), (12, 24), (12, 26), (13, 14), (13, 26), (14, 15), (14, 23), (14, 26), (15, 16), (15, 22), (15, 23), (16, 22), (17, 18), (17, 19), (17, 20), (17, 21), (17, 22), (17, 29), (18, 19), (18, 27), (18, 28), (19, 27), (19, 29), (19, 30), (20, 21), (20, 22), (20, 23), (20, 24), (20, 25), (20, 26), (21, 25), (21, 29), (22, 23), (23, 26), (24, 25), (24, 26), (27, 28), (27, 30), (29, 30)]⟩
def events : List Event := [
  ⟨[], 0, [4, 45], [[1, 4, 45]]⟩,
  ⟨[], 1, [42, 43], [[42, 43, 45]]⟩,
  ⟨[], 1, [44, 66], [[43, 44, 66]]⟩,
  ⟨[(0, 3)], 1, [2, 50], [[2, 4, 50]]⟩,
  ⟨[(0, 3)], 2, [48, 60], [[59, 60, 66], [48, 50, 59]]⟩,
  ⟨[(0, 4)], 1, [3, 46], [[2, 3, 46]]⟩,
  ⟨[(3, 5)], 1, [49, 58], [[48, 49, 58]]⟩,
  ⟨[(5, 6)], 1, [51, 65], [[49, 51, 65]]⟩,
  ⟨[(3, 7)], 2, [52, 56], [[47, 51, 56], [46, 47, 52]]⟩,
  ⟨[(5, 7)], 1, [62, 64], [[58, 62, 64]]⟩,
  ⟨[(0, 8)], 1, [63, 67], [[60, 63, 67]]⟩,
  ⟨[(7, 9)], 2, [68, 69], [[61, 62, 68], [61, 63, 69]]⟩,
  ⟨[(2, 8), (7, 9)], 2, [39, 41], [[39, 40, 44], [40, 41, 67]]⟩,
  ⟨[(6, 9)], 1, [53, 55], [[52, 53, 55]]⟩,
  ⟨[(5, 9)], 2, [71, 72], [[55, 57, 71], [56, 57, 72]]⟩,
  ⟨[(0, 9), (3, 10)], 2, [27, 28], [[26, 28, 65], [26, 27, 64]]⟩,
  ⟨[(2, 10)], 1, [32, 33], [[32, 33, 68]]⟩,
  ⟨[(9, 10)], 2, [25, 29], [[29, 30, 33], [25, 27, 30]]⟩,
  ⟨[(3, 11)], 1, [21, 22], [[21, 22, 72]]⟩,
  ⟨[(2, 12)], 2, [20, 23], [[20, 21, 24], [23, 24, 28]]⟩,
  ⟨[(7, 11), (9, 12)], 2, [31, 36], [[35, 36, 69], [31, 32, 35]]⟩,
  ⟨[(6, 11)], 2, [34, 37], [[37, 38, 41], [34, 36, 38]]⟩,
  ⟨[(5, 12)], 1, [54, 70], [[53, 54, 70]]⟩,
  ⟨[(12, 13)], 1, [8, 9], [[8, 9, 54]]⟩,
  ⟨[(4, 14)], 2, [0, 5], [[5, 6, 8], [0, 3, 6]]⟩,
  ⟨[(12, 14)], 1, [13, 14], [[13, 14, 70]]⟩,
  ⟨[(0, 15)], 2, [12, 17], [[12, 13, 16], [16, 17, 71]]⟩,
  ⟨[(0, 14), (4, 15)], 2, [7, 10], [[10, 11, 14], [7, 9, 11]]⟩,
  ⟨[(2, 14), (4, 15)], 2, [15, 18], [[18, 19, 22], [15, 17, 19]]⟩,
  ⟨[(0, 13), (1, 12), (3, 4), (4, 13), (5, 14), (6, 15), (8, 9), (9, 10), (10, 13), (11, 15), (12, 15), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 8, 140737488355332, 281474976710660, 76846241, 16, 1256858096801, 4875130017, 143955105, 71447123105, 9377, 545, 2397345, 136353],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [], [], [], [], [8], [], [7, 8], [], [], [3], [], [], [2, 3], [], [4], [], [], [1], [], [], [0, 1], [], [15], [], [], [], [15, 16], [], [19], [], [], [18, 19], [], [14], [], [], [12], [], [], [11, 12], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41], [36], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17, 21, 23, 24, 25, 32, 33, 34, 36], [39], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 23, 24, 25, 32, 33, 36], [33, 36], [2, 3, 6, 7, 8, 9, 10], [7, 8, 9], [2, 3, 6, 7, 8, 9, 10, 25, 33, 36], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 23, 24, 25, 33, 36], [2, 3, 4, 5, 6, 7, 8, 9, 10, 23, 25, 33, 36], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17, 21, 23, 24, 25, 32, 33, 34, 35, 36], [38, 39], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 31, 32, 33, 34, 35, 36], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17, 21, 22, 23, 24, 25, 31, 32, 33, 34, 35, 36], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 31, 32, 33, 34, 35, 36], [22], [15, 16, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39], [11, 12, 27], [18, 19, 20], [13, 14], [2, 3, 6], [4, 5], [0, 1, 17]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5006


open D5006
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
end Bench.D5006
end
