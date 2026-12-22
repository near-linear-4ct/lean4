import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D5046
namespace D5046
noncomputable def patch : Patch := ⟨17, 15, [(0, 1), (0, 16), (0, 26), (0, 27), (0, 28), (1, 2), (1, 27), (2, 3), (2, 18), (2, 21), (2, 27), (3, 4), (3, 21), (4, 5), (4, 20), (4, 21), (5, 6), (5, 17), (5, 20), (5, 23), (6, 7), (6, 23), (6, 24), (7, 8), (7, 24), (7, 25), (8, 9), (8, 25), (9, 10), (9, 22), (9, 25), (10, 11), (10, 22), (10, 30), (11, 12), (11, 30), (12, 13), (12, 30), (12, 31), (13, 14), (13, 31), (14, 15), (14, 29), (14, 31), (15, 16), (15, 28), (15, 29), (16, 28), (17, 18), (17, 19), (17, 20), (17, 22), (17, 23), (17, 30), (18, 19), (18, 20), (18, 21), (18, 26), (18, 27), (19, 26), (19, 28), (19, 29), (19, 30), (19, 31), (20, 21), (22, 23), (22, 24), (22, 25), (22, 30), (23, 24), (24, 25), (26, 27), (26, 28), (28, 29), (29, 31), (30, 31)]⟩
def events : List Event := [
  ⟨[], 0, [48, 49, 54], [[48, 49, 54]]⟩,
  ⟨[(0, 2)], 1, [50, 55], [[48, 50, 55]]⟩,
  ⟨[(1, 3)], 1, [53, 62], [[49, 53, 62]]⟩,
  ⟨[(2, 4)], 1, [17, 18], [[17, 18, 50]]⟩,
  ⟨[(4, 5)], 1, [19, 52], [[17, 19, 52]]⟩,
  ⟨[(3, 5)], 2, [65, 68], [[51, 52, 65], [51, 53, 68]]⟩,
  ⟨[(0, 6)], 1, [57, 59], [[54, 57, 59]]⟩,
  ⟨[], 1, [60, 72], [[59, 60, 72]]⟩,
  ⟨[], 1, [2, 4], [[2, 4, 72]]⟩,
  ⟨[], 1, [47], [[1, 4, 47]]⟩,
  ⟨[(7, 9)], 1, [61, 73], [[60, 61, 73]]⟩,
  ⟨[(7, 9)], 2, [44, 46], [[45, 46, 73], [44, 45, 47]]⟩,
  ⟨[(2, 9), (7, 10)], 2, [74, 75], [[62, 63, 75], [61, 63, 74]]⟩,
  ⟨[], 1, [37, 38], [[37, 38, 75]]⟩,
  ⟨[], 1, [36, 40], [[36, 38, 40]]⟩,
  ⟨[(9, 11)], 2, [39, 42], [[42, 43, 74], [39, 40, 43]]⟩,
  ⟨[(7, 11)], 2, [41], [[41, 42, 46]]⟩,
  ⟨[(6, 10), (8, 11)], 2, [3, 58], [[57, 58, 71], [2, 3, 71]]⟩,
  ⟨[(1, 11)], 1, [56, 64], [[55, 56, 64]]⟩,
  ⟨[(1, 12)], 2, [9, 10], [[8, 9, 56], [8, 10, 58]]⟩,
  ⟨[(1, 12)], 1, [14, 15], [[14, 15, 64]]⟩,
  ⟨[(11, 12)], 2, [7, 11], [[7, 9, 12], [11, 12, 15]]⟩,
  ⟨[(1, 12), (10, 13)], 2, [0, 5], [[0, 3, 6], [5, 6, 10]]⟩,
  ⟨[(3, 13)], 1, [16, 21], [[16, 19, 21]]⟩,
  ⟨[(5, 13)], 2, [22, 66], [[65, 66, 69], [21, 22, 69]]⟩,
  ⟨[(4, 13), (11, 14)], 2, [13], [[13, 14, 18]]⟩,
  ⟨[(0, 13)], 1, [32, 33], [[32, 33, 68]]⟩,
  ⟨[(11, 14)], 1, [67, 70], [[66, 67, 70]]⟩,
  ⟨[(13, 15)], 2, [28, 30], [[29, 30, 67], [28, 29, 32]]⟩,
  ⟨[(6, 14), (11, 15)], 2, [31, 34], [[34, 35, 37], [31, 33, 35]]⟩,
  ⟨[(4, 14), (13, 15)], 2, [20, 25], [[20, 22, 24], [24, 25, 70]]⟩,
  ⟨[(11, 14)], 2, [23, 26], [[26, 27, 30], [23, 25, 27]]⟩,
  ⟨[(0, 12), (1, 3), (2, 3), (3, 10), (4, 12), (6, 11), (7, 14), (8, 15), (9, 11), (10, 12), (11, 13), (12, 13), (13, 14), (14, 15)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[141473, 289, 562949953562785, 18593, 545, 613492897, 534689, 4270241, 34678945, 4, 8, 16, 5036194212001, 8934992033, 294550317217],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44], [], [], [], [], [14], [], [], [], [14, 15], [], [16], [], [], [16, 17], [], [], [10], [], [], [13], [], [], [2], [], [], [1], [], [], [0, 1], [], [7], [], [], [5], [], [4, 5], [], [], [27], [], [], [26, 27], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44], [24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44], [10, 16, 17, 18, 19, 21, 41, 43], [], [10, 41], [0, 1, 2, 3, 6, 8, 11, 12, 13, 38, 40], [40], [0, 1, 2, 3, 6, 7, 8, 9, 11, 12, 13, 38, 39, 40], [10, 16, 17, 18, 19, 21, 41, 43, 44], [16, 17, 18, 19, 21], [19], [14, 15, 20, 22, 23], [14, 15, 20], [10, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 37, 41, 43, 44], [10, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 35, 36, 37, 41, 43, 44], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 25, 26, 27, 28, 29, 30, 38, 39, 40, 42], [0, 1, 2, 3, 6, 7, 8, 9, 11, 12, 13, 38, 39, 40, 42], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 28, 29, 38, 39, 40, 42], [16, 17, 18], [0, 1, 2, 3, 6, 8, 11, 12, 13], [0, 1, 2, 3, 6, 8], [0, 1, 6], [7, 9], [12, 13], [2, 3], [23], [35], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44], [25, 26, 27], [4, 5, 28]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5046


open D5046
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
end Bench.D5046
end
