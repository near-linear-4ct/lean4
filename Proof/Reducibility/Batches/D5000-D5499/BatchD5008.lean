import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D5008
namespace D5008
noncomputable def patch : Patch := ⟨17, 15, [(0, 1), (0, 16), (0, 19), (0, 25), (0, 31), (1, 2), (1, 31), (2, 3), (2, 30), (2, 31), (3, 4), (3, 28), (3, 30), (4, 5), (4, 28), (5, 6), (5, 26), (5, 27), (5, 28), (6, 7), (6, 27), (7, 8), (7, 27), (7, 29), (8, 9), (8, 29), (9, 10), (9, 18), (9, 29), (10, 11), (10, 18), (10, 21), (11, 12), (11, 21), (11, 23), (12, 13), (12, 23), (12, 24), (13, 14), (13, 20), (13, 24), (14, 15), (14, 20), (15, 16), (15, 20), (15, 25), (16, 25), (17, 18), (17, 19), (17, 20), (17, 21), (17, 22), (17, 25), (17, 26), (18, 21), (18, 26), (18, 27), (18, 29), (19, 25), (19, 26), (19, 28), (19, 30), (19, 31), (20, 22), (20, 24), (20, 25), (21, 22), (21, 23), (22, 23), (22, 24), (23, 24), (26, 27), (26, 28), (27, 29), (28, 30), (30, 31)]⟩
def events : List Event := [
  ⟨[], 0, [66, 67, 68], [[66, 67, 68]]⟩,
  ⟨[(1, 2)], 1, [33, 34], [[33, 34, 67]]⟩,
  ⟨[(1, 3)], 1, [69, 70], [[68, 69, 70]]⟩,
  ⟨[(1, 3)], 2, [32, 37], [[36, 37, 70], [32, 34, 36]]⟩,
  ⟨[(0, 4)], 1, [50, 51], [[50, 51, 66]]⟩,
  ⟨[(1, 4)], 2, [49, 64], [[49, 51, 63], [63, 64, 69]]⟩,
  ⟨[(0, 4)], 2, [35, 39], [[39, 40, 64], [35, 37, 40]]⟩,
  ⟨[(2, 5)], 1, [29, 31], [[29, 31, 33]]⟩,
  ⟨[(1, 5)], 2, [30, 47], [[30, 31, 54], [47, 50, 54]]⟩,
  ⟨[(0, 6)], 1, [52, 65], [[49, 52, 65]]⟩,
  ⟨[(6, 7)], 1, [48, 58], [[48, 52, 58]]⟩,
  ⟨[(7, 8)], 1, [53, 59], [[48, 53, 59]]⟩,
  ⟨[], 1, [60, 72], [[59, 60, 72]]⟩,
  ⟨[], 1, [16, 18], [[16, 18, 72]]⟩,
  ⟨[], 1, [13, 14], [[13, 14, 18]]⟩,
  ⟨[(9, 12)], 1, [61, 74], [[60, 61, 74]]⟩,
  ⟨[(9, 12)], 2, [10, 12], [[10, 11, 14], [11, 12, 74]]⟩,
  ⟨[(0, 12), (8, 13)], 2, [55], [[47, 53, 55]]⟩,
  ⟨[(9, 12)], 1, [62, 75], [[61, 62, 75]]⟩,
  ⟨[(8, 12)], 2, [7, 9], [[8, 9, 75], [7, 8, 12]]⟩,
  ⟨[(7, 12), (8, 13)], 2, [3, 4], [[2, 3, 58], [2, 4, 62]]⟩,
  ⟨[(8, 12)], 2, [0, 5], [[0, 4, 6], [5, 6, 9]]⟩,
  ⟨[(6, 13)], 1, [44, 45], [[44, 45, 65]]⟩,
  ⟨[(2, 14)], 2, [38, 41], [[38, 39, 42], [41, 42, 44]]⟩,
  ⟨[(8, 14)], 1, [46], [[1, 3, 46]]⟩,
  ⟨[(2, 13)], 2, [43], [[43, 45, 46]]⟩,
  ⟨[(9, 12), (10, 13)], 2, [17, 56], [[55, 56, 71], [16, 17, 71]]⟩,
  ⟨[], 1, [57, 73], [[56, 57, 73]]⟩,
  ⟨[(5, 14)], 2, [26, 28], [[26, 27, 30], [27, 28, 57]]⟩,
  ⟨[(12, 14)], 1, [15, 20], [[15, 17, 20]]⟩,
  ⟨[(5, 14)], 2, [19, 23], [[19, 20, 22], [22, 23, 73]]⟩,
  ⟨[(12, 14)], 2, [21, 24], [[21, 23, 25], [24, 25, 28]]⟩,
  ⟨[(0, 9), (1, 6), (2, 7), (3, 9), (4, 11), (6, 12), (7, 14), (8, 15), (9, 13), (10, 12), (11, 13), (12, 13), (13, 14), (14, 15)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[140737642013857, 153658529, 4, 589033940129, 2234033313, 2392537455699105, 17803289761, 142357341345, 8, 74913, 140449, 2209, 8955041, 289, 16],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44], [], [], [], [], [15], [], [], [15, 16], [], [], [20], [], [23], [], [], [], [23, 26], [], [4], [], [2, 4], [], [], [0], [], [], [0, 1], [], [5], [], [], [34], [], [], [41], [], [], [], [36], [], [12], [], [12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44], [], [0, 1, 2, 3, 4, 6, 7, 8, 9, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [5, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44], [5, 32, 33], [], [0, 1, 2, 3, 4, 6, 7, 8, 9, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30], [0, 1, 2, 3, 4, 6, 7, 8, 9, 22], [5, 32], [0, 1, 2, 3, 4, 6, 7, 8, 9], [0, 1, 2, 3, 4, 6, 7], [0, 1, 6], [17], [15, 16, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28], [15, 16, 18, 19, 20, 21, 24, 25], [15, 16, 18, 19, 21], [18], [5, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44], [35, 36], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44], [5, 32, 33, 39], [34, 43], [5, 32, 33, 34, 39, 43, 44], [5, 32, 33, 34, 39, 40, 41, 42, 43, 44], [40, 41], [9], [23, 26, 27], [2, 3, 4], [20, 24], [15, 16, 19]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5008


open D5008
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
end Bench.D5008
end
