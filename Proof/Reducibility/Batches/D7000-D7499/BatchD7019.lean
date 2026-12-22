import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D7019
namespace D7019
noncomputable def patch : Patch := ⟨17, 14, [(0, 1), (0, 16), (0, 18), (0, 19), (1, 2), (1, 19), (1, 30), (2, 3), (2, 30), (3, 4), (3, 29), (3, 30), (4, 5), (4, 29), (5, 6), (5, 27), (5, 28), (5, 29), (6, 7), (6, 28), (7, 8), (7, 26), (7, 28), (8, 9), (8, 26), (9, 10), (9, 24), (9, 25), (9, 26), (10, 11), (10, 25), (11, 12), (11, 20), (11, 25), (12, 13), (12, 20), (13, 14), (13, 20), (13, 22), (14, 15), (14, 22), (14, 23), (15, 16), (15, 18), (15, 23), (16, 18), (17, 18), (17, 19), (17, 20), (17, 21), (17, 24), (17, 26), (17, 27), (18, 19), (18, 21), (18, 23), (19, 27), (19, 29), (19, 30), (20, 21), (20, 22), (20, 24), (20, 25), (21, 22), (21, 23), (22, 23), (24, 25), (24, 26), (26, 27), (26, 28), (27, 28), (27, 29), (29, 30)]⟩
def events : List Event := [
  ⟨[], 0, [40, 41, 65], [[40, 41, 65]]⟩,
  ⟨[], 1, [63, 64], [[63, 64, 65]]⟩,
  ⟨[(1, 3)], 1, [39, 44], [[39, 41, 44]]⟩,
  ⟨[(1, 3)], 2, [43, 54], [[54, 55, 64], [43, 44, 55]]⟩,
  ⟨[(3, 4)], 1, [42, 45], [[42, 43, 45]]⟩,
  ⟨[], 1, [2], [[1, 2, 45]]⟩,
  ⟨[(3, 5)], 1, [46, 49], [[46, 49, 54]]⟩,
  ⟨[(3, 6)], 2, [3, 47], [[46, 47, 53], [2, 3, 53]]⟩,
  ⟨[(2, 5), (3, 6)], 2, [48, 60], [[59, 60, 63], [48, 49, 59]]⟩,
  ⟨[(5, 6)], 1, [50, 61], [[48, 50, 61]]⟩,
  ⟨[(5, 7)], 1, [37, 38], [[37, 38, 60]]⟩,
  ⟨[(5, 8)], 1, [62, 66], [[61, 62, 66]]⟩,
  ⟨[(7, 9)], 1, [34, 35], [[34, 35, 37]]⟩,
  ⟨[(8, 9)], 2, [31, 33], [[32, 33, 62], [31, 32, 35]]⟩,
  ⟨[(0, 9), (5, 10)], 2, [36], [[36, 38, 40]]⟩,
  ⟨[(6, 9)], 1, [51, 67], [[50, 51, 67]]⟩,
  ⟨[(7, 9)], 2, [27, 28], [[26, 28, 67], [26, 27, 66]]⟩,
  ⟨[(3, 9), (7, 10)], 2, [56, 68], [[51, 52, 68], [47, 52, 56]]⟩,
  ⟨[(2, 10)], 1, [0, 5], [[0, 3, 5]]⟩,
  ⟨[], 1, [6, 58], [[5, 6, 58]]⟩,
  ⟨[(9, 11)], 2, [71, 72], [[57, 58, 72], [56, 57, 71]]⟩,
  ⟨[(11, 12)], 1, [15, 17], [[15, 17, 71]]⟩,
  ⟨[(2, 13)], 2, [16, 69], [[15, 16, 70], [68, 69, 70]]⟩,
  ⟨[(7, 13)], 1, [23, 24], [[23, 24, 28]]⟩,
  ⟨[(7, 13)], 2, [20, 22], [[21, 22, 69], [20, 21, 24]]⟩,
  ⟨[(3, 13), (5, 14)], 2, [25, 29], [[25, 27, 30], [29, 30, 33]]⟩,
  ⟨[(5, 13), (12, 14)], 2, [14, 18], [[14, 16, 19], [18, 19, 22]]⟩,
  ⟨[(11, 14)], 1, [10, 11], [[10, 11, 72]]⟩,
  ⟨[(9, 14)], 2, [4, 7], [[7, 8, 11], [4, 6, 8]]⟩,
  ⟨[(2, 14), (9, 15)], 2, [9, 12], [[12, 13, 17], [9, 10, 13]]⟩,
  ⟨[(0, 10), (1, 2), (2, 9), (3, 14), (4, 15), (5, 13), (6, 11), (7, 14), (8, 14), (9, 13), (10, 12), (11, 12), (12, 14), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[70368744177668, 4, 8, 4875113105, 633318697598980, 294785405585, 2287650230929, 76829329, 143938193, 2380433, 37521, 70289, 1169, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [], [], [], [18], [], [], [3], [], [], [2, 3], [], [1], [], [], [], [0, 1], [], [5], [], [], [5, 6], [], [10], [], [], [], [10, 11], [], [7], [], [], [7, 8], [], [26], [], [26, 27], [], [], [24], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 39, 40, 41, 42], [40], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40, 41, 42], [], [33, 34], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 28, 30, 33, 34], [], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 33, 34], [0, 1, 2, 3, 4, 5, 6, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 33, 34], [0, 1, 2, 3, 4, 14, 15, 16, 17, 18, 20, 33, 34], [34], [35], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 41, 42], [0, 1, 2, 3, 4, 14, 15, 16, 17, 18], [2, 3, 4, 15, 17, 18], [17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 28, 30, 32, 33, 34], [26, 27, 29], [7, 8, 22, 25, 28], [7, 8, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 41, 42], [24, 42], [22], [10, 11, 21], [5, 6, 9, 12, 13], [5, 6, 9], [12], [0, 1, 14], [2, 3, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7019


open D7019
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
end Bench.D7019
end
