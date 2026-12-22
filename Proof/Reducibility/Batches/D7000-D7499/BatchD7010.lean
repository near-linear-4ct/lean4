import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D7010
namespace D7010
noncomputable def patch : Patch := ⟨17, 17, [(0, 1), (0, 16), (0, 31), (0, 32), (1, 2), (1, 32), (1, 33), (2, 3), (2, 33), (3, 4), (3, 20), (3, 21), (3, 33), (4, 5), (4, 21), (4, 25), (5, 6), (5, 25), (6, 7), (6, 24), (6, 25), (7, 8), (7, 23), (7, 24), (8, 9), (8, 17), (8, 19), (8, 23), (9, 10), (9, 19), (9, 29), (10, 11), (10, 29), (11, 12), (11, 28), (11, 29), (12, 13), (12, 28), (13, 14), (13, 26), (13, 27), (13, 28), (14, 15), (14, 27), (15, 16), (15, 18), (15, 27), (15, 30), (16, 30), (16, 31), (17, 18), (17, 19), (17, 20), (17, 21), (17, 22), (17, 23), (18, 19), (18, 20), (18, 26), (18, 27), (18, 30), (19, 26), (19, 28), (19, 29), (20, 21), (20, 30), (20, 31), (20, 32), (20, 33), (21, 22), (21, 25), (22, 23), (22, 24), (22, 25), (23, 24), (24, 25), (26, 27), (26, 28), (28, 29), (30, 31), (31, 32), (32, 33)]⟩
def events : List Event := [
  ⟨[], 0, [69, 70, 73], [[69, 70, 73]]⟩,
  ⟨[(0, 2)], 1, [53, 54], [[53, 54, 69]]⟩,
  ⟨[(0, 3)], 1, [72, 75], [[72, 73, 75]]⟩,
  ⟨[(0, 4)], 2, [55, 74], [[71, 72, 74], [54, 55, 71]]⟩,
  ⟨[(0, 4)], 1, [19, 20], [[19, 20, 75]]⟩,
  ⟨[(0, 5)], 2, [18, 22], [[18, 19, 23], [22, 23, 74]]⟩,
  ⟨[(3, 4)], 2, [21, 25], [[21, 22, 27], [25, 27, 55]]⟩,
  ⟨[], 0, [65, 66, 79], [[65, 66, 79]]⟩,
  ⟨[(6, 8)], 1, [57, 60], [[57, 60, 65]]⟩,
  ⟨[(6, 9)], 1, [48, 49], [[48, 49, 79]]⟩,
  ⟨[(6, 10)], 2, [44, 45], [[45, 47, 60], [44, 47, 48]]⟩,
  ⟨[(2, 9), (8, 10)], 2, [50, 64], [[50, 52, 57], [52, 53, 64]]⟩,
  ⟨[(5, 10)], 2, [26, 56], [[25, 26, 51], [50, 51, 56]]⟩,
  ⟨[(6, 10)], 1, [2], [[1, 2, 49]]⟩,
  ⟨[(7, 9)], 2, [3, 67], [[66, 67, 80], [2, 3, 80]]⟩,
  ⟨[(5, 10)], 1, [10, 11], [[10, 11, 64]]⟩,
  ⟨[(5, 11)], 2, [12, 81], [[10, 12, 68], [67, 68, 81]]⟩,
  ⟨[(1, 10), (5, 11)], 2, [9, 15], [[9, 11, 14], [14, 15, 70]]⟩,
  ⟨[(6, 11)], 1, [58, 61], [[56, 58, 61]]⟩,
  ⟨[(8, 12)], 2, [46, 76], [[58, 59, 76], [45, 46, 59]]⟩,
  ⟨[(8, 12)], 1, [62, 77], [[61, 62, 77]]⟩,
  ⟨[(12, 13)], 1, [63, 78], [[62, 63, 78]]⟩,
  ⟨[(7, 14)], 2, [24, 30], [[24, 26, 29], [29, 30, 63]]⟩,
  ⟨[(5, 13), (9, 14)], 2, [0, 6], [[0, 3, 5], [5, 6, 81]]⟩,
  ⟨[(1, 13)], 2, [4, 7], [[7, 8, 12], [4, 6, 8]]⟩,
  ⟨[(7, 14)], 1, [34, 35], [[34, 35, 78]]⟩,
  ⟨[(9, 14)], 2, [28, 31], [[31, 32, 35], [28, 30, 32]]⟩,
  ⟨[(8, 14), (12, 15)], 2, [40, 41], [[39, 40, 76], [39, 41, 77]]⟩,
  ⟨[(11, 15)], 2, [38, 42], [[38, 40, 43], [42, 43, 46]]⟩,
  ⟨[(0, 14), (6, 15)], 2, [13, 16], [[13, 15, 17], [16, 17, 20]]⟩,
  ⟨[(9, 14), (11, 15)], 2, [33, 36], [[36, 37, 41], [33, 34, 37]]⟩,
  ⟨[(0, 1), (1, 13), (2, 7), (3, 10), (4, 9), (5, 11), (6, 10), (7, 9), (8, 11), (9, 11), (10, 12), (11, 14), (12, 15), (14, 15)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[35988113, 39937041048209, 69542545, 1169, 2193, 18014398545470097, 4530833, 598673, 33425, 629500355217, 1179256169105, 19614999185, 1092952721, 145490157314705, 4, 8, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48], [], [], [], [13], [], [], [12], [], [], [], [11, 12], [], [22], [], [], [2], [], [], [2, 3], [], [], [41], [], [], [], [39], [], [15], [], [], [9], [], [], [8, 9], [], [1], [], [], [], [0, 1], [], [4], [], [], [4, 5], [], [35], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48], [0, 1, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17, 18, 19, 20, 21, 30, 31], [30], [2, 3, 22, 23, 26, 33, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48], [2, 3, 22, 23, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48], [], [39, 40], [0, 1, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17, 18, 19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 30, 31, 32, 33, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48], [4, 5, 6, 19, 20], [4, 5, 20], [34], [0, 1, 7, 8, 9, 10, 15, 16, 17, 18], [8, 9, 10, 15, 16, 17], [15, 16], [26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 30, 31, 32, 33, 34, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48], [11, 12, 13, 14, 24, 25, 27, 28], [11, 12, 13, 14, 24, 25], [11, 12, 24], [2, 3, 22, 23, 39, 40, 41, 42, 43, 44, 45, 46, 48], [22, 23], [39, 40, 45], [39, 40, 41, 42, 44, 45], [2, 3, 39, 40, 41, 42, 43, 44, 45, 46], [41, 42], [2, 3, 43], [6], [0, 1, 7], [8, 9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48], [28], [13, 14]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7010


open D7010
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
end Bench.D7010
end
