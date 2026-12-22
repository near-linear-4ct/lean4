import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D5053
namespace D5053
noncomputable def patch : Patch := ⟨17, 15, [(0, 1), (0, 16), (0, 23), (0, 24), (0, 31), (1, 2), (1, 31), (2, 3), (2, 26), (2, 30), (2, 31), (3, 4), (3, 30), (4, 5), (4, 29), (4, 30), (5, 6), (5, 29), (6, 7), (6, 28), (6, 29), (7, 8), (7, 28), (8, 9), (8, 18), (8, 28), (9, 10), (9, 18), (10, 11), (10, 18), (10, 20), (10, 22), (11, 12), (11, 22), (12, 13), (12, 19), (12, 21), (12, 22), (13, 14), (13, 19), (13, 25), (14, 15), (14, 25), (15, 16), (15, 24), (15, 25), (16, 24), (17, 18), (17, 19), (17, 20), (17, 21), (17, 23), (17, 26), (17, 27), (18, 20), (18, 27), (18, 28), (19, 21), (19, 23), (19, 24), (19, 25), (20, 21), (20, 22), (21, 22), (23, 24), (23, 26), (23, 31), (24, 25), (26, 27), (26, 29), (26, 30), (26, 31), (27, 28), (27, 29), (28, 29), (29, 30)]⟩
def events : List Event := [
  ⟨[], 0, [36, 37, 63], [[36, 37, 63]]⟩,
  ⟨[], 1, [61, 62], [[61, 62, 63]]⟩,
  ⟨[(2, 3)], 1, [49, 50], [[49, 50, 61]]⟩,
  ⟨[(0, 3)], 2, [35, 48], [[48, 50, 57], [35, 36, 57]]⟩,
  ⟨[], 1, [51, 58], [[48, 51, 58]]⟩,
  ⟨[], 1, [59, 64], [[58, 59, 64]]⟩,
  ⟨[], 1, [2, 3], [[2, 3, 64]]⟩,
  ⟨[(6, 7)], 1, [4, 66], [[2, 4, 66]]⟩,
  ⟨[(4, 7)], 2, [52, 71], [[65, 66, 71], [51, 52, 65]]⟩,
  ⟨[(0, 8)], 1, [47, 54], [[47, 49, 54]]⟩,
  ⟨[(2, 8)], 2, [29, 31], [[29, 30, 54], [30, 31, 62]]⟩,
  ⟨[(0, 9)], 1, [8, 10], [[8, 10, 71]]⟩,
  ⟨[(9, 10)], 1, [9, 70], [[8, 9, 70]]⟩,
  ⟨[], 1, [69, 75], [[69, 70, 75]]⟩,
  ⟨[(7, 12)], 2, [53, 73], [[68, 69, 73], [52, 53, 68]]⟩,
  ⟨[(3, 12)], 1, [34, 39], [[34, 35, 39]]⟩,
  ⟨[(5, 12)], 2, [40, 67], [[39, 40, 60], [59, 60, 67]]⟩,
  ⟨[(2, 12), (11, 13)], 2, [55], [[47, 53, 55]]⟩,
  ⟨[(6, 12)], 1, [46], [[1, 3, 46]]⟩,
  ⟨[], 2, [43, 45], [[44, 45, 67], [43, 44, 46]]⟩,
  ⟨[(3, 11), (6, 12)], 2, [56, 74], [[55, 56, 72], [72, 73, 74]]⟩,
  ⟨[(4, 11), (9, 12)], 2, [0, 5], [[0, 4, 6], [5, 6, 10]]⟩,
  ⟨[(7, 12)], 1, [14, 15], [[14, 15, 75]]⟩,
  ⟨[(10, 12)], 2, [7, 11], [[11, 12, 15], [7, 9, 12]]⟩,
  ⟨[(0, 12), (1, 13)], 2, [28, 32], [[28, 31, 33], [32, 33, 37]]⟩,
  ⟨[(4, 13)], 1, [24, 25], [[24, 25, 56]]⟩,
  ⟨[(8, 14)], 2, [23, 26], [[26, 27, 29], [23, 24, 27]]⟩,
  ⟨[(9, 14)], 1, [19, 20], [[19, 20, 74]]⟩,
  ⟨[(8, 15)], 2, [18, 21], [[18, 19, 22], [21, 22, 25]]⟩,
  ⟨[(8, 14), (10, 15)], 2, [13, 16], [[13, 14, 17], [16, 17, 20]]⟩,
  ⟨[(2, 14), (6, 15)], 2, [38, 41], [[38, 40, 42], [41, 42, 45]]⟩,
  ⟨[(0, 11), (1, 7), (2, 11), (3, 7), (4, 11), (5, 6), (6, 8), (7, 10), (8, 13), (10, 12), (12, 13), (13, 14), (14, 15)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[140737507567777, 19212449, 39001073825, 1151674529, 73360812193, 2225416353, 4, 8, 1121332832417, 289, 9147936762308769, 600225, 18593, 545, 16],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44], [], [], [], [], [15], [], [], [], [15, 16], [], [13], [], [], [12, 13], [], [2], [], [], [2, 3], [], [4], [], [], [4, 5], [], [8], [], [7, 8], [], [], [], [10], [], [], [], [10, 11], [], [25], [], [], [0], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44], [], [7, 8, 10, 11, 31, 32, 33, 40, 41, 42, 43, 44], [7, 8, 31, 33], [7, 8, 10, 11, 31, 32, 33, 42, 43, 44], [2, 3, 4, 5, 6, 9, 12, 13, 14, 15, 16, 17, 18, 22, 26, 27, 28, 29, 30, 34, 35, 36], [2, 3, 4, 5, 6, 9, 12, 13, 14, 17, 18, 22, 26, 27, 28, 29], [], [7, 8, 31], [22], [4, 5, 9], [41], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 39, 40, 41, 42, 43, 44], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44], [23, 25], [10, 11, 32, 43, 44], [32], [10, 11, 44], [37], [15, 16, 30, 34, 36], [36], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44], [2, 3, 4, 5, 6, 9, 12, 13, 14, 17, 18, 22, 26, 28, 29], [12, 13, 14, 28, 29], [29], [15, 16, 30], [4, 5, 9, 17, 22], [2, 3, 4, 5, 6, 9, 17, 18, 22], [2, 3, 6], [12, 13, 14]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5053


open D5053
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
theorem step7 : checkChunk gs net (validMask gs) 2 x5 = true := by decide +kernel
theorem v7 : Verified gs net init 7 (validMask gs) :=
  chunk_verified (n:=2) good perm v5 step7
theorem result : Certified patch 7 := DFlat.Cache.certify LocalDB.valid program_ok routing v7
#print axioms result
end Bench.D5053
end
