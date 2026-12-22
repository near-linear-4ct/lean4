import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D7018
namespace D7018
noncomputable def patch : Patch := ⟨17, 16, [(0, 1), (0, 16), (0, 31), (0, 32), (1, 2), (1, 32), (2, 3), (2, 26), (2, 27), (2, 32), (3, 4), (3, 27), (4, 5), (4, 18), (4, 25), (4, 27), (5, 6), (5, 18), (5, 24), (6, 7), (6, 24), (7, 8), (7, 23), (7, 24), (8, 9), (8, 23), (9, 10), (9, 21), (9, 22), (9, 23), (10, 11), (10, 22), (11, 12), (11, 19), (11, 22), (12, 13), (12, 19), (13, 14), (13, 17), (13, 19), (13, 28), (13, 30), (14, 15), (14, 30), (15, 16), (15, 29), (15, 30), (16, 29), (16, 31), (17, 18), (17, 19), (17, 20), (17, 25), (17, 26), (17, 28), (18, 20), (18, 23), (18, 24), (18, 25), (19, 20), (19, 21), (19, 22), (20, 21), (20, 23), (21, 22), (21, 23), (23, 24), (25, 26), (25, 27), (26, 27), (26, 28), (26, 29), (26, 31), (26, 32), (28, 29), (28, 30), (29, 30), (29, 31), (31, 32)]⟩
def events : List Event := [
  ⟨[], 0, [2, 48], [[1, 2, 48]]⟩,
  ⟨[], 1, [47, 77], [[47, 48, 77]]⟩,
  ⟨[(0, 2)], 1, [3, 78], [[2, 3, 78]]⟩,
  ⟨[(0, 2)], 2, [71, 73], [[72, 73, 78], [71, 72, 77]]⟩,
  ⟨[(2, 3)], 1, [70, 74], [[70, 71, 74]]⟩,
  ⟨[(2, 4)], 1, [7, 9], [[7, 9, 73]]⟩,
  ⟨[(3, 5)], 1, [53, 54], [[53, 54, 70]]⟩,
  ⟨[(5, 6)], 1, [52, 67], [[52, 53, 67]]⟩,
  ⟨[(4, 6)], 2, [8, 68], [[67, 68, 69], [7, 8, 69]]⟩,
  ⟨[], 0, [16, 18, 20], [[16, 18, 20]]⟩,
  ⟨[(9, 10)], 1, [17, 57], [[17, 18, 57]]⟩,
  ⟨[], 1, [56, 66], [[56, 57, 66]]⟩,
  ⟨[(9, 11)], 2, [19, 22], [[22, 23, 66], [19, 20, 23]]⟩,
  ⟨[(7, 12)], 1, [14, 15], [[14, 15, 68]]⟩,
  ⟨[(10, 13)], 2, [12, 58], [[13, 14, 58], [12, 13, 17]]⟩,
  ⟨[(6, 12), (10, 13)], 2, [6, 10], [[6, 8, 11], [10, 11, 15]]⟩,
  ⟨[(5, 13)], 1, [38, 40], [[38, 40, 54]]⟩,
  ⟨[(2, 13)], 2, [41, 76], [[74, 75, 76], [40, 41, 75]]⟩,
  ⟨[(4, 13), (10, 14)], 2, [49], [[49, 52, 58]]⟩,
  ⟨[(0, 12), (3, 13)], 2, [0, 4], [[0, 3, 5], [4, 5, 9]]⟩,
  ⟨[(1, 12), (10, 13)], 2, [44, 46], [[45, 46, 76], [44, 45, 47]]⟩,
  ⟨[(3, 12), (9, 13)], 2, [51, 63], [[55, 56, 63], [49, 51, 55]]⟩,
  ⟨[], 1, [62, 65], [[62, 63, 65]]⟩,
  ⟨[(12, 14)], 2, [50, 60], [[59, 60, 62], [50, 51, 59]]⟩,
  ⟨[(2, 14)], 2, [39], [[38, 39, 50]]⟩,
  ⟨[(7, 13)], 1, [21, 25], [[21, 22, 25]]⟩,
  ⟨[(12, 13)], 2, [24, 27], [[24, 25, 29], [27, 29, 65]]⟩,
  ⟨[(2, 13)], 2, [28, 61], [[60, 61, 64], [27, 28, 64]]⟩,
  ⟨[(4, 13), (9, 14)], 2, [37, 42], [[37, 41, 43], [42, 43, 46]]⟩,
  ⟨[(9, 14)], 1, [33, 34], [[33, 34, 61]]⟩,
  ⟨[(4, 14)], 2, [26, 30], [[26, 28, 31], [30, 31, 34]]⟩,
  ⟨[(4, 14), (7, 15)], 2, [32, 35], [[32, 33, 36], [35, 36, 39]]⟩,
  ⟨[(0, 1), (1, 10), (2, 10), (3, 5), (4, 6), (5, 8), (6, 11), (7, 12), (8, 10), (9, 11), (10, 12), (11, 14), (12, 15)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[314692932689, 9297, 9750254673, 2252114506617937, 153687121, 287904849, 4789329, 267345, 17489, 145, 273, 1139326653521, 39759672579153, 2238838281297, 4, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46], [], [], [], [20], [], [], [], [20, 21], [], [26], [], [], [], [26, 27], [], [29], [], [], [35], [], [], [32, 35], [], [11], [], [], [], [9, 11], [], [2], [], [], [2, 3], [], [0], [], [], [0, 1], [], [], [], [5], [], [], [5, 6], [19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 29, 31, 32, 33, 34, 35], [0, 1, 12], [], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 28, 29, 31, 32, 33, 34, 35], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38], [25], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 29, 31, 32, 33, 34, 35], [29, 31, 32, 33, 34, 35], [29, 34], [28], [0, 1, 12, 14], [2, 3, 4, 7, 8], [2, 3, 4], [0, 1, 2, 3, 4, 7, 8, 12, 13, 14], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15], [8], [9, 10, 11], [31, 32, 35], [26, 27, 30, 36, 37], [26, 27, 30], [37], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41], [20, 21, 40, 42, 44], [20, 21, 40], [5, 6, 18, 23, 24], [24], [5, 6, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44], [44]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7018


open D7018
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
end Bench.D7018
end
