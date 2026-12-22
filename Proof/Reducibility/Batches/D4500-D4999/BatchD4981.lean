import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D4981
namespace D4981
noncomputable def patch : Patch := ⟨17, 14, [(0, 1), (0, 16), (0, 22), (0, 23), (1, 2), (1, 17), (1, 21), (1, 22), (2, 3), (2, 21), (3, 4), (3, 20), (3, 21), (3, 30), (4, 5), (4, 30), (5, 6), (5, 29), (5, 30), (6, 7), (6, 29), (7, 8), (7, 25), (7, 29), (8, 9), (8, 25), (8, 26), (8, 27), (9, 10), (9, 27), (10, 11), (10, 27), (10, 28), (11, 12), (11, 28), (12, 13), (12, 18), (12, 28), (13, 14), (13, 18), (13, 19), (14, 15), (14, 19), (14, 24), (15, 16), (15, 24), (16, 23), (16, 24), (17, 18), (17, 19), (17, 20), (17, 21), (17, 22), (17, 26), (18, 19), (18, 26), (18, 27), (18, 28), (19, 22), (19, 23), (19, 24), (20, 21), (20, 25), (20, 26), (20, 29), (20, 30), (22, 23), (23, 24), (25, 26), (25, 29), (26, 27), (27, 28), (29, 30)]⟩
def events : List Event := [
  ⟨[], 0, [59, 60, 67], [[59, 60, 67]]⟩,
  ⟨[], 1, [46, 47], [[46, 47, 67]]⟩,
  ⟨[], 1, [44, 45], [[44, 45, 47]]⟩,
  ⟨[(1, 3)], 2, [41, 42], [[42, 43, 60], [41, 43, 45]]⟩,
  ⟨[(2, 4)], 1, [3], [[1, 3, 46]]⟩,
  ⟨[(0, 3)], 2, [2, 58], [[58, 59, 66], [2, 3, 66]]⟩,
  ⟨[], 1, [49, 52], [[49, 52, 58]]⟩,
  ⟨[], 1, [5, 7], [[5, 7, 52]]⟩,
  ⟨[(5, 6)], 1, [6, 51], [[5, 6, 51]]⟩,
  ⟨[(6, 7)], 1, [4, 9], [[4, 6, 9]]⟩,
  ⟨[], 1, [8, 12], [[8, 9, 12]]⟩,
  ⟨[(6, 8)], 2, [11, 50], [[11, 12, 61], [50, 51, 61]]⟩,
  ⟨[(3, 8), (5, 9)], 2, [0], [[0, 2, 7]]⟩,
  ⟨[(5, 8)], 1, [53, 63], [[50, 53, 63]]⟩,
  ⟨[(4, 9)], 2, [54, 55], [[48, 53, 55], [48, 49, 54]]⟩,
  ⟨[], 1, [56, 70], [[55, 56, 70]]⟩,
  ⟨[], 1, [26, 27], [[26, 27, 70]]⟩,
  ⟨[(4, 11)], 2, [25, 62], [[62, 63, 68], [25, 26, 68]]⟩,
  ⟨[], 1, [64, 69], [[62, 64, 69]]⟩,
  ⟨[(3, 12)], 2, [13, 72], [[64, 65, 72], [11, 13, 65]]⟩,
  ⟨[(8, 12)], 1, [39, 40], [[39, 40, 54]]⟩,
  ⟨[(12, 13)], 1, [35, 36], [[35, 36, 39]]⟩,
  ⟨[(9, 13)], 2, [37, 71], [[36, 37, 57], [56, 57, 71]]⟩,
  ⟨[(2, 13), (12, 14)], 2, [38], [[38, 40, 42]]⟩,
  ⟨[(3, 12), (10, 13)], 2, [21, 23], [[22, 23, 69], [21, 22, 25]]⟩,
  ⟨[(4, 13)], 1, [24, 29], [[24, 27, 29]]⟩,
  ⟨[(3, 13)], 2, [28, 32], [[28, 29, 31], [31, 32, 71]]⟩,
  ⟨[(11, 14)], 1, [10, 15], [[10, 13, 15]]⟩,
  ⟨[(8, 14)], 2, [14, 17], [[14, 15, 18], [17, 18, 72]]⟩,
  ⟨[(4, 14)], 2, [16, 19], [[16, 17, 20], [19, 20, 23]]⟩,
  ⟨[(2, 14), (11, 15)], 2, [30, 33], [[30, 32, 34], [33, 34, 37]]⟩,
  ⟨[(0, 5), (1, 7), (2, 6), (3, 8), (5, 6), (6, 11), (7, 12), (9, 13), (10, 14), (11, 15), (12, 13), (13, 14), (14, 15)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[33, 78671070481, 1143822959889, 2321, 65, 4, 8, 9115282261265, 4801809, 69813521, 136922385, 4582884625, 148753, 8465],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [], [], [], [], [], [27], [], [31], [], [], [30, 31], [], [], [6], [], [], [4, 6], [], [2], [], [], [2, 3], [], [11], [], [], [], [9], [], [7, 9], [], [], [0], [], [], [0, 1], [], [15], [], [], [12], [], [], [39], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42], [39, 40], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29, 30, 31, 32], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32], [28, 29, 30, 31, 32], [32], [27, 33], [2, 3, 4, 5, 6, 10, 11, 17, 18, 19, 20, 21, 26, 28, 29, 30, 31, 32], [15, 16], [0, 1, 7, 8, 9, 13, 14, 22, 23], [0, 1, 7, 8, 9, 13, 14], [0, 1, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], [12, 38], [28, 30, 31], [2, 3, 4, 5, 6, 10, 17, 18, 19], [2, 3, 4, 5, 6, 10, 11, 17, 18, 19, 20, 21], [4, 5, 6, 17, 18], [18], [36], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 42], [11, 21], [2, 3, 10], [22], [7, 8, 9], [4, 5, 6]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4981


open D4981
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
theorem step10 : checkChunk gs net (validMask gs) 2 x8 = true := by decide +kernel
theorem v10 : Verified gs net init 10 (validMask gs) :=
  chunk_verified (n:=2) good perm v8 step10
theorem result : Certified patch 10 := DFlat.Cache.certify LocalDB.valid program_ok routing v10
#print axioms result
end Bench.D4981
end
