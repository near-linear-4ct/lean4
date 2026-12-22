import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D4716
namespace D4716
noncomputable def patch : Patch := ⟨17, 13, [(0, 1), (0, 16), (0, 28), (1, 2), (1, 22), (1, 28), (2, 3), (2, 17), (2, 21), (2, 22), (3, 4), (3, 21), (4, 5), (4, 21), (4, 24), (5, 6), (5, 24), (6, 7), (6, 24), (6, 27), (7, 8), (7, 26), (7, 27), (8, 9), (8, 26), (9, 10), (9, 23), (9, 26), (10, 11), (10, 23), (11, 12), (11, 19), (11, 23), (12, 13), (12, 17), (12, 18), (12, 19), (13, 14), (13, 18), (13, 25), (14, 15), (14, 25), (14, 29), (15, 16), (15, 29), (16, 28), (16, 29), (17, 18), (17, 19), (17, 20), (17, 21), (17, 22), (18, 22), (18, 25), (19, 20), (19, 23), (20, 21), (20, 23), (20, 24), (20, 26), (20, 27), (21, 24), (22, 25), (22, 28), (22, 29), (23, 26), (24, 27), (25, 29), (26, 27), (28, 29)]⟩
def events : List Event := [
  ⟨[], 0, [3, 4, 9], [[3, 4, 9]]⟩,
  ⟨[], 1, [7, 51], [[7, 9, 51]]⟩,
  ⟨[(1, 3)], 1, [5, 63], [[4, 5, 63]]⟩,
  ⟨[], 1, [64, 69], [[63, 64, 69]]⟩,
  ⟨[(1, 5)], 1, [47, 52], [[47, 51, 52]]⟩,
  ⟨[(4, 5)], 2, [53, 67], [[62, 64, 67], [52, 53, 62]]⟩,
  ⟨[(5, 6)], 1, [38, 39], [[38, 39, 53]]⟩,
  ⟨[(5, 6)], 2, [37, 42], [[41, 42, 67], [37, 39, 41]]⟩,
  ⟨[], 1, [40, 44], [[40, 42, 44]]⟩,
  ⟨[(1, 7)], 2, [43, 45], [[43, 44, 46], [45, 46, 69]]⟩,
  ⟨[(4, 7), (5, 8)], 2, [33, 34], [[33, 35, 38], [34, 35, 47]]⟩,
  ⟨[(2, 8)], 1, [8, 50], [[7, 8, 50]]⟩,
  ⟨[], 1, [49, 56], [[49, 50, 56]]⟩,
  ⟨[(2, 10)], 2, [36, 54], [[48, 49, 54], [34, 36, 48]]⟩,
  ⟨[(5, 10)], 1, [2], [[1, 2, 45]]⟩,
  ⟨[(3, 9)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(2, 9)], 1, [58, 61], [[56, 58, 61]]⟩,
  ⟨[(9, 10)], 1, [60, 66], [[58, 60, 66]]⟩,
  ⟨[(10, 11)], 1, [59, 68], [[59, 60, 68]]⟩,
  ⟨[(5, 12)], 2, [55, 65], [[57, 59, 65], [54, 55, 57]]⟩,
  ⟨[(10, 12)], 1, [18, 19], [[18, 19, 66]]⟩,
  ⟨[(12, 13)], 1, [15, 16], [[15, 16, 18]]⟩,
  ⟨[(9, 13)], 2, [12, 13], [[12, 14, 16], [13, 14, 61]]⟩,
  ⟨[(8, 13)], 2, [6, 10], [[10, 11, 13], [6, 8, 11]]⟩,
  ⟨[(5, 13), (12, 14)], 2, [17, 21], [[21, 22, 68], [17, 19, 22]]⟩,
  ⟨[], 1, [20, 24], [[20, 21, 24]]⟩,
  ⟨[(10, 14)], 2, [23, 26], [[26, 27, 65], [23, 24, 27]]⟩,
  ⟨[(3, 14), (11, 15)], 2, [30, 32], [[31, 32, 55], [30, 31, 36]]⟩,
  ⟨[(11, 14)], 2, [25, 28], [[28, 29, 32], [25, 26, 29]]⟩,
  ⟨[(0, 2), (1, 2), (2, 5), (3, 12), (4, 8), (5, 9), (6, 13), (7, 10), (8, 12), (9, 14), (10, 15), (12, 15)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 35745076297, 2459079753, 562949953421449, 265, 17, 76715081, 17481, 559731086409, 2266185, 562249, 4, 4545460737097],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [], [], [], [20], [], [], [], [40], [], [10], [], [9, 10], [], [], [11], [], [11, 13], [], [], [], [8], [], [6], [], [], [5, 6], [], [1], [], [], [0, 1], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25], [], [3], [], [26], [], [], [32], [], [], [30], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [28, 30], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 27], [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 24, 25], [], [25], [39, 40], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 27, 36, 39, 40], [26, 33], [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 24, 25], [0, 1, 2], [24, 25], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 24, 25], [9, 10, 12, 19, 24, 25], [7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 24, 25], [9, 10, 11, 12, 13, 14, 18, 19, 24, 25], [9, 10, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 33, 35, 36, 39, 40], [20, 38], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 31, 32, 33, 34, 35, 36, 39, 40], [4, 5, 6], [11, 13, 14], [31, 32], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4716


open D4716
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
end Bench.D4716
end
