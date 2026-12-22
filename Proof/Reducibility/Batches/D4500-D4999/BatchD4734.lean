import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D4734
namespace D4734
noncomputable def patch : Patch := ⟨17, 15, [(0, 1), (0, 16), (0, 26), (0, 28), (1, 2), (1, 28), (1, 31), (2, 3), (2, 31), (3, 4), (3, 29), (3, 31), (4, 5), (4, 29), (4, 30), (5, 6), (5, 30), (6, 7), (6, 27), (6, 30), (7, 8), (7, 17), (7, 21), (7, 27), (8, 9), (8, 21), (9, 10), (9, 21), (9, 22), (10, 11), (10, 22), (11, 12), (11, 22), (11, 25), (12, 13), (12, 24), (12, 25), (13, 14), (13, 23), (13, 24), (14, 15), (14, 23), (15, 16), (15, 20), (15, 23), (16, 20), (16, 26), (17, 18), (17, 19), (17, 20), (17, 21), (17, 26), (17, 27), (18, 20), (18, 21), (18, 22), (18, 23), (18, 24), (18, 25), (19, 26), (19, 27), (19, 28), (19, 29), (19, 30), (19, 31), (20, 23), (20, 26), (21, 22), (22, 25), (23, 24), (24, 25), (26, 28), (27, 30), (28, 31), (29, 30), (29, 31)]⟩
def events : List Event := [
  ⟨[], 0, [48, 51, 59], [[48, 51, 59]]⟩,
  ⟨[(0, 2)], 1, [52, 60], [[48, 52, 60]]⟩,
  ⟨[(1, 3)], 1, [49, 66], [[49, 51, 66]]⟩,
  ⟨[(3, 4)], 1, [47, 53], [[47, 49, 53]]⟩,
  ⟨[(2, 5)], 1, [21, 23], [[21, 23, 52]]⟩,
  ⟨[(4, 6)], 2, [22, 54], [[47, 50, 54], [21, 22, 50]]⟩,
  ⟨[], 1, [55, 67], [[54, 55, 67]]⟩,
  ⟨[(6, 7)], 1, [58, 68], [[55, 58, 68]]⟩,
  ⟨[(7, 8)], 1, [57, 70], [[57, 58, 70]]⟩,
  ⟨[], 1, [35, 36], [[35, 36, 70]]⟩,
  ⟨[(7, 9)], 2, [31, 32], [[32, 33, 68], [31, 33, 36]]⟩,
  ⟨[(2, 9), (8, 10)], 2, [65, 69], [[56, 57, 69], [53, 56, 65]]⟩,
  ⟨[(7, 9)], 2, [34, 38], [[34, 35, 39], [38, 39, 69]]⟩,
  ⟨[(6, 10)], 1, [27, 28], [[27, 28, 67]]⟩,
  ⟨[(8, 10)], 2, [26, 29], [[26, 28, 30], [29, 30, 32]]⟩,
  ⟨[(0, 11)], 1, [61, 71], [[59, 61, 71]]⟩,
  ⟨[], 1, [2, 3], [[2, 3, 71]]⟩,
  ⟨[(12, 13)], 1, [46], [[1, 2, 46]]⟩,
  ⟨[(3, 12)], 2, [45], [[45, 46, 66]]⟩,
  ⟨[(5, 11), (8, 12)], 2, [20, 24], [[20, 22, 25], [24, 25, 27]]⟩,
  ⟨[(5, 12)], 1, [64, 73], [[61, 64, 73]]⟩,
  ⟨[(12, 13)], 1, [62, 75], [[62, 64, 75]]⟩,
  ⟨[(1, 14)], 2, [72, 74], [[62, 63, 74], [60, 63, 72]]⟩,
  ⟨[(7, 13), (8, 14)], 2, [42, 44], [[43, 44, 65], [42, 43, 45]]⟩,
  ⟨[(4, 13), (7, 14)], 2, [17, 19], [[17, 18, 23], [18, 19, 72]]⟩,
  ⟨[(3, 13), (12, 14)], 2, [0, 6], [[5, 6, 73], [0, 3, 5]]⟩,
  ⟨[], 1, [4, 8], [[4, 6, 8]]⟩,
  ⟨[(1, 14)], 2, [7, 10], [[7, 8, 11], [10, 11, 75]]⟩,
  ⟨[(12, 15)], 1, [15, 16], [[15, 16, 19]]⟩,
  ⟨[(8, 15)], 2, [12, 13], [[13, 14, 74], [12, 14, 16]]⟩,
  ⟨[(12, 15)], 2, [9], [[9, 10, 13]]⟩,
  ⟨[(6, 14), (7, 15)], 2, [37, 40], [[37, 38, 41], [40, 41, 44]]⟩,
  ⟨[(0, 13), (2, 6), (3, 7), (4, 12), (5, 8), (6, 7), (7, 11), (9, 10), (10, 13), (12, 13), (13, 14), (14, 15)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2265745, 140737490621073, 281474978976401, 10052992930449, 4362897, 286429841, 294827233937, 37129196177, 9211908753, 4, 299665, 8, 1169, 17041, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44], [], [], [], [10], [], [], [8], [], [], [6, 8], [], [2], [], [], [4], [], [], [4, 5], [], [], [], [11], [], [19], [], [19, 20], [], [], [25], [], [25, 26], [], [], [], [33], [], [], [28], [], [0], [], [], [0, 1], [14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44], [], [], [0, 1, 13, 19, 20, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41], [39], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 23, 24, 40, 43, 44], [11, 40], [0, 1, 13, 19, 20, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39], [38, 39], [19, 20, 27, 37, 38, 39], [19, 20, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39], [19, 20, 25, 26, 27, 32, 33, 34, 35, 36, 37, 38, 39], [19, 20, 25, 26, 27, 32, 36, 37, 38, 39], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 23, 24, 40, 43], [11, 40, 43], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 40, 43], [2, 3, 4, 5, 11, 12, 15, 16, 40, 43], [4, 5, 11, 12, 16, 40, 43], [2, 3, 4, 5, 6, 7, 8, 11, 12, 15, 16, 17, 40, 43], [0, 1, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44], [19, 20, 27], [25, 26, 32], [28, 29], [33, 34], [23], [4, 5, 12], [9, 10], [2, 3], [6, 7, 8]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4734


open D4734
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
end Bench.D4734
end
