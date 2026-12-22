import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D5010
namespace D5010
noncomputable def patch : Patch := ⟨17, 15, [(0, 1), (0, 16), (0, 19), (0, 25), (1, 2), (1, 19), (1, 31), (2, 3), (2, 31), (3, 4), (3, 30), (3, 31), (4, 5), (4, 29), (4, 30), (5, 6), (5, 17), (5, 21), (5, 29), (6, 7), (6, 21), (7, 8), (7, 21), (7, 22), (8, 9), (8, 22), (9, 10), (9, 22), (9, 27), (10, 11), (10, 27), (11, 12), (11, 20), (11, 23), (11, 27), (12, 13), (12, 23), (13, 14), (13, 23), (13, 26), (14, 15), (14, 24), (14, 26), (15, 16), (15, 24), (16, 24), (16, 25), (17, 18), (17, 19), (17, 20), (17, 21), (17, 28), (17, 29), (18, 19), (18, 20), (18, 23), (18, 24), (18, 25), (18, 26), (19, 25), (19, 28), (19, 31), (20, 21), (20, 22), (20, 23), (20, 27), (21, 22), (22, 27), (23, 26), (24, 25), (24, 26), (28, 29), (28, 30), (28, 31), (29, 30), (30, 31)]⟩
def events : List Event := [
  ⟨[], 0, [16, 18, 52], [[16, 18, 52]]⟩,
  ⟨[], 1, [51, 71], [[51, 52, 71]]⟩,
  ⟨[], 1, [72, 74], [[71, 72, 74]]⟩,
  ⟨[(1, 3)], 2, [12, 14], [[13, 14, 74], [12, 13, 18]]⟩,
  ⟨[(2, 4)], 1, [48, 60], [[48, 51, 60]]⟩,
  ⟨[(1, 4)], 2, [61, 75], [[72, 73, 75], [60, 61, 73]]⟩,
  ⟨[(2, 4)], 2, [9, 11], [[9, 10, 14], [10, 11, 75]]⟩,
  ⟨[(1, 5)], 1, [47, 53], [[47, 48, 53]]⟩,
  ⟨[], 1, [57, 59], [[53, 57, 59]]⟩,
  ⟨[], 1, [2, 3], [[2, 3, 59]]⟩,
  ⟨[], 1, [46], [[1, 3, 46]]⟩,
  ⟨[(6, 7)], 2, [45, 56], [[56, 57, 69], [45, 46, 69]]⟩,
  ⟨[(5, 8)], 1, [49, 54], [[47, 49, 54]]⟩,
  ⟨[], 1, [55, 64], [[54, 55, 64]]⟩,
  ⟨[(5, 10)], 2, [68, 70], [[55, 58, 68], [56, 58, 70]]⟩,
  ⟨[], 1, [41, 42], [[41, 42, 70]]⟩,
  ⟨[(7, 11)], 2, [40, 43], [[40, 41, 44], [43, 44, 45]]⟩,
  ⟨[(0, 10), (8, 11)], 2, [17, 62], [[49, 50, 62], [16, 17, 50]]⟩,
  ⟨[(2, 10), (6, 11)], 2, [0, 6], [[5, 6, 61], [0, 2, 5]]⟩,
  ⟨[(7, 10), (9, 11)], 2, [37, 38], [[37, 39, 42], [38, 39, 68]]⟩,
  ⟨[(1, 10), (9, 11)], 2, [4, 7], [[4, 6, 8], [7, 8, 11]]⟩,
  ⟨[(6, 11)], 1, [63, 66], [[62, 63, 66]]⟩,
  ⟨[(11, 12)], 1, [65, 67], [[63, 65, 67]]⟩,
  ⟨[(5, 13)], 2, [33, 34], [[32, 33, 64], [32, 34, 65]]⟩,
  ⟨[(9, 13)], 2, [31, 35], [[35, 36, 38], [31, 33, 36]]⟩,
  ⟨[(9, 13)], 1, [29, 30], [[29, 30, 34]]⟩,
  ⟨[(5, 13)], 2, [26, 27], [[27, 28, 67], [26, 28, 30]]⟩,
  ⟨[], 1, [24, 25], [[24, 25, 27]]⟩,
  ⟨[(11, 14)], 2, [21, 22], [[21, 23, 25], [22, 23, 66]]⟩,
  ⟨[(2, 14)], 2, [15, 19], [[19, 20, 22], [15, 17, 20]]⟩,
  ⟨[(0, 7), (1, 10), (2, 6), (3, 4), (5, 14), (6, 15), (7, 15), (8, 11), (9, 13), (10, 14), (11, 12), (12, 13), (13, 14), (14, 15)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[70289, 140737488425617, 4, 4918383249, 135825, 8950417, 9213350545, 2373592846993, 8, 586886451857, 287871633, 2251799813755537, 8849, 1169, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44], [], [], [], [19], [], [], [14], [], [], [14, 15], [], [], [35], [], [], [], [41], [], [1], [], [0, 1], [], [], [2], [], [2, 4], [], [], [6], [], [], [], [6, 7], [], [9], [], [8, 9], [], [], [], [16], [], [22], [22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44], [], [14, 15, 18, 19, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 20, 21], [21], [], [41, 44], [14, 15, 18, 19, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 20, 21, 28], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 20, 21, 27, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 20, 21, 24, 25, 26, 27, 28], [14, 15, 18, 19, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 20, 21, 25, 27, 28], [32], [14, 15, 18, 19, 35, 36, 37, 38, 40, 41, 42, 43, 44], [18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13], [2, 4, 5, 6, 7, 11, 12], [10], [6, 7, 11], [0, 1, 3], [2, 4, 5], [8, 9, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44], [16, 24], [41, 43, 44], [35, 40, 41, 42, 43, 44], [14, 15, 35, 36, 37, 40, 41, 42, 43, 44], [35, 40], [14, 15, 36]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5010


open D5010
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
end Bench.D5010
end
