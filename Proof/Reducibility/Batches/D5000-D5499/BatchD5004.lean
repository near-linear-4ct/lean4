import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D5004
namespace D5004
noncomputable def patch : Patch := ⟨17, 13, [(0, 1), (0, 16), (0, 20), (0, 24), (1, 2), (1, 20), (1, 25), (2, 3), (2, 25), (2, 27), (3, 4), (3, 27), (4, 5), (4, 27), (4, 28), (5, 6), (5, 28), (5, 29), (6, 7), (6, 29), (7, 8), (7, 26), (7, 29), (8, 9), (8, 26), (9, 10), (9, 18), (9, 26), (10, 11), (10, 18), (11, 12), (11, 18), (11, 21), (12, 13), (12, 21), (13, 14), (13, 21), (13, 23), (14, 15), (14, 22), (14, 23), (15, 16), (15, 22), (16, 22), (16, 24), (17, 18), (17, 19), (17, 20), (17, 21), (17, 22), (17, 23), (17, 24), (18, 19), (18, 21), (18, 26), (19, 20), (19, 25), (19, 26), (19, 27), (19, 28), (20, 24), (20, 25), (21, 23), (22, 23), (22, 24), (25, 27), (26, 28), (26, 29), (27, 28), (28, 29)]⟩
def events : List Event := [
  ⟨[], 0, [3, 44], [[1, 3, 44]]⟩,
  ⟨[], 1, [43, 64], [[43, 44, 64]]⟩,
  ⟨[], 1, [49, 51], [[49, 51, 64]]⟩,
  ⟨[(0, 2)], 2, [2, 47], [[47, 51, 60], [2, 3, 60]]⟩,
  ⟨[], 1, [46, 55], [[46, 47, 55]]⟩,
  ⟨[], 1, [56, 61], [[55, 56, 61]]⟩,
  ⟨[(2, 4)], 2, [0, 6], [[0, 2, 5], [5, 6, 61]]⟩,
  ⟨[(1, 5)], 1, [41, 42], [[41, 42, 43]]⟩,
  ⟨[(0, 6)], 1, [50, 63], [[49, 50, 63]]⟩,
  ⟨[(0, 6)], 2, [38, 40], [[38, 39, 42], [39, 40, 63]]⟩,
  ⟨[(0, 7)], 1, [48, 62], [[48, 50, 62]]⟩,
  ⟨[(3, 8)], 2, [52, 53], [[45, 48, 53], [45, 46, 52]]⟩,
  ⟨[(2, 8)], 1, [58, 65], [[56, 58, 65]]⟩,
  ⟨[], 1, [8, 9], [[8, 9, 65]]⟩,
  ⟨[], 1, [7, 11], [[7, 9, 11]]⟩,
  ⟨[], 1, [10, 13], [[10, 11, 13]]⟩,
  ⟨[(8, 11)], 2, [14, 59], [[13, 14, 68], [58, 59, 68]]⟩,
  ⟨[(0, 11), (3, 12)], 2, [35, 36], [[35, 37, 40], [36, 37, 62]]⟩,
  ⟨[(1, 11), (9, 12)], 2, [4], [[4, 6, 8]]⟩,
  ⟨[(3, 10), (7, 11)], 2, [54, 66], [[57, 59, 66], [52, 54, 57]]⟩,
  ⟨[(9, 11)], 1, [33, 34], [[33, 34, 36]]⟩,
  ⟨[(2, 11)], 2, [30, 31], [[31, 32, 53], [30, 32, 34]]⟩,
  ⟨[(10, 12)], 1, [26, 27], [[26, 27, 54]]⟩,
  ⟨[(10, 13)], 2, [25, 28], [[28, 29, 31], [25, 26, 29]]⟩,
  ⟨[(9, 13)], 1, [67, 69], [[66, 67, 69]]⟩,
  ⟨[(0, 13)], 2, [12, 17], [[16, 17, 69], [12, 14, 16]]⟩,
  ⟨[(0, 14)], 1, [21, 22], [[21, 22, 67]]⟩,
  ⟨[(0, 14)], 2, [15, 18], [[18, 19, 22], [15, 17, 19]]⟩,
  ⟨[(0, 14), (10, 15)], 2, [20, 23], [[23, 24, 27], [20, 21, 24]]⟩,
  ⟨[(0, 4), (1, 7), (2, 3), (3, 8), (4, 13), (5, 13), (6, 10), (7, 14), (8, 15), (9, 12), (10, 12), (12, 15), (13, 14), (14, 15)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[35184448935057, 76846225, 105553193112721, 4, 4606694545, 594090955921, 147414357137, 8, 65, 2397329, 529, 17553, 136337],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [], [], [], [32], [], [], [16], [], [], [22], [], [21, 22], [], [], [6], [], [], [3], [], [], [2, 3], [], [1], [], [], [0, 1], [], [9], [], [8, 9], [], [], [12], [], [12, 13], [], [], [], [17], [], [28], [28, 31], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 10, 14, 15, 16, 19, 20, 21, 22, 23, 24, 26, 32, 33, 34, 35], [8, 9, 11, 25], [8, 9, 11, 12, 13, 17, 18, 25, 27, 29, 30], [8, 9, 11, 12, 13, 18, 25, 27], [0, 1, 2, 3, 4, 5, 6, 7, 10, 14, 15, 16, 19, 20, 21, 22, 23, 24, 26, 32, 33, 34, 35, 36, 37], [26], [8, 9, 11], [0, 1, 10], [0, 1, 2, 3, 4, 5, 6, 7, 10, 14, 15, 16, 19, 20, 21, 22, 23, 24, 26, 32, 33, 34], [0, 1, 2, 3, 4, 5, 6, 7, 10, 14, 15, 16, 19, 20, 21, 22, 23, 24, 26], [0, 1, 10, 15, 26], [0, 1, 2, 3, 4, 5, 6, 7, 10, 14, 15, 19, 20, 21, 22, 26], [0, 1, 2, 3, 4, 5, 6, 7, 10, 14, 15, 26], [37], [32, 33], [12, 13, 18], [17, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 32, 33, 34, 35, 36, 37, 38], [16, 23], [2, 3, 4, 5, 6, 7], [2, 3, 4], [19, 21, 22], [5, 6]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5004


open D5004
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
end Bench.D5004
end
