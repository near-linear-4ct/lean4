import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D5051
namespace D5051
noncomputable def patch : Patch := ⟨17, 14, [(0, 1), (0, 16), (0, 19), (0, 26), (1, 2), (1, 18), (1, 19), (2, 3), (2, 18), (3, 4), (3, 18), (3, 29), (4, 5), (4, 29), (4, 30), (5, 6), (5, 30), (6, 7), (6, 21), (6, 30), (7, 8), (7, 21), (7, 28), (8, 9), (8, 28), (9, 10), (9, 20), (9, 22), (9, 28), (10, 11), (10, 20), (11, 12), (11, 20), (11, 27), (12, 13), (12, 27), (13, 14), (13, 24), (13, 25), (13, 27), (14, 15), (14, 25), (15, 16), (15, 25), (15, 26), (16, 26), (17, 18), (17, 19), (17, 20), (17, 21), (17, 22), (17, 23), (17, 24), (18, 19), (18, 23), (18, 29), (19, 24), (19, 25), (19, 26), (20, 22), (20, 24), (20, 27), (21, 22), (21, 23), (21, 28), (21, 30), (22, 28), (23, 29), (23, 30), (24, 25), (24, 27), (25, 26), (29, 30)]⟩
def events : List Event := [
  ⟨[], 0, [20, 22, 24], [[20, 22, 24]]⟩,
  ⟨[], 1, [23, 28], [[23, 24, 28]]⟩,
  ⟨[(1, 3)], 1, [21, 64], [[21, 22, 64]]⟩,
  ⟨[(1, 3)], 2, [27, 62], [[62, 64, 66], [27, 28, 66]]⟩,
  ⟨[], 1, [49, 50], [[49, 50, 62]]⟩,
  ⟨[(4, 5)], 1, [51, 63], [[49, 51, 63]]⟩,
  ⟨[(5, 6)], 1, [46, 54], [[46, 51, 54]]⟩,
  ⟨[], 1, [55, 67], [[54, 55, 67]]⟩,
  ⟨[(7, 8)], 1, [10, 11], [[10, 11, 55]]⟩,
  ⟨[(6, 9)], 1, [47, 53], [[46, 47, 53]]⟩,
  ⟨[], 1, [5, 6], [[5, 6, 53]]⟩,
  ⟨[(8, 11)], 2, [4, 7], [[7, 8, 10], [4, 5, 8]]⟩,
  ⟨[(5, 10), (7, 11)], 2, [65, 72], [[67, 68, 72], [63, 65, 68]]⟩,
  ⟨[(9, 11)], 1, [52, 56], [[47, 52, 56]]⟩,
  ⟨[(4, 12)], 2, [59, 60], [[48, 52, 60], [48, 50, 59]]⟩,
  ⟨[(4, 12)], 1, [57, 69], [[56, 57, 69]]⟩,
  ⟨[(12, 13)], 1, [58, 71], [[57, 58, 71]]⟩,
  ⟨[(8, 14)], 2, [0, 3], [[2, 3, 58], [0, 2, 6]]⟩,
  ⟨[(3, 13), (11, 14)], 2, [26], [[26, 27, 59]]⟩,
  ⟨[(6, 12), (9, 13)], 2, [9, 14], [[9, 11, 13], [13, 14, 72]]⟩,
  ⟨[(11, 13)], 1, [45], [[1, 3, 45]]⟩,
  ⟨[(8, 12)], 2, [42, 43], [[43, 44, 71], [42, 44, 45]]⟩,
  ⟨[(6, 13)], 1, [37, 38], [[37, 38, 69]]⟩,
  ⟨[(6, 13)], 2, [36, 40], [[40, 41, 43], [36, 38, 41]]⟩,
  ⟨[(1, 13), (10, 14)], 2, [17, 19], [[18, 19, 65], [17, 18, 21]]⟩,
  ⟨[(4, 13), (6, 14)], 2, [39, 61], [[37, 39, 70], [60, 61, 70]]⟩,
  ⟨[(6, 13), (11, 14)], 2, [12, 15], [[12, 14, 16], [15, 16, 19]]⟩,
  ⟨[(11, 14)], 1, [32, 33], [[32, 33, 61]]⟩,
  ⟨[(6, 14)], 2, [31, 34], [[34, 35, 39], [31, 33, 35]]⟩,
  ⟨[(6, 14), (9, 15)], 2, [25, 29], [[29, 30, 32], [25, 26, 30]]⟩,
  ⟨[(0, 3), (1, 5), (2, 7), (3, 8), (4, 13), (5, 11), (6, 13), (7, 8), (9, 14), (10, 15), (11, 13), (12, 14), (14, 15)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[70368744177697, 33, 4, 76714641, 299665, 143823505, 2322168557862945, 157346337425, 294785290897, 8, 9169965713, 4362897, 2193, 17041],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [], [], [], [], [21], [], [30], [], [29, 30], [], [], [17], [], [], [5], [], [], [5, 6], [], [10], [], [], [42], [], [], [], [41, 42], [], [1], [], [0, 1], [], [], [3], [], [], [], [2, 3], [], [12], [], [11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [], [21, 31, 32], [5, 6, 9, 10, 17, 18, 19, 25, 27, 28, 29, 30, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [5, 6, 9, 17, 18, 27, 28, 29, 30, 33, 34, 35, 36], [5, 6, 9, 10, 17, 18, 27, 28, 29, 30, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 18, 19, 24, 25, 27, 28, 29, 30, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [21, 31], [35], [29, 30, 33], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 18, 19, 21, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 17, 18, 19, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [20], [19], [0, 1, 2, 3, 4, 7, 8], [0, 1, 4], [10, 38, 39, 40, 41, 42], [5, 6, 9, 17, 18, 27, 28, 29, 30, 33, 34, 35], [10, 40], [5, 6, 9], [39, 41, 42], [29, 30, 33, 34, 35], [17, 18, 27, 29, 30, 33, 34, 35], [13], [2, 3, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [17, 18]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5051


open D5051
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
end Bench.D5051
end
