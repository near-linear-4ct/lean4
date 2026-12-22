import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D4989
namespace D4989
noncomputable def patch : Patch := ⟨17, 13, [(0, 1), (0, 16), (0, 18), (0, 20), (1, 2), (1, 18), (1, 29), (2, 3), (2, 29), (3, 4), (3, 27), (3, 29), (4, 5), (4, 27), (4, 28), (5, 6), (5, 28), (6, 7), (6, 19), (6, 26), (6, 28), (7, 8), (7, 26), (8, 9), (8, 21), (8, 26), (9, 10), (9, 21), (9, 22), (10, 11), (10, 22), (11, 12), (11, 22), (11, 23), (12, 13), (12, 23), (12, 24), (13, 14), (13, 24), (13, 25), (14, 15), (14, 25), (15, 16), (15, 20), (15, 25), (16, 20), (17, 18), (17, 19), (17, 20), (17, 21), (17, 22), (17, 23), (17, 24), (18, 19), (18, 20), (18, 27), (18, 29), (19, 21), (19, 26), (19, 27), (19, 28), (20, 24), (20, 25), (21, 22), (21, 26), (22, 23), (23, 24), (24, 25), (27, 28), (27, 29)]⟩
def events : List Event := [
  ⟨[], 0, [55, 56, 69], [[55, 56, 69]]⟩,
  ⟨[(1, 2)], 1, [5, 6], [[5, 6, 56]]⟩,
  ⟨[], 1, [4, 8], [[4, 6, 8]]⟩,
  ⟨[(1, 3)], 2, [7, 10], [[7, 8, 11], [10, 11, 69]]⟩,
  ⟨[(0, 4)], 1, [53, 59], [[53, 55, 59]]⟩,
  ⟨[(0, 5)], 1, [9, 13], [[9, 10, 13]]⟩,
  ⟨[(0, 5)], 2, [14, 60], [[13, 14, 68], [59, 60, 68]]⟩,
  ⟨[(4, 6)], 1, [46, 47], [[46, 47, 53]]⟩,
  ⟨[], 1, [49, 57], [[47, 49, 57]]⟩,
  ⟨[(7, 8)], 1, [50, 63], [[49, 50, 63]]⟩,
  ⟨[(8, 9)], 1, [51, 65], [[50, 51, 65]]⟩,
  ⟨[(9, 10)], 1, [52, 66], [[51, 52, 66]]⟩,
  ⟨[], 1, [35, 36], [[35, 36, 66]]⟩,
  ⟨[(9, 12)], 2, [31, 32], [[31, 33, 35], [32, 33, 65]]⟩,
  ⟨[(4, 12)], 1, [18, 20], [[18, 20, 60]]⟩,
  ⟨[(5, 12)], 2, [12, 15], [[15, 16, 20], [12, 14, 16]]⟩,
  ⟨[(5, 12), (7, 13)], 2, [19, 64], [[57, 58, 64], [18, 19, 58]]⟩,
  ⟨[(6, 12), (10, 13)], 2, [54, 61], [[48, 52, 61], [46, 48, 54]]⟩,
  ⟨[], 1, [62, 67], [[61, 62, 67]]⟩,
  ⟨[(9, 13)], 2, [34, 39], [[38, 39, 67], [34, 36, 38]]⟩,
  ⟨[(2, 13), (12, 14)], 2, [0, 3], [[2, 3, 54], [0, 2, 5]]⟩,
  ⟨[], 1, [45], [[1, 3, 45]]⟩,
  ⟨[(9, 13)], 2, [42, 44], [[43, 44, 62], [42, 43, 45]]⟩,
  ⟨[(12, 13)], 2, [37, 40], [[37, 39, 41], [40, 41, 44]]⟩,
  ⟨[(4, 14)], 1, [29, 30], [[29, 30, 32]]⟩,
  ⟨[(8, 14)], 2, [26, 27], [[26, 28, 30], [27, 28, 63]]⟩,
  ⟨[(10, 14)], 2, [23, 25], [[23, 24, 27], [24, 25, 64]]⟩,
  ⟨[(6, 14)], 2, [17, 21], [[17, 19, 22], [21, 22, 25]]⟩,
  ⟨[(0, 9), (2, 3), (3, 9), (4, 5), (5, 7), (6, 14), (7, 15), (8, 14), (9, 10), (10, 14), (12, 14), (14, 15)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[70368744177668, 4, 299665, 8, 19042961, 279089809, 9204568721, 71481594513, 569697800849, 561809, 1169, 17041, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [], [], [], [13], [], [], [38], [], [], [36, 38], [], [34], [], [], [22], [], [], [], [21, 22], [], [0], [], [], [0, 1], [], [2], [], [], [4], [], [4, 6], [], [], [24], [], [], [15], [], [], [7], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [], [13, 21, 22, 23, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [12, 18], [0, 1, 3, 13, 19, 20, 21, 22, 23, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [0, 1, 2, 3, 5, 13, 19, 20, 21, 22, 23, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [0, 1, 2, 3, 4, 5, 6, 13, 19, 20, 21, 22, 23, 25, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [0, 1, 2, 3, 4, 5, 6, 13, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [13, 21, 22, 23, 32, 33, 34, 35, 36, 37, 38, 39, 40], [12], [13, 36, 37, 38, 39, 40], [13, 39], [0, 1, 3, 19, 20], [20], [21, 22, 23, 32, 33, 34], [21, 22, 23], [0, 1, 2, 3, 4, 5, 6, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [0, 1, 2, 3, 4, 5, 6, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [2, 5], [0, 1, 3], [4, 6, 25], [24, 26], [14, 15], [32, 34], [36, 37, 38]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4989


open D4989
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
end Bench.D4989
end
