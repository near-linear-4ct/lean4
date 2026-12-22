import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D5003
namespace D5003
noncomputable def patch : Patch := ⟨17, 13, [(0, 1), (0, 16), (0, 21), (0, 28), (1, 2), (1, 21), (1, 29), (2, 3), (2, 24), (2, 29), (3, 4), (3, 24), (4, 5), (4, 23), (4, 24), (5, 6), (5, 23), (5, 27), (6, 7), (6, 25), (6, 27), (7, 8), (7, 25), (8, 9), (8, 25), (8, 26), (9, 10), (9, 22), (9, 26), (10, 11), (10, 22), (11, 12), (11, 18), (11, 22), (12, 13), (12, 18), (13, 14), (13, 17), (13, 18), (14, 15), (14, 17), (15, 16), (15, 17), (15, 28), (16, 28), (17, 18), (17, 19), (17, 21), (17, 28), (18, 19), (18, 20), (18, 22), (19, 20), (19, 21), (19, 23), (19, 24), (19, 29), (20, 22), (20, 23), (20, 25), (20, 26), (20, 27), (21, 28), (21, 29), (22, 26), (23, 24), (23, 27), (24, 29), (25, 26), (25, 27)]⟩
def events : List Event := [
  ⟨[], 0, [57, 60, 64], [[57, 60, 64]]⟩,
  ⟨[(0, 2)], 1, [50, 51], [[50, 51, 57]]⟩,
  ⟨[(1, 3)], 1, [59, 68], [[59, 60, 68]]⟩,
  ⟨[(2, 4)], 1, [49, 52], [[49, 50, 52]]⟩,
  ⟨[(3, 5)], 1, [61, 69], [[59, 61, 69]]⟩,
  ⟨[(3, 6)], 2, [54, 66], [[52, 54, 58], [58, 61, 66]]⟩,
  ⟨[(2, 6)], 1, [24, 25], [[24, 25, 68]]⟩,
  ⟨[(0, 6)], 2, [23, 27], [[27, 28, 64], [23, 25, 28]]⟩,
  ⟨[(0, 7)], 1, [21, 22], [[21, 22, 24]]⟩,
  ⟨[(3, 7)], 2, [18, 20], [[19, 20, 69], [18, 19, 22]]⟩,
  ⟨[(5, 8)], 1, [55, 65], [[54, 55, 65]]⟩,
  ⟨[(8, 9)], 1, [56, 67], [[55, 56, 67]]⟩,
  ⟨[(9, 10)], 1, [53, 63], [[53, 56, 63]]⟩,
  ⟨[], 1, [5, 6], [[5, 6, 63]]⟩,
  ⟨[(11, 12)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [3, 62], [[2, 3, 62]]⟩,
  ⟨[(10, 13)], 2, [46, 48], [[47, 48, 62], [46, 47, 53]]⟩,
  ⟨[(10, 14)], 1, [44], [[1, 3, 44]]⟩,
  ⟨[(10, 13)], 2, [41, 42], [[41, 43, 44], [42, 43, 48]]⟩,
  ⟨[(2, 13), (5, 14)], 2, [15, 16], [[16, 17, 66], [15, 17, 20]]⟩,
  ⟨[(4, 13), (10, 14)], 2, [45], [[45, 46, 49]]⟩,
  ⟨[(9, 12), (11, 13)], 2, [4, 8], [[8, 9, 67], [4, 6, 9]]⟩,
  ⟨[(8, 12), (10, 13)], 2, [12, 14], [[13, 14, 65], [12, 13, 16]]⟩,
  ⟨[(10, 12)], 2, [7, 10], [[7, 8, 11], [10, 11, 14]]⟩,
  ⟨[(1, 13)], 1, [32, 33], [[32, 33, 51]]⟩,
  ⟨[(13, 14)], 1, [31, 35], [[31, 32, 35]]⟩,
  ⟨[(11, 14)], 2, [34, 37], [[37, 38, 45], [34, 35, 38]]⟩,
  ⟨[(0, 14), (13, 15)], 2, [26, 29], [[29, 30, 33], [26, 27, 30]]⟩,
  ⟨[(5, 14), (13, 15)], 2, [36, 39], [[39, 40, 42], [36, 37, 40]]⟩,
  ⟨[(0, 9), (1, 8), (2, 12), (3, 8), (4, 10), (5, 10), (6, 7), (7, 8), (9, 10), (10, 13), (12, 13), (13, 14), (14, 15)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[157381072017, 4909733009, 70526125249681, 1125904816575633, 4, 145003665, 9361, 273, 562321, 35951761, 136337, 8, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [], [], [], [23], [], [], [], [13], [], [8], [], [], [8, 9], [], [11], [], [], [], [16], [], [29], [], [29, 30], [], [], [], [32], [], [3], [], [], [2, 3], [], [6], [], [], [5, 6], [], [1], [], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [4, 5, 6], [], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [4, 5, 6, 14], [], [2, 3, 7], [4, 5, 6, 14, 37], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [2, 3, 4, 5, 6, 7, 11, 14, 15, 16, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [2, 3, 7, 39], [2, 3, 7, 11, 15, 16, 28, 29, 30, 31, 32, 33, 35, 36, 38, 39, 40], [2, 3, 7, 29, 30, 31, 32, 33, 38, 39, 40], [2, 3, 7, 31, 32, 39, 40], [2, 3, 7, 16, 28, 29, 30, 31, 32, 33, 36, 38, 39, 40], [22], [23, 24], [31, 32], [8, 9, 10], [11, 15], [12, 13], [29, 30, 33], [16, 28]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5003


open D5003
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
end Bench.D5003
end
