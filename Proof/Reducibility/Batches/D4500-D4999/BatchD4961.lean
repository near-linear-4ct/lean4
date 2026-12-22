import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D4961
namespace D4961
noncomputable def patch : Patch := ⟨17, 13, [(0, 1), (0, 16), (0, 26), (1, 2), (1, 23), (1, 26), (2, 3), (2, 23), (2, 24), (3, 4), (3, 24), (3, 27), (4, 5), (4, 27), (5, 6), (5, 27), (5, 28), (6, 7), (6, 28), (7, 8), (7, 21), (7, 28), (8, 9), (8, 17), (8, 21), (8, 22), (9, 10), (9, 22), (10, 11), (10, 22), (10, 29), (11, 12), (11, 29), (12, 13), (12, 25), (12, 29), (13, 14), (13, 18), (13, 25), (14, 15), (14, 17), (14, 18), (14, 19), (15, 16), (15, 19), (16, 19), (16, 26), (17, 18), (17, 19), (17, 20), (17, 21), (17, 22), (18, 22), (18, 25), (19, 20), (19, 23), (19, 26), (20, 21), (20, 23), (20, 24), (21, 24), (21, 27), (21, 28), (22, 25), (22, 29), (23, 24), (23, 26), (24, 27), (25, 29), (27, 28)]⟩
def events : List Event := [
  ⟨[], 0, [2, 46], [[1, 2, 46]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 66], [[4, 5, 66]]⟩,
  ⟨[(0, 2)], 2, [45, 55], [[55, 56, 66], [45, 46, 56]]⟩,
  ⟨[], 1, [54, 58], [[54, 55, 58]]⟩,
  ⟨[], 1, [59, 65], [[58, 59, 65]]⟩,
  ⟨[(4, 5)], 1, [57, 60], [[57, 59, 60]]⟩,
  ⟨[], 1, [61, 67], [[60, 61, 67]]⟩,
  ⟨[(6, 7)], 1, [62, 69], [[61, 62, 69]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 69]]⟩,
  ⟨[(8, 9)], 1, [12, 13], [[12, 13, 15]]⟩,
  ⟨[(6, 9)], 2, [9, 10], [[9, 11, 13], [10, 11, 67]]⟩,
  ⟨[(3, 9), (5, 10)], 2, [48, 50], [[49, 50, 57], [48, 49, 54]]⟩,
  ⟨[(9, 10)], 1, [40, 42], [[40, 42, 48]]⟩,
  ⟨[(2, 10)], 2, [39, 43], [[39, 42, 44], [43, 44, 45]]⟩,
  ⟨[(2, 11)], 1, [41, 47], [[40, 41, 47]]⟩,
  ⟨[(11, 12)], 1, [36, 37], [[36, 37, 41]]⟩,
  ⟨[], 1, [38, 53], [[37, 38, 53]]⟩,
  ⟨[(11, 13)], 2, [51, 63], [[52, 53, 63], [47, 51, 52]]⟩,
  ⟨[(9, 14)], 2, [24, 25], [[23, 25, 51], [23, 24, 50]]⟩,
  ⟨[(0, 13), (4, 14)], 2, [3, 8], [[3, 4, 7], [7, 8, 65]]⟩,
  ⟨[(5, 13)], 2, [6], [[6, 8, 10]]⟩,
  ⟨[(11, 13)], 1, [33, 34], [[33, 34, 38]]⟩,
  ⟨[(9, 13)], 2, [35, 64], [[34, 35, 68], [63, 64, 68]]⟩,
  ⟨[(0, 13), (7, 14)], 2, [19, 21], [[19, 20, 24], [20, 21, 62]]⟩,
  ⟨[(7, 14)], 1, [29, 30], [[29, 30, 64]]⟩,
  ⟨[(4, 15)], 2, [22, 26], [[26, 27, 29], [22, 25, 27]]⟩,
  ⟨[(0, 14), (4, 15)], 2, [28, 31], [[31, 32, 35], [28, 30, 32]]⟩,
  ⟨[(7, 14), (8, 15)], 2, [14, 17], [[14, 16, 18], [17, 18, 21]]⟩,
  ⟨[(0, 1), (1, 5), (2, 11), (4, 6), (5, 14), (6, 15), (7, 13), (8, 14), (9, 15), (10, 13), (11, 14), (12, 15), (13, 15), (14, 15)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9065033, 148516786761, 4477843821129, 562949962486345, 1200713, 34230857, 17, 265, 19667767881, 4, 2121, 70217, 1145721417],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [], [], [], [39], [], [13], [], [], [12], [], [], [27], [], [27, 29], [], [], [0], [], [], [0, 1], [], [], [7], [], [], [5], [], [4, 5], [], [], [3], [], [], [2, 3], [], [], [11], [], [2, 3, 4, 5, 6, 9, 10, 11, 15, 17, 18, 19, 20, 21], [20], [], [], [22], [22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39], [2, 3, 4, 5, 6, 9, 10, 11, 15, 17, 18, 19], [2, 3, 4, 5, 6, 9, 10, 11, 15, 17, 18, 19, 20, 21, 24], [], [7, 16], [15], [2, 3, 4, 5, 6, 9, 10, 11, 17, 19], [11, 19], [2, 3, 4, 5, 6, 9, 10, 11, 15, 17, 18, 19, 20, 21, 24, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39], [7, 16, 25], [0, 1, 7, 8, 12, 13, 14, 16, 25, 27, 28, 29, 30, 31, 32, 33, 34], [0, 1, 7, 8, 12, 16, 25, 27, 28, 29, 30, 31, 32, 33], [0, 1, 8, 12, 27, 28, 29, 30, 31, 32], [0, 1, 8, 27, 29, 30, 31], [0, 1, 8], [2, 3, 4, 5, 6, 9, 10], [4, 5, 6], [13, 14], [38, 39], [12, 28], [2, 3, 9], [27, 29, 30]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4961


open D4961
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
def x11 : Nat := expandRows gs (snapshot% (compressRows gs (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net x8)))))
theorem step11 : checkChunk gs net x11 3 x8 = true := by decide +kernel
theorem v11 : Verified gs net init 11 x11 :=
  chunk_verified (n:=3) good perm v8 step11
theorem step12 : checkChunk gs net (validMask gs) 1 x11 = true := by decide +kernel
theorem v12 : Verified gs net init 12 (validMask gs) :=
  chunk_verified (n:=1) good perm v11 step12
theorem result : Certified patch 12 := DFlat.Cache.certify LocalDB.valid program_ok routing v12
#print axioms result
end Bench.D4961
end
