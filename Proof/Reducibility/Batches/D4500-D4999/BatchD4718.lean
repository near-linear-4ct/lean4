import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D4718
namespace D4718
noncomputable def patch : Patch := ⟨17, 13, [(0, 1), (0, 16), (0, 17), (0, 18), (0, 25), (1, 2), (1, 18), (1, 22), (2, 3), (2, 22), (3, 4), (3, 22), (3, 27), (4, 5), (4, 27), (5, 6), (5, 26), (5, 27), (6, 7), (6, 20), (6, 21), (6, 26), (7, 8), (7, 21), (7, 28), (8, 9), (8, 28), (9, 10), (9, 28), (9, 29), (10, 11), (10, 29), (11, 12), (11, 19), (11, 23), (11, 29), (12, 13), (12, 23), (13, 14), (13, 23), (13, 24), (14, 15), (14, 24), (15, 16), (15, 24), (15, 25), (16, 25), (17, 18), (17, 19), (17, 20), (17, 23), (17, 24), (17, 25), (18, 20), (18, 22), (18, 26), (18, 27), (19, 20), (19, 21), (19, 23), (19, 28), (19, 29), (20, 21), (20, 26), (21, 28), (22, 27), (23, 24), (24, 25), (26, 27), (28, 29)]⟩
def events : List Event := [
  ⟨[], 0, [48, 49, 57], [[48, 49, 57]]⟩,
  ⟨[(0, 2)], 1, [50, 59], [[48, 50, 59]]⟩,
  ⟨[(2, 3)], 1, [51, 66], [[50, 51, 66]]⟩,
  ⟨[(1, 4)], 1, [47, 53], [[47, 49, 53]]⟩,
  ⟨[(4, 5)], 1, [2, 3], [[2, 3, 47]]⟩,
  ⟨[(3, 6)], 2, [4, 67], [[51, 52, 67], [2, 4, 52]]⟩,
  ⟨[(5, 6)], 1, [46], [[1, 4, 46]]⟩,
  ⟨[], 2, [43, 44], [[43, 45, 46], [44, 45, 67]]⟩,
  ⟨[(0, 6)], 1, [58, 62], [[57, 58, 62]]⟩,
  ⟨[(6, 7)], 1, [60, 64], [[58, 60, 64]]⟩,
  ⟨[(7, 8)], 1, [61, 69], [[60, 61, 69]]⟩,
  ⟨[(2, 9)], 2, [34, 35], [[33, 35, 61], [33, 34, 59]]⟩,
  ⟨[(6, 9)], 1, [19, 20], [[19, 20, 62]]⟩,
  ⟨[(4, 10)], 2, [21, 55], [[19, 21, 63], [53, 55, 63]]⟩,
  ⟨[], 1, [56, 68], [[55, 56, 68]]⟩,
  ⟨[(3, 11)], 1, [0, 6], [[0, 3, 6]]⟩,
  ⟨[(10, 11)], 2, [7, 65], [[54, 56, 65], [6, 7, 54]]⟩,
  ⟨[(4, 11), (7, 12)], 2, [18, 24], [[23, 24, 64], [18, 20, 23]]⟩,
  ⟨[(8, 12)], 1, [32, 37], [[32, 34, 37]]⟩,
  ⟨[(1, 12)], 2, [36, 40], [[36, 37, 39], [39, 40, 66]]⟩,
  ⟨[(3, 12), (9, 13)], 2, [15, 17], [[16, 17, 68], [15, 16, 21]]⟩,
  ⟨[(0, 12), (9, 13)], 2, [38, 41], [[41, 42, 44], [38, 40, 42]]⟩,
  ⟨[(9, 13)], 1, [13, 14], [[13, 14, 17]]⟩,
  ⟨[(7, 13)], 2, [10, 11], [[10, 12, 14], [11, 12, 65]]⟩,
  ⟨[(4, 13)], 2, [5, 8], [[5, 7, 9], [8, 9, 11]]⟩,
  ⟨[(2, 14)], 1, [28, 29], [[28, 29, 69]]⟩,
  ⟨[(6, 14)], 2, [27, 30], [[30, 31, 35], [27, 29, 31]]⟩,
  ⟨[(6, 14), (8, 15)], 2, [22, 25], [[25, 26, 28], [22, 24, 26]]⟩,
  ⟨[(0, 10), (1, 13), (3, 4), (4, 7), (5, 10), (6, 11), (7, 14), (8, 15), (9, 11), (10, 15), (11, 13), (12, 14), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 8, 9835947297, 566561, 1090849, 129, 18425881889, 1173772084513, 16, 75041, 4385, 17081633, 574924065],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [], [], [], [], [21], [], [], [5], [], [5, 6], [], [], [7], [], [], [7, 9], [], [], [], [13], [], [18], [], [], [1], [], [0, 1], [], [], [3], [], [], [], [2, 3], [], [16], [], [14, 16], [], [], [11], [], [10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 34, 35, 36, 37, 38, 39, 40], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], [36], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 36, 37, 40], [5, 6, 7, 8, 9, 12, 13, 19, 20, 21, 22, 23, 24, 36, 37], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 36, 37, 39, 40], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 36, 37, 38, 39, 40], [35], [5, 6, 7, 8, 9, 12, 13, 19, 20, 21, 22, 23, 24], [20, 21], [5, 6, 7, 8, 9, 12, 19, 20, 21, 22], [5, 6, 8, 19, 20, 21], [0, 1, 2, 3, 4, 17, 18, 25, 26, 28, 29, 30], [0, 1, 2, 3, 4, 17, 18, 26, 28, 29], [27], [0, 1, 2, 3, 4, 26, 28], [2, 3, 26], [25], [13, 23], [17, 18], [5, 6, 8], [14, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 34, 35, 36, 37, 38, 39, 40], [7, 9, 12], [0, 1, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4718


open D4718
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
end Bench.D4718
end
