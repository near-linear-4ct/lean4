import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D5456
namespace D5456
noncomputable def patch : Patch := ⟨17, 12, [(0, 1), (0, 16), (0, 24), (0, 26), (1, 2), (1, 26), (2, 3), (2, 25), (2, 26), (3, 4), (3, 25), (4, 5), (4, 25), (4, 28), (5, 6), (5, 28), (6, 7), (6, 27), (6, 28), (7, 8), (7, 17), (7, 18), (7, 27), (8, 9), (8, 18), (9, 10), (9, 18), (9, 19), (10, 11), (10, 19), (10, 21), (11, 12), (11, 21), (12, 13), (12, 21), (12, 22), (13, 14), (13, 22), (14, 15), (14, 20), (14, 22), (15, 16), (15, 17), (15, 20), (15, 24), (16, 24), (17, 18), (17, 19), (17, 20), (17, 23), (17, 24), (17, 27), (18, 19), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (23, 24), (23, 25), (23, 26), (23, 27), (23, 28), (24, 26), (25, 26), (25, 28), (27, 28)]⟩
def events : List Event := [
  ⟨[], 0, [2, 45], [[1, 2, 45]]⟩,
  ⟨[(0, 1)], 1, [3, 63], [[2, 3, 63]]⟩,
  ⟨[], 1, [58, 60], [[58, 60, 63]]⟩,
  ⟨[(2, 3)], 1, [49, 50], [[49, 50, 58]]⟩,
  ⟨[(0, 3)], 2, [41, 42], [[42, 44, 50], [41, 44, 45]]⟩,
  ⟨[], 1, [43, 48], [[42, 43, 48]]⟩,
  ⟨[], 1, [47, 53], [[47, 48, 53]]⟩,
  ⟨[(0, 6)], 1, [51, 61], [[49, 51, 61]]⟩,
  ⟨[(5, 7)], 1, [46, 52], [[46, 47, 52]]⟩,
  ⟨[(6, 8)], 2, [21, 22], [[20, 22, 51], [20, 21, 46]]⟩,
  ⟨[(2, 8)], 1, [59, 64], [[59, 60, 64]]⟩,
  ⟨[(5, 9)], 2, [65, 66], [[59, 62, 65], [61, 62, 66]]⟩,
  ⟨[], 1, [17, 18], [[17, 18, 66]]⟩,
  ⟨[], 1, [14, 15], [[14, 15, 18]]⟩,
  ⟨[(8, 10)], 2, [11, 12], [[12, 13, 65], [11, 13, 15]]⟩,
  ⟨[(5, 11)], 1, [7, 8], [[7, 8, 64]]⟩,
  ⟨[(5, 12)], 2, [6, 9], [[6, 7, 10], [9, 10, 12]]⟩,
  ⟨[(1, 11), (5, 12)], 2, [0, 4], [[4, 5, 8], [0, 3, 5]]⟩,
  ⟨[(2, 11), (9, 12)], 2, [16], [[16, 17, 22]]⟩,
  ⟨[(0, 11)], 1, [54, 55], [[53, 54, 55]]⟩,
  ⟨[(11, 12)], 1, [29, 30], [[29, 30, 54]]⟩,
  ⟨[(6, 13)], 2, [25, 26], [[26, 27, 52], [25, 27, 29]]⟩,
  ⟨[(7, 12)], 2, [19, 23], [[23, 24, 26], [19, 21, 24]]⟩,
  ⟨[(11, 13)], 1, [56, 57], [[55, 56, 57]]⟩,
  ⟨[(4, 14)], 2, [38, 40], [[38, 39, 43], [39, 40, 56]]⟩,
  ⟨[(6, 14)], 1, [28, 32], [[28, 30, 32]]⟩,
  ⟨[(4, 14)], 2, [31, 35], [[34, 35, 57], [31, 32, 34]]⟩,
  ⟨[(6, 14)], 2, [33, 36], [[36, 37, 40], [33, 35, 37]]⟩,
  ⟨[(0, 2), (1, 9), (2, 9), (3, 5), (4, 10), (5, 8), (6, 9), (7, 12), (8, 11), (9, 12), (11, 12), (12, 14), (13, 15), (14, 15)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1133137, 2181713, 143215185, 629523696209, 1116293713, 36818209361, 562949954554449, 4, 145, 8, 150097, 8785],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38], [], [], [], [16], [], [], [15, 16], [], [17], [], [17, 18], [], [], [21], [], [], [21, 22], [], [], [], [14], [], [9], [], [8, 9], [], [], [11], [], [], [4], [], [3, 4], [], [], [1], [], [], [0, 1], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 28, 29, 31, 32], [5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37], [28], [8, 9, 10, 28, 29], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 28, 29, 31], [], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 35, 36, 37], [14, 27], [8, 9, 10], [0, 1, 2, 3, 4, 6, 7, 11, 12, 13], [11, 12], [0, 1, 2, 3, 4, 6, 7], [0, 1, 6], [2, 3, 4], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 36, 37], [14, 17, 18, 20, 21, 22, 23, 24, 25, 27, 30], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30], [14, 27, 30], [14, 21, 22, 23, 25, 27, 30], [37], [15, 16, 19], [17, 18, 20], [21, 22, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5456


open D5456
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
theorem step13 : checkChunk gs net (validMask gs) 2 x11 = true := by decide +kernel
theorem v13 : Verified gs net init 13 (validMask gs) :=
  chunk_verified (n:=2) good perm v11 step13
theorem result : Certified patch 13 := DFlat.Cache.certify LocalDB.valid program_ok routing v13
#print axioms result
end Bench.D5456
end
