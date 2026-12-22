import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D4958
namespace D4958
noncomputable def patch : Patch := ⟨17, 13, [(0, 1), (0, 16), (0, 26), (1, 2), (1, 18), (1, 26), (2, 3), (2, 17), (2, 18), (2, 19), (3, 4), (3, 19), (3, 24), (4, 5), (4, 24), (4, 27), (5, 6), (5, 27), (6, 7), (6, 20), (6, 27), (7, 8), (7, 20), (7, 21), (8, 9), (8, 21), (8, 28), (9, 10), (9, 28), (10, 11), (10, 25), (10, 28), (11, 12), (11, 25), (12, 13), (12, 22), (12, 25), (13, 14), (13, 22), (13, 23), (14, 15), (14, 23), (14, 29), (15, 16), (15, 29), (16, 26), (16, 29), (17, 18), (17, 19), (17, 20), (17, 21), (17, 22), (17, 23), (18, 23), (18, 26), (19, 20), (19, 24), (20, 21), (20, 24), (20, 27), (21, 22), (21, 25), (21, 28), (22, 23), (22, 25), (23, 26), (23, 29), (24, 27), (25, 28), (26, 29)]⟩
def events : List Event := [
  ⟨[], 0, [10, 12, 14], [[10, 12, 14]]⟩,
  ⟨[], 1, [15, 67], [[14, 15, 67]]⟩,
  ⟨[], 1, [58, 59], [[58, 59, 67]]⟩,
  ⟨[(1, 4)], 2, [11, 55], [[55, 56, 58], [11, 12, 56]]⟩,
  ⟨[], 1, [48, 49], [[48, 49, 55]]⟩,
  ⟨[(4, 5)], 1, [7, 9], [[7, 9, 48]]⟩,
  ⟨[(5, 6)], 1, [8, 47], [[7, 8, 47]]⟩,
  ⟨[], 1, [52, 53], [[47, 52, 53]]⟩,
  ⟨[(7, 8)], 1, [51, 63], [[51, 52, 63]]⟩,
  ⟨[], 1, [38, 39], [[38, 39, 63]]⟩,
  ⟨[(8, 10)], 1, [50, 60], [[50, 51, 60]]⟩,
  ⟨[(9, 11)], 1, [34, 35], [[34, 35, 38]]⟩,
  ⟨[(9, 11)], 2, [36, 61], [[35, 36, 64], [60, 61, 64]]⟩,
  ⟨[(4, 11), (10, 12)], 2, [57], [[49, 50, 57]]⟩,
  ⟨[(3, 10), (5, 11)], 2, [6], [[6, 9, 11]]⟩,
  ⟨[(6, 10)], 1, [3, 4], [[3, 4, 8]]⟩,
  ⟨[(7, 10)], 2, [5, 65], [[53, 54, 65], [4, 5, 54]]⟩,
  ⟨[(10, 11)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [45], [[1, 2, 45]]⟩,
  ⟨[(10, 11)], 2, [46, 66], [[45, 46, 69], [65, 66, 69]]⟩,
  ⟨[(1, 12)], 1, [19, 20], [[19, 20, 59]]⟩,
  ⟨[(2, 12)], 2, [13, 16], [[13, 15, 17], [16, 17, 20]]⟩,
  ⟨[(1, 12), (8, 13)], 2, [37, 42], [[41, 42, 66], [37, 39, 41]]⟩,
  ⟨[(11, 12)], 2, [40, 43], [[40, 42, 44], [43, 44, 46]]⟩,
  ⟨[(2, 12), (5, 13)], 2, [18, 23], [[22, 23, 57], [18, 19, 22]]⟩,
  ⟨[(3, 13)], 1, [62, 68], [[61, 62, 68]]⟩,
  ⟨[(3, 14)], 2, [21, 26], [[21, 23, 25], [25, 26, 62]]⟩,
  ⟨[], 1, [24, 28], [[24, 26, 28]]⟩,
  ⟨[(3, 14)], 2, [27, 30], [[27, 28, 31], [30, 31, 68]]⟩,
  ⟨[(4, 14)], 2, [29, 32], [[29, 30, 33], [32, 33, 36]]⟩,
  ⟨[(0, 10), (1, 7), (2, 6), (3, 10), (4, 7), (5, 8), (6, 12), (7, 13), (8, 10), (9, 13), (10, 14), (11, 15), (12, 13), (13, 15), (14, 15)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 17, 521, 599113, 8725577, 39345005641, 571920950345, 4169, 1227170889, 4, 33865, 69542985, 4557650601033],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [], [], [], [20], [], [], [23], [], [], [24], [], [], [40], [], [], [14], [], [], [14, 15], [], [9], [], [], [5], [], [], [4], [], [], [2, 4], [], [0], [], [], [0, 1], [], [28], [], [], [13], [], [], [10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [10, 11], [23, 33], [34], [14, 15, 16, 24, 34, 35, 36, 37, 38, 39, 40], [8, 9, 14, 15, 16, 24, 25, 34, 35, 36, 37, 38, 39, 40], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 15, 16, 24, 25, 26, 27, 29, 34, 35, 36, 37, 38, 39, 40], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 15, 16, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38, 39, 40], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 15, 16, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [20, 22], [14, 15, 16, 24, 36, 37, 38, 39, 40], [24, 37], [8, 9], [14, 15, 16, 38, 39, 40], [14, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 26, 27], [2, 3, 4, 5, 6, 7], [5, 6], [28, 30], [0, 1, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [12, 13], [39, 40], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4958


open D4958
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
end Bench.D4958
end
