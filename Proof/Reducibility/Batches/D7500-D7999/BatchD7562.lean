import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D7562
namespace D7562
noncomputable def patch : Patch := ⟨17, 14, [(0, 1), (0, 16), (0, 18), (0, 21), (1, 2), (1, 18), (2, 3), (2, 17), (2, 18), (2, 25), (3, 4), (3, 25), (3, 27), (4, 5), (4, 27), (5, 6), (5, 23), (5, 27), (5, 30), (6, 7), (6, 30), (7, 8), (7, 29), (7, 30), (8, 9), (8, 29), (9, 10), (9, 28), (9, 29), (10, 11), (10, 26), (10, 28), (11, 12), (11, 17), (11, 20), (11, 26), (12, 13), (12, 20), (13, 14), (13, 20), (13, 22), (14, 15), (14, 22), (15, 16), (15, 19), (15, 21), (15, 22), (16, 21), (17, 18), (17, 19), (17, 20), (17, 23), (17, 24), (17, 25), (17, 26), (18, 19), (18, 21), (19, 20), (19, 21), (19, 22), (20, 22), (23, 24), (23, 25), (23, 27), (23, 30), (24, 26), (24, 28), (24, 29), (24, 30), (25, 27), (26, 28), (28, 29), (29, 30)]⟩
def events : List Event := [
  ⟨[], 0, [22, 23, 72], [[22, 23, 72]]⟩,
  ⟨[(0, 2)], 1, [21, 25], [[21, 22, 25]]⟩,
  ⟨[], 1, [24, 28], [[24, 25, 28]]⟩,
  ⟨[(0, 4)], 1, [67, 68], [[67, 68, 72]]⟩,
  ⟨[(0, 5)], 2, [27, 66], [[66, 67, 71], [27, 28, 71]]⟩,
  ⟨[], 0, [33, 35, 54], [[33, 35, 54]]⟩,
  ⟨[], 1, [52, 65], [[52, 54, 65]]⟩,
  ⟨[(8, 9)], 1, [51, 61], [[51, 52, 61]]⟩,
  ⟨[(9, 10)], 1, [53, 62], [[51, 53, 62]]⟩,
  ⟨[(6, 11)], 1, [34, 50], [[33, 34, 50]]⟩,
  ⟨[], 1, [49, 57], [[49, 50, 57]]⟩,
  ⟨[(10, 13)], 1, [7, 9], [[7, 9, 53]]⟩,
  ⟨[(12, 14)], 2, [8, 55], [[7, 8, 48], [48, 49, 55]]⟩,
  ⟨[(5, 13), (8, 14)], 2, [70], [[65, 66, 70]]⟩,
  ⟨[(0, 12), (9, 13)], 2, [64], [[61, 64, 68]]⟩,
  ⟨[(1, 12)], 1, [19, 20], [[19, 20, 23]]⟩,
  ⟨[(1, 12)], 2, [15, 16], [[16, 18, 64], [15, 18, 20]]⟩,
  ⟨[(6, 12)], 2, [17, 69], [[16, 17, 63], [62, 63, 69]]⟩,
  ⟨[(4, 12), (9, 13)], 2, [26, 30], [[30, 31, 70], [26, 27, 31]]⟩,
  ⟨[(7, 12)], 2, [29], [[29, 30, 35]]⟩,
  ⟨[(0, 11), (9, 12)], 2, [6, 12], [[6, 9, 11], [11, 12, 69]]⟩,
  ⟨[(4, 11)], 2, [10, 13], [[10, 12, 14], [13, 14, 17]]⟩,
  ⟨[(8, 12)], 1, [56, 58], [[55, 56, 58]]⟩,
  ⟨[(12, 13)], 1, [2, 3], [[2, 3, 56]]⟩,
  ⟨[], 1, [47], [[1, 3, 47]]⟩,
  ⟨[(12, 13)], 2, [43, 44], [[44, 45, 58], [43, 45, 47]]⟩,
  ⟨[(10, 13)], 2, [46, 60], [[44, 46, 59], [57, 59, 60]]⟩,
  ⟨[(5, 13), (12, 14)], 2, [0, 4], [[0, 2, 5], [4, 5, 8]]⟩,
  ⟨[(12, 14)], 1, [39, 40], [[39, 40, 60]]⟩,
  ⟨[(0, 15)], 2, [32, 36], [[36, 37, 39], [32, 34, 37]]⟩,
  ⟨[(0, 14), (5, 15)], 2, [38, 41], [[41, 42, 46], [38, 40, 42]]⟩,
  ⟨[(0, 13), (1, 12), (2, 4), (3, 11), (4, 8), (5, 6), (6, 12), (7, 8), (8, 11), (9, 11), (10, 11), (11, 13), (13, 14), (14, 15)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[145, 4, 20139725071441, 17803289681, 8, 1173149492305, 74833, 4503599627370641, 529, 1160291409, 4177, 153658449, 4760657, 271441],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [], [], [], [5], [], [], [5, 6], [], [], [16], [], [], [14], [], [], [14, 15], [], [], [24], [], [], [24, 25], [], [41], [], [], [40, 41], [], [], [20], [], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [], [18], [], [3], [], [2, 3], [], [], [1], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [5, 6, 28], [0, 1, 2, 3, 4, 7, 8, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [14, 15, 16, 17, 21, 22, 30, 33], [], [30], [14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 33, 34, 35, 37, 38, 39, 40, 41, 42], [0, 1, 2, 3, 4, 5, 6, 7, 8, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [12], [0, 1, 2, 3, 4, 7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [0, 1, 7], [2, 3, 4], [14, 15, 16, 17, 21, 22, 30, 33, 34], [14, 15, 16, 17, 21, 22], [14, 15, 21], [23], [14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 33, 34, 37, 38, 39, 40, 41, 42], [14, 15, 16, 17, 21, 22, 23, 24, 25, 26, 30, 33, 34, 37, 38, 39, 40, 41, 42], [14, 15, 16, 17, 21, 22, 23, 24, 25, 26, 30, 33, 34, 39, 42], [14, 15, 16, 17, 21, 22, 23, 26, 30, 33, 34], [16, 17], [19, 20], [38, 40, 41], [24, 25, 42]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7562


open D7562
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
theorem step11 : checkChunk gs net (validMask gs) 3 x8 = true := by decide +kernel
theorem v11 : Verified gs net init 11 (validMask gs) :=
  chunk_verified (n:=3) good perm v8 step11
theorem result : Certified patch 11 := DFlat.Cache.certify LocalDB.valid program_ok routing v11
#print axioms result
end Bench.D7562
end
