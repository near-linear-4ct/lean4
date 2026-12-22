import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D4715
namespace D4715
noncomputable def patch : Patch := ⟨17, 13, [(0, 1), (0, 16), (0, 17), (0, 18), (0, 29), (1, 2), (1, 18), (1, 26), (2, 3), (2, 26), (3, 4), (3, 25), (3, 26), (4, 5), (4, 24), (4, 25), (5, 6), (5, 24), (6, 7), (6, 20), (6, 21), (6, 24), (7, 8), (7, 21), (7, 22), (8, 9), (8, 22), (9, 10), (9, 22), (9, 23), (10, 11), (10, 23), (11, 12), (11, 19), (11, 23), (11, 27), (12, 13), (12, 27), (13, 14), (13, 27), (13, 28), (14, 15), (14, 28), (15, 16), (15, 28), (15, 29), (16, 29), (17, 18), (17, 19), (17, 20), (17, 27), (17, 28), (17, 29), (18, 20), (18, 24), (18, 25), (18, 26), (19, 20), (19, 21), (19, 22), (19, 23), (19, 27), (20, 21), (20, 24), (21, 22), (22, 23), (24, 25), (25, 26), (27, 28), (28, 29)]⟩
def events : List Event := [
  ⟨[], 0, [55, 56, 67], [[55, 56, 67]]⟩,
  ⟨[(1, 2)], 1, [6, 7], [[6, 7, 56]]⟩,
  ⟨[(2, 3)], 1, [0, 3], [[0, 3, 6]]⟩,
  ⟨[], 1, [2, 47], [[2, 3, 47]]⟩,
  ⟨[(0, 5)], 1, [54, 66], [[54, 55, 66]]⟩,
  ⟨[(0, 6)], 2, [49, 63], [[47, 49, 53], [53, 54, 63]]⟩,
  ⟨[], 1, [19, 21], [[19, 21, 63]]⟩,
  ⟨[(5, 7)], 1, [48, 57], [[48, 49, 57]]⟩,
  ⟨[(6, 7)], 2, [20, 58], [[19, 20, 62], [57, 58, 62]]⟩,
  ⟨[], 1, [59, 64], [[58, 59, 64]]⟩,
  ⟨[(7, 8)], 2, [18, 24], [[23, 24, 64], [18, 20, 23]]⟩,
  ⟨[(4, 9)], 1, [4, 52], [[2, 4, 52]]⟩,
  ⟨[], 1, [51, 69], [[51, 52, 69]]⟩,
  ⟨[(6, 11)], 2, [61, 68], [[50, 51, 68], [48, 50, 61]]⟩,
  ⟨[(9, 11)], 1, [46], [[1, 4, 46]]⟩,
  ⟨[(6, 10)], 2, [43, 44], [[44, 45, 69], [43, 45, 46]]⟩,
  ⟨[(4, 11)], 1, [22, 26], [[22, 24, 26]]⟩,
  ⟨[(7, 12)], 1, [60, 65], [[59, 60, 65]]⟩,
  ⟨[(7, 12)], 2, [25, 29], [[25, 26, 28], [28, 29, 65]]⟩,
  ⟨[(6, 12), (7, 13)], 2, [34, 35], [[33, 35, 61], [33, 34, 60]]⟩,
  ⟨[(2, 13)], 1, [5, 9], [[5, 7, 9]]⟩,
  ⟨[(1, 13)], 2, [8, 11], [[11, 12, 67], [8, 9, 12]]⟩,
  ⟨[(0, 13)], 2, [10, 14], [[10, 11, 15], [14, 15, 66]]⟩,
  ⟨[(4, 14)], 1, [41, 42], [[41, 42, 44]]⟩,
  ⟨[(9, 14)], 2, [38, 39], [[38, 40, 42], [39, 40, 68]]⟩,
  ⟨[(2, 14)], 2, [32, 36], [[36, 37, 39], [32, 35, 37]]⟩,
  ⟨[(4, 14), (5, 15)], 2, [13, 16], [[16, 17, 21], [13, 14, 17]]⟩,
  ⟨[(7, 14), (12, 15)], 2, [27, 30], [[27, 29, 31], [30, 31, 34]]⟩,
  ⟨[(0, 3), (2, 3), (3, 13), (4, 7), (5, 12), (6, 8), (7, 11), (9, 14), (10, 15)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 8, 9835980065, 599329, 1123617, 17114401, 574956833, 17697, 2337, 129, 35605783841, 1173772117281, 16],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [], [], [], [], [38], [], [], [13], [], [], [12, 13], [], [], [9], [], [3], [], [], [], [2, 3], [], [28], [], [], [19], [], [16, 19], [], [], [0], [], [], [0, 1], [], [], [5], [], [4, 5], [], [], [6], [], [6, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [37], [0, 1, 2, 3, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [2, 3, 9, 10, 11, 12, 13, 33, 34, 35, 36, 37, 38, 39, 40], [0, 1, 2, 3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 24, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 24, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [26], [2, 3, 9, 10, 11, 12, 13, 33, 35, 36, 38, 39, 40], [9, 10, 11, 12, 13, 36, 38, 39, 40], [11, 12, 13, 38, 39, 40], [38, 39], [0, 1, 15, 16, 17, 18, 19, 27, 28, 29, 30, 31], [0, 1, 15, 16, 17, 18, 19, 27, 28, 29], [0, 1, 15, 16, 17, 18, 19], [0, 1, 15], [14], [30], [2, 3, 33], [27, 28], [16, 17, 19], [9, 10], [11, 12, 13], [4, 5, 7], [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4715


open D4715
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
end Bench.D4715
end
