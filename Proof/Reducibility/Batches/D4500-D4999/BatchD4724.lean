import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D4724
namespace D4724
noncomputable def patch : Patch := ⟨17, 12, [(0, 1), (0, 16), (0, 17), (0, 21), (1, 2), (1, 17), (1, 27), (2, 3), (2, 27), (3, 4), (3, 27), (3, 28), (4, 5), (4, 28), (5, 6), (5, 26), (5, 28), (6, 7), (6, 26), (7, 8), (7, 18), (7, 26), (8, 9), (8, 18), (8, 20), (9, 10), (9, 20), (10, 11), (10, 20), (10, 22), (11, 12), (11, 22), (12, 13), (12, 22), (12, 24), (13, 14), (13, 24), (13, 25), (14, 15), (14, 23), (14, 25), (15, 16), (15, 23), (16, 21), (16, 23), (17, 18), (17, 21), (17, 26), (17, 27), (17, 28), (18, 19), (18, 20), (18, 21), (18, 26), (19, 20), (19, 21), (19, 22), (19, 23), (19, 24), (19, 25), (20, 22), (21, 23), (22, 24), (23, 25), (24, 25), (26, 28), (27, 28)]⟩
def events : List Event := [
  ⟨[], 0, [22, 24, 26], [[22, 24, 26]]⟩,
  ⟨[], 1, [25, 28], [[25, 26, 28]]⟩,
  ⟨[(1, 3)], 1, [23, 51], [[23, 24, 51]]⟩,
  ⟨[(1, 4)], 1, [29, 60], [[28, 29, 60]]⟩,
  ⟨[(1, 4)], 2, [50, 56], [[50, 51, 54], [54, 56, 60]]⟩,
  ⟨[(4, 5)], 1, [52, 55], [[50, 52, 55]]⟩,
  ⟨[], 1, [57, 61], [[55, 57, 61]]⟩,
  ⟨[(6, 7)], 1, [59, 63], [[57, 59, 63]]⟩,
  ⟨[(4, 8)], 2, [62, 64], [[58, 59, 64], [56, 58, 62]]⟩,
  ⟨[(4, 8)], 1, [39, 40], [[39, 40, 63]]⟩,
  ⟨[(4, 8)], 2, [35, 36], [[35, 37, 40], [36, 37, 64]]⟩,
  ⟨[(5, 9)], 1, [45, 46], [[45, 46, 52]]⟩,
  ⟨[(9, 10)], 1, [47, 53], [[45, 47, 53]]⟩,
  ⟨[(3, 10)], 2, [19, 21], [[19, 20, 23], [20, 21, 53]]⟩,
  ⟨[(6, 11)], 1, [43, 44], [[43, 44, 61]]⟩,
  ⟨[(11, 12)], 1, [3], [[1, 3, 43]]⟩,
  ⟨[(9, 11)], 2, [2], [[2, 3, 46]]⟩,
  ⟨[(5, 10), (7, 11)], 2, [32, 33], [[33, 34, 62], [32, 34, 36]]⟩,
  ⟨[(1, 10)], 2, [27, 30], [[27, 29, 31], [30, 31, 33]]⟩,
  ⟨[(6, 11)], 1, [17, 18], [[17, 18, 21]]⟩,
  ⟨[], 1, [14, 15], [[14, 15, 18]]⟩,
  ⟨[(3, 12)], 2, [16, 49], [[15, 16, 65], [47, 49, 65]]⟩,
  ⟨[], 1, [48, 66], [[48, 49, 66]]⟩,
  ⟨[(7, 14)], 2, [0, 6], [[5, 6, 48], [0, 2, 5]]⟩,
  ⟨[(7, 14)], 1, [10, 11], [[10, 11, 66]]⟩,
  ⟨[(12, 14)], 2, [9, 12], [[9, 11, 13], [12, 13, 16]]⟩,
  ⟨[(7, 14), (12, 15)], 2, [4, 7], [[7, 8, 10], [4, 6, 8]]⟩,
  ⟨[(4, 14), (9, 15)], 2, [38, 41], [[38, 39, 42], [41, 42, 44]]⟩,
  ⟨[(0, 13), (1, 4), (2, 9), (3, 7), (4, 12), (5, 7), (6, 11), (8, 13)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 1200785, 1125899908043409, 17453713, 8, 575296145, 589656904337, 18426253969, 142980305553, 37521, 65, 2193],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38], [], [], [], [8], [], [], [3], [], [2, 3], [], [], [4], [], [], [4, 5], [], [12], [], [], [12, 13], [], [21], [], [], [38], [], [37, 38], [], [], [14], [], [14, 15], [], [], [17], [], [], [], [25], [], [0], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38], [0, 1], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 22, 23], [18], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [7, 8], [2, 3, 6, 7, 8, 9], [], [21, 36], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 22, 23, 24], [12, 13, 22], [21, 33, 36], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 22, 23, 24, 32], [21, 33, 34, 35, 36, 37, 38], [14, 15, 16, 17, 21, 25, 26, 27, 28, 29, 30, 33, 34, 35, 36, 37, 38], [14, 15, 16, 21, 29, 33, 34, 35, 36, 37, 38], [14, 15, 16, 17, 21, 26, 28, 29, 33, 34, 35, 36, 37, 38], [35, 37, 38], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38], [14, 15, 16], [25, 27], [17, 26], [4, 5, 10], [2, 3, 6]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4724


open D4724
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
end Bench.D4724
end
