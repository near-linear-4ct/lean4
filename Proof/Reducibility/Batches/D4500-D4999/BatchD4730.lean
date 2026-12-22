import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D4730
namespace D4730
noncomputable def patch : Patch := ⟨17, 14, [(0, 1), (0, 16), (0, 17), (0, 18), (0, 23), (0, 28), (1, 2), (1, 28), (2, 3), (2, 27), (2, 28), (3, 4), (3, 27), (4, 5), (4, 25), (4, 26), (4, 27), (5, 6), (5, 26), (6, 7), (6, 24), (6, 26), (7, 8), (7, 24), (7, 29), (8, 9), (8, 29), (9, 10), (9, 29), (9, 30), (10, 11), (10, 30), (11, 12), (11, 20), (11, 30), (12, 13), (12, 20), (12, 21), (13, 14), (13, 21), (14, 15), (14, 21), (14, 22), (15, 16), (15, 22), (15, 23), (16, 23), (17, 18), (17, 19), (17, 20), (17, 21), (17, 22), (17, 23), (18, 19), (18, 24), (18, 25), (18, 27), (18, 28), (19, 20), (19, 24), (19, 29), (19, 30), (20, 21), (20, 30), (21, 22), (22, 23), (24, 25), (24, 26), (24, 29), (25, 26), (25, 27), (27, 28), (29, 30)]⟩
def events : List Event := [
  ⟨[], 0, [4, 46], [[1, 4, 46]]⟩,
  ⟨[(0, 1)], 1, [2, 52], [[2, 4, 52]]⟩,
  ⟨[], 1, [51, 65], [[51, 52, 65]]⟩,
  ⟨[(0, 2)], 2, [43, 44], [[43, 45, 46], [44, 45, 65]]⟩,
  ⟨[], 0, [14, 15, 69], [[14, 15, 69]]⟩,
  ⟨[], 1, [66, 67], [[66, 67, 69]]⟩,
  ⟨[(6, 7)], 1, [54, 55], [[54, 55, 66]]⟩,
  ⟨[(4, 7)], 2, [16, 56], [[55, 56, 70], [14, 16, 70]]⟩,
  ⟨[], 1, [57, 71], [[56, 57, 71]]⟩,
  ⟨[(1, 9)], 2, [5, 47], [[3, 5, 57], [2, 3, 47]]⟩,
  ⟨[(4, 8)], 2, [48, 59], [[53, 54, 59], [47, 48, 53]]⟩,
  ⟨[(0, 9)], 1, [50, 64], [[50, 51, 64]]⟩,
  ⟨[], 1, [41, 42], [[41, 42, 64]]⟩,
  ⟨[(10, 11)], 1, [38, 39], [[38, 39, 41]]⟩,
  ⟨[(9, 12)], 1, [49, 62], [[49, 50, 62]]⟩,
  ⟨[(9, 12)], 2, [35, 36], [[36, 37, 62], [35, 37, 39]]⟩,
  ⟨[(8, 12), (9, 13)], 2, [58], [[48, 49, 58]]⟩,
  ⟨[(0, 12)], 1, [60, 68], [[59, 60, 68]]⟩,
  ⟨[(0, 13)], 2, [63, 72], [[58, 61, 63], [60, 61, 72]]⟩,
  ⟨[(9, 13)], 2, [32, 34], [[32, 33, 36], [33, 34, 63]]⟩,
  ⟨[(7, 13)], 1, [11, 12], [[11, 12, 16]]⟩,
  ⟨[(1, 13)], 2, [8, 10], [[8, 9, 12], [9, 10, 71]]⟩,
  ⟨[(3, 13), (10, 14)], 2, [40], [[40, 42, 44]]⟩,
  ⟨[(6, 13)], 1, [20, 21], [[20, 21, 67]]⟩,
  ⟨[(0, 14)], 2, [19, 24], [[19, 20, 23], [23, 24, 68]]⟩,
  ⟨[(0, 13), (5, 14)], 2, [13, 17], [[17, 18, 21], [13, 15, 18]]⟩,
  ⟨[(9, 14)], 1, [28, 29], [[28, 29, 72]]⟩,
  ⟨[(5, 15)], 2, [22, 25], [[22, 24, 26], [25, 26, 28]]⟩,
  ⟨[(4, 14), (10, 15)], 2, [0, 6], [[6, 7, 10], [0, 5, 7]]⟩,
  ⟨[(5, 14), (7, 15)], 2, [27, 30], [[27, 29, 31], [30, 31, 34]]⟩,
  ⟨[(0, 5), (1, 7), (2, 3), (3, 7), (4, 13), (5, 9), (6, 9), (7, 13), (8, 10), (9, 14), (10, 15), (11, 12), (12, 15), (13, 15)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 8, 281474976710660, 9836308801, 142980294977, 4712825497921, 16, 1190209, 18753, 35137, 577, 32, 17443137, 575285569],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [], [], [], [], [], [3], [], [], [2, 3], [], [13], [], [], [], [13, 15], [], [8], [], [], [7, 8], [], [9], [], [], [4], [], [4, 5], [], [], [0], [], [], [0, 1], [], [16], [], [], [23], [], [23, 25], [], [], [12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40, 41], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41], [31], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37], [41], [29, 31], [2, 3, 7, 8, 11, 13, 14, 15, 30, 32, 33, 34, 35, 36, 37], [2, 3, 13, 14, 15, 30, 32, 33, 34], [2, 3, 14, 30, 32], [30], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37], [2, 3, 7, 8, 11, 13, 14, 15, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37], [2, 3, 7, 8, 9, 10, 11, 13, 14, 15, 20, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 19, 20, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37], [16, 22], [0, 1, 17], [23, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 40, 41], [7, 8, 11, 36, 37], [7, 8, 11], [9, 10], [37], [13, 15, 34], [2, 3, 14], [4, 5, 6]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4730


open D4730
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
end Bench.D4730
end
