import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D5043
namespace D5043
noncomputable def patch : Patch := ⟨17, 14, [(0, 1), (0, 16), (0, 26), (1, 2), (1, 23), (1, 26), (2, 3), (2, 23), (2, 27), (3, 4), (3, 27), (4, 5), (4, 18), (4, 19), (4, 27), (5, 6), (5, 19), (5, 28), (6, 7), (6, 28), (7, 8), (7, 24), (7, 28), (8, 9), (8, 24), (9, 10), (9, 24), (9, 25), (9, 29), (10, 11), (10, 29), (11, 12), (11, 21), (11, 29), (12, 13), (12, 21), (13, 14), (13, 17), (13, 21), (13, 22), (14, 15), (14, 22), (14, 30), (15, 16), (15, 30), (16, 26), (16, 30), (17, 18), (17, 19), (17, 20), (17, 21), (17, 22), (17, 23), (18, 19), (18, 23), (18, 27), (19, 20), (19, 24), (19, 28), (20, 21), (20, 24), (20, 25), (21, 25), (21, 29), (22, 23), (22, 26), (22, 30), (23, 26), (23, 27), (24, 25), (24, 28), (25, 29), (26, 30)]⟩
def events : List Event := [
  ⟨[], 0, [62, 63, 71], [[62, 63, 71]]⟩,
  ⟨[(1, 2)], 1, [32, 33], [[32, 33, 63]]⟩,
  ⟨[(0, 3)], 1, [59, 61], [[59, 61, 62]]⟩,
  ⟨[(3, 4)], 1, [49, 50], [[49, 50, 59]]⟩,
  ⟨[], 1, [37, 38], [[37, 38, 50]]⟩,
  ⟨[(2, 5)], 2, [31, 34], [[34, 35, 38], [31, 32, 35]]⟩,
  ⟨[(3, 6)], 1, [60, 69], [[60, 61, 69]]⟩,
  ⟨[(4, 7)], 2, [48, 57], [[48, 49, 56], [56, 57, 60]]⟩,
  ⟨[(1, 6), (4, 7)], 2, [26, 28], [[26, 27, 69], [27, 28, 71]]⟩,
  ⟨[(2, 7)], 1, [39, 51], [[37, 39, 51]]⟩,
  ⟨[], 1, [52, 64], [[51, 52, 64]]⟩,
  ⟨[(1, 9)], 2, [53, 54], [[47, 48, 53], [47, 52, 54]]⟩,
  ⟨[(8, 9)], 1, [12, 13], [[12, 13, 53]]⟩,
  ⟨[], 1, [11, 16], [[11, 13, 16]]⟩,
  ⟨[(4, 10)], 2, [17, 70], [[16, 17, 58], [57, 58, 70]]⟩,
  ⟨[(0, 10), (2, 11)], 2, [25, 29], [[29, 30, 33], [25, 28, 30]]⟩,
  ⟨[(6, 11)], 1, [23, 24], [[23, 24, 26]]⟩,
  ⟨[(2, 11)], 2, [20, 22], [[20, 21, 24], [21, 22, 70]]⟩,
  ⟨[(8, 11), (9, 12)], 2, [14, 68], [[54, 55, 68], [12, 14, 55]]⟩,
  ⟨[(0, 11), (9, 12)], 2, [15, 18], [[15, 17, 19], [18, 19, 22]]⟩,
  ⟨[(0, 12)], 1, [9, 10], [[9, 10, 14]]⟩,
  ⟨[(9, 12)], 2, [6, 7], [[6, 8, 10], [7, 8, 68]]⟩,
  ⟨[], 1, [3, 4], [[3, 4, 7]]⟩,
  ⟨[(1, 13)], 2, [5, 65], [[64, 65, 67], [4, 5, 67]]⟩,
  ⟨[], 1, [66, 72], [[65, 66, 72]]⟩,
  ⟨[(7, 15)], 2, [36, 42], [[36, 39, 41], [41, 42, 66]]⟩,
  ⟨[(7, 15)], 1, [45, 46], [[45, 46, 72]]⟩,
  ⟨[(15, 16)], 1, [2], [[1, 2, 45]]⟩,
  ⟨[(13, 15)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(7, 14), (13, 15)], 2, [40, 43], [[40, 42, 44], [43, 44, 46]]⟩,
  ⟨[(0, 13), (2, 12), (3, 9), (5, 11), (6, 13), (7, 8), (8, 12), (9, 10), (10, 13), (12, 13)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[157346466377, 4681, 8777, 563107299887689, 4875127369, 569663326793, 17, 2394697, 143952457, 4, 265, 133705, 278170185, 4486673500745],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [], [], [], [2], [], [10], [], [], [11], [], [], [], [11, 13], [], [25], [], [], [14], [], [], [14, 15], [], [18], [], [18, 20], [], [], [], [22], [], [], [21, 22], [], [37], [], [], [36, 37], [], [], [5], [], [], [0], [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [0, 1], [14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [], [36, 37, 38], [30], [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [26], [10, 11, 12, 13, 16, 17], [11, 13, 17], [14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42], [14, 15, 19, 23, 24, 25], [23, 25], [36, 37, 38, 39], [18, 20, 21, 22, 31, 32, 35, 36, 37, 38, 39, 40, 41, 42], [21, 22, 32, 36, 37, 38, 39, 40, 41, 42], [21, 22, 32, 41, 42], [21, 22, 41], [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [2, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [5, 6], [2, 9], [10, 12], [18, 20, 31], [14, 15, 19], [32], [2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5043


open D5043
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
end Bench.D5043
end
