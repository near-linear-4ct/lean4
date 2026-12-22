import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D4661
namespace D4661
noncomputable def patch : Patch := ⟨17, 12, [(0, 1), (0, 16), (0, 27), (1, 2), (1, 21), (1, 27), (2, 3), (2, 17), (2, 20), (2, 21), (3, 4), (3, 20), (3, 23), (4, 5), (4, 23), (5, 6), (5, 23), (5, 26), (6, 7), (6, 26), (7, 8), (7, 25), (7, 26), (8, 9), (8, 25), (9, 10), (9, 18), (9, 19), (9, 25), (10, 11), (10, 18), (11, 12), (11, 17), (11, 18), (11, 22), (12, 13), (12, 22), (13, 14), (13, 22), (13, 24), (14, 15), (14, 24), (15, 16), (15, 24), (15, 28), (16, 27), (16, 28), (17, 18), (17, 19), (17, 20), (17, 21), (17, 22), (18, 19), (19, 20), (19, 23), (19, 25), (19, 26), (20, 23), (21, 22), (21, 24), (21, 27), (21, 28), (22, 24), (23, 26), (24, 28), (25, 26), (27, 28)]⟩
def events : List Event := [
  ⟨[], 0, [2, 45], [[1, 2, 45]]⟩,
  ⟨[], 1, [46, 66], [[45, 46, 66]]⟩,
  ⟨[], 1, [60, 61], [[60, 61, 66]]⟩,
  ⟨[(0, 3)], 2, [0, 4], [[4, 5, 60], [0, 2, 5]]⟩,
  ⟨[(0, 3)], 1, [59, 64], [[59, 61, 64]]⟩,
  ⟨[(3, 4)], 1, [58, 62], [[58, 59, 62]]⟩,
  ⟨[(4, 5)], 1, [50, 51], [[50, 51, 58]]⟩,
  ⟨[(0, 6)], 2, [3, 7], [[7, 9, 50], [3, 4, 9]]⟩,
  ⟨[(0, 6)], 1, [32, 34], [[32, 34, 51]]⟩,
  ⟨[(0, 7)], 1, [8, 49], [[7, 8, 49]]⟩,
  ⟨[(6, 8)], 1, [33, 47], [[32, 33, 47]]⟩,
  ⟨[(6, 8)], 2, [52, 53], [[48, 49, 53], [47, 48, 52]]⟩,
  ⟨[(4, 9)], 1, [38, 39], [[38, 39, 62]]⟩,
  ⟨[(0, 10)], 2, [31, 35], [[35, 36, 38], [31, 34, 36]]⟩,
  ⟨[(0, 10)], 1, [37, 41], [[37, 39, 41]]⟩,
  ⟨[(3, 10)], 2, [40, 44], [[40, 41, 43], [43, 44, 64]]⟩,
  ⟨[(1, 10)], 2, [42], [[42, 44, 46]]⟩,
  ⟨[(6, 10)], 1, [29, 30], [[29, 30, 33]]⟩,
  ⟨[(8, 10)], 2, [25, 27], [[25, 26, 30], [26, 27, 52]]⟩,
  ⟨[], 1, [28, 55], [[27, 28, 55]]⟩,
  ⟨[], 1, [56, 65], [[55, 56, 65]]⟩,
  ⟨[(4, 13)], 2, [57, 63], [[54, 56, 63], [53, 54, 57]]⟩,
  ⟨[(4, 13)], 1, [21, 22], [[21, 22, 65]]⟩,
  ⟨[(11, 14)], 2, [20, 23], [[23, 24, 28], [20, 21, 24]]⟩,
  ⟨[(7, 13), (12, 14)], 2, [6, 12], [[6, 8, 11], [11, 12, 57]]⟩,
  ⟨[(4, 14)], 1, [16, 17], [[16, 17, 63]]⟩,
  ⟨[(4, 15)], 2, [10, 13], [[13, 14, 16], [10, 12, 14]]⟩,
  ⟨[(4, 14), (11, 15)], 2, [15, 18], [[18, 19, 22], [15, 17, 19]]⟩,
  ⟨[(0, 2), (1, 5), (2, 13), (3, 4), (4, 11), (5, 14), (6, 15), (8, 12), (9, 10), (10, 12), (11, 12), (12, 13)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 76850249, 143959113, 265, 17, 17760035913, 4169, 586843202633, 2401353, 140361, 4, 18866224014409],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38], [], [], [], [35], [], [], [], [30], [], [5], [], [], [3], [], [2, 3], [], [], [1], [], [], [0, 1], [], [8], [], [], [], [7, 8], [], [14], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 24, 25, 26, 27], [14, 16], [], [], [22], [], [21, 22], [], [], [20], [], [18, 20], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37], [17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 24, 25, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 24, 27], [27], [29, 30], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 24, 25, 26, 27, 28], [15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [0, 1, 2, 3, 4, 7, 8, 9, 10, 12, 13], [7, 8, 13], [0, 1, 7, 8, 9, 12, 13], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 24, 25, 26, 27, 28, 29, 30, 31], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32], [34, 35], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33], [21, 22, 23], [2, 3, 4], [18, 19, 20], [0, 1, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4661


open D4661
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
def x14 : Nat := expandRows gs (snapshot% (compressRows gs (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net x11)))))
theorem step14 : checkChunk gs net x14 3 x11 = true := by decide +kernel
theorem v14 : Verified gs net init 14 x14 :=
  chunk_verified (n:=3) good perm v11 step14
def x17 : Nat := expandRows gs (snapshot% (compressRows gs (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net x14)))))
theorem step17 : checkChunk gs net x17 3 x14 = true := by decide +kernel
theorem v17 : Verified gs net init 17 x17 :=
  chunk_verified (n:=3) good perm v14 step17
def x20 : Nat := expandRows gs (snapshot% (compressRows gs (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net x17)))))
theorem step20 : checkChunk gs net x20 3 x17 = true := by decide +kernel
theorem v20 : Verified gs net init 20 x20 :=
  chunk_verified (n:=3) good perm v17 step20
theorem step21 : checkChunk gs net (validMask gs) 1 x20 = true := by decide +kernel
theorem v21 : Verified gs net init 21 (validMask gs) :=
  chunk_verified (n:=1) good perm v20 step21
theorem result : Certified patch 21 := DFlat.Cache.certify LocalDB.valid program_ok routing v21
#print axioms result
end Bench.D4661
end
