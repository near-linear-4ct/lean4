import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D4717
namespace D4717
noncomputable def patch : Patch := ⟨17, 13, [(0, 1), (0, 16), (0, 20), (0, 23), (1, 2), (1, 23), (2, 3), (2, 19), (2, 23), (2, 27), (3, 4), (3, 27), (4, 5), (4, 26), (4, 27), (5, 6), (5, 26), (6, 7), (6, 25), (6, 26), (7, 8), (7, 25), (8, 9), (8, 18), (8, 25), (8, 28), (9, 10), (9, 28), (9, 29), (10, 11), (10, 29), (11, 12), (11, 17), (11, 22), (11, 29), (12, 13), (12, 22), (13, 14), (13, 22), (13, 24), (14, 15), (14, 24), (15, 16), (15, 21), (15, 24), (16, 20), (16, 21), (17, 18), (17, 21), (17, 22), (17, 24), (17, 28), (17, 29), (18, 19), (18, 20), (18, 21), (18, 25), (18, 28), (19, 20), (19, 23), (19, 25), (19, 26), (19, 27), (20, 21), (20, 23), (21, 24), (22, 24), (25, 26), (26, 27), (28, 29)]⟩
def events : List Event := [
  ⟨[], 0, [53, 56, 60], [[53, 56, 60]]⟩,
  ⟨[(0, 2)], 1, [54, 58], [[53, 54, 58]]⟩,
  ⟨[(2, 3)], 1, [55, 63], [[54, 55, 63]]⟩,
  ⟨[(3, 4)], 1, [47, 48], [[47, 48, 55]]⟩,
  ⟨[(4, 5)], 1, [51, 57], [[47, 51, 57]]⟩,
  ⟨[(1, 5)], 2, [24, 25], [[23, 25, 57], [23, 24, 56]]⟩,
  ⟨[], 1, [22, 27], [[22, 25, 27]]⟩,
  ⟨[(1, 6)], 2, [28, 52], [[27, 28, 69], [51, 52, 69]]⟩,
  ⟨[(2, 7)], 1, [59, 64], [[58, 59, 64]]⟩,
  ⟨[], 1, [2, 3], [[2, 3, 64]]⟩,
  ⟨[(8, 9)], 1, [45], [[1, 2, 45]]⟩,
  ⟨[(3, 8)], 2, [46], [[45, 46, 63]]⟩,
  ⟨[(3, 8)], 1, [0, 5], [[0, 3, 5]]⟩,
  ⟨[(7, 8)], 2, [4, 7], [[4, 5, 8], [7, 8, 59]]⟩,
  ⟨[], 1, [9, 62], [[7, 9, 62]]⟩,
  ⟨[(0, 9)], 2, [67, 68], [[61, 62, 68], [60, 61, 67]]⟩,
  ⟨[(3, 10)], 1, [42, 43], [[42, 43, 46]]⟩,
  ⟨[(4, 10)], 2, [44, 50], [[43, 44, 65], [48, 50, 65]]⟩,
  ⟨[(10, 11)], 1, [40, 41], [[40, 41, 44]]⟩,
  ⟨[(10, 12)], 1, [49, 66], [[49, 50, 66]]⟩,
  ⟨[(10, 12)], 2, [37, 38], [[37, 39, 41], [38, 39, 66]]⟩,
  ⟨[(2, 12), (10, 13)], 2, [33, 34], [[32, 33, 49], [32, 34, 52]]⟩,
  ⟨[(9, 13)], 1, [18, 19], [[18, 19, 67]]⟩,
  ⟨[(5, 14)], 2, [17, 20], [[17, 18, 21], [20, 21, 24]]⟩,
  ⟨[(10, 13), (12, 14)], 2, [31, 35], [[31, 33, 36], [35, 36, 38]]⟩,
  ⟨[(6, 13), (9, 14)], 2, [26, 29], [[26, 28, 30], [29, 30, 34]]⟩,
  ⟨[(5, 14)], 1, [15, 16], [[15, 16, 19]]⟩,
  ⟨[(3, 14)], 2, [12, 14], [[12, 13, 16], [13, 14, 68]]⟩,
  ⟨[(0, 14)], 2, [6, 10], [[6, 9, 11], [10, 11, 14]]⟩,
  ⟨[(0, 7), (1, 8), (2, 14), (3, 15), (4, 7), (5, 15), (6, 10), (7, 12), (9, 13), (10, 15), (11, 15), (12, 13), (13, 14), (14, 15)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4904358993, 9606225, 145, 4, 10070160217169, 9199326289, 8, 586872427601, 300113, 9297, 529, 34772049, 273847377],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [], [], [], [26], [], [], [24, 26], [], [], [0], [], [], [0, 1], [], [2], [], [], [2, 4], [], [9], [], [], [9, 10], [], [], [33], [], [], [5], [], [], [], [5, 6], [], [7], [], [7, 8], [], [], [14], [], [], [14, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [20], [5, 6, 13, 31, 32, 33, 34, 36], [7, 8, 12, 14, 15, 16, 17, 18, 19], [12], [7, 8, 12, 15, 16], [5, 6, 13, 31, 32, 33], [5, 6, 13], [0, 1, 2, 3, 4, 9, 10, 11, 21, 22, 23, 35, 40], [0, 1, 2, 3, 4, 9, 10, 11, 21, 22, 23, 24, 25, 26, 29, 30, 35, 39, 40], [5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 18, 19, 31, 32, 33, 34, 36, 37], [9, 10, 35], [34], [24, 25, 26, 29, 30], [24, 25, 26], [0, 1, 2, 3, 4, 11, 21, 22, 23], [0, 1, 3, 21, 23], [23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [29], [14, 17, 18], [7, 8, 15], [2, 4, 11], [0, 1, 3], [31, 33]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4717


open D4717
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
end Bench.D4717
end
