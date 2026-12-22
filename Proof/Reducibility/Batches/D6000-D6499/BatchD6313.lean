import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D6313
namespace D6313
noncomputable def patch : Patch := ⟨17, 12, [(0, 1), (0, 16), (0, 17), (0, 18), (0, 24), (0, 28), (1, 2), (1, 24), (2, 3), (2, 23), (2, 24), (3, 4), (3, 22), (3, 23), (4, 5), (4, 22), (5, 6), (5, 21), (5, 22), (6, 7), (6, 21), (7, 8), (7, 20), (7, 21), (8, 9), (8, 20), (9, 10), (9, 19), (9, 20), (10, 11), (10, 19), (10, 25), (11, 12), (11, 25), (12, 13), (12, 25), (12, 26), (13, 14), (13, 26), (13, 27), (14, 15), (14, 27), (15, 16), (15, 27), (15, 28), (16, 28), (17, 18), (17, 19), (17, 20), (17, 21), (17, 22), (17, 23), (17, 24), (18, 19), (18, 25), (18, 26), (18, 27), (18, 28), (19, 20), (19, 25), (20, 21), (21, 22), (22, 23), (23, 24), (25, 26), (26, 27), (27, 28)]⟩
def events : List Event := [
  ⟨[], 0, [34, 36, 38], [[34, 36, 38]]⟩,
  ⟨[(1, 2)], 1, [35, 64], [[35, 36, 64]]⟩,
  ⟨[], 1, [54, 55], [[54, 55, 64]]⟩,
  ⟨[(1, 3)], 2, [39, 56], [[55, 56, 65], [38, 39, 65]]⟩,
  ⟨[], 1, [57, 66], [[56, 57, 66]]⟩,
  ⟨[(4, 5)], 1, [3, 5], [[3, 5, 57]]⟩,
  ⟨[], 1, [45], [[1, 5, 45]]⟩,
  ⟨[(4, 5)], 2, [42, 43], [[42, 44, 45], [43, 44, 66]]⟩,
  ⟨[(1, 6)], 1, [53, 59], [[53, 54, 59]]⟩,
  ⟨[(6, 7)], 1, [46, 47], [[46, 47, 53]]⟩,
  ⟨[], 1, [48, 58], [[47, 48, 58]]⟩,
  ⟨[], 1, [27, 28], [[27, 28, 58]]⟩,
  ⟨[(6, 10)], 2, [26, 31], [[26, 27, 30], [30, 31, 59]]⟩,
  ⟨[(1, 9), (3, 10)], 2, [37, 40], [[37, 39, 41], [40, 41, 43]]⟩,
  ⟨[(4, 9), (7, 10)], 2, [2], [[2, 3, 46]]⟩,
  ⟨[(2, 8), (3, 9)], 2, [29, 32], [[29, 31, 33], [32, 33, 35]]⟩,
  ⟨[(3, 9)], 1, [4, 52], [[2, 4, 52]]⟩,
  ⟨[], 1, [51, 63], [[51, 52, 63]]⟩,
  ⟨[(2, 11)], 1, [49, 60], [[48, 49, 60]]⟩,
  ⟨[(10, 12)], 2, [61, 62], [[50, 51, 62], [49, 50, 61]]⟩,
  ⟨[(9, 12)], 1, [0, 7], [[0, 4, 7]]⟩,
  ⟨[(2, 12)], 2, [6, 9], [[9, 10, 63], [6, 7, 10]]⟩,
  ⟨[(9, 12)], 2, [8, 12], [[12, 13, 62], [8, 9, 13]]⟩,
  ⟨[(10, 13)], 1, [22, 23], [[22, 23, 60]]⟩,
  ⟨[(6, 14)], 2, [21, 24], [[21, 22, 25], [24, 25, 28]]⟩,
  ⟨[(6, 14)], 1, [19, 20], [[19, 20, 23]]⟩,
  ⟨[(11, 14)], 2, [16, 18], [[16, 17, 20], [17, 18, 61]]⟩,
  ⟨[(10, 14)], 2, [11, 14], [[11, 12, 15], [14, 15, 18]]⟩,
  ⟨[(0, 2), (1, 9), (2, 12), (3, 14), (4, 15), (5, 10), (6, 11), (7, 13), (8, 11), (10, 11), (11, 14), (13, 15), (14, 15)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 8, 153700673, 4802881, 149825, 4417, 577, 16, 2234075457, 73637906753, 571854113089, 32],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38], [], [], [], [], [], [12], [], [], [11, 12], [], [], [9], [], [0], [], [], [0, 1], [], [2], [], [], [2, 4], [], [5], [], [], [5, 6], [], [23], [], [], [18], [], [18, 19], [], [], [38], [], [], [21], [], [21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 33, 34, 35, 36, 37, 38], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38], [20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 25, 26], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [0, 1, 3, 8, 9, 10, 11, 12, 13, 14, 16, 17], [8, 9, 10, 11, 12, 13, 16, 17], [10, 11, 12, 16, 17], [17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 23, 24, 25, 26, 27, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 36, 37], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 34, 35, 36, 37, 38], [32], [5, 6, 25], [23, 24], [2, 4, 7], [0, 1, 3], [8, 9], [10, 11, 12], [18, 19, 37], [35, 38], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 32, 33, 34, 35, 36, 37, 38]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D6313


open D6313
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
theorem step16 : checkChunk gs net (validMask gs) 2 x14 = true := by decide +kernel
theorem v16 : Verified gs net init 16 (validMask gs) :=
  chunk_verified (n:=2) good perm v14 step16
theorem result : Certified patch 16 := DFlat.Cache.certify LocalDB.valid program_ok routing v16
#print axioms result
end Bench.D6313
end
