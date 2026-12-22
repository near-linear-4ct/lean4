import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D4660
namespace D4660
noncomputable def patch : Patch := ⟨17, 12, [(0, 1), (0, 16), (0, 27), (1, 2), (1, 21), (1, 27), (2, 3), (2, 17), (2, 20), (2, 21), (3, 4), (3, 20), (4, 5), (4, 19), (4, 20), (4, 26), (5, 6), (5, 26), (6, 7), (6, 25), (6, 26), (7, 8), (7, 25), (8, 9), (8, 23), (8, 25), (9, 10), (9, 23), (10, 11), (10, 18), (10, 23), (11, 12), (11, 17), (11, 18), (11, 22), (12, 13), (12, 22), (13, 14), (13, 22), (13, 24), (14, 15), (14, 24), (15, 16), (15, 24), (15, 28), (16, 27), (16, 28), (17, 18), (17, 19), (17, 20), (17, 21), (17, 22), (18, 19), (18, 23), (19, 20), (19, 23), (19, 25), (19, 26), (21, 22), (21, 24), (21, 27), (21, 28), (22, 24), (23, 25), (24, 28), (25, 26), (27, 28)]⟩
def events : List Event := [
  ⟨[], 0, [32, 34, 51], [[32, 34, 51]]⟩,
  ⟨[(0, 2)], 1, [33, 47], [[32, 33, 47]]⟩,
  ⟨[], 1, [48, 52], [[47, 48, 52]]⟩,
  ⟨[(0, 4)], 1, [50, 58], [[50, 51, 58]]⟩,
  ⟨[(4, 5)], 1, [7, 9], [[7, 9, 50]]⟩,
  ⟨[(3, 6)], 2, [8, 54], [[7, 8, 49], [48, 49, 54]]⟩,
  ⟨[(1, 6)], 1, [31, 36], [[31, 34, 36]]⟩,
  ⟨[], 1, [35, 38], [[35, 36, 38]]⟩,
  ⟨[(4, 7)], 2, [39, 59], [[58, 59, 62], [38, 39, 62]]⟩,
  ⟨[(0, 8)], 1, [53, 55], [[52, 53, 55]]⟩,
  ⟨[(2, 9)], 2, [28, 30], [[29, 30, 53], [28, 29, 33]]⟩,
  ⟨[(0, 9)], 1, [61, 64], [[59, 61, 64]]⟩,
  ⟨[(9, 10)], 1, [60, 66], [[60, 61, 66]]⟩,
  ⟨[], 1, [45, 46], [[45, 46, 66]]⟩,
  ⟨[(9, 11)], 2, [42, 43], [[43, 44, 64], [42, 44, 46]]⟩,
  ⟨[(3, 11), (10, 12)], 2, [3, 5], [[4, 5, 60], [3, 4, 9]]⟩,
  ⟨[(7, 11), (10, 12)], 2, [37, 40], [[40, 41, 43], [37, 39, 41]]⟩,
  ⟨[(1, 12)], 1, [13, 14], [[13, 14, 54]]⟩,
  ⟨[(5, 12)], 2, [6, 10], [[10, 11, 14], [6, 8, 11]]⟩,
  ⟨[(5, 13)], 1, [15, 57], [[13, 15, 57]]⟩,
  ⟨[(2, 13)], 2, [63, 65], [[56, 57, 65], [55, 56, 63]]⟩,
  ⟨[(9, 14)], 1, [2], [[1, 2, 45]]⟩,
  ⟨[(10, 13)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(0, 13)], 1, [26, 27], [[26, 27, 30]]⟩,
  ⟨[(10, 13)], 2, [23, 25], [[23, 24, 27], [24, 25, 63]]⟩,
  ⟨[(2, 14)], 1, [12, 17], [[12, 15, 17]]⟩,
  ⟨[(9, 14)], 2, [16, 19], [[19, 20, 65], [16, 17, 20]]⟩,
  ⟨[(2, 14)], 2, [18, 21], [[21, 22, 25], [18, 19, 22]]⟩,
  ⟨[(1, 7), (2, 12), (3, 5), (4, 9), (5, 12), (6, 14), (7, 15), (8, 13), (9, 10), (10, 13), (11, 14), (12, 13), (13, 14), (14, 15)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 614798409, 9289, 265, 17, 17526232137, 19207241, 586609398857, 595017, 33865, 4, 18865990210633],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38], [], [], [], [8], [], [], [], [19], [], [14], [], [], [13, 14], [], [], [4], [], [], [3, 4], [], [1], [], [], [0, 1], [], [5], [], [], [5, 7], [], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 25, 26, 27, 32, 33, 36, 37], [26], [], [], [31], [], [30, 31], [], [], [17], [], [16, 17], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38], [21], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 25, 27, 32, 33, 36], [13, 14, 15, 32, 33], [32], [19, 34], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 25, 26, 27, 32, 33, 36, 37, 38], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 25, 27], [5, 7, 25], [13, 14, 15], [0, 1, 2, 3, 4, 6, 10, 11, 12], [2, 3, 4, 10, 12], [12], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 19, 25, 26, 27, 32, 33, 34, 35, 36, 37, 38], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 19, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38], [8, 18], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38], [29, 30, 31], [0, 1, 6], [16, 17, 20], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4660


open D4660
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
theorem step20 : checkChunk gs net (validMask gs) 3 x17 = true := by decide +kernel
theorem v20 : Verified gs net init 20 (validMask gs) :=
  chunk_verified (n:=3) good perm v17 step20
theorem result : Certified patch 20 := DFlat.Cache.certify LocalDB.valid program_ok routing v20
#print axioms result
end Bench.D4660
end
