import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D4662
namespace D4662
noncomputable def patch : Patch := ⟨17, 12, [(0, 1), (0, 16), (0, 27), (1, 2), (1, 24), (1, 27), (2, 3), (2, 24), (3, 4), (3, 21), (3, 24), (4, 5), (4, 21), (5, 6), (5, 17), (5, 20), (5, 21), (6, 7), (6, 20), (6, 26), (7, 8), (7, 26), (8, 9), (8, 25), (8, 26), (9, 10), (9, 25), (10, 11), (10, 23), (10, 25), (11, 12), (11, 19), (11, 23), (12, 13), (12, 17), (12, 18), (12, 19), (13, 14), (13, 18), (14, 15), (14, 18), (14, 22), (14, 28), (15, 16), (15, 28), (16, 27), (16, 28), (17, 18), (17, 19), (17, 20), (17, 21), (17, 22), (18, 22), (19, 20), (19, 23), (20, 23), (20, 25), (20, 26), (21, 22), (21, 24), (22, 24), (22, 27), (22, 28), (23, 25), (24, 27), (25, 26), (27, 28)]⟩
def events : List Event := [
  ⟨[], 0, [41, 42, 62], [[41, 42, 62]]⟩,
  ⟨[(0, 2)], 1, [40, 52], [[40, 41, 52]]⟩,
  ⟨[(0, 3)], 1, [61, 66], [[61, 62, 66]]⟩,
  ⟨[(0, 4)], 1, [47, 51], [[47, 51, 52]]⟩,
  ⟨[], 1, [50, 58], [[50, 51, 58]]⟩,
  ⟨[(3, 5)], 2, [59, 64], [[60, 61, 64], [58, 59, 60]]⟩,
  ⟨[(2, 6)], 1, [37, 38], [[37, 38, 40]]⟩,
  ⟨[(4, 6)], 2, [33, 34], [[33, 35, 38], [34, 35, 47]]⟩,
  ⟨[], 1, [36, 48], [[34, 36, 48]]⟩,
  ⟨[], 1, [49, 53], [[48, 49, 53]]⟩,
  ⟨[(3, 9)], 2, [15, 16], [[14, 15, 49], [14, 16, 50]]⟩,
  ⟨[(3, 9)], 1, [54, 55], [[53, 54, 55]]⟩,
  ⟨[(7, 10)], 2, [30, 32], [[31, 32, 54], [30, 31, 36]]⟩,
  ⟨[(0, 10)], 1, [45, 46], [[45, 46, 66]]⟩,
  ⟨[(10, 11)], 1, [2], [[1, 2, 45]]⟩,
  ⟨[(2, 10)], 2, [0, 4], [[0, 2, 5], [4, 5, 64]]⟩,
  ⟨[(1, 10), (2, 11)], 2, [39, 43], [[39, 42, 44], [43, 44, 46]]⟩,
  ⟨[(5, 11)], 1, [9, 10], [[9, 10, 59]]⟩,
  ⟨[(2, 11)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(0, 12)], 1, [27, 28], [[27, 28, 32]]⟩,
  ⟨[(7, 12)], 2, [29, 56], [[55, 56, 63], [28, 29, 63]]⟩,
  ⟨[(2, 12), (3, 13)], 2, [8, 11], [[8, 9, 12], [11, 12, 16]]⟩,
  ⟨[(3, 13)], 1, [57, 65], [[56, 57, 65]]⟩,
  ⟨[(8, 14)], 2, [13, 19], [[18, 19, 57], [13, 15, 18]]⟩,
  ⟨[(8, 14)], 1, [23, 24], [[23, 24, 65]]⟩,
  ⟨[(2, 15)], 2, [22, 25], [[25, 26, 29], [22, 23, 26]]⟩,
  ⟨[(2, 14), (8, 15)], 2, [17, 20], [[20, 21, 24], [17, 19, 21]]⟩,
  ⟨[(0, 1), (1, 11), (2, 11), (3, 12), (4, 12), (5, 13), (6, 14), (7, 15), (8, 11), (9, 11), (10, 15), (12, 14), (13, 14), (14, 15)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18761, 35606636873, 2320640329, 35145, 585, 2346299042121, 307374409, 17, 9578825, 534857, 4, 4545322297673],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38], [], [], [], [18], [], [14], [], [], [13, 14], [], [8], [], [], [], [8, 9], [], [6], [], [], [1], [], [], [0, 1], [], [3], [], [], [2, 3], [], [], [12], [], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 22, 23, 24, 25, 27, 28], [], [23], [], [29], [], [29, 31], [], [], [], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38], [16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 22, 23, 24, 25, 27, 28, 30], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 22, 24, 25, 27], [25], [8, 9, 26], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 22, 23, 24, 25, 27, 28, 29, 30, 31, 35, 37], [29, 31, 37], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 22, 24], [12, 22], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11], [0, 1, 4, 5, 6, 7], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 37], [13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37], [38], [2, 3, 11], [18, 19], [0, 1, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4662


open D4662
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
theorem step17 : checkChunk gs net (validMask gs) 3 x14 = true := by decide +kernel
theorem v17 : Verified gs net init 17 (validMask gs) :=
  chunk_verified (n:=3) good perm v14 step17
theorem result : Certified patch 17 := DFlat.Cache.certify LocalDB.valid program_ok routing v17
#print axioms result
end Bench.D4662
end
