import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D4692
namespace D4692
noncomputable def patch : Patch := ⟨17, 11, [(0, 1), (0, 16), (0, 24), (1, 2), (1, 21), (1, 24), (2, 3), (2, 21), (3, 4), (3, 17), (3, 21), (4, 5), (4, 17), (4, 20), (5, 6), (5, 20), (6, 7), (6, 20), (6, 23), (7, 8), (7, 23), (8, 9), (8, 23), (8, 26), (9, 10), (9, 26), (10, 11), (10, 25), (10, 26), (11, 12), (11, 25), (12, 13), (12, 18), (12, 19), (12, 25), (13, 14), (13, 18), (13, 22), (14, 15), (14, 22), (14, 27), (15, 16), (15, 27), (16, 24), (16, 27), (17, 18), (17, 19), (17, 20), (17, 21), (17, 22), (18, 19), (18, 22), (19, 20), (19, 23), (19, 25), (19, 26), (20, 23), (21, 22), (21, 24), (22, 24), (22, 27), (23, 26), (24, 27), (25, 26)]⟩
def events : List Event := [
  ⟨[], 0, [32, 33, 50], [[32, 33, 50]]⟩,
  ⟨[(1, 2)], 1, [34, 54], [[33, 34, 54]]⟩,
  ⟨[(1, 3)], 1, [45, 46], [[45, 46, 50]]⟩,
  ⟨[], 1, [47, 52], [[46, 47, 52]]⟩,
  ⟨[(1, 5)], 1, [55, 63], [[54, 55, 63]]⟩,
  ⟨[(1, 6)], 2, [56, 61], [[53, 55, 61], [52, 53, 56]]⟩,
  ⟨[(3, 6)], 1, [49, 51], [[45, 49, 51]]⟩,
  ⟨[(6, 7)], 1, [48, 57], [[48, 49, 57]]⟩,
  ⟨[(7, 8)], 1, [9, 10], [[9, 10, 48]]⟩,
  ⟨[(4, 9)], 2, [8, 13], [[12, 13, 47], [8, 9, 12]]⟩,
  ⟨[(1, 9)], 1, [27, 28], [[27, 28, 63]]⟩,
  ⟨[(2, 10)], 2, [26, 29], [[29, 30, 34], [26, 27, 30]]⟩,
  ⟨[(7, 10)], 1, [58, 59], [[57, 58, 59]]⟩,
  ⟨[], 1, [60, 62], [[59, 60, 62]]⟩,
  ⟨[(6, 12)], 1, [36, 37], [[36, 37, 51]]⟩,
  ⟨[(11, 12)], 2, [35, 40], [[35, 37, 39], [39, 40, 60]]⟩,
  ⟨[(10, 13)], 1, [4, 5], [[4, 5, 58]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [43], [[1, 2, 43]]⟩,
  ⟨[(6, 14)], 2, [44], [[43, 44, 62]]⟩,
  ⟨[(10, 13)], 2, [38, 41], [[41, 42, 44], [38, 40, 42]]⟩,
  ⟨[(0, 13), (11, 14)], 2, [31], [[31, 32, 36]]⟩,
  ⟨[(4, 12), (10, 13)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(1, 13)], 1, [11, 15], [[11, 13, 15]]⟩,
  ⟨[(5, 13)], 2, [14, 18], [[14, 15, 17], [17, 18, 56]]⟩,
  ⟨[], 1, [16, 20], [[16, 18, 20]]⟩,
  ⟨[(3, 14)], 2, [19, 23], [[22, 23, 61], [19, 20, 22]]⟩,
  ⟨[(2, 14)], 2, [21, 24], [[24, 25, 28], [21, 23, 25]]⟩,
  ⟨[(0, 6), (1, 12), (2, 12), (3, 8), (4, 5), (5, 13), (6, 8), (7, 12), (8, 14), (9, 15), (10, 15), (11, 12), (12, 15)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 4918430025, 9213397321, 8521, 17, 140209899849, 280905, 4, 153700681, 8997193, 1136642312521],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], [], [], [], [15], [], [9], [], [], [8, 9], [], [26], [], [], [7], [], [5, 7], [], [], [4], [], [3, 4], [], [], [1], [], [], [0, 1], [], [23], [], [], [], [22, 23], [], [10], [], [], [17], [], [], [12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], [11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 22, 23, 24, 25, 26, 30, 31, 32, 33, 34, 35, 36], [0, 1, 2, 3, 4, 5, 6, 7, 22, 23, 24, 25, 26, 30, 31, 32, 33, 35], [25, 26], [8, 9, 27], [0, 1, 2, 3, 4, 5, 6, 7, 10, 19, 22, 23, 24, 25, 26, 29, 30, 31, 32, 33, 34, 35, 36], [36], [10, 19], [0, 1, 2, 3, 4, 5, 6, 7, 22, 23, 24, 30, 31, 32, 35], [0, 1, 2, 3, 4, 22, 23, 24, 30, 32, 35], [22, 23, 35], [0, 1, 22, 23, 24, 32, 35], [5, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 19, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], [15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], [17, 18], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], [0, 1, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4692


open D4692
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
def x23 : Nat := expandRows gs (snapshot% (compressRows gs (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net x20)))))
theorem step23 : checkChunk gs net x23 3 x20 = true := by decide +kernel
theorem v23 : Verified gs net init 23 x23 :=
  chunk_verified (n:=3) good perm v20 step23
theorem step24 : checkChunk gs net (validMask gs) 1 x23 = true := by decide +kernel
theorem v24 : Verified gs net init 24 (validMask gs) :=
  chunk_verified (n:=1) good perm v23 step24
theorem result : Certified patch 24 := DFlat.Cache.certify LocalDB.valid program_ok routing v24
#print axioms result
end Bench.D4692
end
