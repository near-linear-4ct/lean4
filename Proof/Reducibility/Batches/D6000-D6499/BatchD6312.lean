import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D6312
namespace D6312
noncomputable def patch : Patch := ⟨17, 12, [(0, 1), (0, 16), (0, 17), (0, 18), (0, 24), (0, 27), (1, 2), (1, 24), (2, 3), (2, 23), (2, 24), (3, 4), (3, 22), (3, 23), (4, 5), (4, 22), (5, 6), (5, 21), (5, 22), (6, 7), (6, 21), (7, 8), (7, 20), (7, 21), (8, 9), (8, 20), (9, 10), (9, 19), (9, 20), (10, 11), (10, 19), (10, 25), (11, 12), (11, 25), (12, 13), (12, 25), (12, 28), (13, 14), (13, 28), (14, 15), (14, 26), (14, 28), (15, 16), (15, 26), (15, 27), (16, 27), (17, 18), (17, 19), (17, 20), (17, 21), (17, 22), (17, 23), (17, 24), (18, 19), (18, 25), (18, 26), (18, 27), (18, 28), (19, 20), (19, 25), (20, 21), (21, 22), (22, 23), (23, 24), (25, 28), (26, 27), (26, 28)]⟩
def events : List Event := [
  ⟨[], 0, [40, 41, 66], [[40, 41, 66]]⟩,
  ⟨[(0, 2)], 1, [39, 43], [[39, 40, 43]]⟩,
  ⟨[], 1, [44, 65], [[43, 44, 65]]⟩,
  ⟨[(0, 3)], 2, [56, 57], [[55, 56, 65], [55, 57, 66]]⟩,
  ⟨[(1, 4)], 1, [37, 38], [[37, 38, 41]]⟩,
  ⟨[], 1, [34, 36], [[34, 36, 38]]⟩,
  ⟨[(1, 5)], 2, [35, 54], [[35, 36, 64], [54, 57, 64]]⟩,
  ⟨[(3, 6)], 1, [3, 5], [[3, 5, 56]]⟩,
  ⟨[(6, 7)], 1, [2, 46], [[2, 3, 46]]⟩,
  ⟨[(3, 7)], 2, [47, 59], [[46, 47, 53], [53, 54, 59]]⟩,
  ⟨[(7, 8)], 1, [48, 58], [[47, 48, 58]]⟩,
  ⟨[], 1, [27, 28], [[27, 28, 58]]⟩,
  ⟨[(7, 10)], 2, [26, 31], [[26, 27, 30], [30, 31, 59]]⟩,
  ⟨[(8, 10)], 1, [49, 60], [[48, 49, 60]]⟩,
  ⟨[(10, 11)], 1, [50, 61], [[49, 50, 61]]⟩,
  ⟨[(3, 12)], 1, [4, 52], [[2, 4, 52]]⟩,
  ⟨[(11, 12)], 2, [62, 63], [[51, 52, 63], [50, 51, 62]]⟩,
  ⟨[(6, 13)], 1, [45], [[1, 5, 45]]⟩,
  ⟨[(0, 12)], 2, [42], [[42, 44, 45]]⟩,
  ⟨[(0, 12)], 1, [12, 13], [[12, 13, 62]]⟩,
  ⟨[(6, 12)], 2, [8, 10], [[9, 10, 63], [8, 9, 13]]⟩,
  ⟨[(11, 12)], 2, [0, 6], [[0, 4, 7], [6, 7, 10]]⟩,
  ⟨[(5, 12), (8, 13)], 2, [29, 32], [[29, 31, 33], [32, 33, 35]]⟩,
  ⟨[(6, 13)], 1, [11, 15], [[11, 12, 15]]⟩,
  ⟨[(3, 13)], 2, [14, 17], [[14, 15, 18], [17, 18, 61]]⟩,
  ⟨[(10, 14)], 1, [22, 23], [[22, 23, 60]]⟩,
  ⟨[(7, 15)], 2, [21, 24], [[21, 22, 25], [24, 25, 28]]⟩,
  ⟨[(7, 14), (10, 15)], 2, [16, 19], [[16, 17, 20], [19, 20, 23]]⟩,
  ⟨[(0, 5), (1, 8), (2, 11), (4, 13), (5, 14), (6, 15), (8, 10), (10, 12), (11, 15), (14, 15)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 8, 153700673, 4802881, 149825, 4417, 577, 16, 2234075457, 1259048880449, 32, 73637906753],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38], [], [], [], [], [], [10], [], [], [10, 11], [], [], [13], [], [7], [], [], [5, 7], [], [0], [], [], [0, 1], [], [2], [], [], [2, 3], [], [22], [], [], [8], [], [8, 9], [], [], [32], [], [], [32, 33], [], [37], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38], [28], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 24, 25], [0, 1, 4, 5, 6, 7, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21], [5, 6, 7, 10, 11, 12, 13, 14, 17, 18, 19, 20], [10, 11, 12, 13, 14, 17, 18, 19], [10, 11, 12, 17, 19], [19], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 24, 25, 26, 28], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 35, 38], [29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31], [2, 3, 24], [22, 23], [0, 1, 4], [5, 6, 7], [13, 14], [10, 11, 12], [8, 9, 30], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38], [32, 33, 38]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D6312


open D6312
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
end Bench.D6312
end
