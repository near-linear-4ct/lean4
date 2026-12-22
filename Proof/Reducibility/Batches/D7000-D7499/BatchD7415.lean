import Routes12
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D7415
namespace D7415
noncomputable def patch : Patch := ⟨12, 11, [(0, 1), (0, 11), (0, 12), (0, 17), (1, 2), (1, 12), (2, 3), (2, 12), (2, 22), (3, 4), (3, 22), (4, 5), (4, 20), (4, 22), (5, 6), (5, 20), (5, 21), (6, 7), (6, 21), (7, 8), (7, 19), (7, 21), (8, 9), (8, 13), (8, 15), (8, 19), (9, 10), (9, 15), (9, 16), (10, 11), (10, 16), (10, 17), (11, 17), (12, 13), (12, 14), (12, 17), (12, 18), (12, 20), (12, 22), (13, 14), (13, 15), (13, 18), (13, 19), (14, 15), (14, 16), (14, 17), (15, 16), (16, 17), (18, 19), (18, 20), (18, 21), (19, 21), (20, 21), (20, 22)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [36, 37, 49], [[36, 37, 49]]⟩,
  ⟨[], 1, [50, 52], [[49, 50, 52]]⟩,
  ⟨[(0, 3)], 1, [33, 41], [[33, 36, 41]]⟩,
  ⟨[(2, 3)], 2, [42, 51], [[41, 42, 48], [48, 50, 51]]⟩,
  ⟨[(2, 4)], 1, [34, 39], [[33, 34, 39]]⟩,
  ⟨[], 1, [40, 43], [[39, 40, 43]]⟩,
  ⟨[], 1, [44, 46], [[43, 44, 46]]⟩,
  ⟨[(4, 7)], 2, [35, 47], [[34, 35, 45], [44, 45, 47]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 47]]⟩,
  ⟨[(4, 8)], 2, [26, 27], [[27, 28, 46], [26, 28, 30]]⟩,
  ⟨[(5, 7)], 2, [22, 23], [[22, 24, 27], [23, 24, 40]]⟩,
  ⟨[(3, 7)], 2, [25], [[23, 25, 42]]⟩,
  ⟨[(4, 7)], 1, [29, 32], [[29, 31, 32]]⟩,
  ⟨[], 1, [3], [[1, 3, 32]]⟩,
  ⟨[(6, 7)], 2, [2], [[2, 3, 35]]⟩,
  ⟨[(1, 7)], 1, [38, 53], [[37, 38, 53]]⟩,
  ⟨[(7, 8)], 1, [7, 8], [[7, 8, 38]]⟩,
  ⟨[(1, 9)], 2, [0, 4], [[4, 5, 7], [0, 2, 5]]⟩,
  ⟨[(2, 8), (4, 9)], 2, [19, 21], [[20, 21, 51], [19, 20, 25]]⟩,
  ⟨[(7, 9)], 1, [12, 13], [[12, 13, 53]]⟩,
  ⟨[(1, 9)], 2, [6, 9], [[9, 10, 13], [6, 8, 10]]⟩,
  ⟨[(0, 9), (1, 10)], 2, [11, 16], [[15, 16, 52], [11, 12, 15]]⟩,
  ⟨[(7, 9)], 2, [14, 17], [[14, 16, 18], [17, 18, 21]]⟩,
  ⟨[(0, 2), (1, 4), (3, 4), (4, 7), (5, 9), (6, 10), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 9062993, 17179869188, 17451601, 273304145, 8, 68719476740, 1198673, 4689, 68177, 273],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [], [], [], [10], [], [9, 10], [], [], [5], [], [], [4, 5], [], [3], [], [], [0], [], [], [0, 1], [], [], [], [8], [], [17], [], [], [20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 27, 28, 29, 30, 31], [], [13], [], [4, 5, 6, 9, 10, 11, 12], [9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 26, 27, 28, 29, 30, 31], [18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 27, 28, 30, 31], [8, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 18, 25, 26, 27, 28, 29, 30, 31], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 24, 25, 26, 27, 28, 29, 30, 31], [13, 22], [17, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 28, 30, 31], [4, 5, 6, 9, 10, 11, 12, 31], [2, 3, 4, 5, 6, 9, 10, 11, 12, 30, 31], [0, 1, 7], [2, 3], [4, 5, 6]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7415


open D7415
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
theorem step5 : checkChunk gs net (validMask gs) 5 init = true := by decide +kernel
theorem v5 : Verified gs net init 5 (validMask gs) :=
  chunk_verified (n:=5) good perm v0 step5
theorem result : Certified patch 5 := DFlat.Cache.certify LocalDB.valid program_ok routing v5
#print axioms result
end Bench.D7415
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D7256
namespace D7256
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 14), (1, 2), (1, 12), (1, 14), (2, 3), (2, 12), (3, 4), (3, 12), (3, 15), (4, 5), (4, 15), (5, 6), (5, 15), (5, 16), (6, 7), (6, 16), (6, 17), (6, 20), (7, 8), (7, 20), (8, 9), (8, 19), (8, 20), (9, 10), (9, 18), (9, 19), (10, 11), (10, 13), (10, 18), (11, 13), (11, 14), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 18), (15, 16), (16, 17), (17, 18), (17, 19), (17, 20), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [29, 30, 40], [[29, 30, 40]]⟩,
  ⟨[], 1, [33, 38], [[33, 38, 40]]⟩,
  ⟨[(2, 3)], 1, [34, 39], [[33, 34, 39]]⟩,
  ⟨[(0, 3)], 2, [28, 32], [[28, 29, 31], [31, 32, 39]]⟩,
  ⟨[(1, 4)], 1, [25, 26], [[25, 26, 30]]⟩,
  ⟨[], 1, [27, 46], [[26, 27, 46]]⟩,
  ⟨[(2, 5)], 2, [37, 44], [[43, 44, 46], [37, 38, 43]]⟩,
  ⟨[], 1, [45, 47], [[44, 45, 47]]⟩,
  ⟨[(5, 7)], 1, [36, 42], [[36, 37, 42]]⟩,
  ⟨[(6, 7)], 2, [17, 19], [[18, 19, 45], [17, 18, 42]]⟩,
  ⟨[(7, 8)], 1, [13, 15], [[13, 15, 17]]⟩,
  ⟨[(6, 8)], 2, [14, 35], [[35, 36, 41], [14, 15, 41]]⟩,
  ⟨[(2, 8), (5, 9)], 2, [22, 24], [[22, 23, 27], [23, 24, 47]]⟩,
  ⟨[(7, 8)], 2, [16, 20], [[16, 19, 21], [20, 21, 24]]⟩,
  ⟨[(1, 9)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(0, 8)], 2, [0, 4], [[4, 5, 34], [0, 2, 5]]⟩,
  ⟨[(2, 9)], 1, [11, 12], [[11, 12, 14]]⟩,
  ⟨[(5, 9)], 2, [8, 9], [[8, 10, 12], [9, 10, 35]]⟩,
  ⟨[(2, 9)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(0, 8), (1, 9), (2, 10), (3, 10), (4, 5), (5, 6), (6, 8), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 575744329, 4, 1097, 35145, 272713, 72427849, 9513289, 534857],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [6], [], [1], [], [0, 1], [], [], [2], [], [2, 4], [], [], [14], [], [], [], [8], [], [], [8, 9], [], [], [10], [], [], [22], [23], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 26, 27], [5, 6], [0, 1, 3], [0, 1, 2, 3, 4, 12, 13], [0, 1, 2, 3, 4, 12, 13, 14, 16, 17], [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27], [22, 27], [2, 4, 13], [14, 16], [8, 9, 10, 11, 15, 18, 19, 21], [8, 9, 11, 15, 18], [15], [10, 21], [8, 9, 11]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7256


open D7256
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
theorem step9 : checkChunk gs net (validMask gs) 9 init = true := by decide +kernel
theorem v9 : Verified gs net init 9 (validMask gs) :=
  chunk_verified (n:=9) good perm v0 step9
theorem result : Certified patch 9 := DFlat.Cache.certify LocalDB.valid program_ok routing v9
#print axioms result
end Bench.D7256
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D5153
namespace D5153
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 15), (1, 18), (2, 3), (2, 14), (2, 15), (3, 4), (3, 13), (3, 14), (4, 5), (4, 13), (5, 6), (5, 12), (5, 13), (6, 7), (6, 12), (7, 8), (7, 12), (7, 17), (8, 9), (8, 17), (9, 10), (9, 17), (9, 19), (10, 11), (10, 19), (11, 18), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (14, 15), (15, 16), (15, 18), (16, 17), (16, 18), (16, 19), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [41, 42, 44], [[41, 42, 44]]⟩,
  ⟨[(0, 2)], 1, [38, 39], [[38, 39, 41]]⟩,
  ⟨[(1, 3)], 1, [40, 43], [[40, 42, 43]]⟩,
  ⟨[(2, 4)], 2, [33, 35], [[34, 35, 40], [33, 34, 38]]⟩,
  ⟨[(0, 4)], 1, [29, 30], [[29, 30, 44]]⟩,
  ⟨[(2, 5)], 1, [25, 26], [[25, 26, 43]]⟩,
  ⟨[(2, 5)], 2, [24, 27], [[27, 28, 30], [24, 26, 28]]⟩,
  ⟨[(4, 6)], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(1, 5)], 2, [0, 4], [[4, 5, 39], [0, 2, 5]]⟩,
  ⟨[], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(3, 6)], 2, [7, 32], [[7, 8, 37], [32, 33, 37]]⟩,
  ⟨[(6, 7)], 1, [6, 11], [[6, 7, 11]]⟩,
  ⟨[(6, 7)], 2, [10, 31], [[10, 11, 36], [31, 32, 36]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 31]]⟩,
  ⟨[(7, 8)], 2, [9, 12], [[12, 13, 16], [9, 10, 13]]⟩,
  ⟨[(2, 9)], 1, [22, 23], [[22, 23, 25]]⟩,
  ⟨[(0, 9)], 2, [19, 20], [[19, 21, 23], [20, 21, 35]]⟩,
  ⟨[(7, 9)], 2, [14, 17], [[17, 18, 20], [14, 15, 18]]⟩,
  ⟨[(0, 5), (1, 3), (2, 6), (3, 8), (4, 6), (5, 9), (6, 10), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[37449, 1097, 137, 17, 17179906633, 2249289, 4, 71979593],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [15], [], [], [13], [], [], [10], [], [6], [], [], [5, 6], [], [1], [], [0, 1], [], [], [2], [], [2, 4], [], [], [18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25], [17, 18], [5, 6, 7], [5, 6, 7, 8, 9, 10], [5, 6, 7, 8, 9, 10, 11, 12, 13], [], [0, 1, 3], [8, 10], [11, 13], [5, 6, 7, 8, 9, 10, 11, 12, 13, 22], [14, 15], [0, 1, 3, 21], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 22, 24], [0, 1, 2, 3, 4, 19, 21, 23], [2, 4, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 21, 22, 23, 24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5153


open D5153
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
theorem step11 : checkChunk gs net (validMask gs) 11 init = true := by decide +kernel
theorem v11 : Verified gs net init 11 (validMask gs) :=
  chunk_verified (n:=11) good perm v0 step11
theorem result : Certified patch 11 := DFlat.Cache.certify LocalDB.valid program_ok routing v11
#print axioms result
end Bench.D5153
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D8026
namespace D8026
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 18), (0, 19), (1, 2), (1, 19), (2, 3), (2, 12), (2, 19), (3, 4), (3, 12), (4, 5), (4, 12), (4, 13), (5, 6), (5, 13), (6, 7), (6, 13), (6, 14), (7, 8), (7, 14), (7, 15), (8, 9), (8, 15), (8, 16), (9, 10), (9, 16), (10, 11), (10, 16), (10, 17), (11, 17), (11, 18), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (13, 14), (14, 15), (15, 16), (16, 17), (17, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [20, 21, 40], [[20, 21, 40]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 40]]⟩,
  ⟨[], 1, [35, 41], [[34, 35, 41]]⟩,
  ⟨[(1, 3)], 2, [19, 24], [[23, 24, 41], [19, 21, 23]]⟩,
  ⟨[(1, 4)], 1, [36, 42], [[35, 36, 42]]⟩,
  ⟨[], 1, [28, 29], [[28, 29, 42]]⟩,
  ⟨[(1, 6)], 2, [22, 25], [[22, 24, 26], [25, 26, 28]]⟩,
  ⟨[(4, 6)], 1, [37, 43], [[36, 37, 43]]⟩,
  ⟨[(1, 6)], 2, [27, 31], [[30, 31, 43], [27, 29, 30]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(1, 6)], 2, [3, 38], [[37, 38, 44], [2, 3, 44]]⟩,
  ⟨[(2, 7)], 1, [32, 39], [[32, 33, 39]]⟩,
  ⟨[(0, 7)], 2, [16, 17], [[17, 18, 39], [16, 18, 20]]⟩,
  ⟨[(6, 8)], 1, [0, 5], [[0, 3, 5]]⟩,
  ⟨[(2, 8)], 2, [4, 7], [[7, 8, 38], [4, 5, 8]]⟩,
  ⟨[], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(0, 9)], 2, [9, 13], [[12, 13, 32], [9, 10, 12]]⟩,
  ⟨[(6, 9)], 2, [11, 14], [[11, 13, 15], [14, 15, 17]]⟩,
  ⟨[(0, 2), (1, 8), (3, 6), (4, 9), (5, 10), (6, 7), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[145, 8785, 281169, 2181713, 17386065, 575228497, 4, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [7], [], [], [6, 7], [], [4], [], [3, 4], [], [], [0], [], [0, 1], [], [], [9], [], [], [22], [], [], [17], [], [17, 18], [], [15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [2, 3, 4], [0, 1, 2, 3, 4, 8, 10], [0, 1, 2, 3, 4, 8, 9, 10, 24, 25], [0, 1, 2, 3, 4, 8, 9, 10, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 8, 9, 10, 17, 18, 19, 20, 21, 22, 23, 24, 25], [5, 6, 7, 11, 12], [5, 6, 7], [0, 1, 8], [9, 25], [21, 22], [17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [12]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D8026


open D8026
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
theorem step12 : checkChunk gs net (validMask gs) 12 init = true := by decide +kernel
theorem v12 : Verified gs net init 12 (validMask gs) :=
  chunk_verified (n:=12) good perm v0 step12
theorem result : Certified patch 12 := DFlat.Cache.certify LocalDB.valid program_ok routing v12
#print axioms result
end Bench.D8026
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D0143
namespace D0143
noncomputable def patch : Patch := ⟨12, 7, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 16), (1, 18), (2, 3), (2, 16), (3, 4), (3, 16), (3, 17), (4, 5), (4, 17), (5, 6), (5, 15), (5, 17), (6, 7), (6, 15), (7, 8), (7, 12), (7, 13), (7, 15), (8, 9), (8, 13), (9, 10), (9, 13), (9, 14), (10, 11), (10, 14), (11, 14), (11, 18), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (14, 18), (15, 17), (16, 17), (16, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 30], [[1, 2, 30]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 41], [[4, 5, 41]]⟩,
  ⟨[], 1, [34, 36], [[34, 36, 41]]⟩,
  ⟨[(0, 3)], 2, [29, 32], [[29, 30, 38], [32, 36, 38]]⟩,
  ⟨[], 1, [31, 37], [[31, 32, 37]]⟩,
  ⟨[], 1, [25, 26], [[25, 26, 37]]⟩,
  ⟨[(5, 6)], 1, [22, 23], [[22, 23, 25]]⟩,
  ⟨[(4, 6)], 2, [18, 19], [[18, 20, 23], [19, 20, 31]]⟩,
  ⟨[(3, 6), (5, 7)], 2, [24, 27], [[27, 28, 29], [24, 26, 28]]⟩,
  ⟨[(0, 7)], 1, [35, 40], [[34, 35, 40]]⟩,
  ⟨[(5, 8)], 2, [21, 39], [[33, 35, 39], [19, 21, 33]]⟩,
  ⟨[(5, 8)], 1, [9, 10], [[9, 10, 40]]⟩,
  ⟨[(2, 9)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(5, 9)], 1, [14, 15], [[14, 15, 39]]⟩,
  ⟨[(7, 10)], 2, [13, 16], [[13, 14, 17], [16, 17, 21]]⟩,
  ⟨[(2, 9), (7, 10)], 2, [8, 11], [[11, 12, 15], [8, 10, 12]]⟩,
  ⟨[(0, 1), (1, 8), (2, 5), (3, 9), (4, 10), (6, 7), (7, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[600393, 1124681, 71641417, 18761, 17, 1097, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [], [], [], [22], [], [6], [], [5, 6], [], [], [1], [], [], [0, 1], [], [2], [], [], [], [2, 3], [], [13], [], [13, 15], [], [], [12], [11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [14], [13, 14, 15, 16, 17], [2, 3, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 1, 2, 3, 4, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 20, 21, 22], [13, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 19, 20, 21, 22], [0, 1, 4], [5, 6, 7], [21, 22]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0143


open D0143
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
theorem step17 : checkChunk gs net (validMask gs) 17 init = true := by decide +kernel
theorem v17 : Verified gs net init 17 (validMask gs) :=
  chunk_verified (n:=17) good perm v0 step17
theorem result : Certified patch 17 := DFlat.Cache.certify LocalDB.valid program_ok routing v17
#print axioms result
end Bench.D0143
end
