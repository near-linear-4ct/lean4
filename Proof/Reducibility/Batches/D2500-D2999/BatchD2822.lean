import Routes10
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D2822
namespace D2822
noncomputable def patch : Patch := ⟨10, 8, [(0, 1), (0, 9), (0, 14), (1, 2), (1, 10), (1, 14), (2, 3), (2, 10), (3, 4), (3, 10), (3, 11), (3, 12), (3, 13), (4, 5), (4, 13), (4, 17), (5, 6), (5, 17), (6, 7), (6, 16), (6, 17), (7, 8), (7, 12), (7, 15), (7, 16), (8, 9), (8, 15), (9, 14), (9, 15), (10, 11), (10, 14), (11, 12), (11, 14), (11, 15), (12, 13), (12, 15), (12, 16), (13, 16), (13, 17), (14, 15), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [8, 12, 14], [[8, 12, 14]]⟩,
  ⟨[], 1, [15, 38], [[14, 15, 38]]⟩,
  ⟨[], 1, [37, 40], [[37, 38, 40]]⟩,
  ⟨[(1, 4)], 2, [11, 36], [[11, 12, 34], [34, 36, 37]]⟩,
  ⟨[(1, 4)], 1, [19, 20], [[19, 20, 40]]⟩,
  ⟨[(2, 4)], 2, [13, 16], [[16, 17, 20], [13, 15, 17]]⟩,
  ⟨[(1, 4), (2, 5)], 2, [18, 22], [[22, 24, 36], [18, 19, 24]]⟩,
  ⟨[(3, 5)], 1, [10, 31], [[10, 11, 31]]⟩,
  ⟨[(3, 5)], 2, [23, 33], [[22, 23, 35], [31, 33, 35]]⟩,
  ⟨[], 1, [32, 39], [[32, 33, 39]]⟩,
  ⟨[(3, 7)], 2, [9, 30], [[9, 10, 29], [29, 30, 32]]⟩,
  ⟨[(6, 7)], 1, [6, 7], [[6, 7, 9]]⟩,
  ⟨[(6, 7)], 2, [3, 5], [[3, 4, 7], [4, 5, 30]]⟩,
  ⟨[(3, 8)], 1, [27, 28], [[27, 28, 39]]⟩,
  ⟨[(8, 9)], 1, [2], [[1, 2, 27]]⟩,
  ⟨[(3, 8)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(3, 7), (5, 8)], 2, [21, 25], [[25, 26, 28], [21, 23, 26]]⟩,
  ⟨[(0, 5), (1, 3), (2, 6), (3, 5), (4, 5), (5, 6)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 1097, 2121, 4169, 4, 8724809, 598345, 33097],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [], [], [], [2], [], [5], [], [5, 7], [], [], [], [], [23], [], [], [17], [], [], [16, 17], [], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [], [15], [], [1], [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [0, 1], [5, 7, 8], [2, 6], [13], [2, 5, 6, 7, 8, 9], [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [19], [11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [16, 17, 18, 19, 20, 21, 22, 23], [16, 17, 18, 21, 22, 23], [22, 23], [2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [16, 17, 18]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2822


open D2822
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
end Bench.D2822
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0010
namespace D0010
noncomputable def patch : Patch := ⟨10, 7, [(0, 1), (0, 9), (0, 14), (1, 2), (1, 14), (1, 15), (2, 3), (2, 15), (3, 4), (3, 10), (3, 11), (3, 15), (4, 5), (4, 11), (5, 6), (5, 11), (5, 12), (6, 7), (6, 12), (7, 8), (7, 12), (7, 13), (8, 9), (8, 10), (8, 13), (8, 16), (9, 14), (9, 16), (10, 11), (10, 13), (10, 15), (10, 16), (11, 12), (11, 13), (12, 13), (14, 15), (14, 16), (15, 16)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 26], [[1, 2, 26]]⟩,
  ⟨[], 1, [27, 36], [[26, 27, 36]]⟩,
  ⟨[], 1, [35, 37], [[35, 36, 37]]⟩,
  ⟨[(0, 3)], 2, [0, 5], [[4, 5, 35], [0, 2, 4]]⟩,
  ⟨[], 1, [3, 7], [[3, 5, 7]]⟩,
  ⟨[], 1, [6, 11], [[6, 7, 11]]⟩,
  ⟨[(0, 4)], 2, [9, 31], [[30, 31, 37], [9, 11, 30]]⟩,
  ⟨[(1, 4)], 2, [22, 23], [[22, 25, 27], [23, 25, 31]]⟩,
  ⟨[], 1, [24, 29], [[23, 24, 29]]⟩,
  ⟨[(1, 5)], 2, [10, 33], [[28, 29, 33], [9, 10, 28]]⟩,
  ⟨[(1, 6)], 1, [19, 21], [[19, 21, 24]]⟩,
  ⟨[(1, 6)], 2, [20, 32], [[20, 21, 34], [32, 33, 34]]⟩,
  ⟨[(5, 7)], 1, [8, 13], [[8, 10, 13]]⟩,
  ⟨[(5, 7)], 2, [12, 16], [[15, 16, 32], [12, 13, 15]]⟩,
  ⟨[(6, 7)], 2, [14, 17], [[14, 16, 18], [17, 18, 20]]⟩,
  ⟨[(0, 2), (1, 3), (3, 5), (4, 6), (5, 7), (6, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 1097, 69961, 2249033, 4, 33, 34230601],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [], [], [18], [], [], [16], [], [], [], [15, 16], [], [4], [], [3, 4], [], [], [0], [], [0, 1], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [7], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [11], [9], [0, 1, 2, 3, 4, 5, 6, 8, 9], [14, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6], [0, 1, 5], [17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0010


open D0010
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
theorem step10 : checkChunk gs net (validMask gs) 10 init = true := by decide +kernel
theorem v10 : Verified gs net init 10 (validMask gs) :=
  chunk_verified (n:=10) good perm v0 step10
theorem result : Certified patch 10 := DFlat.Cache.certify LocalDB.valid program_ok routing v10
#print axioms result
end Bench.D0010
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0011
namespace D0011
noncomputable def patch : Patch := ⟨10, 7, [(0, 1), (0, 9), (0, 10), (1, 2), (1, 10), (1, 15), (2, 3), (2, 13), (2, 15), (2, 16), (3, 4), (3, 16), (4, 5), (4, 12), (4, 16), (5, 6), (5, 12), (6, 7), (6, 12), (6, 14), (7, 8), (7, 11), (7, 13), (7, 14), (8, 9), (8, 11), (9, 10), (9, 11), (10, 11), (10, 15), (11, 13), (11, 15), (12, 14), (12, 16), (13, 14), (13, 15), (13, 16), (14, 16)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 26], [[1, 2, 26]]⟩,
  ⟨[], 1, [27, 28], [[26, 27, 28]]⟩,
  ⟨[], 1, [29, 31], [[28, 29, 31]]⟩,
  ⟨[(0, 3)], 2, [0, 5], [[0, 2, 4], [4, 5, 29]]⟩,
  ⟨[(0, 3)], 1, [30, 35], [[30, 31, 35]]⟩,
  ⟨[(0, 3)], 2, [3, 7], [[3, 5, 8], [7, 8, 35]]⟩,
  ⟨[(0, 4)], 1, [21, 22], [[21, 22, 30]]⟩,
  ⟨[], 1, [23, 34], [[22, 23, 34]]⟩,
  ⟨[], 1, [36, 37], [[34, 36, 37]]⟩,
  ⟨[], 1, [32, 33], [[32, 33, 37]]⟩,
  ⟨[(5, 8)], 2, [17, 18], [[18, 19, 32], [17, 19, 23]]⟩,
  ⟨[(0, 7), (6, 8)], 2, [9], [[7, 9, 36]]⟩,
  ⟨[(1, 6), (4, 7)], 2, [20, 24], [[20, 21, 25], [24, 25, 27]]⟩,
  ⟨[(1, 7)], 1, [15, 16], [[15, 16, 18]]⟩,
  ⟨[(5, 7)], 2, [12, 14], [[12, 13, 16], [13, 14, 33]]⟩,
  ⟨[(4, 7)], 2, [6, 10], [[10, 11, 14], [6, 9, 11]]⟩,
  ⟨[(0, 2), (1, 3), (2, 7), (3, 8), (6, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 2266185, 9289, 137, 562249, 33, 521],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [], [], [17], [], [], [], [14], [], [], [1], [], [], [0, 1], [], [2], [], [2, 4], [], [], [], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12], [9], [], [5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [5, 6], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [17, 18], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], [2, 4, 8], [0, 1, 3], [0, 1, 2, 3, 4, 7, 8, 10, 11], [14, 15], [7], [0, 1, 2, 3, 4, 8, 10]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0011


open D0011
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
theorem step10 : checkChunk gs net (validMask gs) 10 init = true := by decide +kernel
theorem v10 : Verified gs net init 10 (validMask gs) :=
  chunk_verified (n:=10) good perm v0 step10
theorem result : Certified patch 10 := DFlat.Cache.certify LocalDB.valid program_ok routing v10
#print axioms result
end Bench.D0011
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0270
namespace D0270
noncomputable def patch : Patch := ⟨10, 6, [(0, 1), (0, 9), (0, 15), (1, 2), (1, 10), (1, 15), (2, 3), (2, 10), (2, 11), (3, 4), (3, 11), (4, 5), (4, 11), (4, 14), (5, 6), (5, 14), (6, 7), (6, 13), (6, 14), (7, 8), (7, 12), (7, 13), (8, 9), (8, 12), (9, 12), (9, 15), (10, 11), (10, 12), (10, 15), (11, 12), (11, 13), (11, 14), (12, 13), (12, 15), (13, 14)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 4, 7], [[3, 4, 7]]⟩,
  ⟨[(1, 2)], 1, [5, 28], [[4, 5, 28]]⟩,
  ⟨[(1, 3)], 1, [8, 26], [[7, 8, 26]]⟩,
  ⟨[(1, 3)], 2, [29, 33], [[27, 28, 33], [26, 27, 29]]⟩,
  ⟨[(3, 4)], 1, [30, 32], [[29, 30, 32]]⟩,
  ⟨[], 1, [20, 21], [[20, 21, 32]]⟩,
  ⟨[], 1, [16, 17], [[16, 17, 21]]⟩,
  ⟨[(4, 6)], 2, [18, 31], [[17, 18, 34], [30, 31, 34]]⟩,
  ⟨[(2, 7)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [25], [[1, 2, 25]]⟩,
  ⟨[(3, 7)], 2, [24], [[24, 25, 33]]⟩,
  ⟨[(5, 6)], 2, [19, 22], [[22, 23, 24], [19, 20, 23]]⟩,
  ⟨[(5, 7)], 1, [14, 15], [[14, 15, 18]]⟩,
  ⟨[(2, 7)], 2, [11, 12], [[11, 13, 15], [12, 13, 31]]⟩,
  ⟨[(1, 7)], 2, [6, 9], [[6, 8, 10], [9, 10, 12]]⟩,
  ⟨[(0, 3), (1, 3), (2, 7), (3, 8), (4, 8), (5, 7), (6, 8), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 265, 1133129, 150089, 8777, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [], [], [], [9], [], [19], [], [], [0], [], [0, 1], [], [], [2], [], [], [2, 4], [], [], [12], [], [6], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [17, 19], [0, 1, 2, 3, 4, 10, 11, 12, 13, 14, 16, 17, 19], [9, 18], [0, 1, 2, 3, 4, 10, 11, 12, 13, 14], [0, 1, 2, 3, 4, 10, 11], [0, 1, 3], [12, 13], [0, 1, 2, 3, 4, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [2, 4, 10]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0270


open D0270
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
end Bench.D0270
end
