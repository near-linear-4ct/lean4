import Routes10
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0144
namespace D0144
noncomputable def patch : Patch := ⟨10, 8, [(0, 1), (0, 9), (0, 17), (1, 2), (1, 15), (1, 17), (2, 3), (2, 15), (3, 4), (3, 12), (3, 15), (4, 5), (4, 12), (5, 6), (5, 11), (5, 12), (5, 13), (6, 7), (6, 11), (7, 8), (7, 11), (7, 16), (8, 9), (8, 16), (9, 16), (9, 17), (10, 12), (10, 13), (10, 14), (10, 15), (10, 17), (11, 13), (11, 14), (11, 16), (12, 13), (12, 15), (13, 14), (14, 16), (14, 17), (15, 17), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [26, 27, 34], [[26, 27, 34]]⟩,
  ⟨[(0, 2)], 1, [29, 35], [[26, 29, 35]]⟩,
  ⟨[(2, 3)], 1, [30, 39], [[29, 30, 39]]⟩,
  ⟨[(1, 4)], 2, [36, 38], [[28, 30, 38], [27, 28, 36]]⟩,
  ⟨[(3, 4)], 1, [31, 32], [[31, 32, 36]]⟩,
  ⟨[(0, 5)], 2, [14, 15], [[15, 16, 34], [14, 16, 31]]⟩,
  ⟨[(0, 4), (3, 5)], 2, [33, 40], [[37, 38, 40], [32, 33, 37]]⟩,
  ⟨[], 1, [24, 25], [[24, 25, 40]]⟩,
  ⟨[], 1, [2], [[1, 2, 25]]⟩,
  ⟨[(1, 5)], 2, [0, 4], [[0, 2, 5], [4, 5, 39]]⟩,
  ⟨[(3, 6)], 1, [11, 12], [[11, 12, 15]]⟩,
  ⟨[(2, 6)], 2, [8, 10], [[9, 10, 35], [8, 9, 12]]⟩,
  ⟨[(3, 6)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(4, 7)], 1, [20, 21], [[20, 21, 33]]⟩,
  ⟨[(0, 8)], 2, [13, 17], [[17, 18, 20], [13, 14, 18]]⟩,
  ⟨[(0, 7), (1, 8)], 2, [19, 22], [[19, 21, 23], [22, 23, 24]]⟩,
  ⟨[(0, 5), (1, 6), (2, 4)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[67109449, 18761, 585, 67913, 335544905, 17, 2238793, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [], [], [], [10], [], [5], [], [], [5, 6], [], [8], [], [], [8, 9], [], [], [3], [], [2, 3], [], [], [0], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [], [8, 9, 16, 23], [], [5, 6, 7, 22], [5, 6, 7, 10, 11, 21, 22], [17], [8, 9, 16, 17, 18, 20, 23], [2, 3, 4], [8, 9, 16], [5, 6, 7], [8, 9, 16, 20, 23], [2, 3, 4, 8, 9, 15, 16, 17, 18, 20, 23], [5, 6, 7, 10, 11, 19, 21, 22], [10, 11], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0144


open D0144
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
theorem step4 : checkChunk gs net (validMask gs) 4 init = true := by decide +kernel
theorem v4 : Verified gs net init 4 (validMask gs) :=
  chunk_verified (n:=4) good perm v0 step4
theorem result : Certified patch 4 := DFlat.Cache.certify LocalDB.valid program_ok routing v4
#print axioms result
end Bench.D0144
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0023
namespace D0023
noncomputable def patch : Patch := ⟨10, 7, [(0, 1), (0, 9), (0, 16), (1, 2), (1, 14), (1, 16), (2, 3), (2, 14), (3, 4), (3, 10), (3, 14), (4, 5), (4, 10), (5, 6), (5, 10), (5, 12), (6, 7), (6, 12), (6, 13), (7, 8), (7, 13), (7, 15), (8, 9), (8, 15), (9, 15), (9, 16), (10, 11), (10, 12), (10, 14), (11, 12), (11, 13), (11, 14), (11, 15), (11, 16), (12, 13), (13, 15), (14, 16), (15, 16)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [16, 18, 20], [[16, 18, 20]]⟩,
  ⟨[], 1, [21, 35], [[20, 21, 35]]⟩,
  ⟨[(1, 3)], 1, [17, 34], [[17, 18, 34]]⟩,
  ⟨[(1, 3)], 2, [29, 32], [[29, 30, 34], [30, 32, 35]]⟩,
  ⟨[], 1, [33, 37], [[32, 33, 37]]⟩,
  ⟨[(3, 5)], 1, [26, 27], [[26, 27, 29]]⟩,
  ⟨[(4, 6)], 2, [28, 36], [[26, 28, 31], [31, 33, 36]]⟩,
  ⟨[(1, 5), (4, 6)], 2, [13, 14], [[13, 15, 17], [14, 15, 27]]⟩,
  ⟨[(3, 6)], 1, [24, 25], [[24, 25, 37]]⟩,
  ⟨[], 1, [2], [[1, 2, 25]]⟩,
  ⟨[(4, 6)], 2, [0, 4], [[4, 5, 36], [0, 2, 5]]⟩,
  ⟨[(1, 7)], 1, [9, 10], [[9, 10, 28]]⟩,
  ⟨[(3, 8)], 2, [8, 11], [[11, 12, 14], [8, 9, 12]]⟩,
  ⟨[(1, 7), (3, 8)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(2, 7), (4, 8)], 2, [19, 22], [[19, 21, 23], [22, 23, 24]]⟩,
  ⟨[(0, 6), (1, 2), (2, 4), (3, 4)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 67109449, 35145, 272713, 17, 2173257, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [], [], [], [8], [], [3], [], [], [2, 3], [], [5], [], [4, 5], [], [], [11], [], [], [21], [], [], [0], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [], [4, 5, 12], [2, 3, 6], [4, 5, 12, 15], [4, 5, 11, 12, 15, 17, 19], [2, 3, 6, 13], [4, 5, 11, 12, 15, 17, 18, 19, 20, 21], [2, 3, 6, 7, 8, 13, 14], [11, 19], [20, 21], [7, 8], [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0023


open D0023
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
end Bench.D0023
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0067
namespace D0067
noncomputable def patch : Patch := ⟨10, 7, [(0, 1), (0, 9), (0, 16), (1, 2), (1, 11), (1, 16), (2, 3), (2, 11), (2, 12), (3, 4), (3, 12), (4, 5), (4, 12), (4, 15), (5, 6), (5, 15), (6, 7), (6, 13), (6, 15), (7, 8), (7, 10), (7, 13), (7, 14), (8, 9), (8, 10), (9, 10), (9, 16), (10, 11), (10, 14), (10, 16), (11, 12), (11, 14), (11, 16), (12, 13), (12, 14), (12, 15), (13, 14), (13, 15)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 26], [[1, 2, 26]]⟩,
  ⟨[], 1, [25, 29], [[25, 26, 29]]⟩,
  ⟨[], 1, [27, 32], [[27, 29, 32]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[4, 5, 32], [0, 2, 5]]⟩,
  ⟨[], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(0, 4)], 1, [28, 31], [[27, 28, 31]]⟩,
  ⟨[(0, 4)], 2, [8, 34], [[30, 31, 34], [7, 8, 30]]⟩,
  ⟨[(1, 5)], 1, [23, 24], [[23, 24, 25]]⟩,
  ⟨[(0, 5)], 2, [19, 22], [[19, 20, 24], [20, 22, 28]]⟩,
  ⟨[(1, 5)], 2, [21, 33], [[33, 34, 36], [21, 22, 36]]⟩,
  ⟨[], 1, [35, 37], [[33, 35, 37]]⟩,
  ⟨[(5, 6)], 2, [16, 18], [[16, 17, 21], [17, 18, 37]]⟩,
  ⟨[(5, 7)], 1, [12, 13], [[12, 13, 35]]⟩,
  ⟨[(4, 8)], 2, [6, 9], [[9, 10, 12], [6, 8, 10]]⟩,
  ⟨[(4, 7), (5, 8)], 2, [11, 14], [[11, 13, 15], [14, 15, 18]]⟩,
  ⟨[(0, 2), (1, 3), (2, 4), (3, 5), (4, 7), (5, 8), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1133129, 17, 265, 150089, 4278857, 8777, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [], [], [], [18], [], [16], [], [], [3], [], [2, 3], [], [], [0], [], [], [0, 1], [], [], [5], [], [], [10], [10, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16], [11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19], [14, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 16], [17, 18], [0, 1, 2, 3, 4, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [2, 3, 4], [5, 9], [0, 1, 6]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0067


open D0067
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
end Bench.D0067
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0082
namespace D0082
noncomputable def patch : Patch := ⟨10, 9, [(0, 1), (0, 9), (0, 11), (1, 2), (1, 10), (1, 11), (1, 13), (2, 3), (2, 10), (2, 18), (3, 4), (3, 18), (4, 5), (4, 12), (4, 18), (5, 6), (5, 12), (5, 13), (5, 17), (6, 7), (6, 17), (7, 8), (7, 15), (7, 17), (8, 9), (8, 14), (8, 15), (9, 11), (9, 14), (10, 12), (10, 13), (10, 18), (11, 13), (11, 14), (11, 16), (12, 13), (12, 18), (13, 16), (13, 17), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 34, 40], [[33, 34, 40]]⟩,
  ⟨[(0, 2)], 1, [27, 28], [[27, 28, 33]]⟩,
  ⟨[], 1, [24, 25], [[24, 25, 28]]⟩,
  ⟨[(0, 3)], 2, [26, 41], [[25, 26, 39], [39, 40, 41]]⟩,
  ⟨[(3, 4)], 1, [21, 22], [[21, 22, 26]]⟩,
  ⟨[(3, 4)], 2, [23, 43], [[22, 23, 42], [41, 42, 43]]⟩,
  ⟨[(1, 4)], 2, [32, 38], [[32, 34, 37], [37, 38, 43]]⟩,
  ⟨[(2, 5)], 1, [2], [[1, 2, 27]]⟩,
  ⟨[], 2, [0, 6], [[0, 2, 5], [5, 6, 32]]⟩,
  ⟨[], 1, [4, 30], [[4, 6, 30]]⟩,
  ⟨[(2, 6)], 1, [17, 18], [[17, 18, 38]]⟩,
  ⟨[(2, 7)], 2, [16, 29], [[16, 17, 35], [29, 30, 35]]⟩,
  ⟨[(5, 7)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(5, 7)], 2, [9, 36], [[8, 9, 31], [29, 31, 36]]⟩,
  ⟨[(6, 7)], 2, [12, 14], [[12, 13, 16], [13, 14, 36]]⟩,
  ⟨[(1, 7), (2, 8)], 2, [15, 19], [[19, 20, 23], [15, 18, 20]]⟩,
  ⟨[(2, 7), (6, 8)], 2, [7, 10], [[7, 9, 11], [10, 11, 14]]⟩,
  ⟨[(0, 4), (1, 5), (2, 7), (3, 8), (4, 5), (5, 7), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 4, 9353, 65, 36213897, 4756617, 17179869188, 267401, 521],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [13], [], [], [8], [], [], [0], [], [], [0, 1], [], [4], [0, 1, 4, 5, 6, 7, 8, 9, 10, 12], [], [], [3], [], [], [2, 3], [], [], [20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [23], [0, 1, 5, 6, 7, 8], [12], [6, 8], [13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 25], [], [0, 1, 5, 6, 7, 8, 10, 12], [0, 1, 5], [13, 14, 16], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12], [20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19], [2, 3, 18], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0082


open D0082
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
end Bench.D0082
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0097
namespace D0097
noncomputable def patch : Patch := ⟨10, 8, [(0, 1), (0, 9), (0, 14), (1, 2), (1, 10), (1, 14), (2, 3), (2, 10), (3, 4), (3, 10), (3, 12), (4, 5), (4, 11), (4, 12), (5, 6), (5, 11), (6, 7), (6, 11), (6, 13), (7, 8), (7, 13), (8, 9), (8, 13), (8, 15), (8, 17), (9, 14), (9, 17), (10, 12), (10, 14), (10, 16), (11, 12), (11, 13), (12, 13), (12, 15), (12, 16), (13, 15), (14, 16), (14, 17), (15, 16), (15, 17), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [36, 37, 40], [[36, 37, 40]]⟩,
  ⟨[], 1, [38, 39], [[38, 39, 40]]⟩,
  ⟨[(2, 3)], 1, [33, 34], [[33, 34, 38]]⟩,
  ⟨[(0, 3)], 2, [27, 28], [[27, 29, 34], [28, 29, 36]]⟩,
  ⟨[(2, 4)], 1, [23, 24], [[23, 24, 39]]⟩,
  ⟨[(0, 5)], 2, [22, 32], [[22, 23, 35], [32, 33, 35]]⟩,
  ⟨[(1, 5)], 1, [25, 26], [[25, 26, 37]]⟩,
  ⟨[(5, 6)], 1, [2], [[1, 2, 25]]⟩,
  ⟨[(2, 5)], 2, [0, 4], [[4, 5, 28], [0, 2, 5]]⟩,
  ⟨[(3, 6)], 1, [9, 10], [[9, 10, 27]]⟩,
  ⟨[(3, 7)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(0, 6), (2, 7)], 2, [21], [[21, 24, 26]]⟩,
  ⟨[(1, 6)], 1, [30, 31], [[30, 31, 32]]⟩,
  ⟨[(3, 7)], 2, [8, 12], [[12, 13, 30], [8, 10, 13]]⟩,
  ⟨[], 1, [11, 15], [[11, 12, 15]]⟩,
  ⟨[(3, 7)], 2, [14, 18], [[14, 15, 17], [17, 18, 31]]⟩,
  ⟨[(4, 7)], 2, [16, 19], [[19, 20, 22], [16, 18, 20]]⟩,
  ⟨[(0, 5), (1, 5), (3, 6), (4, 6), (5, 6), (6, 7), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 4425, 1097, 280905, 4, 8997193, 536870929, 17385801],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [], [], [], [13], [], [9], [], [9, 10], [], [], [], [6], [], [4], [], [2, 4], [], [], [1], [], [0, 1], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23], [8], [9, 10, 11], [12, 13], [], [5, 6], [2, 3, 4], [2, 3, 4, 5, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7, 16, 17], [9, 10, 11, 19], [0, 1, 16], [12, 13, 20], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 16, 17, 19, 21], [18], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 16, 17, 18, 19, 21, 22]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0097


open D0097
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
end Bench.D0097
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0279
namespace D0279
noncomputable def patch : Patch := ⟨10, 8, [(0, 1), (0, 9), (0, 14), (1, 2), (1, 10), (1, 14), (2, 3), (2, 10), (3, 4), (3, 10), (3, 15), (3, 17), (4, 5), (4, 13), (4, 17), (5, 6), (5, 12), (5, 13), (6, 7), (6, 12), (7, 8), (7, 11), (7, 12), (8, 9), (8, 11), (9, 11), (9, 14), (10, 14), (10, 15), (11, 12), (11, 13), (11, 14), (11, 16), (12, 13), (13, 16), (13, 17), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [30, 32, 34], [[30, 32, 34]]⟩,
  ⟨[(1, 2)], 1, [31, 37], [[31, 32, 37]]⟩,
  ⟨[], 1, [36, 38], [[36, 37, 38]]⟩,
  ⟨[(1, 3)], 2, [35, 39], [[34, 35, 40], [38, 39, 40]]⟩,
  ⟨[], 1, [10, 11], [[10, 11, 39]]⟩,
  ⟨[(1, 5)], 2, [9, 27], [[9, 10, 28], [27, 28, 36]]⟩,
  ⟨[(1, 4), (3, 5)], 2, [8, 13], [[8, 11, 14], [13, 14, 35]]⟩,
  ⟨[(3, 5)], 1, [4, 5], [[4, 5, 27]]⟩,
  ⟨[(1, 6)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(2, 6)], 1, [25, 26], [[25, 26, 31]]⟩,
  ⟨[], 1, [2], [[1, 2, 26]]⟩,
  ⟨[(1, 6)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(3, 6)], 1, [12, 17], [[12, 13, 17]]⟩,
  ⟨[(0, 6)], 2, [16, 29], [[29, 30, 33], [16, 17, 33]]⟩,
  ⟨[(6, 7)], 1, [15, 19], [[15, 16, 19]]⟩,
  ⟨[(6, 7)], 2, [18, 21], [[18, 19, 22], [21, 22, 29]]⟩,
  ⟨[(1, 7)], 2, [20, 23], [[23, 24, 25], [20, 21, 24]]⟩,
  ⟨[(0, 3), (1, 5), (3, 4), (5, 6)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 2396489, 69961, 8521, 4, 1097, 4297363785, 2121],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [], [], [], [8], [], [12], [], [11, 12], [], [], [], [], [14], [], [], [7], [], [4], [], [], [2, 4], [], [1], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [8, 13], [11, 12, 16], [2, 3, 4], [2, 3, 4, 5, 6, 7], [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [], [6, 7], [2, 3, 4, 5, 6, 7, 23], [14, 15], [8, 11, 12, 13, 16, 17], [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23], [2, 3, 4, 5, 6, 7, 14, 15, 18, 19, 20, 23], [18], [2, 3, 4, 5, 6, 7, 14, 15, 19, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0279


open D0279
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
end Bench.D0279
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0281
namespace D0281
noncomputable def patch : Patch := ⟨10, 8, [(0, 1), (0, 9), (0, 17), (1, 2), (1, 14), (1, 17), (2, 3), (2, 14), (2, 15), (3, 4), (3, 15), (4, 5), (4, 11), (4, 15), (5, 6), (5, 10), (5, 11), (6, 7), (6, 10), (6, 16), (7, 8), (7, 12), (7, 16), (8, 9), (8, 12), (9, 12), (9, 17), (10, 11), (10, 13), (10, 16), (11, 13), (11, 14), (11, 15), (12, 13), (12, 14), (12, 16), (12, 17), (13, 14), (13, 16), (14, 15), (14, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 26], [[1, 2, 26]]⟩,
  ⟨[], 1, [25, 36], [[25, 26, 36]]⟩,
  ⟨[], 1, [34, 40], [[34, 36, 40]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[4, 5, 40], [0, 2, 5]]⟩,
  ⟨[(0, 3)], 1, [33, 37], [[33, 34, 37]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 37]]⟩,
  ⟨[(4, 5)], 1, [27, 28], [[27, 28, 30]]⟩,
  ⟨[], 1, [29, 38], [[28, 29, 38]]⟩,
  ⟨[(6, 7)], 1, [18, 19], [[18, 19, 29]]⟩,
  ⟨[(5, 8)], 2, [14, 16], [[14, 15, 18], [15, 16, 27]]⟩,
  ⟨[(3, 7), (6, 8)], 2, [35], [[33, 35, 38]]⟩,
  ⟨[(5, 6)], 2, [17, 21], [[17, 19, 22], [21, 22, 35]]⟩,
  ⟨[(1, 6)], 2, [20, 23], [[23, 24, 25], [20, 21, 24]]⟩,
  ⟨[(5, 7)], 1, [11, 12], [[11, 12, 16]]⟩,
  ⟨[(4, 7)], 2, [13, 39], [[12, 13, 32], [31, 32, 39]]⟩,
  ⟨[(0, 7)], 2, [3, 8], [[7, 8, 39], [3, 4, 7]]⟩,
  ⟨[(0, 7)], 2, [6, 9], [[6, 8, 10], [9, 10, 13]]⟩,
  ⟨[(0, 2), (1, 2), (2, 7), (3, 8), (5, 8), (6, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[35401, 4681, 2247241, 268470857, 17, 265, 543305, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [], [], [], [20], [], [3], [], [], [0], [], [], [0, 1], [], [], [6], [], [12], [], [], [], [9], [], [8], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [6, 13], [], [12, 14], [6, 13, 16], [0, 1, 2, 3, 4, 5], [0, 1, 4], [9, 10, 11, 12, 14, 15], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [9, 10], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 13, 16, 17], [12, 14, 15], [2, 3], [19, 20]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0281


open D0281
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
end Bench.D0281
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0058
namespace D0058
noncomputable def patch : Patch := ⟨10, 7, [(0, 1), (0, 9), (0, 13), (1, 2), (1, 13), (1, 15), (1, 16), (2, 3), (2, 11), (2, 15), (3, 4), (3, 11), (4, 5), (4, 11), (4, 12), (5, 6), (5, 12), (6, 7), (6, 10), (6, 12), (7, 8), (7, 10), (7, 14), (8, 9), (8, 14), (9, 13), (9, 14), (10, 11), (10, 12), (10, 14), (10, 15), (10, 16), (11, 12), (11, 15), (13, 14), (13, 16), (14, 16), (15, 16)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 25], [[1, 2, 25]]⟩,
  ⟨[(0, 1)], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[(0, 2)], 1, [26, 34], [[25, 26, 34]]⟩,
  ⟨[(0, 2)], 2, [6, 36], [[4, 6, 35], [34, 35, 36]]⟩,
  ⟨[], 1, [29, 31], [[29, 31, 36]]⟩,
  ⟨[(2, 3)], 2, [5, 30], [[5, 6, 37], [30, 31, 37]]⟩,
  ⟨[(2, 4)], 1, [21, 22], [[21, 22, 29]]⟩,
  ⟨[(0, 4)], 2, [20, 23], [[20, 22, 24], [23, 24, 26]]⟩,
  ⟨[(3, 5)], 1, [3, 9], [[3, 5, 9]]⟩,
  ⟨[(2, 5)], 2, [8, 27], [[27, 30, 33], [8, 9, 33]]⟩,
  ⟨[(0, 6)], 1, [17, 18], [[17, 18, 21]]⟩,
  ⟨[(0, 6)], 2, [19, 32], [[18, 19, 28], [27, 28, 32]]⟩,
  ⟨[(6, 7)], 1, [15, 16], [[15, 16, 19]]⟩,
  ⟨[(6, 7)], 2, [12, 13], [[13, 14, 32], [12, 14, 16]]⟩,
  ⟨[(5, 7)], 2, [7, 10], [[7, 8, 11], [10, 11, 13]]⟩,
  ⟨[(0, 1), (1, 2), (2, 7), (3, 8), (4, 5), (5, 6), (6, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[300169, 265, 17545, 4, 4363401, 33, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [], [], [20], [], [], [], [], [10], [], [0], [], [0, 1], [], [], [3], [], [], [3, 4], [], [7], [], [], [11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [11, 12], [0, 1, 2, 3, 4, 5, 6], [3, 4, 5], [7, 13], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 14, 15], [0, 1, 2], [9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 20], [17, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16], [14]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0058


open D0058
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
theorem step6 : checkChunk gs net (validMask gs) 6 init = true := by decide +kernel
theorem v6 : Verified gs net init 6 (validMask gs) :=
  chunk_verified (n:=6) good perm v0 step6
theorem result : Certified patch 6 := DFlat.Cache.certify LocalDB.valid program_ok routing v6
#print axioms result
end Bench.D0058
end
