import Routes8
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires8 Routes8
namespace Bench.D0007
namespace D0007
noncomputable def patch : Patch := ⟨8, 6, [(0, 1), (0, 7), (0, 9), (1, 2), (1, 8), (1, 9), (2, 3), (2, 8), (3, 4), (3, 8), (3, 10), (4, 5), (4, 10), (5, 6), (5, 10), (5, 12), (6, 7), (6, 11), (6, 12), (7, 9), (7, 11), (8, 9), (8, 10), (8, 13), (9, 11), (9, 13), (10, 12), (10, 13), (11, 12), (11, 13), (12, 13)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [17, 18, 28], [[17, 18, 28]]⟩,
  ⟨[], 1, [29, 30], [[28, 29, 30]]⟩,
  ⟨[(2, 3)], 1, [24, 25], [[24, 25, 29]]⟩,
  ⟨[(0, 4)], 2, [16, 19], [[19, 20, 24], [16, 17, 20]]⟩,
  ⟨[], 1, [2], [[1, 2, 19]]⟩,
  ⟨[(0, 4)], 1, [21, 23], [[21, 23, 25]]⟩,
  ⟨[(0, 5)], 2, [0, 4], [[4, 5, 21], [0, 2, 5]]⟩,
  ⟨[(0, 4), (2, 5)], 2, [22, 26], [[26, 27, 30], [22, 23, 27]]⟩,
  ⟨[(1, 4)], 2, [13, 14], [[14, 15, 26], [13, 15, 18]]⟩,
  ⟨[(1, 5)], 1, [9, 10], [[9, 10, 22]]⟩,
  ⟨[(2, 6)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(1, 5), (2, 6)], 2, [8, 11], [[11, 12, 14], [8, 10, 12]]⟩,
  ⟨[(3, 5), (4, 6), (5, 6)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 4, 1097, 141641, 35145, 8388625],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [], [], [], [10], [], [2], [], [2, 3], [], [], [1], [], [0, 1], [], [], [], [6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17], [14], [9, 10], [2, 3, 4], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17], [9, 10, 11], [0, 1, 5], [2, 3, 4, 8], [6, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 16, 17], [0, 1, 2, 3, 4, 5, 7, 8]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0007


open D0007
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
end Bench.D0007
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires8 Routes8
namespace Bench.D0004
namespace D0004
noncomputable def patch : Patch := ⟨8, 5, [(0, 1), (0, 7), (0, 12), (1, 2), (1, 9), (1, 12), (2, 3), (2, 8), (2, 9), (3, 4), (3, 8), (4, 5), (4, 8), (4, 10), (5, 6), (5, 10), (5, 11), (6, 7), (6, 11), (7, 11), (7, 12), (8, 9), (8, 10), (9, 10), (9, 11), (9, 12), (10, 11), (11, 12)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 20], [[1, 2, 20]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 2)], 1, [19, 27], [[19, 20, 27]]⟩,
  ⟨[(0, 2)], 2, [4, 24], [[24, 25, 27], [4, 5, 25]]⟩,
  ⟨[(0, 3)], 1, [17, 18], [[17, 18, 19]]⟩,
  ⟨[(0, 4)], 1, [23, 26], [[23, 24, 26]]⟩,
  ⟨[(0, 4)], 2, [14, 15], [[15, 16, 26], [14, 16, 18]]⟩,
  ⟨[], 1, [11, 13], [[11, 13, 15]]⟩,
  ⟨[(0, 5)], 2, [12, 21], [[12, 13, 22], [21, 22, 23]]⟩,
  ⟨[(2, 5)], 2, [3, 7], [[3, 4, 8], [7, 8, 21]]⟩,
  ⟨[(2, 5)], 2, [6, 9], [[9, 10, 12], [6, 7, 10]]⟩,
  ⟨[(0, 1), (1, 2), (2, 5), (3, 6), (4, 5)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 17, 8777, 68169, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [], [], [], [14], [], [], [2], [], [1], [], [0, 1], [], [], [6], [], [], [8], [8, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [2, 3], [0, 1, 4], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5, 6, 7, 9], [12, 14], [6, 7], [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 14]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0004


open D0004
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
end Bench.D0004
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires8 Routes8
namespace Bench.D0040
namespace D0040
noncomputable def patch : Patch := ⟨8, 5, [(0, 1), (0, 7), (0, 12), (1, 2), (1, 9), (1, 12), (2, 3), (2, 9), (2, 10), (3, 4), (3, 8), (3, 10), (4, 5), (4, 8), (5, 6), (5, 8), (5, 11), (6, 7), (6, 11), (7, 11), (7, 12), (8, 10), (8, 11), (9, 10), (9, 11), (9, 12), (10, 11), (11, 12)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 20], [[1, 2, 20]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 25], [[4, 5, 25]]⟩,
  ⟨[(0, 2)], 2, [19, 24], [[24, 25, 27], [19, 20, 27]]⟩,
  ⟨[(0, 3)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(0, 3)], 2, [8, 26], [[7, 8, 23], [23, 24, 26]]⟩,
  ⟨[], 1, [21, 22], [[21, 22, 26]]⟩,
  ⟨[(3, 5)], 2, [6, 10], [[10, 11, 21], [6, 8, 11]]⟩,
  ⟨[(3, 5)], 1, [15, 16], [[15, 16, 22]]⟩,
  ⟨[(2, 5)], 2, [14, 17], [[17, 18, 19], [14, 16, 18]]⟩,
  ⟨[(2, 5), (3, 6)], 2, [9, 12], [[9, 10, 13], [12, 13, 15]]⟩,
  ⟨[(0, 1), (2, 4), (3, 5), (4, 6), (5, 6)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1097, 17, 265, 70217, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [], [], [], [14], [], [10], [], [], [], [6], [], [0], [], [0, 1], [], [], [3], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [5, 6], [0, 1, 4], [8, 10], [0, 1, 4, 5, 6, 7, 8, 9, 10], [13, 14], [0, 1, 4, 5, 6, 7], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0040


open D0040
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
end Bench.D0040
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires8 Routes8
namespace Bench.D0002
namespace D0002
noncomputable def patch : Patch := ⟨8, 7, [(0, 1), (0, 7), (0, 13), (1, 2), (1, 13), (1, 14), (2, 3), (2, 10), (2, 11), (2, 14), (3, 4), (3, 11), (3, 12), (4, 5), (4, 12), (5, 6), (5, 8), (5, 12), (6, 7), (6, 8), (6, 9), (6, 10), (7, 9), (7, 13), (8, 10), (8, 11), (8, 12), (9, 10), (9, 13), (9, 14), (10, 11), (10, 14), (11, 12), (13, 14)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [20, 21, 27], [[20, 21, 27]]⟩,
  ⟨[], 1, [29, 31], [[27, 29, 31]]⟩,
  ⟨[(2, 3)], 1, [28, 33], [[28, 29, 33]]⟩,
  ⟨[(0, 4)], 2, [18, 23], [[22, 23, 28], [18, 20, 22]]⟩,
  ⟨[], 1, [2], [[1, 2, 23]]⟩,
  ⟨[(0, 3)], 2, [0, 5], [[0, 2, 4], [4, 5, 33]]⟩,
  ⟨[(2, 3)], 2, [3, 7], [[3, 5, 9], [7, 9, 31]]⟩,
  ⟨[(1, 4)], 1, [19, 24], [[19, 21, 24]]⟩,
  ⟨[(1, 4)], 2, [8, 25], [[24, 25, 30], [7, 8, 30]]⟩,
  ⟨[], 1, [26, 32], [[25, 26, 32]]⟩,
  ⟨[(1, 6)], 2, [15, 17], [[15, 16, 19], [16, 17, 26]]⟩,
  ⟨[(1, 5), (4, 6)], 2, [6, 12], [[6, 8, 11], [11, 12, 32]]⟩,
  ⟨[(4, 5)], 2, [10, 13], [[13, 14, 17], [10, 12, 14]]⟩,
  ⟨[(0, 2), (1, 3), (2, 4), (3, 5), (4, 6)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[74825, 1090633, 137, 265, 4169, 4, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [], [], [12], [], [], [], [], [10], [], [2], [], [], [1], [], [], [0, 1], [], [4], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19], [0, 1, 2, 3, 5, 6, 7, 8], [0, 1, 2, 3, 5, 6], [0, 1, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 19], [8], [10, 11], [2, 3], [12, 13]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0002


open D0002
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
theorem step7 : checkChunk gs net (validMask gs) 7 init = true := by decide +kernel
theorem v7 : Verified gs net init 7 (validMask gs) :=
  chunk_verified (n:=7) good perm v0 step7
theorem result : Certified patch 7 := DFlat.Cache.certify LocalDB.valid program_ok routing v7
#print axioms result
end Bench.D0002
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires8 Routes8
namespace Bench.D0003
namespace D0003
noncomputable def patch : Patch := ⟨8, 5, [(0, 1), (0, 7), (0, 9), (1, 2), (1, 8), (1, 9), (1, 12), (2, 3), (2, 8), (3, 4), (3, 8), (3, 11), (4, 5), (4, 11), (5, 6), (5, 10), (5, 11), (6, 7), (6, 10), (7, 9), (7, 10), (8, 11), (8, 12), (9, 10), (9, 12), (10, 11), (10, 12), (11, 12)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 19], [[1, 2, 19]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [6, 24], [[5, 6, 24]]⟩,
  ⟨[(0, 2)], 2, [20, 26], [[23, 24, 26], [19, 20, 23]]⟩,
  ⟨[(0, 3)], 1, [4, 22], [[4, 6, 22]]⟩,
  ⟨[(0, 3)], 2, [21, 25], [[21, 22, 27], [25, 26, 27]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 25]]⟩,
  ⟨[(2, 5)], 2, [14, 17], [[14, 15, 18], [17, 18, 20]]⟩,
  ⟨[(3, 5)], 1, [10, 11], [[10, 11, 21]]⟩,
  ⟨[(0, 6)], 2, [3, 7], [[3, 4, 8], [7, 8, 10]]⟩,
  ⟨[(0, 5), (2, 6)], 2, [9, 12], [[9, 11, 13], [12, 13, 16]]⟩,
  ⟨[(0, 1), (3, 5), (4, 6), (5, 6)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 4, 37513, 2185, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [], [], [], [14], [], [], [2], [], [2, 3], [], [], [0], [], [], [0, 1], [], [5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [5, 6], [2, 3, 4], [10], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 13, 14], [13, 14], [0, 1, 7], [0, 1, 2, 3, 4, 7, 8, 9, 10], [2, 3, 4, 8, 10]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0003


open D0003
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
theorem step7 : checkChunk gs net (validMask gs) 7 init = true := by decide +kernel
theorem v7 : Verified gs net init 7 (validMask gs) :=
  chunk_verified (n:=7) good perm v0 step7
theorem result : Certified patch 7 := DFlat.Cache.certify LocalDB.valid program_ok routing v7
#print axioms result
end Bench.D0003
end
