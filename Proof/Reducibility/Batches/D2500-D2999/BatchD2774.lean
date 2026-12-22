import Wide16x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D2774
namespace D2774
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 26), (1, 2), (1, 19), (1, 26), (2, 3), (2, 18), (2, 19), (2, 20), (3, 4), (3, 18), (4, 5), (4, 18), (4, 22), (5, 6), (5, 22), (6, 7), (6, 17), (6, 22), (6, 23), (7, 8), (7, 23), (8, 9), (8, 16), (8, 23), (9, 10), (9, 16), (10, 11), (10, 16), (10, 25), (11, 12), (11, 25), (12, 13), (12, 24), (12, 25), (13, 14), (13, 21), (13, 24), (14, 15), (14, 21), (15, 21), (15, 26), (16, 20), (16, 23), (16, 25), (17, 18), (17, 20), (17, 22), (17, 23), (18, 20), (18, 22), (19, 20), (19, 21), (19, 26), (20, 21), (20, 23), (20, 24), (20, 25), (21, 24), (21, 26), (24, 25)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 42], [[1, 2, 42]]⟩,
  ⟨[], 1, [41, 60], [[41, 42, 60]]⟩,
  ⟨[], 1, [53, 54], [[53, 54, 60]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[4, 5, 54], [0, 2, 5]]⟩,
  ⟨[(1, 3)], 1, [39, 40], [[39, 40, 41]]⟩,
  ⟨[(0, 4)], 1, [52, 55], [[52, 53, 55]]⟩,
  ⟨[(0, 5)], 1, [36, 37], [[36, 37, 40]]⟩,
  ⟨[(0, 5)], 2, [38, 57], [[55, 57, 59], [37, 38, 59]]⟩,
  ⟨[(5, 6)], 1, [33, 34], [[33, 34, 38]]⟩,
  ⟨[(5, 6)], 2, [35, 58], [[34, 35, 61], [57, 58, 61]]⟩,
  ⟨[(1, 6), (4, 7)], 2, [3, 9], [[8, 9, 52], [3, 4, 8]]⟩,
  ⟨[], 1, [7, 50], [[7, 9, 50]]⟩,
  ⟨[], 1, [46, 47], [[46, 47, 50]]⟩,
  ⟨[], 1, [49, 56], [[47, 49, 56]]⟩,
  ⟨[(4, 9)], 2, [44, 45], [[43, 44, 56], [43, 45, 58]]⟩,
  ⟨[(7, 10)], 1, [6, 11], [[6, 7, 11]]⟩,
  ⟨[], 1, [10, 13], [[10, 11, 13]]⟩,
  ⟨[(8, 11)], 2, [14, 48], [[13, 14, 51], [46, 48, 51]]⟩,
  ⟨[(4, 11)], 2, [19, 20], [[18, 20, 49], [18, 19, 48]]⟩,
  ⟨[(4, 12)], 2, [12, 15], [[12, 14, 16], [15, 16, 19]]⟩,
  ⟨[(7, 12)], 1, [29, 30], [[29, 30, 45]]⟩,
  ⟨[(1, 12)], 2, [28, 31], [[28, 30, 32], [31, 32, 35]]⟩,
  ⟨[(1, 13)], 1, [26, 27], [[26, 27, 29]]⟩,
  ⟨[(9, 13)], 2, [23, 25], [[24, 25, 44], [23, 24, 27]]⟩,
  ⟨[(4, 13)], 2, [17, 21], [[17, 20, 22], [21, 22, 25]]⟩,
  ⟨[(0, 2), (1, 6), (2, 10), (3, 8), (4, 11), (5, 7), (6, 13), (7, 14), (8, 11), (10, 12), (11, 13), (12, 14), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[19043401, 300105, 137, 17, 521, 148522570825, 17481, 1086537, 19673551945, 1151505481, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [32], [], [], [22], [], [], [15], [], [14, 15], [], [], [8], [], [], [8, 9], [], [], [0], [], [], [0, 1], [], [3], [], [3, 4], [], [], [5], [], [], [5, 6], [], [], [25], [], [28], [28, 30], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [0, 1, 2, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20], [0, 1, 2], [3, 4, 7], [8, 9, 11, 12, 13, 14, 15], [8, 9, 11, 12, 13, 14, 15, 19, 20], [8, 9, 11], [10], [20], [12, 14, 15], [21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29], [31, 32], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27], [8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [25, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 31, 32, 33], [5, 6, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2774


open D2774
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2774
namespace Bench.D2786
namespace D2786
noncomputable def patch : Patch := ⟨16, 12, [(0, 1), (0, 15), (0, 25), (1, 2), (1, 18), (1, 25), (2, 3), (2, 18), (3, 4), (3, 18), (3, 24), (3, 26), (4, 5), (4, 26), (4, 27), (5, 6), (5, 27), (6, 7), (6, 22), (6, 27), (7, 8), (7, 22), (8, 9), (8, 21), (8, 22), (8, 23), (9, 10), (9, 23), (10, 11), (10, 17), (10, 23), (11, 12), (11, 17), (12, 13), (12, 16), (12, 17), (13, 14), (13, 16), (13, 19), (13, 21), (14, 15), (14, 19), (15, 19), (15, 20), (15, 25), (16, 17), (16, 21), (16, 23), (17, 23), (18, 20), (18, 21), (18, 24), (18, 25), (19, 20), (19, 21), (20, 21), (20, 25), (21, 22), (21, 23), (21, 24), (22, 24), (22, 26), (22, 27), (24, 26), (26, 27)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [42, 43, 53], [[42, 43, 53]]⟩,
  ⟨[], 1, [54, 55], [[53, 54, 55]]⟩,
  ⟨[(2, 3)], 1, [38, 39], [[38, 39, 54]]⟩,
  ⟨[(0, 4)], 2, [36, 40], [[40, 41, 42], [36, 38, 41]]⟩,
  ⟨[(2, 4)], 1, [49, 50], [[49, 50, 55]]⟩,
  ⟨[(1, 5)], 2, [44, 52], [[49, 52, 56], [43, 44, 56]]⟩,
  ⟨[(0, 5)], 1, [37, 46], [[37, 39, 46]]⟩,
  ⟨[(5, 6)], 1, [33, 34], [[33, 34, 37]]⟩,
  ⟨[], 1, [35, 45], [[34, 35, 45]]⟩,
  ⟨[(5, 7)], 2, [48, 58], [[45, 47, 48], [46, 47, 58]]⟩,
  ⟨[(4, 8)], 1, [2], [[1, 2, 44]]⟩,
  ⟨[(0, 7)], 2, [0, 4], [[0, 2, 5], [4, 5, 52]]⟩,
  ⟨[(1, 8)], 1, [51, 59], [[50, 51, 59]]⟩,
  ⟨[(8, 9)], 1, [9, 10], [[9, 10, 51]]⟩,
  ⟨[(1, 10)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(8, 10)], 1, [57, 60], [[57, 59, 60]]⟩,
  ⟨[(4, 11)], 2, [24, 25], [[23, 24, 57], [23, 25, 58]]⟩,
  ⟨[(1, 10), (4, 11)], 2, [11, 61], [[60, 61, 63], [10, 11, 63]]⟩,
  ⟨[(1, 11)], 1, [20, 21], [[20, 21, 24]]⟩,
  ⟨[], 1, [17, 18], [[17, 18, 21]]⟩,
  ⟨[(1, 12)], 2, [19, 64], [[18, 19, 62], [61, 62, 64]]⟩,
  ⟨[(10, 12)], 2, [8, 14], [[8, 11, 13], [13, 14, 64]]⟩,
  ⟨[(10, 12)], 2, [12, 15], [[15, 16, 19], [12, 14, 16]]⟩,
  ⟨[(4, 13)], 1, [22, 27], [[22, 25, 27]]⟩,
  ⟨[(0, 13)], 2, [26, 29], [[26, 27, 30], [29, 30, 48]]⟩,
  ⟨[(5, 13)], 2, [28, 31], [[31, 32, 35], [28, 29, 32]]⟩,
  ⟨[(0, 7), (1, 9), (2, 8), (3, 10), (4, 12), (5, 12), (6, 9), (7, 11), (8, 11), (9, 12), (10, 13), (11, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[19668308297, 609390921, 17, 285956280649, 9975402500425, 9605449, 299337, 34771273, 1097, 4, 2121, 16713],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37], [], [], [], [22], [], [19], [], [18, 19], [], [], [], [7], [], [], [6], [], [], [5, 6], [], [11], [], [], [11, 12], [], [], [4], [], [], [2, 4], [], [1], [], [], [0, 1], [], [28], [], [0, 1, 2, 3, 4, 16, 25, 26, 27, 28, 29], [], [34], [33, 34], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37], [0, 1, 27], [0, 1, 2, 3, 4, 16, 25, 26, 27], [0, 1, 2, 3, 4, 25, 27], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 26, 27, 28, 29, 32, 33, 34, 35, 36, 37], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21], [18, 19, 20], [22, 23], [33, 34, 37], [0, 1, 2, 3, 4, 16, 25, 26, 27, 28, 29, 35], [0, 1, 2, 3, 4, 16, 25, 26, 27, 28, 29, 33, 34, 35, 36, 37], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37], [11, 12, 15], [16], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17], [5, 6, 7, 8, 9, 10, 13, 14], [5, 6, 7, 8, 9, 10], [5, 6, 9], [14], [7, 8]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2786


open D2786
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2786
noncomputable def D2774seed1_0 := weave 24 Bench.D2774.init Bench.D2786.init
theorem D2774v0 : Verified Wide16x1.dims Wide16x1.wires D2774seed1_0 0 D2774seed1_0 := start _ _ _
def D2774x3 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (weave 24 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [2, 42], [[1, 2, 42]]⟩,
  ⟨[], 1, [41, 60], [[41, 42, 60]]⟩,
  ⟨[], 1, [53, 54], [[53, 54, 60]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[4, 5, 54], [0, 2, 5]]⟩,
  ⟨[(1, 3)], 1, [39, 40], [[39, 40, 41]]⟩,
  ⟨[(0, 4)], 1, [52, 55], [[52, 53, 55]]⟩,
  ⟨[(0, 5)], 1, [36, 37], [[36, 37, 40]]⟩,
  ⟨[(0, 5)], 2, [38, 57], [[55, 57, 59], [37, 38, 59]]⟩,
  ⟨[(5, 6)], 1, [33, 34], [[33, 34, 38]]⟩,
  ⟨[(5, 6)], 2, [35, 58], [[34, 35, 61], [57, 58, 61]]⟩,
  ⟨[(1, 6), (4, 7)], 2, [3, 9], [[8, 9, 52], [3, 4, 8]]⟩,
  ⟨[], 1, [7, 50], [[7, 9, 50]]⟩,
  ⟨[], 1, [46, 47], [[46, 47, 50]]⟩,
  ⟨[], 1, [49, 56], [[47, 49, 56]]⟩,
  ⟨[(4, 9)], 2, [44, 45], [[43, 44, 56], [43, 45, 58]]⟩,
  ⟨[(7, 10)], 1, [6, 11], [[6, 7, 11]]⟩,
  ⟨[], 1, [10, 13], [[10, 11, 13]]⟩,
  ⟨[(8, 11)], 2, [14, 48], [[13, 14, 51], [46, 48, 51]]⟩,
  ⟨[(4, 11)], 2, [19, 20], [[18, 20, 49], [18, 19, 48]]⟩,
  ⟨[(4, 12)], 2, [12, 15], [[12, 14, 16], [15, 16, 19]]⟩,
  ⟨[(7, 12)], 1, [29, 30], [[29, 30, 45]]⟩,
  ⟨[(1, 12)], 2, [28, 31], [[28, 30, 32], [31, 32, 35]]⟩,
  ⟨[(1, 13)], 1, [26, 27], [[26, 27, 29]]⟩,
  ⟨[(9, 13)], 2, [23, 25], [[24, 25, 44], [23, 24, 27]]⟩,
  ⟨[(4, 13)], 2, [17, 21], [[17, 20, 22], [21, 22, 25]]⟩,
  ⟨[(0, 2), (1, 6), (2, 10), (3, 8), (4, 11), (5, 7), (6, 13), (7, 14), (8, 11), (10, 12), (11, 13), (12, 14), (13, 14)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [42, 43, 53], [[42, 43, 53]]⟩,
  ⟨[], 1, [54, 55], [[53, 54, 55]]⟩,
  ⟨[(2, 3)], 1, [38, 39], [[38, 39, 54]]⟩,
  ⟨[(0, 4)], 2, [36, 40], [[40, 41, 42], [36, 38, 41]]⟩,
  ⟨[(2, 4)], 1, [49, 50], [[49, 50, 55]]⟩,
  ⟨[(1, 5)], 2, [44, 52], [[49, 52, 56], [43, 44, 56]]⟩,
  ⟨[(0, 5)], 1, [37, 46], [[37, 39, 46]]⟩,
  ⟨[(5, 6)], 1, [33, 34], [[33, 34, 37]]⟩,
  ⟨[], 1, [35, 45], [[34, 35, 45]]⟩,
  ⟨[(5, 7)], 2, [48, 58], [[45, 47, 48], [46, 47, 58]]⟩,
  ⟨[(4, 8)], 1, [2], [[1, 2, 44]]⟩,
  ⟨[(0, 7)], 2, [0, 4], [[0, 2, 5], [4, 5, 52]]⟩,
  ⟨[(1, 8)], 1, [51, 59], [[50, 51, 59]]⟩,
  ⟨[(8, 9)], 1, [9, 10], [[9, 10, 51]]⟩,
  ⟨[(1, 10)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(8, 10)], 1, [57, 60], [[57, 59, 60]]⟩,
  ⟨[(4, 11)], 2, [24, 25], [[23, 24, 57], [23, 25, 58]]⟩,
  ⟨[(1, 10), (4, 11)], 2, [11, 61], [[60, 61, 63], [10, 11, 63]]⟩,
  ⟨[(1, 11)], 1, [20, 21], [[20, 21, 24]]⟩,
  ⟨[], 1, [17, 18], [[17, 18, 21]]⟩,
  ⟨[(1, 12)], 2, [19, 64], [[18, 19, 62], [61, 62, 64]]⟩,
  ⟨[(10, 12)], 2, [8, 14], [[8, 11, 13], [13, 14, 64]]⟩,
  ⟨[(10, 12)], 2, [12, 15], [[15, 16, 19], [12, 14, 16]]⟩,
  ⟨[(4, 13)], 1, [22, 27], [[22, 25, 27]]⟩,
  ⟨[(0, 13)], 2, [26, 29], [[26, 27, 30], [29, 30, 48]]⟩,
  ⟨[(5, 13)], 2, [28, 31], [[31, 32, 35], [28, 29, 32]]⟩,
  ⟨[(0, 7), (1, 9), (2, 8), (3, 10), (4, 12), (5, 12), (6, 9), (7, 11), (8, 11), (9, 12), (10, 13), (11, 14)], 0, [], []⟩] cnv)))))))
theorem D2774ck3 : checkChunk Wide16x1.dims Wide16x1.wires D2774x3 3 D2774seed1_0 = true := by decide +kernel
theorem D2774v3 : Verified Wide16x1.dims Wide16x1.wires D2774seed1_0 3 D2774x3 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D2774v0 D2774ck3
def D2774x6 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D2774x3)))))
theorem D2774ck6 : checkChunk Wide16x1.dims Wide16x1.wires D2774x6 3 D2774x3 = true := by decide +kernel
theorem D2774v6 : Verified Wide16x1.dims Wide16x1.wires D2774seed1_0 6 D2774x6 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D2774v3 D2774ck6
def D2774x9 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D2774x6)))))
theorem D2774ck9 : checkChunk Wide16x1.dims Wide16x1.wires D2774x9 3 D2774x6 = true := by decide +kernel
theorem D2774v9 : Verified Wide16x1.dims Wide16x1.wires D2774seed1_0 9 D2774x9 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D2774v6 D2774ck9
def D2774x12 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D2774x9)))))
theorem D2774ck12 : checkChunk Wide16x1.dims Wide16x1.wires D2774x12 3 D2774x9 = true := by decide +kernel
theorem D2774v12 : Verified Wide16x1.dims Wide16x1.wires D2774seed1_0 12 D2774x12 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D2774v9 D2774ck12
def D2774x15 := expandRows Wide16x1.dims (snapshot% (compressRows Wide16x1.dims (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires (Probe.Feasible.step Wide16x1.dims Wide16x1.wires D2774x12)))))
theorem D2774ck15 : checkChunk Wide16x1.dims Wide16x1.wires D2774x15 3 D2774x12 = true := by decide +kernel
theorem D2774v15 : Verified Wide16x1.dims Wide16x1.wires D2774seed1_0 15 D2774x15 := chunk_verified (n:=3) Wide16x1.good Wide16x1.perm D2774v12 D2774ck15
theorem D2774ck17 : checkChunk Wide16x1.dims Wide16x1.wires (validMask Wide16x1.dims) 2 D2774x15 = true := by decide +kernel
theorem D2774v17 : Verified Wide16x1.dims Wide16x1.wires D2774seed1_0 17 (validMask Wide16x1.dims) := chunk_verified (n:=2) Wide16x1.good Wide16x1.perm D2774v15 D2774ck17
theorem D2774split1_0 : Full gs net Bench.D2774.init 17 ∧ Full gs net Bench.D2786.init 17 :=
  split_batch (n:=24) routing.layout Wide16x1.good Wide16x1.mapped rfl D2774v17
theorem Bench.D2774.result : Certified Bench.D2774.D2774.patch 17 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2774.program_ok routing D2774split1_0.1
#print axioms Bench.D2774.result
theorem Bench.D2786.result : Certified Bench.D2786.D2786.patch 17 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2786.program_ok routing D2774split1_0.2
#print axioms Bench.D2786.result
