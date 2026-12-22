import Wide15x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires15 Routes15
namespace Bench.D0694
namespace D0694
noncomputable def patch : Patch := ⟨15, 10, [(0, 1), (0, 14), (0, 23), (1, 2), (1, 20), (1, 23), (2, 3), (2, 20), (3, 4), (3, 20), (3, 21), (4, 5), (4, 21), (5, 6), (5, 15), (5, 16), (5, 21), (6, 7), (6, 15), (7, 8), (7, 15), (7, 24), (8, 9), (8, 24), (9, 10), (9, 17), (9, 24), (10, 11), (10, 16), (10, 17), (10, 18), (11, 12), (11, 18), (12, 13), (12, 18), (12, 22), (13, 14), (13, 22), (14, 19), (14, 22), (14, 23), (15, 16), (15, 17), (15, 24), (16, 17), (16, 18), (16, 19), (16, 21), (17, 24), (18, 19), (18, 22), (19, 20), (19, 21), (19, 22), (19, 23), (20, 21), (20, 23)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 40], [[1, 2, 40]]⟩,
  ⟨[], 1, [38, 54], [[38, 40, 54]]⟩,
  ⟨[], 1, [51, 56], [[51, 54, 56]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[4, 5, 56], [0, 2, 5]]⟩,
  ⟨[(0, 3)], 1, [52, 55], [[51, 52, 55]]⟩,
  ⟨[(3, 4)], 1, [46, 47], [[46, 47, 52]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 47]]⟩,
  ⟨[], 1, [11, 12], [[11, 12, 16]]⟩,
  ⟨[(3, 6)], 2, [8, 9], [[8, 10, 12], [9, 10, 55]]⟩,
  ⟨[(4, 7)], 1, [45, 49], [[45, 46, 49]]⟩,
  ⟨[(1, 7)], 2, [39, 50], [[38, 39, 53], [49, 50, 53]]⟩,
  ⟨[(5, 8)], 1, [14, 41], [[14, 15, 41]]⟩,
  ⟨[(1, 9)], 1, [28, 30], [[28, 30, 45]]⟩,
  ⟨[(1, 10)], 2, [29, 42], [[28, 29, 44], [41, 42, 44]]⟩,
  ⟨[(0, 9), (4, 10)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(5, 10)], 1, [34, 35], [[34, 35, 50]]⟩,
  ⟨[(1, 11)], 2, [27, 31], [[27, 30, 32], [31, 32, 34]]⟩,
  ⟨[(4, 11)], 1, [43, 48], [[42, 43, 48]]⟩,
  ⟨[(0, 11)], 2, [24, 26], [[24, 25, 29], [25, 26, 48]]⟩,
  ⟨[(1, 11), (7, 12)], 2, [33, 36], [[36, 37, 39], [33, 35, 37]]⟩,
  ⟨[(7, 12)], 1, [22, 23], [[22, 23, 26]]⟩,
  ⟨[(0, 12)], 2, [19, 20], [[19, 21, 23], [20, 21, 43]]⟩,
  ⟨[(8, 12)], 2, [13, 17], [[17, 18, 20], [13, 14, 18]]⟩,
  ⟨[(0, 2), (1, 9), (2, 5), (3, 6), (4, 6), (5, 12), (6, 13), (7, 8), (8, 12), (11, 13), (12, 13)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18761, 35145, 38414665, 1095379273, 354490657097, 17, 1097, 36663077193, 4, 2238793],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32], [], [], [], [29], [], [14], [], [13, 14], [], [], [22], [], [], [], [22, 24], [], [1], [], [0, 1], [], [], [2], [], [], [2, 4], [], [0, 1, 2, 3, 4, 7, 8, 9, 15, 16, 18], [7], [], [], [10], [], [10, 11], [], [], [6], [], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [18], [0, 1, 2, 3, 4, 8, 9], [0, 1, 3], [0, 1, 2, 3, 4, 8, 9, 16, 18], [0, 1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21], [22, 24, 25], [2, 4, 8], [5, 6, 10, 11, 12, 19, 20], [10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26], [5, 6, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30], [13, 14, 23], [28, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0694


open D0694
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0694
namespace Bench.D3554
namespace D3554
noncomputable def patch : Patch := ⟨15, 10, [(0, 1), (0, 14), (0, 23), (1, 2), (1, 20), (1, 23), (2, 3), (2, 20), (3, 4), (3, 15), (3, 16), (3, 20), (4, 5), (4, 16), (4, 21), (5, 6), (5, 21), (6, 7), (6, 17), (6, 21), (7, 8), (7, 17), (8, 9), (8, 15), (8, 17), (8, 18), (9, 10), (9, 18), (10, 11), (10, 18), (10, 22), (11, 12), (11, 22), (12, 13), (12, 19), (12, 22), (12, 24), (13, 14), (13, 24), (14, 23), (14, 24), (15, 16), (15, 17), (15, 18), (15, 19), (15, 20), (16, 17), (16, 21), (17, 21), (18, 19), (18, 22), (19, 20), (19, 22), (19, 23), (19, 24), (20, 23), (23, 24)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [46, 47, 48], [[46, 47, 48]]⟩,
  ⟨[(1, 2)], 1, [13, 14], [[13, 14, 47]]⟩,
  ⟨[(0, 3)], 1, [41, 42], [[41, 42, 46]]⟩,
  ⟨[(2, 4)], 2, [8, 9], [[9, 10, 41], [8, 10, 13]]⟩,
  ⟨[(2, 4)], 1, [23, 24], [[23, 24, 42]]⟩,
  ⟨[(4, 5)], 1, [25, 43], [[23, 25, 43]]⟩,
  ⟨[], 1, [44, 49], [[43, 44, 49]]⟩,
  ⟨[(2, 7)], 2, [11, 51], [[9, 11, 45], [44, 45, 51]]⟩,
  ⟨[], 1, [53, 55], [[51, 53, 55]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 55]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [39], [[1, 2, 39]]⟩,
  ⟨[(7, 9)], 2, [40, 54], [[39, 40, 56], [53, 54, 56]]⟩,
  ⟨[(1, 10)], 1, [18, 19], [[18, 19, 48]]⟩,
  ⟨[(0, 10)], 2, [12, 15], [[12, 14, 16], [15, 16, 19]]⟩,
  ⟨[(9, 11)], 1, [37, 38], [[37, 38, 40]]⟩,
  ⟨[(1, 11)], 2, [33, 34], [[33, 36, 38], [34, 36, 54]]⟩,
  ⟨[(0, 11), (4, 12)], 2, [17, 20], [[17, 18, 21], [20, 21, 24]]⟩,
  ⟨[(6, 11), (8, 12)], 2, [3, 6], [[3, 4, 7], [6, 7, 11]]⟩,
  ⟨[(2, 11), (4, 12)], 2, [35, 50], [[34, 35, 52], [49, 50, 52]]⟩,
  ⟨[(5, 12)], 1, [22, 27], [[22, 25, 27]]⟩,
  ⟨[(5, 12)], 2, [26, 30], [[26, 27, 29], [29, 30, 50]]⟩,
  ⟨[(11, 12)], 2, [28, 31], [[28, 30, 32], [31, 32, 35]]⟩,
  ⟨[(0, 7), (1, 2), (2, 4), (4, 10), (5, 9), (7, 8), (8, 9), (9, 11), (10, 12), (11, 13), (12, 13)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 1097, 299337, 34771273, 19668308297, 17, 16713, 1146261833, 4, 71207915849],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32], [], [], [], [20], [], [7], [], [], [], [7, 8], [], [29], [], [], [14], [], [], [14, 15], [], [9], [], [9, 10, 14, 15, 16, 27, 28, 29, 30, 31, 32], [9, 10], [], [], [4], [], [2, 4], [], [], [0], [], [], [0, 1], [], [], [11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32], [11, 13], [28], [14, 15, 16, 28, 29, 30, 31, 32], [9, 10, 14, 15, 16, 26, 27, 28, 29, 30, 31, 32], [0, 1, 2, 3, 4, 5, 6, 9, 10, 14, 15, 16, 25, 26, 27, 28, 29, 30, 31, 32], [7, 8, 23], [14, 15, 16, 29, 31, 32], [29, 31], [14, 15, 16], [0, 1, 2, 3, 4, 5, 6], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32], [0, 1, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32], [12], [20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3554


open D3554
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3554
noncomputable def D0694seed1_0 := weave 22 Bench.D0694.init Bench.D3554.init
theorem D0694v0 : Verified Wide15x1.dims Wide15x1.wires D0694seed1_0 0 D0694seed1_0 := start _ _ _
def D0694x4 := expandRows Wide15x1.dims (snapshot% (compressRows Wide15x1.dims (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (weave 22 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [2, 40], [[1, 2, 40]]⟩,
  ⟨[], 1, [38, 54], [[38, 40, 54]]⟩,
  ⟨[], 1, [51, 56], [[51, 54, 56]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[4, 5, 56], [0, 2, 5]]⟩,
  ⟨[(0, 3)], 1, [52, 55], [[51, 52, 55]]⟩,
  ⟨[(3, 4)], 1, [46, 47], [[46, 47, 52]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 47]]⟩,
  ⟨[], 1, [11, 12], [[11, 12, 16]]⟩,
  ⟨[(3, 6)], 2, [8, 9], [[8, 10, 12], [9, 10, 55]]⟩,
  ⟨[(4, 7)], 1, [45, 49], [[45, 46, 49]]⟩,
  ⟨[(1, 7)], 2, [39, 50], [[38, 39, 53], [49, 50, 53]]⟩,
  ⟨[(5, 8)], 1, [14, 41], [[14, 15, 41]]⟩,
  ⟨[(1, 9)], 1, [28, 30], [[28, 30, 45]]⟩,
  ⟨[(1, 10)], 2, [29, 42], [[28, 29, 44], [41, 42, 44]]⟩,
  ⟨[(0, 9), (4, 10)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(5, 10)], 1, [34, 35], [[34, 35, 50]]⟩,
  ⟨[(1, 11)], 2, [27, 31], [[27, 30, 32], [31, 32, 34]]⟩,
  ⟨[(4, 11)], 1, [43, 48], [[42, 43, 48]]⟩,
  ⟨[(0, 11)], 2, [24, 26], [[24, 25, 29], [25, 26, 48]]⟩,
  ⟨[(1, 11), (7, 12)], 2, [33, 36], [[36, 37, 39], [33, 35, 37]]⟩,
  ⟨[(7, 12)], 1, [22, 23], [[22, 23, 26]]⟩,
  ⟨[(0, 12)], 2, [19, 20], [[19, 21, 23], [20, 21, 43]]⟩,
  ⟨[(8, 12)], 2, [13, 17], [[17, 18, 20], [13, 14, 18]]⟩,
  ⟨[(0, 2), (1, 9), (2, 5), (3, 6), (4, 6), (5, 12), (6, 13), (7, 8), (8, 12), (11, 13), (12, 13)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [46, 47, 48], [[46, 47, 48]]⟩,
  ⟨[(1, 2)], 1, [13, 14], [[13, 14, 47]]⟩,
  ⟨[(0, 3)], 1, [41, 42], [[41, 42, 46]]⟩,
  ⟨[(2, 4)], 2, [8, 9], [[9, 10, 41], [8, 10, 13]]⟩,
  ⟨[(2, 4)], 1, [23, 24], [[23, 24, 42]]⟩,
  ⟨[(4, 5)], 1, [25, 43], [[23, 25, 43]]⟩,
  ⟨[], 1, [44, 49], [[43, 44, 49]]⟩,
  ⟨[(2, 7)], 2, [11, 51], [[9, 11, 45], [44, 45, 51]]⟩,
  ⟨[], 1, [53, 55], [[51, 53, 55]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 55]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [39], [[1, 2, 39]]⟩,
  ⟨[(7, 9)], 2, [40, 54], [[39, 40, 56], [53, 54, 56]]⟩,
  ⟨[(1, 10)], 1, [18, 19], [[18, 19, 48]]⟩,
  ⟨[(0, 10)], 2, [12, 15], [[12, 14, 16], [15, 16, 19]]⟩,
  ⟨[(9, 11)], 1, [37, 38], [[37, 38, 40]]⟩,
  ⟨[(1, 11)], 2, [33, 34], [[33, 36, 38], [34, 36, 54]]⟩,
  ⟨[(0, 11), (4, 12)], 2, [17, 20], [[17, 18, 21], [20, 21, 24]]⟩,
  ⟨[(6, 11), (8, 12)], 2, [3, 6], [[3, 4, 7], [6, 7, 11]]⟩,
  ⟨[(2, 11), (4, 12)], 2, [35, 50], [[34, 35, 52], [49, 50, 52]]⟩,
  ⟨[(5, 12)], 1, [22, 27], [[22, 25, 27]]⟩,
  ⟨[(5, 12)], 2, [26, 30], [[26, 27, 29], [29, 30, 50]]⟩,
  ⟨[(11, 12)], 2, [28, 31], [[28, 30, 32], [31, 32, 35]]⟩,
  ⟨[(0, 7), (1, 2), (2, 4), (4, 10), (5, 9), (7, 8), (8, 9), (9, 11), (10, 12), (11, 13), (12, 13)], 0, [], []⟩] cnv))))))))
theorem D0694ck4 : checkChunk Wide15x1.dims Wide15x1.wires D0694x4 4 D0694seed1_0 = true := by decide +kernel
theorem D0694v4 : Verified Wide15x1.dims Wide15x1.wires D0694seed1_0 4 D0694x4 := chunk_verified (n:=4) Wide15x1.good Wide15x1.perm D0694v0 D0694ck4
def D0694x8 := expandRows Wide15x1.dims (snapshot% (compressRows Wide15x1.dims (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires D0694x4))))))
theorem D0694ck8 : checkChunk Wide15x1.dims Wide15x1.wires D0694x8 4 D0694x4 = true := by decide +kernel
theorem D0694v8 : Verified Wide15x1.dims Wide15x1.wires D0694seed1_0 8 D0694x8 := chunk_verified (n:=4) Wide15x1.good Wide15x1.perm D0694v4 D0694ck8
def D0694x12 := expandRows Wide15x1.dims (snapshot% (compressRows Wide15x1.dims (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires D0694x8))))))
theorem D0694ck12 : checkChunk Wide15x1.dims Wide15x1.wires D0694x12 4 D0694x8 = true := by decide +kernel
theorem D0694v12 : Verified Wide15x1.dims Wide15x1.wires D0694seed1_0 12 D0694x12 := chunk_verified (n:=4) Wide15x1.good Wide15x1.perm D0694v8 D0694ck12
def D0694x16 := expandRows Wide15x1.dims (snapshot% (compressRows Wide15x1.dims (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires D0694x12))))))
theorem D0694ck16 : checkChunk Wide15x1.dims Wide15x1.wires D0694x16 4 D0694x12 = true := by decide +kernel
theorem D0694v16 : Verified Wide15x1.dims Wide15x1.wires D0694seed1_0 16 D0694x16 := chunk_verified (n:=4) Wide15x1.good Wide15x1.perm D0694v12 D0694ck16
def D0694x20 := expandRows Wide15x1.dims (snapshot% (compressRows Wide15x1.dims (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires D0694x16))))))
theorem D0694ck20 : checkChunk Wide15x1.dims Wide15x1.wires D0694x20 4 D0694x16 = true := by decide +kernel
theorem D0694v20 : Verified Wide15x1.dims Wide15x1.wires D0694seed1_0 20 D0694x20 := chunk_verified (n:=4) Wide15x1.good Wide15x1.perm D0694v16 D0694ck20
theorem D0694ck23 : checkChunk Wide15x1.dims Wide15x1.wires (validMask Wide15x1.dims) 3 D0694x20 = true := by decide +kernel
theorem D0694v23 : Verified Wide15x1.dims Wide15x1.wires D0694seed1_0 23 (validMask Wide15x1.dims) := chunk_verified (n:=3) Wide15x1.good Wide15x1.perm D0694v20 D0694ck23
theorem D0694split1_0 : Full gs net Bench.D0694.init 23 ∧ Full gs net Bench.D3554.init 23 :=
  split_batch (n:=22) routing.layout Wide15x1.good Wide15x1.mapped rfl D0694v23
theorem Bench.D0694.result : Certified Bench.D0694.D0694.patch 23 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0694.program_ok routing D0694split1_0.1
#print axioms Bench.D0694.result
theorem Bench.D3554.result : Certified Bench.D3554.D3554.patch 23 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3554.program_ok routing D0694split1_0.2
#print axioms Bench.D3554.result
