import Filter0_0
import Filter0_1
import Filter0_2
import Filter0_3
import Filter0_4
import Filter0_5
import Filter0_6
import Filter0_7
import Filter0_8
import Filter0_9
import Filter0_10
import Filter0_11
import Filter0_12
import Filter0_13
import Filter0_14
import Filter0_15
import Filter0_16
import Filter0_17
import Filter0_18
import Filter0_19
import Filter0_20
import Filter0_21
import Filter0_22
import Filter0_23
import Filter0_24
import Filter0_25
import Filter0_26
import Filter0_27
import Filter0_28
import Filter0_29
import Filter0_30
import Filter0_31
import FilterOne
import Filter2

namespace DFlat.Flat
open Plane
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private theorem emptyStage (t : Test) : Stage t [] [] := by
  intro x h; contradiction

private noncomputable def middles := [out0,out1,out2,out3,out4,out5,out6,out7,out8,out9,out10,out11,out12,out13,out14,out15,out16,out17,out18,out19,out20,out21,out22,out23,out24,out25,out26,out27,out28,out29,out30,out31].flatten

private theorem start : Stage tree0 states middles := by
  unfold states groups middles
  simp only [List.flatten_cons,List.flatten_nil,expand,List.flatMap_append,List.flatMap_nil]
  exact join test0_0 (join test0_1 (join test0_2 (join test0_3 (join test0_4 (join test0_5 (join test0_6 (join test0_7 (join test0_8 (join test0_9 (join test0_10 (join test0_11 (join test0_12 (join test0_13 (join test0_14 (join test0_15 (join test0_16 (join test0_17 (join test0_18 (join test0_19 (join test0_20 (join test0_21 (join test0_22 (join test0_23 (join test0_24 (join test0_25 (join test0_26 (join test0_27 (join test0_28 (join test0_29 (join test0_30 (join test0_31 (emptyStage _))))))))))))))))))))))))))))))))

private theorem first : Stage tree0 states pool1 := by
  have h : middles = pool1 := by
    have eq : (middles.map fun s => (s.word,s.bits)) = pool1.map (fun s => (s.word,s.bits)) := by
      decide +kernel
    have z := congrArg (List.map (fun p => State.mk p.1 p.2)) eq
    simpa [List.map_map,Function.comp_def] using z
  rw [← h]; exact start

private theorem second : Stage tree1 pool1 pool2 := by
  have h : end1 = pool2 := by
    have eq : (end1.map fun s => (s.word,s.bits)) = pool2.map (fun s => (s.word,s.bits)) := by
      decide +kernel
    have z := congrArg (List.map (fun p => State.mk p.1 p.2)) eq
    simpa [List.map_map,Function.comp_def] using z
  rw [← h]; exact test1

theorem third {n e f : Nat} {G : Plane.Rotation n e f} {x} {t : G.Triangulated} {k}
    (input : Region t states x (k+3)) : Region t pool3 x k :=
  test2.shrink (second.shrink (first.shrink input))

#print axioms third
end DFlat.Flat
