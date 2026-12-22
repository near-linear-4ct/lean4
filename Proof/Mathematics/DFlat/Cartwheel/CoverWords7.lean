import DFlat.Cartwheel.Numeric
import DFlat.Cartwheel.AllWords7

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace DFlat.Cartwheel
theorem Check7_555 : middleBucket 7 5 5 5 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=5) (b:=5) (c:=5) (by decide +kernel)) ?_
  have h : fast 7 5 5 5 = ((((packs7.drop 0).take 16).flatten).drop 0).take 501 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_556 : middleBucket 7 5 5 6 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=5) (b:=5) (c:=6) (by decide +kernel)) ?_
  have h : fast 7 5 5 6 = ((((packs7.drop 15).take 17).flatten).drop 21).take 492 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_557 : middleBucket 7 5 5 7 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=5) (b:=5) (c:=7) (by decide +kernel)) ?_
  have h : fast 7 5 5 7 = ((((packs7.drop 31).take 16).flatten).drop 1).take 484 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_558 : middleBucket 7 5 5 8 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=5) (b:=5) (c:=8) (by decide +kernel)) ?_
  have h : fast 7 5 5 8 = ((((packs7.drop 46).take 16).flatten).drop 5).take 476 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_559 : middleBucket 7 5 5 9 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=5) (b:=5) (c:=9) (by decide +kernel)) ?_
  have h : fast 7 5 5 9 = ((((packs7.drop 61).take 15).flatten).drop 1).take 468 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_565 : middleBucket 7 5 6 5 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=5) (b:=6) (c:=5) (by decide +kernel)) ?_
  have h : fast 7 5 6 5 = ((((packs7.drop 75).take 13).flatten).drop 21).take 368 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_566 : middleBucket 7 5 6 6 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=5) (b:=6) (c:=6) (by decide +kernel)) ?_
  have h : fast 7 5 6 6 = ((((packs7.drop 87).take 14).flatten).drop 5).take 437 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_567 : middleBucket 7 5 6 7 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=5) (b:=6) (c:=7) (by decide +kernel)) ?_
  have h : fast 7 5 6 7 = ((((packs7.drop 100).take 15).flatten).drop 26).take 429 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_568 : middleBucket 7 5 6 8 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=5) (b:=6) (c:=8) (by decide +kernel)) ?_
  have h : fast 7 5 6 8 = ((((packs7.drop 114).take 14).flatten).drop 7).take 421 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_569 : middleBucket 7 5 6 9 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=5) (b:=6) (c:=9) (by decide +kernel)) ?_
  have h : fast 7 5 6 9 = ((((packs7.drop 127).take 14).flatten).drop 12).take 413 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_575 : middleBucket 7 5 7 5 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=5) (b:=7) (c:=5) (by decide +kernel)) ?_
  have h : fast 7 5 7 5 = ((((packs7.drop 140).take 9).flatten).drop 9).take 252 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_576 : middleBucket 7 5 7 6 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=5) (b:=7) (c:=6) (by decide +kernel)) ?_
  have h : fast 7 5 7 6 = ((((packs7.drop 148).take 13).flatten).drop 5).take 384 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_577 : middleBucket 7 5 7 7 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=5) (b:=7) (c:=7) (by decide +kernel)) ?_
  have h : fast 7 5 7 7 = ((((packs7.drop 160).take 12).flatten).drop 5).take 376 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_578 : middleBucket 7 5 7 8 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=5) (b:=7) (c:=8) (by decide +kernel)) ?_
  have h : fast 7 5 7 8 = ((((packs7.drop 171).take 13).flatten).drop 29).take 368 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_579 : middleBucket 7 5 7 9 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=5) (b:=7) (c:=9) (by decide +kernel)) ?_
  have h : fast 7 5 7 9 = ((((packs7.drop 183).take 12).flatten).drop 13).take 360 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_585 : middleBucket 7 5 8 5 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=5) (b:=8) (c:=5) (by decide +kernel)) ?_
  have h : fast 7 5 8 5 = ((((packs7.drop 194).take 6).flatten).drop 21).take 152 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_586 : middleBucket 7 5 8 6 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=5) (b:=8) (c:=6) (by decide +kernel)) ?_
  have h : fast 7 5 8 6 = ((((packs7.drop 199).take 11).flatten).drop 13).take 333 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_587 : middleBucket 7 5 8 7 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=5) (b:=8) (c:=7) (by decide +kernel)) ?_
  have h : fast 7 5 8 7 = ((((packs7.drop 209).take 11).flatten).drop 26).take 325 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_588 : middleBucket 7 5 8 8 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=5) (b:=8) (c:=8) (by decide +kernel)) ?_
  have h : fast 7 5 8 8 = ((((packs7.drop 219).take 11).flatten).drop 31).take 317 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_589 : middleBucket 7 5 8 9 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=5) (b:=8) (c:=9) (by decide +kernel)) ?_
  have h : fast 7 5 8 9 = ((((packs7.drop 229).take 11).flatten).drop 28).take 309 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_595 : middleBucket 7 5 9 5 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=5) (b:=9) (c:=5) (by decide +kernel)) ?_
  have h : fast 7 5 9 5 = ((((packs7.drop 239).take 3).flatten).drop 17).take 68 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_596 : middleBucket 7 5 9 6 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=5) (b:=9) (c:=6) (by decide +kernel)) ?_
  have h : fast 7 5 9 6 = ((((packs7.drop 241).take 10).flatten).drop 21).take 284 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_597 : middleBucket 7 5 9 7 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=5) (b:=9) (c:=7) (by decide +kernel)) ?_
  have h : fast 7 5 9 7 = ((((packs7.drop 250).take 10).flatten).drop 17).take 276 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_598 : middleBucket 7 5 9 8 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=5) (b:=9) (c:=8) (by decide +kernel)) ?_
  have h : fast 7 5 9 8 = ((((packs7.drop 259).take 9).flatten).drop 5).take 268 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_599 : middleBucket 7 5 9 9 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=5) (b:=9) (c:=9) (by decide +kernel)) ?_
  have h : fast 7 5 9 9 = ((((packs7.drop 267).take 9).flatten).drop 17).take 260 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_655 : middleBucket 7 6 5 5 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=6) (b:=5) (c:=5) (by decide +kernel)) ?_
  have h : fast 7 6 5 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_656 : middleBucket 7 6 5 6 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=6) (b:=5) (c:=6) (by decide +kernel)) ?_
  have h : fast 7 6 5 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_657 : middleBucket 7 6 5 7 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=6) (b:=5) (c:=7) (by decide +kernel)) ?_
  have h : fast 7 6 5 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_658 : middleBucket 7 6 5 8 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=6) (b:=5) (c:=8) (by decide +kernel)) ?_
  have h : fast 7 6 5 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_659 : middleBucket 7 6 5 9 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=6) (b:=5) (c:=9) (by decide +kernel)) ?_
  have h : fast 7 6 5 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_665 : middleBucket 7 6 6 5 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=6) (b:=6) (c:=5) (by decide +kernel)) ?_
  have h : fast 7 6 6 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_666 : middleBucket 7 6 6 6 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=6) (b:=6) (c:=6) (by decide +kernel)) ?_
  have h : fast 7 6 6 6 = ((((packs7.drop 275).take 7).flatten).drop 21).take 193 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_667 : middleBucket 7 6 6 7 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=6) (b:=6) (c:=7) (by decide +kernel)) ?_
  have h : fast 7 6 6 7 = ((((packs7.drop 281).take 7).flatten).drop 22).take 186 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_668 : middleBucket 7 6 6 8 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=6) (b:=6) (c:=8) (by decide +kernel)) ?_
  have h : fast 7 6 6 8 = ((((packs7.drop 287).take 7).flatten).drop 16).take 180 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_669 : middleBucket 7 6 6 9 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=6) (b:=6) (c:=9) (by decide +kernel)) ?_
  have h : fast 7 6 6 9 = ((((packs7.drop 293).take 6).flatten).drop 4).take 174 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_675 : middleBucket 7 6 7 5 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=6) (b:=7) (c:=5) (by decide +kernel)) ?_
  have h : fast 7 6 7 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_676 : middleBucket 7 6 7 6 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=6) (b:=7) (c:=6) (by decide +kernel)) ?_
  have h : fast 7 6 7 6 = ((((packs7.drop 298).take 5).flatten).drop 18).take 126 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_677 : middleBucket 7 6 7 7 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=6) (b:=7) (c:=7) (by decide +kernel)) ?_
  have h : fast 7 6 7 7 = ((((packs7.drop 302).take 6).flatten).drop 16).take 154 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_678 : middleBucket 7 6 7 8 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=6) (b:=7) (c:=8) (by decide +kernel)) ?_
  have h : fast 7 6 7 8 = ((((packs7.drop 307).take 5).flatten).drop 10).take 148 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_679 : middleBucket 7 6 7 9 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=6) (b:=7) (c:=9) (by decide +kernel)) ?_
  have h : fast 7 6 7 9 = ((((packs7.drop 311).take 6).flatten).drop 30).take 142 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_685 : middleBucket 7 6 8 5 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=6) (b:=8) (c:=5) (by decide +kernel)) ?_
  have h : fast 7 6 8 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_686 : middleBucket 7 6 8 6 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=6) (b:=8) (c:=6) (by decide +kernel)) ?_
  have h : fast 7 6 8 6 = ((((packs7.drop 316).take 3).flatten).drop 12).take 72 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_687 : middleBucket 7 6 8 7 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=6) (b:=8) (c:=7) (by decide +kernel)) ?_
  have h : fast 7 6 8 7 = ((((packs7.drop 318).take 5).flatten).drop 20).take 124 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_688 : middleBucket 7 6 8 8 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=6) (b:=8) (c:=8) (by decide +kernel)) ?_
  have h : fast 7 6 8 8 = ((((packs7.drop 322).take 5).flatten).drop 16).take 118 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_689 : middleBucket 7 6 8 9 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=6) (b:=8) (c:=9) (by decide +kernel)) ?_
  have h : fast 7 6 8 9 = ((((packs7.drop 326).take 4).flatten).drop 6).take 112 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_695 : middleBucket 7 6 9 5 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=6) (b:=9) (c:=5) (by decide +kernel)) ?_
  have h : fast 7 6 9 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_696 : middleBucket 7 6 9 6 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=6) (b:=9) (c:=6) (by decide +kernel)) ?_
  have h : fast 7 6 9 6 = ((((packs7.drop 329).take 2).flatten).drop 22).take 30 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_697 : middleBucket 7 6 9 7 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=6) (b:=9) (c:=7) (by decide +kernel)) ?_
  have h : fast 7 6 9 7 = ((((packs7.drop 330).take 4).flatten).drop 20).take 96 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_698 : middleBucket 7 6 9 8 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=6) (b:=9) (c:=8) (by decide +kernel)) ?_
  have h : fast 7 6 9 8 = ((((packs7.drop 333).take 4).flatten).drop 20).take 90 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_699 : middleBucket 7 6 9 9 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=6) (b:=9) (c:=9) (by decide +kernel)) ?_
  have h : fast 7 6 9 9 = ((((packs7.drop 336).take 4).flatten).drop 14).take 84 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_755 : middleBucket 7 7 5 5 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=7) (b:=5) (c:=5) (by decide +kernel)) ?_
  have h : fast 7 7 5 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_756 : middleBucket 7 7 5 6 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=7) (b:=5) (c:=6) (by decide +kernel)) ?_
  have h : fast 7 7 5 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_757 : middleBucket 7 7 5 7 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=7) (b:=5) (c:=7) (by decide +kernel)) ?_
  have h : fast 7 7 5 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_758 : middleBucket 7 7 5 8 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=7) (b:=5) (c:=8) (by decide +kernel)) ?_
  have h : fast 7 7 5 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_759 : middleBucket 7 7 5 9 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=7) (b:=5) (c:=9) (by decide +kernel)) ?_
  have h : fast 7 7 5 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_765 : middleBucket 7 7 6 5 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=7) (b:=6) (c:=5) (by decide +kernel)) ?_
  have h : fast 7 7 6 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_766 : middleBucket 7 7 6 6 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=7) (b:=6) (c:=6) (by decide +kernel)) ?_
  have h : fast 7 7 6 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_767 : middleBucket 7 7 6 7 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=7) (b:=6) (c:=7) (by decide +kernel)) ?_
  have h : fast 7 7 6 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_768 : middleBucket 7 7 6 8 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=7) (b:=6) (c:=8) (by decide +kernel)) ?_
  have h : fast 7 7 6 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_769 : middleBucket 7 7 6 9 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=7) (b:=6) (c:=9) (by decide +kernel)) ?_
  have h : fast 7 7 6 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_775 : middleBucket 7 7 7 5 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=7) (b:=7) (c:=5) (by decide +kernel)) ?_
  have h : fast 7 7 7 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_776 : middleBucket 7 7 7 6 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=7) (b:=7) (c:=6) (by decide +kernel)) ?_
  have h : fast 7 7 7 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_777 : middleBucket 7 7 7 7 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=7) (b:=7) (c:=7) (by decide +kernel)) ?_
  have h : fast 7 7 7 7 = ((((packs7.drop 339).take 2).flatten).drop 2).take 55 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_778 : middleBucket 7 7 7 8 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=7) (b:=7) (c:=8) (by decide +kernel)) ?_
  have h : fast 7 7 7 8 = ((((packs7.drop 340).take 3).flatten).drop 25).take 50 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_779 : middleBucket 7 7 7 9 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=7) (b:=7) (c:=9) (by decide +kernel)) ?_
  have h : fast 7 7 7 9 = ((((packs7.drop 342).take 2).flatten).drop 11).take 46 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_785 : middleBucket 7 7 8 5 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=7) (b:=8) (c:=5) (by decide +kernel)) ?_
  have h : fast 7 7 8 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_786 : middleBucket 7 7 8 6 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=7) (b:=8) (c:=6) (by decide +kernel)) ?_
  have h : fast 7 7 8 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_787 : middleBucket 7 7 8 7 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=7) (b:=8) (c:=7) (by decide +kernel)) ?_
  have h : fast 7 7 8 7 = ((((packs7.drop 343).take 2).flatten).drop 25).take 28 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_788 : middleBucket 7 7 8 8 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=7) (b:=8) (c:=8) (by decide +kernel)) ?_
  have h : fast 7 7 8 8 = ((((packs7.drop 344).take 2).flatten).drop 21).take 35 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_789 : middleBucket 7 7 8 9 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=7) (b:=8) (c:=9) (by decide +kernel)) ?_
  have h : fast 7 7 8 9 = ((((packs7.drop 345).take 2).flatten).drop 24).take 31 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_795 : middleBucket 7 7 9 5 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=7) (b:=9) (c:=5) (by decide +kernel)) ?_
  have h : fast 7 7 9 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_796 : middleBucket 7 7 9 6 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=7) (b:=9) (c:=6) (by decide +kernel)) ?_
  have h : fast 7 7 9 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_797 : middleBucket 7 7 9 7 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=7) (b:=9) (c:=7) (by decide +kernel)) ?_
  have h : fast 7 7 9 7 = ((((packs7.drop 346).take 2).flatten).drop 23).take 10 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_798 : middleBucket 7 7 9 8 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=7) (b:=9) (c:=8) (by decide +kernel)) ?_
  have h : fast 7 7 9 8 = ((((packs7.drop 347).take 1).flatten).drop 1).take 22 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_799 : middleBucket 7 7 9 9 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=7) (b:=9) (c:=9) (by decide +kernel)) ?_
  have h : fast 7 7 9 9 = ((((packs7.drop 347).take 2).flatten).drop 23).take 18 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_855 : middleBucket 7 8 5 5 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=8) (b:=5) (c:=5) (by decide +kernel)) ?_
  have h : fast 7 8 5 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_856 : middleBucket 7 8 5 6 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=8) (b:=5) (c:=6) (by decide +kernel)) ?_
  have h : fast 7 8 5 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_857 : middleBucket 7 8 5 7 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=8) (b:=5) (c:=7) (by decide +kernel)) ?_
  have h : fast 7 8 5 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_858 : middleBucket 7 8 5 8 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=8) (b:=5) (c:=8) (by decide +kernel)) ?_
  have h : fast 7 8 5 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_859 : middleBucket 7 8 5 9 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=8) (b:=5) (c:=9) (by decide +kernel)) ?_
  have h : fast 7 8 5 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_865 : middleBucket 7 8 6 5 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=8) (b:=6) (c:=5) (by decide +kernel)) ?_
  have h : fast 7 8 6 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_866 : middleBucket 7 8 6 6 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=8) (b:=6) (c:=6) (by decide +kernel)) ?_
  have h : fast 7 8 6 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_867 : middleBucket 7 8 6 7 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=8) (b:=6) (c:=7) (by decide +kernel)) ?_
  have h : fast 7 8 6 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_868 : middleBucket 7 8 6 8 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=8) (b:=6) (c:=8) (by decide +kernel)) ?_
  have h : fast 7 8 6 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_869 : middleBucket 7 8 6 9 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=8) (b:=6) (c:=9) (by decide +kernel)) ?_
  have h : fast 7 8 6 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_875 : middleBucket 7 8 7 5 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=8) (b:=7) (c:=5) (by decide +kernel)) ?_
  have h : fast 7 8 7 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_876 : middleBucket 7 8 7 6 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=8) (b:=7) (c:=6) (by decide +kernel)) ?_
  have h : fast 7 8 7 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_877 : middleBucket 7 8 7 7 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=8) (b:=7) (c:=7) (by decide +kernel)) ?_
  have h : fast 7 8 7 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_878 : middleBucket 7 8 7 8 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=8) (b:=7) (c:=8) (by decide +kernel)) ?_
  have h : fast 7 8 7 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_879 : middleBucket 7 8 7 9 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=8) (b:=7) (c:=9) (by decide +kernel)) ?_
  have h : fast 7 8 7 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_885 : middleBucket 7 8 8 5 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=8) (b:=8) (c:=5) (by decide +kernel)) ?_
  have h : fast 7 8 8 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_886 : middleBucket 7 8 8 6 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=8) (b:=8) (c:=6) (by decide +kernel)) ?_
  have h : fast 7 8 8 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_887 : middleBucket 7 8 8 7 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=8) (b:=8) (c:=7) (by decide +kernel)) ?_
  have h : fast 7 8 8 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_888 : middleBucket 7 8 8 8 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=8) (b:=8) (c:=8) (by decide +kernel)) ?_
  have h : fast 7 8 8 8 = ((((packs7.drop 348).take 1).flatten).drop 9).take 9 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_889 : middleBucket 7 8 8 9 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=8) (b:=8) (c:=9) (by decide +kernel)) ?_
  have h : fast 7 8 8 9 = ((((packs7.drop 348).take 1).flatten).drop 18).take 6 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_895 : middleBucket 7 8 9 5 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=8) (b:=9) (c:=5) (by decide +kernel)) ?_
  have h : fast 7 8 9 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_896 : middleBucket 7 8 9 6 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=8) (b:=9) (c:=6) (by decide +kernel)) ?_
  have h : fast 7 8 9 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_897 : middleBucket 7 8 9 7 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=8) (b:=9) (c:=7) (by decide +kernel)) ?_
  have h : fast 7 8 9 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_898 : middleBucket 7 8 9 8 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=8) (b:=9) (c:=8) (by decide +kernel)) ?_
  have h : fast 7 8 9 8 = ((((packs7.drop 348).take 1).flatten).drop 24).take 2 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_899 : middleBucket 7 8 9 9 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=8) (b:=9) (c:=9) (by decide +kernel)) ?_
  have h : fast 7 8 9 9 = ((((packs7.drop 348).take 1).flatten).drop 26).take 2 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check7_955 : middleBucket 7 9 5 5 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=9) (b:=5) (c:=5) (by decide +kernel)) ?_
  have h : fast 7 9 5 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_956 : middleBucket 7 9 5 6 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=9) (b:=5) (c:=6) (by decide +kernel)) ?_
  have h : fast 7 9 5 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_957 : middleBucket 7 9 5 7 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=9) (b:=5) (c:=7) (by decide +kernel)) ?_
  have h : fast 7 9 5 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_958 : middleBucket 7 9 5 8 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=9) (b:=5) (c:=8) (by decide +kernel)) ?_
  have h : fast 7 9 5 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_959 : middleBucket 7 9 5 9 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=9) (b:=5) (c:=9) (by decide +kernel)) ?_
  have h : fast 7 9 5 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_965 : middleBucket 7 9 6 5 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=9) (b:=6) (c:=5) (by decide +kernel)) ?_
  have h : fast 7 9 6 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_966 : middleBucket 7 9 6 6 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=9) (b:=6) (c:=6) (by decide +kernel)) ?_
  have h : fast 7 9 6 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_967 : middleBucket 7 9 6 7 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=9) (b:=6) (c:=7) (by decide +kernel)) ?_
  have h : fast 7 9 6 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_968 : middleBucket 7 9 6 8 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=9) (b:=6) (c:=8) (by decide +kernel)) ?_
  have h : fast 7 9 6 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_969 : middleBucket 7 9 6 9 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=9) (b:=6) (c:=9) (by decide +kernel)) ?_
  have h : fast 7 9 6 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_975 : middleBucket 7 9 7 5 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=9) (b:=7) (c:=5) (by decide +kernel)) ?_
  have h : fast 7 9 7 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_976 : middleBucket 7 9 7 6 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=9) (b:=7) (c:=6) (by decide +kernel)) ?_
  have h : fast 7 9 7 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_977 : middleBucket 7 9 7 7 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=9) (b:=7) (c:=7) (by decide +kernel)) ?_
  have h : fast 7 9 7 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_978 : middleBucket 7 9 7 8 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=9) (b:=7) (c:=8) (by decide +kernel)) ?_
  have h : fast 7 9 7 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_979 : middleBucket 7 9 7 9 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=9) (b:=7) (c:=9) (by decide +kernel)) ?_
  have h : fast 7 9 7 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_985 : middleBucket 7 9 8 5 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=9) (b:=8) (c:=5) (by decide +kernel)) ?_
  have h : fast 7 9 8 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_986 : middleBucket 7 9 8 6 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=9) (b:=8) (c:=6) (by decide +kernel)) ?_
  have h : fast 7 9 8 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_987 : middleBucket 7 9 8 7 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=9) (b:=8) (c:=7) (by decide +kernel)) ?_
  have h : fast 7 9 8 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_988 : middleBucket 7 9 8 8 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=9) (b:=8) (c:=8) (by decide +kernel)) ?_
  have h : fast 7 9 8 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_989 : middleBucket 7 9 8 9 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=9) (b:=8) (c:=9) (by decide +kernel)) ?_
  have h : fast 7 9 8 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_995 : middleBucket 7 9 9 5 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=9) (b:=9) (c:=5) (by decide +kernel)) ?_
  have h : fast 7 9 9 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_996 : middleBucket 7 9 9 6 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=9) (b:=9) (c:=6) (by decide +kernel)) ?_
  have h : fast 7 9 9 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_997 : middleBucket 7 9 9 7 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=9) (b:=9) (c:=7) (by decide +kernel)) ?_
  have h : fast 7 9 9 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_998 : middleBucket 7 9 9 8 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=9) (b:=9) (c:=8) (by decide +kernel)) ?_
  have h : fast 7 9 9 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check7_999 : middleBucket 7 9 9 9 ⊆ packs7.flatten := by
  refine List.Subset.trans (middle_sub (d:=7) (a:=9) (b:=9) (c:=9) (by decide +kernel)) ?_
  have h : fast 7 9 9 9 = ((((packs7.drop 348).take 1).flatten).drop 28).take 1 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩



theorem covers7 {a b c : Nat} (ha : a ∈ alphabet) (hb : b ∈ alphabet) (hc : c ∈ alphabet) :
  middleBucket 7 a b c ⊆ packs7.flatten := by
  simp only [alphabet,List.mem_cons,List.not_mem_nil,or_false] at ha hb hc
  rcases ha with rfl|rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl|rfl <;> rcases hc with rfl|rfl|rfl|rfl|rfl
  · exact Check7_555
  · exact Check7_556
  · exact Check7_557
  · exact Check7_558
  · exact Check7_559
  · exact Check7_565
  · exact Check7_566
  · exact Check7_567
  · exact Check7_568
  · exact Check7_569
  · exact Check7_575
  · exact Check7_576
  · exact Check7_577
  · exact Check7_578
  · exact Check7_579
  · exact Check7_585
  · exact Check7_586
  · exact Check7_587
  · exact Check7_588
  · exact Check7_589
  · exact Check7_595
  · exact Check7_596
  · exact Check7_597
  · exact Check7_598
  · exact Check7_599
  · exact Check7_655
  · exact Check7_656
  · exact Check7_657
  · exact Check7_658
  · exact Check7_659
  · exact Check7_665
  · exact Check7_666
  · exact Check7_667
  · exact Check7_668
  · exact Check7_669
  · exact Check7_675
  · exact Check7_676
  · exact Check7_677
  · exact Check7_678
  · exact Check7_679
  · exact Check7_685
  · exact Check7_686
  · exact Check7_687
  · exact Check7_688
  · exact Check7_689
  · exact Check7_695
  · exact Check7_696
  · exact Check7_697
  · exact Check7_698
  · exact Check7_699
  · exact Check7_755
  · exact Check7_756
  · exact Check7_757
  · exact Check7_758
  · exact Check7_759
  · exact Check7_765
  · exact Check7_766
  · exact Check7_767
  · exact Check7_768
  · exact Check7_769
  · exact Check7_775
  · exact Check7_776
  · exact Check7_777
  · exact Check7_778
  · exact Check7_779
  · exact Check7_785
  · exact Check7_786
  · exact Check7_787
  · exact Check7_788
  · exact Check7_789
  · exact Check7_795
  · exact Check7_796
  · exact Check7_797
  · exact Check7_798
  · exact Check7_799
  · exact Check7_855
  · exact Check7_856
  · exact Check7_857
  · exact Check7_858
  · exact Check7_859
  · exact Check7_865
  · exact Check7_866
  · exact Check7_867
  · exact Check7_868
  · exact Check7_869
  · exact Check7_875
  · exact Check7_876
  · exact Check7_877
  · exact Check7_878
  · exact Check7_879
  · exact Check7_885
  · exact Check7_886
  · exact Check7_887
  · exact Check7_888
  · exact Check7_889
  · exact Check7_895
  · exact Check7_896
  · exact Check7_897
  · exact Check7_898
  · exact Check7_899
  · exact Check7_955
  · exact Check7_956
  · exact Check7_957
  · exact Check7_958
  · exact Check7_959
  · exact Check7_965
  · exact Check7_966
  · exact Check7_967
  · exact Check7_968
  · exact Check7_969
  · exact Check7_975
  · exact Check7_976
  · exact Check7_977
  · exact Check7_978
  · exact Check7_979
  · exact Check7_985
  · exact Check7_986
  · exact Check7_987
  · exact Check7_988
  · exact Check7_989
  · exact Check7_995
  · exact Check7_996
  · exact Check7_997
  · exact Check7_998
  · exact Check7_999
#print axioms covers7

end DFlat.Cartwheel
