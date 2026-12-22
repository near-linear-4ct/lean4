import DFlat.Cartwheel.Numeric
import DFlat.Cartwheel.AllWords8

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace DFlat.Cartwheel
theorem Check8_555 : middleBucket 8 5 5 5 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=5) (b:=5) (c:=5) (by decide +kernel)) ?_
  have h : fast 8 5 5 5 = ((((packs8.drop 0).take 78).flatten).drop 0).take 2495 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_556 : middleBucket 8 5 5 6 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=5) (b:=5) (c:=6) (by decide +kernel)) ?_
  have h : fast 8 5 5 6 = ((((packs8.drop 77).take 78).flatten).drop 31).take 2438 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_557 : middleBucket 8 5 5 7 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=5) (b:=5) (c:=7) (by decide +kernel)) ?_
  have h : fast 8 5 5 7 = ((((packs8.drop 154).take 75).flatten).drop 5).take 2382 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_558 : middleBucket 8 5 5 8 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=5) (b:=5) (c:=8) (by decide +kernel)) ?_
  have h : fast 8 5 5 8 = ((((packs8.drop 228).take 74).flatten).drop 19).take 2326 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_559 : middleBucket 8 5 5 9 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=5) (b:=5) (c:=9) (by decide +kernel)) ?_
  have h : fast 8 5 5 9 = ((((packs8.drop 301).take 72).flatten).drop 9).take 2270 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_565 : middleBucket 8 5 6 5 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=5) (b:=6) (c:=5) (by decide +kernel)) ?_
  have h : fast 8 5 6 5 = ((((packs8.drop 372).take 56).flatten).drop 7).take 1774 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_566 : middleBucket 8 5 6 6 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=5) (b:=6) (c:=6) (by decide +kernel)) ?_
  have h : fast 8 5 6 6 = ((((packs8.drop 427).take 66).flatten).drop 21).take 2091 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_567 : middleBucket 8 5 6 7 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=5) (b:=6) (c:=7) (by decide +kernel)) ?_
  have h : fast 8 5 6 7 = ((((packs8.drop 493).take 64).flatten).drop 0).take 2037 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_568 : middleBucket 8 5 6 8 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=5) (b:=6) (c:=8) (by decide +kernel)) ?_
  have h : fast 8 5 6 8 = ((((packs8.drop 556).take 63).flatten).drop 21).take 1983 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_569 : middleBucket 8 5 6 9 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=5) (b:=6) (c:=9) (by decide +kernel)) ?_
  have h : fast 8 5 6 9 = ((((packs8.drop 618).take 61).flatten).drop 20).take 1929 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_575 : middleBucket 8 5 7 5 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=5) (b:=7) (c:=5) (by decide +kernel)) ?_
  have h : fast 8 5 7 5 = ((((packs8.drop 678).take 38).flatten).drop 29).take 1170 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_576 : middleBucket 8 5 7 6 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=5) (b:=7) (c:=6) (by decide +kernel)) ?_
  have h : fast 8 5 7 6 = ((((packs8.drop 715).take 56).flatten).drop 15).take 1768 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_577 : middleBucket 8 5 7 7 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=5) (b:=7) (c:=7) (by decide +kernel)) ?_
  have h : fast 8 5 7 7 = ((((packs8.drop 770).take 55).flatten).drop 23).take 1716 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_578 : middleBucket 8 5 7 8 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=5) (b:=7) (c:=8) (by decide +kernel)) ?_
  have h : fast 8 5 7 8 = ((((packs8.drop 824).take 53).flatten).drop 11).take 1664 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_579 : middleBucket 8 5 7 9 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=5) (b:=7) (c:=9) (by decide +kernel)) ?_
  have h : fast 8 5 7 9 = ((((packs8.drop 876).take 51).flatten).drop 11).take 1612 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_585 : middleBucket 8 5 8 5 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=5) (b:=8) (c:=5) (by decide +kernel)) ?_
  have h : fast 8 5 8 5 = ((((packs8.drop 926).take 22).flatten).drop 23).take 677 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_586 : middleBucket 8 5 8 6 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=5) (b:=8) (c:=6) (by decide +kernel)) ?_
  have h : fast 8 5 8 6 = ((((packs8.drop 947).take 47).flatten).drop 28).take 1469 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_587 : middleBucket 8 5 8 7 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=5) (b:=8) (c:=7) (by decide +kernel)) ?_
  have h : fast 8 5 8 7 = ((((packs8.drop 993).take 46).flatten).drop 25).take 1419 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_588 : middleBucket 8 5 8 8 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=5) (b:=8) (c:=8) (by decide +kernel)) ?_
  have h : fast 8 5 8 8 = ((((packs8.drop 1038).take 43).flatten).drop 4).take 1369 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_589 : middleBucket 8 5 8 9 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=5) (b:=8) (c:=9) (by decide +kernel)) ?_
  have h : fast 8 5 8 9 = ((((packs8.drop 1080).take 43).flatten).drop 29).take 1319 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_595 : middleBucket 8 5 9 5 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=5) (b:=9) (c:=5) (by decide +kernel)) ?_
  have h : fast 8 5 9 5 = ((((packs8.drop 1122).take 10).flatten).drop 4).take 289 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_596 : middleBucket 8 5 9 6 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=5) (b:=9) (c:=6) (by decide +kernel)) ?_
  have h : fast 8 5 9 6 = ((((packs8.drop 1131).take 38).flatten).drop 5).take 1194 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_597 : middleBucket 8 5 9 7 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=5) (b:=9) (c:=7) (by decide +kernel)) ?_
  have h : fast 8 5 9 7 = ((((packs8.drop 1168).take 37).flatten).drop 15).take 1146 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_598 : middleBucket 8 5 9 8 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=5) (b:=9) (c:=8) (by decide +kernel)) ?_
  have h : fast 8 5 9 8 = ((((packs8.drop 1204).take 35).flatten).drop 9).take 1098 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_599 : middleBucket 8 5 9 9 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=5) (b:=9) (c:=9) (by decide +kernel)) ?_
  have h : fast 8 5 9 9 = ((((packs8.drop 1238).take 34).flatten).drop 19).take 1050 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_655 : middleBucket 8 6 5 5 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=6) (b:=5) (c:=5) (by decide +kernel)) ?_
  have h : fast 8 6 5 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_656 : middleBucket 8 6 5 6 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=6) (b:=5) (c:=6) (by decide +kernel)) ?_
  have h : fast 8 6 5 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_657 : middleBucket 8 6 5 7 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=6) (b:=5) (c:=7) (by decide +kernel)) ?_
  have h : fast 8 6 5 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_658 : middleBucket 8 6 5 8 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=6) (b:=5) (c:=8) (by decide +kernel)) ?_
  have h : fast 8 6 5 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_659 : middleBucket 8 6 5 9 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=6) (b:=5) (c:=9) (by decide +kernel)) ?_
  have h : fast 8 6 5 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_665 : middleBucket 8 6 6 5 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=6) (b:=6) (c:=5) (by decide +kernel)) ?_
  have h : fast 8 6 6 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_666 : middleBucket 8 6 6 6 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=6) (b:=6) (c:=6) (by decide +kernel)) ?_
  have h : fast 8 6 6 6 = ((((packs8.drop 1271).take 25).flatten).drop 13).take 766 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_667 : middleBucket 8 6 6 7 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=6) (b:=6) (c:=7) (by decide +kernel)) ?_
  have h : fast 8 6 6 7 = ((((packs8.drop 1295).take 24).flatten).drop 11).take 732 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_668 : middleBucket 8 6 6 8 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=6) (b:=6) (c:=8) (by decide +kernel)) ?_
  have h : fast 8 6 6 8 = ((((packs8.drop 1318).take 23).flatten).drop 7).take 699 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_669 : middleBucket 8 6 6 9 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=6) (b:=6) (c:=9) (by decide +kernel)) ?_
  have h : fast 8 6 6 9 = ((((packs8.drop 1340).take 21).flatten).drop 2).take 666 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_675 : middleBucket 8 6 7 5 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=6) (b:=7) (c:=5) (by decide +kernel)) ?_
  have h : fast 8 6 7 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_676 : middleBucket 8 6 7 6 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=6) (b:=7) (c:=6) (by decide +kernel)) ?_
  have h : fast 8 6 7 6 = ((((packs8.drop 1360).take 16).flatten).drop 28).take 477 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_677 : middleBucket 8 6 7 7 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=6) (b:=7) (c:=7) (by decide +kernel)) ?_
  have h : fast 8 6 7 7 = ((((packs8.drop 1375).take 19).flatten).drop 25).take 574 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_678 : middleBucket 8 6 7 8 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=6) (b:=7) (c:=8) (by decide +kernel)) ?_
  have h : fast 8 6 7 8 = ((((packs8.drop 1393).take 18).flatten).drop 23).take 543 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_679 : middleBucket 8 6 7 9 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=6) (b:=7) (c:=9) (by decide +kernel)) ?_
  have h : fast 8 6 7 9 = ((((packs8.drop 1410).take 17).flatten).drop 22).take 512 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_685 : middleBucket 8 6 8 5 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=6) (b:=8) (c:=5) (by decide +kernel)) ?_
  have h : fast 8 6 8 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_686 : middleBucket 8 6 8 6 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=6) (b:=8) (c:=6) (by decide +kernel)) ?_
  have h : fast 8 6 8 6 = ((((packs8.drop 1426).take 9).flatten).drop 22).take 257 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_687 : middleBucket 8 6 8 7 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=6) (b:=8) (c:=7) (by decide +kernel)) ?_
  have h : fast 8 6 8 7 = ((((packs8.drop 1434).take 15).flatten).drop 23).take 434 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_688 : middleBucket 8 6 8 8 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=6) (b:=8) (c:=8) (by decide +kernel)) ?_
  have h : fast 8 6 8 8 = ((((packs8.drop 1448).take 13).flatten).drop 9).take 405 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_689 : middleBucket 8 6 8 9 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=6) (b:=8) (c:=9) (by decide +kernel)) ?_
  have h : fast 8 6 8 9 = ((((packs8.drop 1460).take 13).flatten).drop 30).take 376 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_695 : middleBucket 8 6 9 5 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=6) (b:=9) (c:=5) (by decide +kernel)) ?_
  have h : fast 8 6 9 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_696 : middleBucket 8 6 9 6 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=6) (b:=9) (c:=6) (by decide +kernel)) ?_
  have h : fast 8 6 9 6 = ((((packs8.drop 1472).take 4).flatten).drop 22).take 100 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_697 : middleBucket 8 6 9 7 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=6) (b:=9) (c:=7) (by decide +kernel)) ?_
  have h : fast 8 6 9 7 = ((((packs8.drop 1475).take 11).flatten).drop 26).take 312 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_698 : middleBucket 8 6 9 8 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=6) (b:=9) (c:=8) (by decide +kernel)) ?_
  have h : fast 8 6 9 8 = ((((packs8.drop 1485).take 10).flatten).drop 18).take 285 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_699 : middleBucket 8 6 9 9 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=6) (b:=9) (c:=9) (by decide +kernel)) ?_
  have h : fast 8 6 9 9 = ((((packs8.drop 1494).take 9).flatten).drop 15).take 258 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_755 : middleBucket 8 7 5 5 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=7) (b:=5) (c:=5) (by decide +kernel)) ?_
  have h : fast 8 7 5 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_756 : middleBucket 8 7 5 6 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=7) (b:=5) (c:=6) (by decide +kernel)) ?_
  have h : fast 8 7 5 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_757 : middleBucket 8 7 5 7 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=7) (b:=5) (c:=7) (by decide +kernel)) ?_
  have h : fast 8 7 5 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_758 : middleBucket 8 7 5 8 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=7) (b:=5) (c:=8) (by decide +kernel)) ?_
  have h : fast 8 7 5 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_759 : middleBucket 8 7 5 9 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=7) (b:=5) (c:=9) (by decide +kernel)) ?_
  have h : fast 8 7 5 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_765 : middleBucket 8 7 6 5 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=7) (b:=6) (c:=5) (by decide +kernel)) ?_
  have h : fast 8 7 6 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_766 : middleBucket 8 7 6 6 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=7) (b:=6) (c:=6) (by decide +kernel)) ?_
  have h : fast 8 7 6 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_767 : middleBucket 8 7 6 7 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=7) (b:=6) (c:=7) (by decide +kernel)) ?_
  have h : fast 8 7 6 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_768 : middleBucket 8 7 6 8 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=7) (b:=6) (c:=8) (by decide +kernel)) ?_
  have h : fast 8 7 6 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_769 : middleBucket 8 7 6 9 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=7) (b:=6) (c:=9) (by decide +kernel)) ?_
  have h : fast 8 7 6 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_775 : middleBucket 8 7 7 5 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=7) (b:=7) (c:=5) (by decide +kernel)) ?_
  have h : fast 8 7 7 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_776 : middleBucket 8 7 7 6 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=7) (b:=7) (c:=6) (by decide +kernel)) ?_
  have h : fast 8 7 7 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_777 : middleBucket 8 7 7 7 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=7) (b:=7) (c:=7) (by decide +kernel)) ?_
  have h : fast 8 7 7 7 = ((((packs8.drop 1502).take 6).flatten).drop 17).take 162 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_778 : middleBucket 8 7 7 8 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=7) (b:=7) (c:=8) (by decide +kernel)) ?_
  have h : fast 8 7 7 8 = ((((packs8.drop 1507).take 6).flatten).drop 19).take 145 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_779 : middleBucket 8 7 7 9 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=7) (b:=7) (c:=9) (by decide +kernel)) ?_
  have h : fast 8 7 7 9 = ((((packs8.drop 1512).take 5).flatten).drop 4).take 129 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_785 : middleBucket 8 7 8 5 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=7) (b:=8) (c:=5) (by decide +kernel)) ?_
  have h : fast 8 7 8 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_786 : middleBucket 8 7 8 6 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=7) (b:=8) (c:=6) (by decide +kernel)) ?_
  have h : fast 8 7 8 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_787 : middleBucket 8 7 8 7 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=7) (b:=8) (c:=7) (by decide +kernel)) ?_
  have h : fast 8 7 8 7 = ((((packs8.drop 1516).take 3).flatten).drop 5).take 77 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_788 : middleBucket 8 7 8 8 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=7) (b:=8) (c:=8) (by decide +kernel)) ?_
  have h : fast 8 7 8 8 = ((((packs8.drop 1518).take 4).flatten).drop 18).take 92 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_789 : middleBucket 8 7 8 9 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=7) (b:=8) (c:=9) (by decide +kernel)) ?_
  have h : fast 8 7 8 9 = ((((packs8.drop 1521).take 3).flatten).drop 14).take 78 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_795 : middleBucket 8 7 9 5 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=7) (b:=9) (c:=5) (by decide +kernel)) ?_
  have h : fast 8 7 9 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_796 : middleBucket 8 7 9 6 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=7) (b:=9) (c:=6) (by decide +kernel)) ?_
  have h : fast 8 7 9 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_797 : middleBucket 8 7 9 7 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=7) (b:=9) (c:=7) (by decide +kernel)) ?_
  have h : fast 8 7 9 7 = ((((packs8.drop 1523).take 2).flatten).drop 28).take 25 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_798 : middleBucket 8 7 9 8 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=7) (b:=9) (c:=8) (by decide +kernel)) ?_
  have h : fast 8 7 9 8 = ((((packs8.drop 1524).take 3).flatten).drop 21).take 51 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_799 : middleBucket 8 7 9 9 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=7) (b:=9) (c:=9) (by decide +kernel)) ?_
  have h : fast 8 7 9 9 = ((((packs8.drop 1526).take 2).flatten).drop 8).take 39 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_855 : middleBucket 8 8 5 5 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=8) (b:=5) (c:=5) (by decide +kernel)) ?_
  have h : fast 8 8 5 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_856 : middleBucket 8 8 5 6 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=8) (b:=5) (c:=6) (by decide +kernel)) ?_
  have h : fast 8 8 5 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_857 : middleBucket 8 8 5 7 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=8) (b:=5) (c:=7) (by decide +kernel)) ?_
  have h : fast 8 8 5 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_858 : middleBucket 8 8 5 8 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=8) (b:=5) (c:=8) (by decide +kernel)) ?_
  have h : fast 8 8 5 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_859 : middleBucket 8 8 5 9 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=8) (b:=5) (c:=9) (by decide +kernel)) ?_
  have h : fast 8 8 5 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_865 : middleBucket 8 8 6 5 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=8) (b:=6) (c:=5) (by decide +kernel)) ?_
  have h : fast 8 8 6 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_866 : middleBucket 8 8 6 6 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=8) (b:=6) (c:=6) (by decide +kernel)) ?_
  have h : fast 8 8 6 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_867 : middleBucket 8 8 6 7 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=8) (b:=6) (c:=7) (by decide +kernel)) ?_
  have h : fast 8 8 6 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_868 : middleBucket 8 8 6 8 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=8) (b:=6) (c:=8) (by decide +kernel)) ?_
  have h : fast 8 8 6 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_869 : middleBucket 8 8 6 9 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=8) (b:=6) (c:=9) (by decide +kernel)) ?_
  have h : fast 8 8 6 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_875 : middleBucket 8 8 7 5 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=8) (b:=7) (c:=5) (by decide +kernel)) ?_
  have h : fast 8 8 7 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_876 : middleBucket 8 8 7 6 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=8) (b:=7) (c:=6) (by decide +kernel)) ?_
  have h : fast 8 8 7 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_877 : middleBucket 8 8 7 7 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=8) (b:=7) (c:=7) (by decide +kernel)) ?_
  have h : fast 8 8 7 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_878 : middleBucket 8 8 7 8 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=8) (b:=7) (c:=8) (by decide +kernel)) ?_
  have h : fast 8 8 7 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_879 : middleBucket 8 8 7 9 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=8) (b:=7) (c:=9) (by decide +kernel)) ?_
  have h : fast 8 8 7 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_885 : middleBucket 8 8 8 5 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=8) (b:=8) (c:=5) (by decide +kernel)) ?_
  have h : fast 8 8 8 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_886 : middleBucket 8 8 8 6 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=8) (b:=8) (c:=6) (by decide +kernel)) ?_
  have h : fast 8 8 8 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_887 : middleBucket 8 8 8 7 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=8) (b:=8) (c:=7) (by decide +kernel)) ?_
  have h : fast 8 8 8 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_888 : middleBucket 8 8 8 8 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=8) (b:=8) (c:=8) (by decide +kernel)) ?_
  have h : fast 8 8 8 8 = ((((packs8.drop 1527).take 1).flatten).drop 15).take 17 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_889 : middleBucket 8 8 8 9 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=8) (b:=8) (c:=9) (by decide +kernel)) ?_
  have h : fast 8 8 8 9 = ((((packs8.drop 1528).take 1).flatten).drop 0).take 11 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_895 : middleBucket 8 8 9 5 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=8) (b:=9) (c:=5) (by decide +kernel)) ?_
  have h : fast 8 8 9 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_896 : middleBucket 8 8 9 6 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=8) (b:=9) (c:=6) (by decide +kernel)) ?_
  have h : fast 8 8 9 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_897 : middleBucket 8 8 9 7 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=8) (b:=9) (c:=7) (by decide +kernel)) ?_
  have h : fast 8 8 9 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_898 : middleBucket 8 8 9 8 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=8) (b:=9) (c:=8) (by decide +kernel)) ?_
  have h : fast 8 8 9 8 = ((((packs8.drop 1528).take 1).flatten).drop 11).take 4 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_899 : middleBucket 8 8 9 9 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=8) (b:=9) (c:=9) (by decide +kernel)) ?_
  have h : fast 8 8 9 9 = ((((packs8.drop 1528).take 1).flatten).drop 15).take 3 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩


theorem Check8_955 : middleBucket 8 9 5 5 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=9) (b:=5) (c:=5) (by decide +kernel)) ?_
  have h : fast 8 9 5 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_956 : middleBucket 8 9 5 6 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=9) (b:=5) (c:=6) (by decide +kernel)) ?_
  have h : fast 8 9 5 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_957 : middleBucket 8 9 5 7 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=9) (b:=5) (c:=7) (by decide +kernel)) ?_
  have h : fast 8 9 5 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_958 : middleBucket 8 9 5 8 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=9) (b:=5) (c:=8) (by decide +kernel)) ?_
  have h : fast 8 9 5 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_959 : middleBucket 8 9 5 9 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=9) (b:=5) (c:=9) (by decide +kernel)) ?_
  have h : fast 8 9 5 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_965 : middleBucket 8 9 6 5 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=9) (b:=6) (c:=5) (by decide +kernel)) ?_
  have h : fast 8 9 6 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_966 : middleBucket 8 9 6 6 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=9) (b:=6) (c:=6) (by decide +kernel)) ?_
  have h : fast 8 9 6 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_967 : middleBucket 8 9 6 7 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=9) (b:=6) (c:=7) (by decide +kernel)) ?_
  have h : fast 8 9 6 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_968 : middleBucket 8 9 6 8 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=9) (b:=6) (c:=8) (by decide +kernel)) ?_
  have h : fast 8 9 6 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_969 : middleBucket 8 9 6 9 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=9) (b:=6) (c:=9) (by decide +kernel)) ?_
  have h : fast 8 9 6 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_975 : middleBucket 8 9 7 5 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=9) (b:=7) (c:=5) (by decide +kernel)) ?_
  have h : fast 8 9 7 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_976 : middleBucket 8 9 7 6 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=9) (b:=7) (c:=6) (by decide +kernel)) ?_
  have h : fast 8 9 7 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_977 : middleBucket 8 9 7 7 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=9) (b:=7) (c:=7) (by decide +kernel)) ?_
  have h : fast 8 9 7 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_978 : middleBucket 8 9 7 8 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=9) (b:=7) (c:=8) (by decide +kernel)) ?_
  have h : fast 8 9 7 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_979 : middleBucket 8 9 7 9 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=9) (b:=7) (c:=9) (by decide +kernel)) ?_
  have h : fast 8 9 7 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_985 : middleBucket 8 9 8 5 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=9) (b:=8) (c:=5) (by decide +kernel)) ?_
  have h : fast 8 9 8 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_986 : middleBucket 8 9 8 6 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=9) (b:=8) (c:=6) (by decide +kernel)) ?_
  have h : fast 8 9 8 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_987 : middleBucket 8 9 8 7 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=9) (b:=8) (c:=7) (by decide +kernel)) ?_
  have h : fast 8 9 8 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_988 : middleBucket 8 9 8 8 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=9) (b:=8) (c:=8) (by decide +kernel)) ?_
  have h : fast 8 9 8 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_989 : middleBucket 8 9 8 9 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=9) (b:=8) (c:=9) (by decide +kernel)) ?_
  have h : fast 8 9 8 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_995 : middleBucket 8 9 9 5 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=9) (b:=9) (c:=5) (by decide +kernel)) ?_
  have h : fast 8 9 9 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_996 : middleBucket 8 9 9 6 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=9) (b:=9) (c:=6) (by decide +kernel)) ?_
  have h : fast 8 9 9 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_997 : middleBucket 8 9 9 7 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=9) (b:=9) (c:=7) (by decide +kernel)) ?_
  have h : fast 8 9 9 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_998 : middleBucket 8 9 9 8 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=9) (b:=9) (c:=8) (by decide +kernel)) ?_
  have h : fast 8 9 9 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check8_999 : middleBucket 8 9 9 9 ⊆ packs8.flatten := by
  refine List.Subset.trans (middle_sub (d:=8) (a:=9) (b:=9) (c:=9) (by decide +kernel)) ?_
  have h : fast 8 9 9 9 = ((((packs8.drop 1528).take 1).flatten).drop 18).take 1 := by decide +kernel
  rw [h]
  intro w m
  obtain ⟨l,a,b⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))
  exact List.mem_flatten.mpr ⟨l,List.mem_of_mem_drop (List.mem_of_mem_take a),b⟩



theorem covers8 {a b c : Nat} (ha : a ∈ alphabet) (hb : b ∈ alphabet) (hc : c ∈ alphabet) :
  middleBucket 8 a b c ⊆ packs8.flatten := by
  simp only [alphabet,List.mem_cons,List.not_mem_nil,or_false] at ha hb hc
  rcases ha with rfl|rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl|rfl <;> rcases hc with rfl|rfl|rfl|rfl|rfl
  · exact Check8_555
  · exact Check8_556
  · exact Check8_557
  · exact Check8_558
  · exact Check8_559
  · exact Check8_565
  · exact Check8_566
  · exact Check8_567
  · exact Check8_568
  · exact Check8_569
  · exact Check8_575
  · exact Check8_576
  · exact Check8_577
  · exact Check8_578
  · exact Check8_579
  · exact Check8_585
  · exact Check8_586
  · exact Check8_587
  · exact Check8_588
  · exact Check8_589
  · exact Check8_595
  · exact Check8_596
  · exact Check8_597
  · exact Check8_598
  · exact Check8_599
  · exact Check8_655
  · exact Check8_656
  · exact Check8_657
  · exact Check8_658
  · exact Check8_659
  · exact Check8_665
  · exact Check8_666
  · exact Check8_667
  · exact Check8_668
  · exact Check8_669
  · exact Check8_675
  · exact Check8_676
  · exact Check8_677
  · exact Check8_678
  · exact Check8_679
  · exact Check8_685
  · exact Check8_686
  · exact Check8_687
  · exact Check8_688
  · exact Check8_689
  · exact Check8_695
  · exact Check8_696
  · exact Check8_697
  · exact Check8_698
  · exact Check8_699
  · exact Check8_755
  · exact Check8_756
  · exact Check8_757
  · exact Check8_758
  · exact Check8_759
  · exact Check8_765
  · exact Check8_766
  · exact Check8_767
  · exact Check8_768
  · exact Check8_769
  · exact Check8_775
  · exact Check8_776
  · exact Check8_777
  · exact Check8_778
  · exact Check8_779
  · exact Check8_785
  · exact Check8_786
  · exact Check8_787
  · exact Check8_788
  · exact Check8_789
  · exact Check8_795
  · exact Check8_796
  · exact Check8_797
  · exact Check8_798
  · exact Check8_799
  · exact Check8_855
  · exact Check8_856
  · exact Check8_857
  · exact Check8_858
  · exact Check8_859
  · exact Check8_865
  · exact Check8_866
  · exact Check8_867
  · exact Check8_868
  · exact Check8_869
  · exact Check8_875
  · exact Check8_876
  · exact Check8_877
  · exact Check8_878
  · exact Check8_879
  · exact Check8_885
  · exact Check8_886
  · exact Check8_887
  · exact Check8_888
  · exact Check8_889
  · exact Check8_895
  · exact Check8_896
  · exact Check8_897
  · exact Check8_898
  · exact Check8_899
  · exact Check8_955
  · exact Check8_956
  · exact Check8_957
  · exact Check8_958
  · exact Check8_959
  · exact Check8_965
  · exact Check8_966
  · exact Check8_967
  · exact Check8_968
  · exact Check8_969
  · exact Check8_975
  · exact Check8_976
  · exact Check8_977
  · exact Check8_978
  · exact Check8_979
  · exact Check8_985
  · exact Check8_986
  · exact Check8_987
  · exact Check8_988
  · exact Check8_989
  · exact Check8_995
  · exact Check8_996
  · exact Check8_997
  · exact Check8_998
  · exact Check8_999
#print axioms covers8

end DFlat.Cartwheel
