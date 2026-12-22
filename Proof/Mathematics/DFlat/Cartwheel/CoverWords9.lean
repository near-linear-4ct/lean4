import DFlat.Cartwheel.Numeric
import DFlat.Cartwheel.AllWords9

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace DFlat.Cartwheel
theorem Check9_555 : bucket 9 5 5 5 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=5) (b:=5) (c:=5) (by decide +kernel)) ?_
  have h : short 9 5 5 5 = (packs9.flatten.drop 0).take 1998 := by decide +kernel
  rw [h]
  exact fun _ m => List.mem_of_mem_drop (List.mem_of_mem_take m)


theorem Check9_556 : bucket 9 5 5 6 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=5) (b:=5) (c:=6) (by decide +kernel)) ?_
  have h : short 9 5 5 6 = (packs9.flatten.drop 1998).take 948 := by decide +kernel
  rw [h]
  exact fun _ m => List.mem_of_mem_drop (List.mem_of_mem_take m)


theorem Check9_557 : bucket 9 5 5 7 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=5) (b:=5) (c:=7) (by decide +kernel)) ?_
  have h : short 9 5 5 7 = (packs9.flatten.drop 2946).take 578 := by decide +kernel
  rw [h]
  exact fun _ m => List.mem_of_mem_drop (List.mem_of_mem_take m)


theorem Check9_558 : bucket 9 5 5 8 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=5) (b:=5) (c:=8) (by decide +kernel)) ?_
  have h : short 9 5 5 8 = (packs9.flatten.drop 3524).take 124 := by decide +kernel
  rw [h]
  exact fun _ m => List.mem_of_mem_drop (List.mem_of_mem_take m)


theorem Check9_559 : bucket 9 5 5 9 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=5) (b:=5) (c:=9) (by decide +kernel)) ?_
  have h : short 9 5 5 9 = (packs9.flatten.drop 3648).take 51 := by decide +kernel
  rw [h]
  exact fun _ m => List.mem_of_mem_drop (List.mem_of_mem_take m)


theorem Check9_565 : bucket 9 5 6 5 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=5) (b:=6) (c:=5) (by decide +kernel)) ?_
  have h : short 9 5 6 5 = (packs9.flatten.drop 3699).take 372 := by decide +kernel
  rw [h]
  exact fun _ m => List.mem_of_mem_drop (List.mem_of_mem_take m)


theorem Check9_566 : bucket 9 5 6 6 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=5) (b:=6) (c:=6) (by decide +kernel)) ?_
  have h : short 9 5 6 6 = (packs9.flatten.drop 4071).take 182 := by decide +kernel
  rw [h]
  exact fun _ m => List.mem_of_mem_drop (List.mem_of_mem_take m)


theorem Check9_567 : bucket 9 5 6 7 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=5) (b:=6) (c:=7) (by decide +kernel)) ?_
  have h : short 9 5 6 7 = (packs9.flatten.drop 4253).take 45 := by decide +kernel
  rw [h]
  exact fun _ m => List.mem_of_mem_drop (List.mem_of_mem_take m)


theorem Check9_568 : bucket 9 5 6 8 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=5) (b:=6) (c:=8) (by decide +kernel)) ?_
  have h : short 9 5 6 8 = (packs9.flatten.drop 4298).take 1 := by decide +kernel
  rw [h]
  exact fun _ m => List.mem_of_mem_drop (List.mem_of_mem_take m)


theorem Check9_569 : bucket 9 5 6 9 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=5) (b:=6) (c:=9) (by decide +kernel)) ?_
  have h : short 9 5 6 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_575 : bucket 9 5 7 5 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=5) (b:=7) (c:=5) (by decide +kernel)) ?_
  have h : short 9 5 7 5 = (packs9.flatten.drop 4299).take 14 := by decide +kernel
  rw [h]
  exact fun _ m => List.mem_of_mem_drop (List.mem_of_mem_take m)


theorem Check9_576 : bucket 9 5 7 6 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=5) (b:=7) (c:=6) (by decide +kernel)) ?_
  have h : short 9 5 7 6 = (packs9.flatten.drop 4313).take 11 := by decide +kernel
  rw [h]
  exact fun _ m => List.mem_of_mem_drop (List.mem_of_mem_take m)


theorem Check9_577 : bucket 9 5 7 7 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=5) (b:=7) (c:=7) (by decide +kernel)) ?_
  have h : short 9 5 7 7 = (packs9.flatten.drop 4324).take 3 := by decide +kernel
  rw [h]
  exact fun _ m => List.mem_of_mem_drop (List.mem_of_mem_take m)


theorem Check9_578 : bucket 9 5 7 8 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=5) (b:=7) (c:=8) (by decide +kernel)) ?_
  have h : short 9 5 7 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_579 : bucket 9 5 7 9 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=5) (b:=7) (c:=9) (by decide +kernel)) ?_
  have h : short 9 5 7 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_585 : bucket 9 5 8 5 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=5) (b:=8) (c:=5) (by decide +kernel)) ?_
  have h : short 9 5 8 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_586 : bucket 9 5 8 6 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=5) (b:=8) (c:=6) (by decide +kernel)) ?_
  have h : short 9 5 8 6 = (packs9.flatten.drop 4327).take 1 := by decide +kernel
  rw [h]
  exact fun _ m => List.mem_of_mem_drop (List.mem_of_mem_take m)


theorem Check9_587 : bucket 9 5 8 7 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=5) (b:=8) (c:=7) (by decide +kernel)) ?_
  have h : short 9 5 8 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_588 : bucket 9 5 8 8 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=5) (b:=8) (c:=8) (by decide +kernel)) ?_
  have h : short 9 5 8 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_589 : bucket 9 5 8 9 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=5) (b:=8) (c:=9) (by decide +kernel)) ?_
  have h : short 9 5 8 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_595 : bucket 9 5 9 5 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=5) (b:=9) (c:=5) (by decide +kernel)) ?_
  have h : short 9 5 9 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_596 : bucket 9 5 9 6 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=5) (b:=9) (c:=6) (by decide +kernel)) ?_
  have h : short 9 5 9 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_597 : bucket 9 5 9 7 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=5) (b:=9) (c:=7) (by decide +kernel)) ?_
  have h : short 9 5 9 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_598 : bucket 9 5 9 8 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=5) (b:=9) (c:=8) (by decide +kernel)) ?_
  have h : short 9 5 9 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_599 : bucket 9 5 9 9 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=5) (b:=9) (c:=9) (by decide +kernel)) ?_
  have h : short 9 5 9 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_655 : bucket 9 6 5 5 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=6) (b:=5) (c:=5) (by decide +kernel)) ?_
  have h : short 9 6 5 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_656 : bucket 9 6 5 6 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=6) (b:=5) (c:=6) (by decide +kernel)) ?_
  have h : short 9 6 5 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_657 : bucket 9 6 5 7 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=6) (b:=5) (c:=7) (by decide +kernel)) ?_
  have h : short 9 6 5 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_658 : bucket 9 6 5 8 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=6) (b:=5) (c:=8) (by decide +kernel)) ?_
  have h : short 9 6 5 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_659 : bucket 9 6 5 9 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=6) (b:=5) (c:=9) (by decide +kernel)) ?_
  have h : short 9 6 5 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_665 : bucket 9 6 6 5 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=6) (b:=6) (c:=5) (by decide +kernel)) ?_
  have h : short 9 6 6 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_666 : bucket 9 6 6 6 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=6) (b:=6) (c:=6) (by decide +kernel)) ?_
  have h : short 9 6 6 6 = (packs9.flatten.drop 4328).take 3 := by decide +kernel
  rw [h]
  exact fun _ m => List.mem_of_mem_drop (List.mem_of_mem_take m)


theorem Check9_667 : bucket 9 6 6 7 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=6) (b:=6) (c:=7) (by decide +kernel)) ?_
  have h : short 9 6 6 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_668 : bucket 9 6 6 8 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=6) (b:=6) (c:=8) (by decide +kernel)) ?_
  have h : short 9 6 6 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_669 : bucket 9 6 6 9 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=6) (b:=6) (c:=9) (by decide +kernel)) ?_
  have h : short 9 6 6 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_675 : bucket 9 6 7 5 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=6) (b:=7) (c:=5) (by decide +kernel)) ?_
  have h : short 9 6 7 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_676 : bucket 9 6 7 6 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=6) (b:=7) (c:=6) (by decide +kernel)) ?_
  have h : short 9 6 7 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_677 : bucket 9 6 7 7 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=6) (b:=7) (c:=7) (by decide +kernel)) ?_
  have h : short 9 6 7 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_678 : bucket 9 6 7 8 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=6) (b:=7) (c:=8) (by decide +kernel)) ?_
  have h : short 9 6 7 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_679 : bucket 9 6 7 9 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=6) (b:=7) (c:=9) (by decide +kernel)) ?_
  have h : short 9 6 7 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_685 : bucket 9 6 8 5 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=6) (b:=8) (c:=5) (by decide +kernel)) ?_
  have h : short 9 6 8 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_686 : bucket 9 6 8 6 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=6) (b:=8) (c:=6) (by decide +kernel)) ?_
  have h : short 9 6 8 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_687 : bucket 9 6 8 7 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=6) (b:=8) (c:=7) (by decide +kernel)) ?_
  have h : short 9 6 8 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_688 : bucket 9 6 8 8 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=6) (b:=8) (c:=8) (by decide +kernel)) ?_
  have h : short 9 6 8 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_689 : bucket 9 6 8 9 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=6) (b:=8) (c:=9) (by decide +kernel)) ?_
  have h : short 9 6 8 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_695 : bucket 9 6 9 5 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=6) (b:=9) (c:=5) (by decide +kernel)) ?_
  have h : short 9 6 9 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_696 : bucket 9 6 9 6 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=6) (b:=9) (c:=6) (by decide +kernel)) ?_
  have h : short 9 6 9 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_697 : bucket 9 6 9 7 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=6) (b:=9) (c:=7) (by decide +kernel)) ?_
  have h : short 9 6 9 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_698 : bucket 9 6 9 8 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=6) (b:=9) (c:=8) (by decide +kernel)) ?_
  have h : short 9 6 9 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_699 : bucket 9 6 9 9 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=6) (b:=9) (c:=9) (by decide +kernel)) ?_
  have h : short 9 6 9 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_755 : bucket 9 7 5 5 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=7) (b:=5) (c:=5) (by decide +kernel)) ?_
  have h : short 9 7 5 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_756 : bucket 9 7 5 6 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=7) (b:=5) (c:=6) (by decide +kernel)) ?_
  have h : short 9 7 5 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_757 : bucket 9 7 5 7 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=7) (b:=5) (c:=7) (by decide +kernel)) ?_
  have h : short 9 7 5 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_758 : bucket 9 7 5 8 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=7) (b:=5) (c:=8) (by decide +kernel)) ?_
  have h : short 9 7 5 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_759 : bucket 9 7 5 9 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=7) (b:=5) (c:=9) (by decide +kernel)) ?_
  have h : short 9 7 5 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_765 : bucket 9 7 6 5 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=7) (b:=6) (c:=5) (by decide +kernel)) ?_
  have h : short 9 7 6 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_766 : bucket 9 7 6 6 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=7) (b:=6) (c:=6) (by decide +kernel)) ?_
  have h : short 9 7 6 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_767 : bucket 9 7 6 7 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=7) (b:=6) (c:=7) (by decide +kernel)) ?_
  have h : short 9 7 6 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_768 : bucket 9 7 6 8 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=7) (b:=6) (c:=8) (by decide +kernel)) ?_
  have h : short 9 7 6 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_769 : bucket 9 7 6 9 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=7) (b:=6) (c:=9) (by decide +kernel)) ?_
  have h : short 9 7 6 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_775 : bucket 9 7 7 5 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=7) (b:=7) (c:=5) (by decide +kernel)) ?_
  have h : short 9 7 7 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_776 : bucket 9 7 7 6 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=7) (b:=7) (c:=6) (by decide +kernel)) ?_
  have h : short 9 7 7 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_777 : bucket 9 7 7 7 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=7) (b:=7) (c:=7) (by decide +kernel)) ?_
  have h : short 9 7 7 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_778 : bucket 9 7 7 8 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=7) (b:=7) (c:=8) (by decide +kernel)) ?_
  have h : short 9 7 7 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_779 : bucket 9 7 7 9 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=7) (b:=7) (c:=9) (by decide +kernel)) ?_
  have h : short 9 7 7 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_785 : bucket 9 7 8 5 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=7) (b:=8) (c:=5) (by decide +kernel)) ?_
  have h : short 9 7 8 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_786 : bucket 9 7 8 6 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=7) (b:=8) (c:=6) (by decide +kernel)) ?_
  have h : short 9 7 8 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_787 : bucket 9 7 8 7 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=7) (b:=8) (c:=7) (by decide +kernel)) ?_
  have h : short 9 7 8 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_788 : bucket 9 7 8 8 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=7) (b:=8) (c:=8) (by decide +kernel)) ?_
  have h : short 9 7 8 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_789 : bucket 9 7 8 9 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=7) (b:=8) (c:=9) (by decide +kernel)) ?_
  have h : short 9 7 8 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_795 : bucket 9 7 9 5 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=7) (b:=9) (c:=5) (by decide +kernel)) ?_
  have h : short 9 7 9 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_796 : bucket 9 7 9 6 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=7) (b:=9) (c:=6) (by decide +kernel)) ?_
  have h : short 9 7 9 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_797 : bucket 9 7 9 7 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=7) (b:=9) (c:=7) (by decide +kernel)) ?_
  have h : short 9 7 9 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_798 : bucket 9 7 9 8 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=7) (b:=9) (c:=8) (by decide +kernel)) ?_
  have h : short 9 7 9 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_799 : bucket 9 7 9 9 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=7) (b:=9) (c:=9) (by decide +kernel)) ?_
  have h : short 9 7 9 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_855 : bucket 9 8 5 5 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=8) (b:=5) (c:=5) (by decide +kernel)) ?_
  have h : short 9 8 5 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_856 : bucket 9 8 5 6 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=8) (b:=5) (c:=6) (by decide +kernel)) ?_
  have h : short 9 8 5 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_857 : bucket 9 8 5 7 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=8) (b:=5) (c:=7) (by decide +kernel)) ?_
  have h : short 9 8 5 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_858 : bucket 9 8 5 8 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=8) (b:=5) (c:=8) (by decide +kernel)) ?_
  have h : short 9 8 5 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_859 : bucket 9 8 5 9 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=8) (b:=5) (c:=9) (by decide +kernel)) ?_
  have h : short 9 8 5 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_865 : bucket 9 8 6 5 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=8) (b:=6) (c:=5) (by decide +kernel)) ?_
  have h : short 9 8 6 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_866 : bucket 9 8 6 6 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=8) (b:=6) (c:=6) (by decide +kernel)) ?_
  have h : short 9 8 6 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_867 : bucket 9 8 6 7 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=8) (b:=6) (c:=7) (by decide +kernel)) ?_
  have h : short 9 8 6 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_868 : bucket 9 8 6 8 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=8) (b:=6) (c:=8) (by decide +kernel)) ?_
  have h : short 9 8 6 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_869 : bucket 9 8 6 9 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=8) (b:=6) (c:=9) (by decide +kernel)) ?_
  have h : short 9 8 6 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_875 : bucket 9 8 7 5 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=8) (b:=7) (c:=5) (by decide +kernel)) ?_
  have h : short 9 8 7 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_876 : bucket 9 8 7 6 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=8) (b:=7) (c:=6) (by decide +kernel)) ?_
  have h : short 9 8 7 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_877 : bucket 9 8 7 7 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=8) (b:=7) (c:=7) (by decide +kernel)) ?_
  have h : short 9 8 7 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_878 : bucket 9 8 7 8 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=8) (b:=7) (c:=8) (by decide +kernel)) ?_
  have h : short 9 8 7 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_879 : bucket 9 8 7 9 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=8) (b:=7) (c:=9) (by decide +kernel)) ?_
  have h : short 9 8 7 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_885 : bucket 9 8 8 5 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=8) (b:=8) (c:=5) (by decide +kernel)) ?_
  have h : short 9 8 8 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_886 : bucket 9 8 8 6 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=8) (b:=8) (c:=6) (by decide +kernel)) ?_
  have h : short 9 8 8 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_887 : bucket 9 8 8 7 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=8) (b:=8) (c:=7) (by decide +kernel)) ?_
  have h : short 9 8 8 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_888 : bucket 9 8 8 8 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=8) (b:=8) (c:=8) (by decide +kernel)) ?_
  have h : short 9 8 8 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_889 : bucket 9 8 8 9 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=8) (b:=8) (c:=9) (by decide +kernel)) ?_
  have h : short 9 8 8 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_895 : bucket 9 8 9 5 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=8) (b:=9) (c:=5) (by decide +kernel)) ?_
  have h : short 9 8 9 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_896 : bucket 9 8 9 6 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=8) (b:=9) (c:=6) (by decide +kernel)) ?_
  have h : short 9 8 9 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_897 : bucket 9 8 9 7 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=8) (b:=9) (c:=7) (by decide +kernel)) ?_
  have h : short 9 8 9 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_898 : bucket 9 8 9 8 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=8) (b:=9) (c:=8) (by decide +kernel)) ?_
  have h : short 9 8 9 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_899 : bucket 9 8 9 9 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=8) (b:=9) (c:=9) (by decide +kernel)) ?_
  have h : short 9 8 9 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_955 : bucket 9 9 5 5 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=9) (b:=5) (c:=5) (by decide +kernel)) ?_
  have h : short 9 9 5 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_956 : bucket 9 9 5 6 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=9) (b:=5) (c:=6) (by decide +kernel)) ?_
  have h : short 9 9 5 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_957 : bucket 9 9 5 7 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=9) (b:=5) (c:=7) (by decide +kernel)) ?_
  have h : short 9 9 5 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_958 : bucket 9 9 5 8 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=9) (b:=5) (c:=8) (by decide +kernel)) ?_
  have h : short 9 9 5 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_959 : bucket 9 9 5 9 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=9) (b:=5) (c:=9) (by decide +kernel)) ?_
  have h : short 9 9 5 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_965 : bucket 9 9 6 5 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=9) (b:=6) (c:=5) (by decide +kernel)) ?_
  have h : short 9 9 6 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_966 : bucket 9 9 6 6 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=9) (b:=6) (c:=6) (by decide +kernel)) ?_
  have h : short 9 9 6 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_967 : bucket 9 9 6 7 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=9) (b:=6) (c:=7) (by decide +kernel)) ?_
  have h : short 9 9 6 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_968 : bucket 9 9 6 8 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=9) (b:=6) (c:=8) (by decide +kernel)) ?_
  have h : short 9 9 6 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_969 : bucket 9 9 6 9 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=9) (b:=6) (c:=9) (by decide +kernel)) ?_
  have h : short 9 9 6 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_975 : bucket 9 9 7 5 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=9) (b:=7) (c:=5) (by decide +kernel)) ?_
  have h : short 9 9 7 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_976 : bucket 9 9 7 6 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=9) (b:=7) (c:=6) (by decide +kernel)) ?_
  have h : short 9 9 7 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_977 : bucket 9 9 7 7 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=9) (b:=7) (c:=7) (by decide +kernel)) ?_
  have h : short 9 9 7 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_978 : bucket 9 9 7 8 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=9) (b:=7) (c:=8) (by decide +kernel)) ?_
  have h : short 9 9 7 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_979 : bucket 9 9 7 9 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=9) (b:=7) (c:=9) (by decide +kernel)) ?_
  have h : short 9 9 7 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_985 : bucket 9 9 8 5 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=9) (b:=8) (c:=5) (by decide +kernel)) ?_
  have h : short 9 9 8 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_986 : bucket 9 9 8 6 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=9) (b:=8) (c:=6) (by decide +kernel)) ?_
  have h : short 9 9 8 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_987 : bucket 9 9 8 7 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=9) (b:=8) (c:=7) (by decide +kernel)) ?_
  have h : short 9 9 8 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_988 : bucket 9 9 8 8 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=9) (b:=8) (c:=8) (by decide +kernel)) ?_
  have h : short 9 9 8 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_989 : bucket 9 9 8 9 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=9) (b:=8) (c:=9) (by decide +kernel)) ?_
  have h : short 9 9 8 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_995 : bucket 9 9 9 5 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=9) (b:=9) (c:=5) (by decide +kernel)) ?_
  have h : short 9 9 9 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_996 : bucket 9 9 9 6 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=9) (b:=9) (c:=6) (by decide +kernel)) ?_
  have h : short 9 9 9 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_997 : bucket 9 9 9 7 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=9) (b:=9) (c:=7) (by decide +kernel)) ?_
  have h : short 9 9 9 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_998 : bucket 9 9 9 8 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=9) (b:=9) (c:=8) (by decide +kernel)) ?_
  have h : short 9 9 9 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check9_999 : bucket 9 9 9 9 ⊆ packs9.flatten := by
  refine List.Subset.trans (bucket_sub (d:=9) (a:=9) (b:=9) (c:=9) (by decide +kernel)) ?_
  have h : short 9 9 9 9 = [] := by decide +kernel
  rw [h]
  simp



theorem covers9 {a b c : Nat} (ha : a ∈ alphabet) (hb : b ∈ alphabet) (hc : c ∈ alphabet) :
  bucket 9 a b c ⊆ packs9.flatten := by
  simp only [alphabet,List.mem_cons,List.not_mem_nil,or_false] at ha hb hc
  rcases ha with rfl|rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl|rfl <;> rcases hc with rfl|rfl|rfl|rfl|rfl
  · exact Check9_555
  · exact Check9_556
  · exact Check9_557
  · exact Check9_558
  · exact Check9_559
  · exact Check9_565
  · exact Check9_566
  · exact Check9_567
  · exact Check9_568
  · exact Check9_569
  · exact Check9_575
  · exact Check9_576
  · exact Check9_577
  · exact Check9_578
  · exact Check9_579
  · exact Check9_585
  · exact Check9_586
  · exact Check9_587
  · exact Check9_588
  · exact Check9_589
  · exact Check9_595
  · exact Check9_596
  · exact Check9_597
  · exact Check9_598
  · exact Check9_599
  · exact Check9_655
  · exact Check9_656
  · exact Check9_657
  · exact Check9_658
  · exact Check9_659
  · exact Check9_665
  · exact Check9_666
  · exact Check9_667
  · exact Check9_668
  · exact Check9_669
  · exact Check9_675
  · exact Check9_676
  · exact Check9_677
  · exact Check9_678
  · exact Check9_679
  · exact Check9_685
  · exact Check9_686
  · exact Check9_687
  · exact Check9_688
  · exact Check9_689
  · exact Check9_695
  · exact Check9_696
  · exact Check9_697
  · exact Check9_698
  · exact Check9_699
  · exact Check9_755
  · exact Check9_756
  · exact Check9_757
  · exact Check9_758
  · exact Check9_759
  · exact Check9_765
  · exact Check9_766
  · exact Check9_767
  · exact Check9_768
  · exact Check9_769
  · exact Check9_775
  · exact Check9_776
  · exact Check9_777
  · exact Check9_778
  · exact Check9_779
  · exact Check9_785
  · exact Check9_786
  · exact Check9_787
  · exact Check9_788
  · exact Check9_789
  · exact Check9_795
  · exact Check9_796
  · exact Check9_797
  · exact Check9_798
  · exact Check9_799
  · exact Check9_855
  · exact Check9_856
  · exact Check9_857
  · exact Check9_858
  · exact Check9_859
  · exact Check9_865
  · exact Check9_866
  · exact Check9_867
  · exact Check9_868
  · exact Check9_869
  · exact Check9_875
  · exact Check9_876
  · exact Check9_877
  · exact Check9_878
  · exact Check9_879
  · exact Check9_885
  · exact Check9_886
  · exact Check9_887
  · exact Check9_888
  · exact Check9_889
  · exact Check9_895
  · exact Check9_896
  · exact Check9_897
  · exact Check9_898
  · exact Check9_899
  · exact Check9_955
  · exact Check9_956
  · exact Check9_957
  · exact Check9_958
  · exact Check9_959
  · exact Check9_965
  · exact Check9_966
  · exact Check9_967
  · exact Check9_968
  · exact Check9_969
  · exact Check9_975
  · exact Check9_976
  · exact Check9_977
  · exact Check9_978
  · exact Check9_979
  · exact Check9_985
  · exact Check9_986
  · exact Check9_987
  · exact Check9_988
  · exact Check9_989
  · exact Check9_995
  · exact Check9_996
  · exact Check9_997
  · exact Check9_998
  · exact Check9_999
#print axioms covers9

end DFlat.Cartwheel
