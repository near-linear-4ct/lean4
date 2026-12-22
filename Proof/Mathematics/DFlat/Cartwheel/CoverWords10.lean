import DFlat.Cartwheel.Numeric
import DFlat.Cartwheel.AllWords10

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace DFlat.Cartwheel
theorem Check10_555 : bucket 10 5 5 5 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=5) (b:=5) (c:=5) (by decide +kernel)) ?_
  have h : short 10 5 5 5 = (packs10.flatten.drop 0).take 732 := by decide +kernel
  rw [h]
  exact fun _ m => List.mem_of_mem_drop (List.mem_of_mem_take m)


theorem Check10_556 : bucket 10 5 5 6 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=5) (b:=5) (c:=6) (by decide +kernel)) ?_
  have h : short 10 5 5 6 = (packs10.flatten.drop 732).take 163 := by decide +kernel
  rw [h]
  exact fun _ m => List.mem_of_mem_drop (List.mem_of_mem_take m)


theorem Check10_557 : bucket 10 5 5 7 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=5) (b:=5) (c:=7) (by decide +kernel)) ?_
  have h : short 10 5 5 7 = (packs10.flatten.drop 895).take 56 := by decide +kernel
  rw [h]
  exact fun _ m => List.mem_of_mem_drop (List.mem_of_mem_take m)


theorem Check10_558 : bucket 10 5 5 8 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=5) (b:=5) (c:=8) (by decide +kernel)) ?_
  have h : short 10 5 5 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_559 : bucket 10 5 5 9 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=5) (b:=5) (c:=9) (by decide +kernel)) ?_
  have h : short 10 5 5 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_565 : bucket 10 5 6 5 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=5) (b:=6) (c:=5) (by decide +kernel)) ?_
  have h : short 10 5 6 5 = (packs10.flatten.drop 951).take 35 := by decide +kernel
  rw [h]
  exact fun _ m => List.mem_of_mem_drop (List.mem_of_mem_take m)


theorem Check10_566 : bucket 10 5 6 6 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=5) (b:=6) (c:=6) (by decide +kernel)) ?_
  have h : short 10 5 6 6 = (packs10.flatten.drop 986).take 5 := by decide +kernel
  rw [h]
  exact fun _ m => List.mem_of_mem_drop (List.mem_of_mem_take m)


theorem Check10_567 : bucket 10 5 6 7 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=5) (b:=6) (c:=7) (by decide +kernel)) ?_
  have h : short 10 5 6 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_568 : bucket 10 5 6 8 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=5) (b:=6) (c:=8) (by decide +kernel)) ?_
  have h : short 10 5 6 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_569 : bucket 10 5 6 9 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=5) (b:=6) (c:=9) (by decide +kernel)) ?_
  have h : short 10 5 6 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_575 : bucket 10 5 7 5 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=5) (b:=7) (c:=5) (by decide +kernel)) ?_
  have h : short 10 5 7 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_576 : bucket 10 5 7 6 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=5) (b:=7) (c:=6) (by decide +kernel)) ?_
  have h : short 10 5 7 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_577 : bucket 10 5 7 7 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=5) (b:=7) (c:=7) (by decide +kernel)) ?_
  have h : short 10 5 7 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_578 : bucket 10 5 7 8 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=5) (b:=7) (c:=8) (by decide +kernel)) ?_
  have h : short 10 5 7 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_579 : bucket 10 5 7 9 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=5) (b:=7) (c:=9) (by decide +kernel)) ?_
  have h : short 10 5 7 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_585 : bucket 10 5 8 5 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=5) (b:=8) (c:=5) (by decide +kernel)) ?_
  have h : short 10 5 8 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_586 : bucket 10 5 8 6 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=5) (b:=8) (c:=6) (by decide +kernel)) ?_
  have h : short 10 5 8 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_587 : bucket 10 5 8 7 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=5) (b:=8) (c:=7) (by decide +kernel)) ?_
  have h : short 10 5 8 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_588 : bucket 10 5 8 8 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=5) (b:=8) (c:=8) (by decide +kernel)) ?_
  have h : short 10 5 8 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_589 : bucket 10 5 8 9 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=5) (b:=8) (c:=9) (by decide +kernel)) ?_
  have h : short 10 5 8 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_595 : bucket 10 5 9 5 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=5) (b:=9) (c:=5) (by decide +kernel)) ?_
  have h : short 10 5 9 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_596 : bucket 10 5 9 6 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=5) (b:=9) (c:=6) (by decide +kernel)) ?_
  have h : short 10 5 9 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_597 : bucket 10 5 9 7 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=5) (b:=9) (c:=7) (by decide +kernel)) ?_
  have h : short 10 5 9 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_598 : bucket 10 5 9 8 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=5) (b:=9) (c:=8) (by decide +kernel)) ?_
  have h : short 10 5 9 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_599 : bucket 10 5 9 9 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=5) (b:=9) (c:=9) (by decide +kernel)) ?_
  have h : short 10 5 9 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_655 : bucket 10 6 5 5 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=6) (b:=5) (c:=5) (by decide +kernel)) ?_
  have h : short 10 6 5 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_656 : bucket 10 6 5 6 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=6) (b:=5) (c:=6) (by decide +kernel)) ?_
  have h : short 10 6 5 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_657 : bucket 10 6 5 7 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=6) (b:=5) (c:=7) (by decide +kernel)) ?_
  have h : short 10 6 5 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_658 : bucket 10 6 5 8 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=6) (b:=5) (c:=8) (by decide +kernel)) ?_
  have h : short 10 6 5 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_659 : bucket 10 6 5 9 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=6) (b:=5) (c:=9) (by decide +kernel)) ?_
  have h : short 10 6 5 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_665 : bucket 10 6 6 5 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=6) (b:=6) (c:=5) (by decide +kernel)) ?_
  have h : short 10 6 6 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_666 : bucket 10 6 6 6 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=6) (b:=6) (c:=6) (by decide +kernel)) ?_
  have h : short 10 6 6 6 = (packs10.flatten.drop 991).take 1 := by decide +kernel
  rw [h]
  exact fun _ m => List.mem_of_mem_drop (List.mem_of_mem_take m)


theorem Check10_667 : bucket 10 6 6 7 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=6) (b:=6) (c:=7) (by decide +kernel)) ?_
  have h : short 10 6 6 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_668 : bucket 10 6 6 8 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=6) (b:=6) (c:=8) (by decide +kernel)) ?_
  have h : short 10 6 6 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_669 : bucket 10 6 6 9 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=6) (b:=6) (c:=9) (by decide +kernel)) ?_
  have h : short 10 6 6 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_675 : bucket 10 6 7 5 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=6) (b:=7) (c:=5) (by decide +kernel)) ?_
  have h : short 10 6 7 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_676 : bucket 10 6 7 6 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=6) (b:=7) (c:=6) (by decide +kernel)) ?_
  have h : short 10 6 7 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_677 : bucket 10 6 7 7 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=6) (b:=7) (c:=7) (by decide +kernel)) ?_
  have h : short 10 6 7 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_678 : bucket 10 6 7 8 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=6) (b:=7) (c:=8) (by decide +kernel)) ?_
  have h : short 10 6 7 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_679 : bucket 10 6 7 9 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=6) (b:=7) (c:=9) (by decide +kernel)) ?_
  have h : short 10 6 7 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_685 : bucket 10 6 8 5 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=6) (b:=8) (c:=5) (by decide +kernel)) ?_
  have h : short 10 6 8 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_686 : bucket 10 6 8 6 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=6) (b:=8) (c:=6) (by decide +kernel)) ?_
  have h : short 10 6 8 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_687 : bucket 10 6 8 7 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=6) (b:=8) (c:=7) (by decide +kernel)) ?_
  have h : short 10 6 8 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_688 : bucket 10 6 8 8 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=6) (b:=8) (c:=8) (by decide +kernel)) ?_
  have h : short 10 6 8 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_689 : bucket 10 6 8 9 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=6) (b:=8) (c:=9) (by decide +kernel)) ?_
  have h : short 10 6 8 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_695 : bucket 10 6 9 5 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=6) (b:=9) (c:=5) (by decide +kernel)) ?_
  have h : short 10 6 9 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_696 : bucket 10 6 9 6 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=6) (b:=9) (c:=6) (by decide +kernel)) ?_
  have h : short 10 6 9 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_697 : bucket 10 6 9 7 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=6) (b:=9) (c:=7) (by decide +kernel)) ?_
  have h : short 10 6 9 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_698 : bucket 10 6 9 8 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=6) (b:=9) (c:=8) (by decide +kernel)) ?_
  have h : short 10 6 9 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_699 : bucket 10 6 9 9 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=6) (b:=9) (c:=9) (by decide +kernel)) ?_
  have h : short 10 6 9 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_755 : bucket 10 7 5 5 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=7) (b:=5) (c:=5) (by decide +kernel)) ?_
  have h : short 10 7 5 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_756 : bucket 10 7 5 6 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=7) (b:=5) (c:=6) (by decide +kernel)) ?_
  have h : short 10 7 5 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_757 : bucket 10 7 5 7 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=7) (b:=5) (c:=7) (by decide +kernel)) ?_
  have h : short 10 7 5 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_758 : bucket 10 7 5 8 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=7) (b:=5) (c:=8) (by decide +kernel)) ?_
  have h : short 10 7 5 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_759 : bucket 10 7 5 9 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=7) (b:=5) (c:=9) (by decide +kernel)) ?_
  have h : short 10 7 5 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_765 : bucket 10 7 6 5 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=7) (b:=6) (c:=5) (by decide +kernel)) ?_
  have h : short 10 7 6 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_766 : bucket 10 7 6 6 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=7) (b:=6) (c:=6) (by decide +kernel)) ?_
  have h : short 10 7 6 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_767 : bucket 10 7 6 7 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=7) (b:=6) (c:=7) (by decide +kernel)) ?_
  have h : short 10 7 6 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_768 : bucket 10 7 6 8 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=7) (b:=6) (c:=8) (by decide +kernel)) ?_
  have h : short 10 7 6 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_769 : bucket 10 7 6 9 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=7) (b:=6) (c:=9) (by decide +kernel)) ?_
  have h : short 10 7 6 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_775 : bucket 10 7 7 5 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=7) (b:=7) (c:=5) (by decide +kernel)) ?_
  have h : short 10 7 7 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_776 : bucket 10 7 7 6 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=7) (b:=7) (c:=6) (by decide +kernel)) ?_
  have h : short 10 7 7 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_777 : bucket 10 7 7 7 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=7) (b:=7) (c:=7) (by decide +kernel)) ?_
  have h : short 10 7 7 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_778 : bucket 10 7 7 8 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=7) (b:=7) (c:=8) (by decide +kernel)) ?_
  have h : short 10 7 7 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_779 : bucket 10 7 7 9 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=7) (b:=7) (c:=9) (by decide +kernel)) ?_
  have h : short 10 7 7 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_785 : bucket 10 7 8 5 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=7) (b:=8) (c:=5) (by decide +kernel)) ?_
  have h : short 10 7 8 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_786 : bucket 10 7 8 6 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=7) (b:=8) (c:=6) (by decide +kernel)) ?_
  have h : short 10 7 8 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_787 : bucket 10 7 8 7 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=7) (b:=8) (c:=7) (by decide +kernel)) ?_
  have h : short 10 7 8 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_788 : bucket 10 7 8 8 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=7) (b:=8) (c:=8) (by decide +kernel)) ?_
  have h : short 10 7 8 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_789 : bucket 10 7 8 9 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=7) (b:=8) (c:=9) (by decide +kernel)) ?_
  have h : short 10 7 8 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_795 : bucket 10 7 9 5 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=7) (b:=9) (c:=5) (by decide +kernel)) ?_
  have h : short 10 7 9 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_796 : bucket 10 7 9 6 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=7) (b:=9) (c:=6) (by decide +kernel)) ?_
  have h : short 10 7 9 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_797 : bucket 10 7 9 7 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=7) (b:=9) (c:=7) (by decide +kernel)) ?_
  have h : short 10 7 9 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_798 : bucket 10 7 9 8 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=7) (b:=9) (c:=8) (by decide +kernel)) ?_
  have h : short 10 7 9 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_799 : bucket 10 7 9 9 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=7) (b:=9) (c:=9) (by decide +kernel)) ?_
  have h : short 10 7 9 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_855 : bucket 10 8 5 5 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=8) (b:=5) (c:=5) (by decide +kernel)) ?_
  have h : short 10 8 5 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_856 : bucket 10 8 5 6 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=8) (b:=5) (c:=6) (by decide +kernel)) ?_
  have h : short 10 8 5 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_857 : bucket 10 8 5 7 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=8) (b:=5) (c:=7) (by decide +kernel)) ?_
  have h : short 10 8 5 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_858 : bucket 10 8 5 8 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=8) (b:=5) (c:=8) (by decide +kernel)) ?_
  have h : short 10 8 5 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_859 : bucket 10 8 5 9 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=8) (b:=5) (c:=9) (by decide +kernel)) ?_
  have h : short 10 8 5 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_865 : bucket 10 8 6 5 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=8) (b:=6) (c:=5) (by decide +kernel)) ?_
  have h : short 10 8 6 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_866 : bucket 10 8 6 6 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=8) (b:=6) (c:=6) (by decide +kernel)) ?_
  have h : short 10 8 6 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_867 : bucket 10 8 6 7 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=8) (b:=6) (c:=7) (by decide +kernel)) ?_
  have h : short 10 8 6 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_868 : bucket 10 8 6 8 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=8) (b:=6) (c:=8) (by decide +kernel)) ?_
  have h : short 10 8 6 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_869 : bucket 10 8 6 9 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=8) (b:=6) (c:=9) (by decide +kernel)) ?_
  have h : short 10 8 6 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_875 : bucket 10 8 7 5 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=8) (b:=7) (c:=5) (by decide +kernel)) ?_
  have h : short 10 8 7 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_876 : bucket 10 8 7 6 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=8) (b:=7) (c:=6) (by decide +kernel)) ?_
  have h : short 10 8 7 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_877 : bucket 10 8 7 7 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=8) (b:=7) (c:=7) (by decide +kernel)) ?_
  have h : short 10 8 7 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_878 : bucket 10 8 7 8 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=8) (b:=7) (c:=8) (by decide +kernel)) ?_
  have h : short 10 8 7 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_879 : bucket 10 8 7 9 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=8) (b:=7) (c:=9) (by decide +kernel)) ?_
  have h : short 10 8 7 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_885 : bucket 10 8 8 5 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=8) (b:=8) (c:=5) (by decide +kernel)) ?_
  have h : short 10 8 8 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_886 : bucket 10 8 8 6 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=8) (b:=8) (c:=6) (by decide +kernel)) ?_
  have h : short 10 8 8 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_887 : bucket 10 8 8 7 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=8) (b:=8) (c:=7) (by decide +kernel)) ?_
  have h : short 10 8 8 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_888 : bucket 10 8 8 8 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=8) (b:=8) (c:=8) (by decide +kernel)) ?_
  have h : short 10 8 8 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_889 : bucket 10 8 8 9 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=8) (b:=8) (c:=9) (by decide +kernel)) ?_
  have h : short 10 8 8 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_895 : bucket 10 8 9 5 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=8) (b:=9) (c:=5) (by decide +kernel)) ?_
  have h : short 10 8 9 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_896 : bucket 10 8 9 6 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=8) (b:=9) (c:=6) (by decide +kernel)) ?_
  have h : short 10 8 9 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_897 : bucket 10 8 9 7 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=8) (b:=9) (c:=7) (by decide +kernel)) ?_
  have h : short 10 8 9 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_898 : bucket 10 8 9 8 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=8) (b:=9) (c:=8) (by decide +kernel)) ?_
  have h : short 10 8 9 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_899 : bucket 10 8 9 9 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=8) (b:=9) (c:=9) (by decide +kernel)) ?_
  have h : short 10 8 9 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_955 : bucket 10 9 5 5 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=9) (b:=5) (c:=5) (by decide +kernel)) ?_
  have h : short 10 9 5 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_956 : bucket 10 9 5 6 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=9) (b:=5) (c:=6) (by decide +kernel)) ?_
  have h : short 10 9 5 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_957 : bucket 10 9 5 7 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=9) (b:=5) (c:=7) (by decide +kernel)) ?_
  have h : short 10 9 5 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_958 : bucket 10 9 5 8 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=9) (b:=5) (c:=8) (by decide +kernel)) ?_
  have h : short 10 9 5 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_959 : bucket 10 9 5 9 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=9) (b:=5) (c:=9) (by decide +kernel)) ?_
  have h : short 10 9 5 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_965 : bucket 10 9 6 5 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=9) (b:=6) (c:=5) (by decide +kernel)) ?_
  have h : short 10 9 6 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_966 : bucket 10 9 6 6 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=9) (b:=6) (c:=6) (by decide +kernel)) ?_
  have h : short 10 9 6 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_967 : bucket 10 9 6 7 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=9) (b:=6) (c:=7) (by decide +kernel)) ?_
  have h : short 10 9 6 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_968 : bucket 10 9 6 8 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=9) (b:=6) (c:=8) (by decide +kernel)) ?_
  have h : short 10 9 6 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_969 : bucket 10 9 6 9 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=9) (b:=6) (c:=9) (by decide +kernel)) ?_
  have h : short 10 9 6 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_975 : bucket 10 9 7 5 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=9) (b:=7) (c:=5) (by decide +kernel)) ?_
  have h : short 10 9 7 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_976 : bucket 10 9 7 6 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=9) (b:=7) (c:=6) (by decide +kernel)) ?_
  have h : short 10 9 7 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_977 : bucket 10 9 7 7 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=9) (b:=7) (c:=7) (by decide +kernel)) ?_
  have h : short 10 9 7 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_978 : bucket 10 9 7 8 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=9) (b:=7) (c:=8) (by decide +kernel)) ?_
  have h : short 10 9 7 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_979 : bucket 10 9 7 9 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=9) (b:=7) (c:=9) (by decide +kernel)) ?_
  have h : short 10 9 7 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_985 : bucket 10 9 8 5 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=9) (b:=8) (c:=5) (by decide +kernel)) ?_
  have h : short 10 9 8 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_986 : bucket 10 9 8 6 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=9) (b:=8) (c:=6) (by decide +kernel)) ?_
  have h : short 10 9 8 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_987 : bucket 10 9 8 7 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=9) (b:=8) (c:=7) (by decide +kernel)) ?_
  have h : short 10 9 8 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_988 : bucket 10 9 8 8 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=9) (b:=8) (c:=8) (by decide +kernel)) ?_
  have h : short 10 9 8 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_989 : bucket 10 9 8 9 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=9) (b:=8) (c:=9) (by decide +kernel)) ?_
  have h : short 10 9 8 9 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_995 : bucket 10 9 9 5 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=9) (b:=9) (c:=5) (by decide +kernel)) ?_
  have h : short 10 9 9 5 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_996 : bucket 10 9 9 6 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=9) (b:=9) (c:=6) (by decide +kernel)) ?_
  have h : short 10 9 9 6 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_997 : bucket 10 9 9 7 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=9) (b:=9) (c:=7) (by decide +kernel)) ?_
  have h : short 10 9 9 7 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_998 : bucket 10 9 9 8 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=9) (b:=9) (c:=8) (by decide +kernel)) ?_
  have h : short 10 9 9 8 = [] := by decide +kernel
  rw [h]
  simp


theorem Check10_999 : bucket 10 9 9 9 ⊆ packs10.flatten := by
  refine List.Subset.trans (bucket_sub (d:=10) (a:=9) (b:=9) (c:=9) (by decide +kernel)) ?_
  have h : short 10 9 9 9 = [] := by decide +kernel
  rw [h]
  simp



theorem covers10 {a b c : Nat} (ha : a ∈ alphabet) (hb : b ∈ alphabet) (hc : c ∈ alphabet) :
  bucket 10 a b c ⊆ packs10.flatten := by
  simp only [alphabet,List.mem_cons,List.not_mem_nil,or_false] at ha hb hc
  rcases ha with rfl|rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl|rfl <;> rcases hc with rfl|rfl|rfl|rfl|rfl
  · exact Check10_555
  · exact Check10_556
  · exact Check10_557
  · exact Check10_558
  · exact Check10_559
  · exact Check10_565
  · exact Check10_566
  · exact Check10_567
  · exact Check10_568
  · exact Check10_569
  · exact Check10_575
  · exact Check10_576
  · exact Check10_577
  · exact Check10_578
  · exact Check10_579
  · exact Check10_585
  · exact Check10_586
  · exact Check10_587
  · exact Check10_588
  · exact Check10_589
  · exact Check10_595
  · exact Check10_596
  · exact Check10_597
  · exact Check10_598
  · exact Check10_599
  · exact Check10_655
  · exact Check10_656
  · exact Check10_657
  · exact Check10_658
  · exact Check10_659
  · exact Check10_665
  · exact Check10_666
  · exact Check10_667
  · exact Check10_668
  · exact Check10_669
  · exact Check10_675
  · exact Check10_676
  · exact Check10_677
  · exact Check10_678
  · exact Check10_679
  · exact Check10_685
  · exact Check10_686
  · exact Check10_687
  · exact Check10_688
  · exact Check10_689
  · exact Check10_695
  · exact Check10_696
  · exact Check10_697
  · exact Check10_698
  · exact Check10_699
  · exact Check10_755
  · exact Check10_756
  · exact Check10_757
  · exact Check10_758
  · exact Check10_759
  · exact Check10_765
  · exact Check10_766
  · exact Check10_767
  · exact Check10_768
  · exact Check10_769
  · exact Check10_775
  · exact Check10_776
  · exact Check10_777
  · exact Check10_778
  · exact Check10_779
  · exact Check10_785
  · exact Check10_786
  · exact Check10_787
  · exact Check10_788
  · exact Check10_789
  · exact Check10_795
  · exact Check10_796
  · exact Check10_797
  · exact Check10_798
  · exact Check10_799
  · exact Check10_855
  · exact Check10_856
  · exact Check10_857
  · exact Check10_858
  · exact Check10_859
  · exact Check10_865
  · exact Check10_866
  · exact Check10_867
  · exact Check10_868
  · exact Check10_869
  · exact Check10_875
  · exact Check10_876
  · exact Check10_877
  · exact Check10_878
  · exact Check10_879
  · exact Check10_885
  · exact Check10_886
  · exact Check10_887
  · exact Check10_888
  · exact Check10_889
  · exact Check10_895
  · exact Check10_896
  · exact Check10_897
  · exact Check10_898
  · exact Check10_899
  · exact Check10_955
  · exact Check10_956
  · exact Check10_957
  · exact Check10_958
  · exact Check10_959
  · exact Check10_965
  · exact Check10_966
  · exact Check10_967
  · exact Check10_968
  · exact Check10_969
  · exact Check10_975
  · exact Check10_976
  · exact Check10_977
  · exact Check10_978
  · exact Check10_979
  · exact Check10_985
  · exact Check10_986
  · exact Check10_987
  · exact Check10_988
  · exact Check10_989
  · exact Check10_995
  · exact Check10_996
  · exact Check10_997
  · exact Check10_998
  · exact Check10_999
#print axioms covers10

end DFlat.Cartwheel
