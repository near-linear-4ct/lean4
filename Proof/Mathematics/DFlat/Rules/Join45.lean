import DFlat.Rules.Close

namespace DFlat.Rules.Propagation
open Plane Rotation
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
variable {n e f : Nat} {M : Plane.Rotation n e f}
    {u v : Fin (n+1)} (h : M.Triangulated)

theorem glue1577 (active : Live h u v pc1577) :
    ∃ F, Glued h pc1577 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f43,h43⟩ := rule rule023_1 (active 43 (by decide +kernel)) rfl
  obtain ⟨f46,h46⟩ := rule rule024_2 (active 46 (by decide +kernel)) rfl
  have e15_3 : f15 3 = (f13 3) := (Frame.forced (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e18_3 : f18 3 = (f13 3) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e43_3 : f43 3 = (f13 3) := (Frame.forced (side h43 true 1 2 3 rfl (by decide) (by decide) h43.source h43.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e15_4 : f15 4 = (f13 4) := (Frame.forced (side h15 false 3 1 4 rfl (by decide) (by decide) e15_3 h15.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e43_4 : f43 4 = (f13 4) := (Frame.forced (side h43 false 3 1 4 rfl (by decide) (by decide) e43_3 h43.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e43_5 : f43 5 = (f15 5) := (Frame.forced (side h43 true 1 4 5 rfl (by decide) (by decide) h43.source e43_4) (side h15 true 1 4 5 rfl (by decide) (by decide) h15.source e15_4)).trans rfl
  have e46_3 : f46 3 = (f18 4) := (Frame.forced (side h46 false 1 2 3 rfl (by decide) (by decide) h46.source h46.target) (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target)).trans rfl
  have e46_4 : f46 4 = (f18 5) := (Frame.forced (side h46 false 1 3 4 rfl (by decide) (by decide) h46.source e46_3) (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source rfl)).trans rfl
  have e46_6 : f46 6 = (f15 5) := (align h15 h46 3 4 5 6 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h13.source ▸ h13.exact 1 7 rfl rfl (by decide))).symm.trans rfl
  have d1 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d2 := interval h13 h18 3 3 rfl e18_3 5 5 rfl rfl
  have d3 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d4 := interval h43 h43 6 6 rfl rfl 7 0 rfl rfl
  have d5 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d6 := interval h13 h13 2 2 h13.target h13.target 7 0 rfl rfl
  have d7 := interval h18 h46 4 3 rfl e46_3 5 5 rfl rfl
  have d8 := interval h46 h18 4 5 e46_4 rfl 6 6 rfl rfl
  have d9 := interval h46 h46 5 5 rfl rfl 6 6 rfl rfl
  have d10 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have t5_3 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t5_2 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t6_5 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t2_6 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t2_5 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t3_2 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t5_10 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl e15_4
  have t3_5 := transport h15 4 1 5 rfl (by decide) (by decide) e15_4 h15.source rfl
  have t10_3 := transport h15 5 4 1 rfl (by decide) (by decide) rfl e15_4 h15.source
  have t5_6 := transport h18 1 2 4 rfl (by decide) (by decide) h18.source h18.target rfl
  have t5_7 := transport h18 1 4 5 rfl (by decide) (by decide) h18.source rfl rfl
  have t6_7 := transport h18 2 4 1 rfl (by decide) (by decide) h18.target rfl h18.source
  have t7_1 := transport h18 4 6 5 rfl (by decide) (by decide) rfl rfl rfl
  have t7_8 := transport h18 4 5 1 rfl (by decide) (by decide) rfl rfl h18.source
  have t7_5 := transport h18 4 1 2 rfl (by decide) (by decide) rfl h18.source h18.target
  have t8_5 := transport h18 5 1 4 rfl (by decide) (by decide) rfl h18.source rfl
  have t8_7 := transport h18 5 4 6 rfl (by decide) (by decide) rfl rfl rfl
  have t1_8 := transport h18 6 5 4 rfl (by decide) (by decide) rfl rfl rfl
  have t2_3 := transport h43 3 4 6 rfl (by decide) (by decide) e43_3 e43_4 rfl
  have t3_4 := transport h43 4 6 3 rfl (by decide) (by decide) e43_4 rfl e43_3
  have t4_2 := transport h43 6 3 4 rfl (by decide) (by decide) rfl e43_3 e43_4
  have t5_8 := transport h46 1 4 5 rfl (by decide) (by decide) h46.source e46_4 rfl
  have t5_9 := transport h46 1 5 6 rfl (by decide) (by decide) h46.source rfl e46_6
  have t8_9 := transport h46 4 5 1 rfl (by decide) (by decide) e46_4 rfl h46.source
  have t9_10 := transport h46 5 6 1 rfl (by decide) (by decide) rfl e46_6 h46.source
  have t9_5 := transport h46 5 1 4 rfl (by decide) (by decide) rfl h46.source e46_4
  have t10_5 := transport h46 6 1 5 rfl (by decide) (by decide) e46_6 h46.source rfl
  refine ⟨(fun i => ([u, (f18 6), (f13 3), (f13 4), (f43 6), u, v, (f18 4), (f18 5), (f46 5), (f15 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t6_7.edge t7_1.edge d7 (by decide), ⟨⟨t1_8.edge, t1_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_6.edge))), ⟨⟨t2_6.edge, t2_6⟩, ⟨t2_5.edge, t2_5⟩, ⟨t2_3.edge, t2_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t6_5.edge t5_3.edge d5 (by decide), ⟨⟨t3_4.edge, t3_4⟩, ⟨t3_2.edge, t3_2⟩, ⟨t3_5.edge, t3_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_6.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_2.edge))) d2 (by decide), ⟨⟨t4_2.edge, t4_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t6_5.edge, ⟨⟨t5_3.edge, t5_3⟩, ⟨t5_2.edge, t5_2⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_7.edge, t5_7⟩, ⟨t5_8.edge, t5_8⟩, ⟨t5_9.edge, t5_9⟩, ⟨t5_10.edge, t5_10⟩, trivial⟩⟩,
    ⟨d6, .self 2, ⟨⟨t6_7.edge, t6_7⟩, ⟨t6_5.edge, t6_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t6_7.edge, ⟨⟨t7_1.edge, t7_1⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_5.edge, t7_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t6_7.edge t7_8.edge d7 (by decide), ⟨⟨t8_9.edge, t8_9⟩, ⟨t8_5.edge, t8_5⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t6_5.edge t5_9.edge d5 (by decide), ⟨⟨t9_10.edge, t9_10⟩, ⟨t9_5.edge, t9_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t6_5.edge t5_10.edge d5 (by decide), ⟨⟨t10_3.edge, t10_3⟩, ⟨t10_5.edge, t10_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1581 (active : Live h u v pc1581) :
    ∃ F, Glued h pc1581 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f22,h22⟩ := rule rule012_2 (active 22 (by decide +kernel)) rfl
  obtain ⟨f43,h43⟩ := rule rule023_1 (active 43 (by decide +kernel)) rfl
  obtain ⟨f46,h46⟩ := rule rule024_2 (active 46 (by decide +kernel)) rfl
  have e15_3 : f15 3 = (f13 3) := (Frame.forced (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e22_3 : f22 3 = (f13 3) := (Frame.forced (side h22 true 1 2 3 rfl (by decide) (by decide) h22.source h22.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e43_3 : f43 3 = (f13 3) := (Frame.forced (side h43 true 1 2 3 rfl (by decide) (by decide) h43.source h43.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e15_4 : f15 4 = (f13 4) := (Frame.forced (side h15 false 3 1 4 rfl (by decide) (by decide) e15_3 h15.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e22_4 : f22 4 = (f13 4) := (Frame.forced (side h22 false 3 1 4 rfl (by decide) (by decide) e22_3 h22.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e43_4 : f43 4 = (f13 4) := (Frame.forced (side h43 false 3 1 4 rfl (by decide) (by decide) e43_3 h43.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e43_5 : f43 5 = (f15 5) := (Frame.forced (side h43 true 1 4 5 rfl (by decide) (by decide) h43.source e43_4) (side h15 true 1 4 5 rfl (by decide) (by decide) h15.source e15_4)).trans rfl
  have e46_3 : f46 3 = (f22 5) := (Frame.forced (side h46 false 1 2 3 rfl (by decide) (by decide) h46.source h46.target) (side h22 false 1 2 5 rfl (by decide) (by decide) h22.source h22.target)).trans rfl
  have e46_4 : f46 4 = (f22 6) := (Frame.forced (side h46 false 1 3 4 rfl (by decide) (by decide) h46.source e46_3) (side h22 false 1 5 6 rfl (by decide) (by decide) h22.source rfl)).trans rfl
  have e46_6 : f46 6 = (f15 5) := (align h15 h46 3 4 5 6 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h13.source ▸ h13.exact 1 7 rfl rfl (by decide))).symm.trans rfl
  have d1 := interval h22 h22 7 7 rfl rfl 5 5 rfl rfl
  have d2 := interval h13 h22 3 3 rfl e22_3 5 5 rfl rfl
  have d3 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d4 := interval h43 h43 6 6 rfl rfl 7 0 rfl rfl
  have d5 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d6 := interval h22 h13 2 2 h22.target h13.target 8 0 rfl rfl
  have d7 := interval h22 h22 5 5 rfl rfl 5 5 rfl rfl
  have d8 := interval h22 h22 6 6 rfl rfl 6 6 rfl rfl
  have d9 := interval h46 h46 5 5 rfl rfl 6 6 rfl rfl
  have d10 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have t5_3 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t5_2 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t6_5 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t2_6 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t2_5 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t3_2 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t5_10 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl e15_4
  have t3_5 := transport h15 4 1 5 rfl (by decide) (by decide) e15_4 h15.source rfl
  have t10_3 := transport h15 5 4 1 rfl (by decide) (by decide) rfl e15_4 h15.source
  have t5_6 := transport h22 1 2 5 rfl (by decide) (by decide) h22.source h22.target rfl
  have t5_7 := transport h22 1 5 6 rfl (by decide) (by decide) h22.source rfl rfl
  have t6_7 := transport h22 2 5 1 rfl (by decide) (by decide) h22.target rfl h22.source
  have t7_1 := transport h22 5 7 6 rfl (by decide) (by decide) rfl rfl rfl
  have t7_8 := transport h22 5 6 1 rfl (by decide) (by decide) rfl rfl h22.source
  have t7_5 := transport h22 5 1 2 rfl (by decide) (by decide) rfl h22.source h22.target
  have t8_5 := transport h22 6 1 5 rfl (by decide) (by decide) rfl h22.source rfl
  have t8_7 := transport h22 6 5 7 rfl (by decide) (by decide) rfl rfl rfl
  have t1_8 := transport h22 7 6 5 rfl (by decide) (by decide) rfl rfl rfl
  have t2_3 := transport h43 3 4 6 rfl (by decide) (by decide) e43_3 e43_4 rfl
  have t3_4 := transport h43 4 6 3 rfl (by decide) (by decide) e43_4 rfl e43_3
  have t4_2 := transport h43 6 3 4 rfl (by decide) (by decide) rfl e43_3 e43_4
  have t5_8 := transport h46 1 4 5 rfl (by decide) (by decide) h46.source e46_4 rfl
  have t5_9 := transport h46 1 5 6 rfl (by decide) (by decide) h46.source rfl e46_6
  have t8_9 := transport h46 4 5 1 rfl (by decide) (by decide) e46_4 rfl h46.source
  have t9_10 := transport h46 5 6 1 rfl (by decide) (by decide) rfl e46_6 h46.source
  have t9_5 := transport h46 5 1 4 rfl (by decide) (by decide) rfl h46.source e46_4
  have t10_5 := transport h46 6 1 5 rfl (by decide) (by decide) e46_6 h46.source rfl
  refine ⟨(fun i => ([u, (f22 7), (f13 3), (f13 4), (f43 6), u, v, (f22 5), (f22 6), (f46 5), (f15 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t6_7.edge t7_1.edge d7 (by decide), ⟨⟨t1_8.edge, t1_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_6.edge))), ⟨⟨t2_6.edge, t2_6⟩, ⟨t2_5.edge, t2_5⟩, ⟨t2_3.edge, t2_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t6_5.edge t5_3.edge d5 (by decide), ⟨⟨t3_4.edge, t3_4⟩, ⟨t3_2.edge, t3_2⟩, ⟨t3_5.edge, t3_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_6.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_2.edge))) d2 (by decide), ⟨⟨t4_2.edge, t4_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t6_5.edge, ⟨⟨t5_3.edge, t5_3⟩, ⟨t5_2.edge, t5_2⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_7.edge, t5_7⟩, ⟨t5_8.edge, t5_8⟩, ⟨t5_9.edge, t5_9⟩, ⟨t5_10.edge, t5_10⟩, trivial⟩⟩,
    ⟨d6, .self 2, ⟨⟨t6_7.edge, t6_7⟩, ⟨t6_5.edge, t6_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t6_7.edge, ⟨⟨t7_1.edge, t7_1⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_5.edge, t7_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t6_7.edge t7_8.edge d7 (by decide), ⟨⟨t8_9.edge, t8_9⟩, ⟨t8_5.edge, t8_5⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t6_5.edge t5_9.edge d5 (by decide), ⟨⟨t9_10.edge, t9_10⟩, ⟨t9_5.edge, t9_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t6_5.edge t5_10.edge d5 (by decide), ⟨⟨t10_3.edge, t10_3⟩, ⟨t10_5.edge, t10_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1583 (active : Live h u v pc1583) :
    ∃ F, Glued h pc1583 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f22,h22⟩ := rule rule012_2 (active 22 (by decide +kernel)) rfl
  obtain ⟨f43,h43⟩ := rule rule023_1 (active 43 (by decide +kernel)) rfl
  obtain ⟨f46,h46⟩ := rule rule024_2 (active 46 (by decide +kernel)) rfl
  have e18_3 : f18 3 = (f13 3) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e22_3 : f22 3 = (f13 3) := (Frame.forced (side h22 true 1 2 3 rfl (by decide) (by decide) h22.source h22.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e43_3 : f43 3 = (f13 3) := (Frame.forced (side h43 true 1 2 3 rfl (by decide) (by decide) h43.source h43.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e22_4 : f22 4 = (f13 4) := (Frame.forced (side h22 false 3 1 4 rfl (by decide) (by decide) e22_3 h22.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e43_4 : f43 4 = (f13 4) := (Frame.forced (side h43 false 3 1 4 rfl (by decide) (by decide) e43_3 h43.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e22_5 : f22 5 = (f18 4) := (Frame.forced (side h22 false 1 2 5 rfl (by decide) (by decide) h22.source h22.target) (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target)).trans rfl
  have e46_3 : f46 3 = (f18 4) := (Frame.forced (side h46 false 1 2 3 rfl (by decide) (by decide) h46.source h46.target) (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target)).trans rfl
  have e22_6 : f22 6 = (f18 5) := (Frame.forced (side h22 false 1 5 6 rfl (by decide) (by decide) h22.source e22_5) (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source rfl)).trans rfl
  have e46_4 : f46 4 = (f18 5) := (Frame.forced (side h46 false 1 3 4 rfl (by decide) (by decide) h46.source e46_3) (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source rfl)).trans rfl
  have e22_7 : f22 7 = (f18 6) := (Frame.forced (side h22 true 5 6 7 rfl (by decide) (by decide) e22_5 e22_6) (side h18 true 4 5 6 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have e46_6 : f46 6 = (f43 5) := (align h43 h46 3 4 5 6 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h13.source ▸ h13.exact 1 7 rfl rfl (by decide))).symm.trans rfl
  have d1 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d2 := interval h13 h18 3 3 rfl e18_3 5 5 rfl rfl
  have d3 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d4 := interval h43 h43 6 6 rfl rfl 7 0 rfl rfl
  have d5 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d6 := interval h22 h13 2 2 h22.target h13.target 8 0 rfl rfl
  have d7 := interval h18 h22 4 5 rfl e22_5 5 5 rfl rfl
  have d8 := interval h22 h18 6 5 e22_6 rfl 6 6 rfl rfl
  have d9 := interval h46 h46 5 5 rfl rfl 6 6 rfl rfl
  have d10 := interval h43 h43 5 5 rfl rfl 5 5 rfl rfl
  have t5_3 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t5_2 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t6_5 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t2_6 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t2_5 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t3_2 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t5_6 := transport h18 1 2 4 rfl (by decide) (by decide) h18.source h18.target rfl
  have t5_7 := transport h18 1 4 5 rfl (by decide) (by decide) h18.source rfl rfl
  have t6_7 := transport h18 2 4 1 rfl (by decide) (by decide) h18.target rfl h18.source
  have t7_1 := transport h18 4 6 5 rfl (by decide) (by decide) rfl rfl rfl
  have t7_8 := transport h18 4 5 1 rfl (by decide) (by decide) rfl rfl h18.source
  have t7_5 := transport h18 4 1 2 rfl (by decide) (by decide) rfl h18.source h18.target
  have t8_5 := transport h18 5 1 4 rfl (by decide) (by decide) rfl h18.source rfl
  have t8_7 := transport h18 5 4 6 rfl (by decide) (by decide) rfl rfl rfl
  have t1_8 := transport h18 6 5 4 rfl (by decide) (by decide) rfl rfl rfl
  have t5_10 := transport h43 1 5 4 rfl (by decide) (by decide) h43.source rfl e43_4
  have t2_3 := transport h43 3 4 6 rfl (by decide) (by decide) e43_3 e43_4 rfl
  have t3_4 := transport h43 4 6 3 rfl (by decide) (by decide) e43_4 rfl e43_3
  have t3_5 := transport h43 4 1 5 rfl (by decide) (by decide) e43_4 h43.source rfl
  have t10_3 := transport h43 5 4 1 rfl (by decide) (by decide) rfl e43_4 h43.source
  have t4_2 := transport h43 6 3 4 rfl (by decide) (by decide) rfl e43_3 e43_4
  have t5_8 := transport h46 1 4 5 rfl (by decide) (by decide) h46.source e46_4 rfl
  have t5_9 := transport h46 1 5 6 rfl (by decide) (by decide) h46.source rfl e46_6
  have t8_9 := transport h46 4 5 1 rfl (by decide) (by decide) e46_4 rfl h46.source
  have t9_10 := transport h46 5 6 1 rfl (by decide) (by decide) rfl e46_6 h46.source
  have t9_5 := transport h46 5 1 4 rfl (by decide) (by decide) rfl h46.source e46_4
  have t10_5 := transport h46 6 1 5 rfl (by decide) (by decide) e46_6 h46.source rfl
  refine ⟨(fun i => ([u, (f18 6), (f13 3), (f13 4), (f43 6), u, v, (f18 4), (f18 5), (f46 5), (f43 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t6_7.edge t7_1.edge d7 (by decide), ⟨⟨t1_8.edge, t1_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_6.edge))), ⟨⟨t2_6.edge, t2_6⟩, ⟨t2_5.edge, t2_5⟩, ⟨t2_3.edge, t2_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t6_5.edge t5_3.edge d5 (by decide), ⟨⟨t3_4.edge, t3_4⟩, ⟨t3_2.edge, t3_2⟩, ⟨t3_5.edge, t3_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_6.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_2.edge))) d2 (by decide), ⟨⟨t4_2.edge, t4_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t6_5.edge, ⟨⟨t5_3.edge, t5_3⟩, ⟨t5_2.edge, t5_2⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_7.edge, t5_7⟩, ⟨t5_8.edge, t5_8⟩, ⟨t5_9.edge, t5_9⟩, ⟨t5_10.edge, t5_10⟩, trivial⟩⟩,
    ⟨d6, .self 2, ⟨⟨t6_7.edge, t6_7⟩, ⟨t6_5.edge, t6_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t6_7.edge, ⟨⟨t7_1.edge, t7_1⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_5.edge, t7_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t6_7.edge t7_8.edge d7 (by decide), ⟨⟨t8_9.edge, t8_9⟩, ⟨t8_5.edge, t8_5⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t6_5.edge t5_9.edge d5 (by decide), ⟨⟨t9_10.edge, t9_10⟩, ⟨t9_5.edge, t9_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t6_5.edge t5_10.edge d5 (by decide), ⟨⟨t10_3.edge, t10_3⟩, ⟨t10_5.edge, t10_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1584 (active : Live h u v pc1584) :
    ∃ F, Glued h pc1584 u v F := by
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f22,h22⟩ := rule rule012_2 (active 22 (by decide +kernel)) rfl
  obtain ⟨f43,h43⟩ := rule rule023_1 (active 43 (by decide +kernel)) rfl
  obtain ⟨f46,h46⟩ := rule rule024_2 (active 46 (by decide +kernel)) rfl
  have e18_3 : f18 3 = (f15 3) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e22_3 : f22 3 = (f15 3) := (Frame.forced (side h22 true 1 2 3 rfl (by decide) (by decide) h22.source h22.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e43_3 : f43 3 = (f15 3) := (Frame.forced (side h43 true 1 2 3 rfl (by decide) (by decide) h43.source h43.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e22_4 : f22 4 = (f15 4) := (Frame.forced (side h22 false 3 1 4 rfl (by decide) (by decide) e22_3 h22.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e43_4 : f43 4 = (f15 4) := (Frame.forced (side h43 false 3 1 4 rfl (by decide) (by decide) e43_3 h43.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e43_5 : f43 5 = (f15 5) := (Frame.forced (side h43 false 4 1 5 rfl (by decide) (by decide) e43_4 h43.source) (side h15 false 4 1 5 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e22_5 : f22 5 = (f18 4) := (Frame.forced (side h22 false 1 2 5 rfl (by decide) (by decide) h22.source h22.target) (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target)).trans rfl
  have e46_3 : f46 3 = (f18 4) := (Frame.forced (side h46 false 1 2 3 rfl (by decide) (by decide) h46.source h46.target) (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target)).trans rfl
  have e22_6 : f22 6 = (f18 5) := (Frame.forced (side h22 false 1 5 6 rfl (by decide) (by decide) h22.source e22_5) (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source rfl)).trans rfl
  have e46_4 : f46 4 = (f18 5) := (Frame.forced (side h46 false 1 3 4 rfl (by decide) (by decide) h46.source e46_3) (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source rfl)).trans rfl
  have e22_7 : f22 7 = (f18 6) := (Frame.forced (side h22 true 5 6 7 rfl (by decide) (by decide) e22_5 e22_6) (side h18 true 4 5 6 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have e46_6 : f46 6 = (f15 5) := (align h15 h46 3 4 5 6 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h15.source ▸ h15.exact 1 7 rfl rfl (by decide))).symm.trans rfl
  have d1 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d2 := interval h15 h18 3 3 rfl e18_3 5 5 rfl rfl
  have d3 := interval h15 h22 4 4 rfl e22_4 5 5 rfl rfl
  have d4 := interval h43 h43 6 6 rfl rfl 7 0 rfl rfl
  have d5 := interval h15 h15 1 1 h15.source h15.source 7 7 rfl rfl
  have d6 := interval h22 h15 2 2 h22.target h15.target 8 0 rfl rfl
  have d7 := interval h18 h22 4 5 rfl e22_5 5 5 rfl rfl
  have d8 := interval h22 h18 6 5 e22_6 rfl 6 6 rfl rfl
  have d9 := interval h46 h46 5 5 rfl rfl 6 6 rfl rfl
  have d10 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have t5_10 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl rfl
  have t5_3 := transport h15 1 4 3 rfl (by decide) (by decide) h15.source rfl rfl
  have t5_2 := transport h15 1 3 2 rfl (by decide) (by decide) h15.source rfl h15.target
  have t6_5 := transport h15 2 1 3 rfl (by decide) (by decide) h15.target h15.source rfl
  have t2_6 := transport h15 3 2 1 rfl (by decide) (by decide) rfl h15.target h15.source
  have t2_5 := transport h15 3 1 4 rfl (by decide) (by decide) rfl h15.source rfl
  have t3_2 := transport h15 4 3 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t3_5 := transport h15 4 1 5 rfl (by decide) (by decide) rfl h15.source rfl
  have t10_3 := transport h15 5 4 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t5_6 := transport h18 1 2 4 rfl (by decide) (by decide) h18.source h18.target rfl
  have t5_7 := transport h18 1 4 5 rfl (by decide) (by decide) h18.source rfl rfl
  have t6_7 := transport h18 2 4 1 rfl (by decide) (by decide) h18.target rfl h18.source
  have t7_1 := transport h18 4 6 5 rfl (by decide) (by decide) rfl rfl rfl
  have t7_8 := transport h18 4 5 1 rfl (by decide) (by decide) rfl rfl h18.source
  have t7_5 := transport h18 4 1 2 rfl (by decide) (by decide) rfl h18.source h18.target
  have t8_5 := transport h18 5 1 4 rfl (by decide) (by decide) rfl h18.source rfl
  have t8_7 := transport h18 5 4 6 rfl (by decide) (by decide) rfl rfl rfl
  have t1_8 := transport h18 6 5 4 rfl (by decide) (by decide) rfl rfl rfl
  have t2_3 := transport h43 3 4 6 rfl (by decide) (by decide) e43_3 e43_4 rfl
  have t3_4 := transport h43 4 6 3 rfl (by decide) (by decide) e43_4 rfl e43_3
  have t4_2 := transport h43 6 3 4 rfl (by decide) (by decide) rfl e43_3 e43_4
  have t5_8 := transport h46 1 4 5 rfl (by decide) (by decide) h46.source e46_4 rfl
  have t5_9 := transport h46 1 5 6 rfl (by decide) (by decide) h46.source rfl e46_6
  have t8_9 := transport h46 4 5 1 rfl (by decide) (by decide) e46_4 rfl h46.source
  have t9_10 := transport h46 5 6 1 rfl (by decide) (by decide) rfl e46_6 h46.source
  have t9_5 := transport h46 5 1 4 rfl (by decide) (by decide) rfl h46.source e46_4
  have t10_5 := transport h46 6 1 5 rfl (by decide) (by decide) e46_6 h46.source rfl
  refine ⟨(fun i => ([u, (f18 6), (f15 3), (f15 4), (f43 6), u, v, (f18 4), (f18 5), (f46 5), (f15 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t6_7.edge t7_1.edge d7 (by decide), ⟨⟨t1_8.edge, t1_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_6.edge))), ⟨⟨t2_6.edge, t2_6⟩, ⟨t2_5.edge, t2_5⟩, ⟨t2_3.edge, t2_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t6_5.edge t5_3.edge d5 (by decide), ⟨⟨t3_4.edge, t3_4⟩, ⟨t3_2.edge, t3_2⟩, ⟨t3_5.edge, t3_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_6.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_2.edge))) d2 (by decide), ⟨⟨t4_2.edge, t4_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t6_5.edge, ⟨⟨t5_3.edge, t5_3⟩, ⟨t5_2.edge, t5_2⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_7.edge, t5_7⟩, ⟨t5_8.edge, t5_8⟩, ⟨t5_9.edge, t5_9⟩, ⟨t5_10.edge, t5_10⟩, trivial⟩⟩,
    ⟨d6, .self 2, ⟨⟨t6_7.edge, t6_7⟩, ⟨t6_5.edge, t6_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t6_7.edge, ⟨⟨t7_1.edge, t7_1⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_5.edge, t7_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t6_7.edge t7_8.edge d7 (by decide), ⟨⟨t8_9.edge, t8_9⟩, ⟨t8_5.edge, t8_5⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t6_5.edge t5_9.edge d5 (by decide), ⟨⟨t9_10.edge, t9_10⟩, ⟨t9_5.edge, t9_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t6_5.edge t5_10.edge d5 (by decide), ⟨⟨t10_3.edge, t10_3⟩, ⟨t10_5.edge, t10_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1617 (active : Live h u v pc1617) :
    ∃ F, Glued h pc1617 u v F := by
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f19,h19⟩ := rule rule011_1 (active 19 (by decide +kernel)) rfl
  obtain ⟨f44,h44⟩ := rule rule023_2 (active 44 (by decide +kernel)) rfl
  obtain ⟨f51,h51⟩ := rule rule027_1 (active 51 (by decide +kernel)) rfl
  have e16_3 : f16 3 = (f14 3) := (Frame.forced (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e19_4 : f19 4 = (f14 3) := (Frame.forced (side h19 false 1 2 4 rfl (by decide) (by decide) h19.source h19.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e44_3 : f44 3 = (f14 3) := (Frame.forced (side h44 false 1 2 3 rfl (by decide) (by decide) h44.source h44.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e51_6 : f51 6 = (f14 3) := (Frame.forced (side h51 false 1 2 6 rfl (by decide) (by decide) h51.source h51.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e16_4 : f16 4 = (f14 4) := (Frame.forced (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source e16_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e44_4 : f44 4 = (f14 4) := (Frame.forced (side h44 false 1 3 4 rfl (by decide) (by decide) h44.source e44_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e44_5 : f44 5 = (f16 5) := (Frame.forced (side h44 false 1 4 5 rfl (by decide) (by decide) h44.source e44_4) (side h16 false 1 4 5 rfl (by decide) (by decide) h16.source e16_4)).trans rfl
  have e51_3 : f51 3 = (f19 3) := (Frame.forced (side h51 true 1 2 3 rfl (by decide) (by decide) h51.source h51.target) (side h19 true 1 2 3 rfl (by decide) (by decide) h19.source h19.target)).trans rfl
  have e51_4 : f51 4 = (f19 5) := (Frame.forced (side h51 false 3 1 4 rfl (by decide) (by decide) e51_3 h51.source) (side h19 false 3 1 5 rfl (by decide) (by decide) rfl h19.source)).trans rfl
  have e51_8 : f51 8 = (f44 6) := (align5 h44 h51 2 3 6 8 3 6 (by decide) (by decide) rfl rfl rfl (Eq.trans (show f44 3 = (f14 3) from e44_3) (Eq.symm e51_6)) (h44.exact 3 5 rfl rfl (by decide))).symm
  have d1 := interval h19 h19 6 6 rfl rfl 5 5 rfl rfl
  have d2 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d4 := interval h14 h14 1 1 h14.source h14.source 7 7 rfl rfl
  have d5 := interval h14 h51 2 2 h14.target h51.target 7 7 rfl rfl
  have d6 := interval h19 h19 3 3 rfl rfl 7 7 rfl rfl
  have d7 := interval h19 h19 5 5 rfl rfl 5 5 rfl rfl
  have d8 := interval h51 h51 5 5 rfl rfl 6 0 rfl rfl
  have d9 := interval h14 h19 3 4 rfl e19_4 5 5 rfl rfl
  have d10 := interval h51 h51 7 7 rfl rfl 6 6 rfl rfl
  have d11 := interval h44 h44 6 6 rfl rfl 7 0 rfl rfl
  have t4_5 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t4_9 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t5_9 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t9_2 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t9_4 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t2_4 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t4_2 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source e16_4 rfl
  have t2_3 := transport h16 4 5 1 rfl (by decide) (by decide) e16_4 rfl h16.source
  have t3_4 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source e16_4
  have t4_7 := transport h19 1 5 3 rfl (by decide) (by decide) h19.source rfl rfl
  have t4_6 := transport h19 1 3 2 rfl (by decide) (by decide) h19.source rfl h19.target
  have t5_4 := transport h19 2 1 3 rfl (by decide) (by decide) h19.target h19.source rfl
  have t6_5 := transport h19 3 2 1 rfl (by decide) (by decide) rfl h19.target h19.source
  have t6_4 := transport h19 3 1 5 rfl (by decide) (by decide) rfl h19.source rfl
  have t6_7 := transport h19 3 5 6 rfl (by decide) (by decide) rfl rfl rfl
  have t7_1 := transport h19 5 6 3 rfl (by decide) (by decide) rfl rfl rfl
  have t7_6 := transport h19 5 3 1 rfl (by decide) (by decide) rfl rfl h19.source
  have t1_6 := transport h19 6 3 5 rfl (by decide) (by decide) rfl rfl rfl
  have t9_11 := transport h44 3 6 4 rfl (by decide) (by decide) e44_3 rfl e44_4
  have t2_9 := transport h44 4 3 6 rfl (by decide) (by decide) e44_4 e44_3 rfl
  have t11_2 := transport h44 6 4 3 rfl (by decide) (by decide) rfl e44_4 e44_3
  have t5_10 := transport h51 2 7 6 rfl (by decide) (by decide) h51.target rfl e51_6
  have t5_6 := transport h51 2 3 5 rfl (by decide) (by decide) h51.target e51_3 rfl
  have t6_8 := transport h51 3 5 2 rfl (by decide) (by decide) e51_3 rfl h51.target
  have t8_5 := transport h51 5 2 3 rfl (by decide) (by decide) rfl h51.target e51_3
  have t9_5 := transport h51 6 2 7 rfl (by decide) (by decide) e51_6 h51.target rfl
  have t9_10 := transport h51 6 7 8 rfl (by decide) (by decide) e51_6 rfl e51_8
  have t10_11 := transport h51 7 8 6 rfl (by decide) (by decide) rfl e51_8 e51_6
  have t10_9 := transport h51 7 6 2 rfl (by decide) (by decide) rfl e51_6 h51.target
  have t11_9 := transport h51 8 6 7 rfl (by decide) (by decide) e51_8 e51_6 rfl
  refine ⟨(fun i => ([u, (f19 6), (f14 4), (f16 5), u, v, (f19 3), (f19 5), (f51 5), (f14 3), (f51 7), (f44 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t5_6.edge ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_6.edge))) d6 (by decide), ⟨⟨t1_6.edge, t1_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t5_9.edge t9_2.edge d9 (by decide), ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_4.edge, t2_4⟩, ⟨t2_9.edge, t2_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t5_4.edge ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))) d4 (by decide), ⟨⟨t3_4.edge, t3_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t5_4.edge, ⟨⟨t4_7.edge, t4_7⟩, ⟨t4_6.edge, t4_6⟩, ⟨t4_5.edge, t4_5⟩, ⟨t4_9.edge, t4_9⟩, ⟨t4_2.edge, t4_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, .self 2, ⟨⟨t5_10.edge, t5_10⟩, ⟨t5_9.edge, t5_9⟩, ⟨t5_4.edge, t5_4⟩, ⟨t5_6.edge, t5_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t5_6.edge, ⟨⟨t6_8.edge, t6_8⟩, ⟨t6_5.edge, t6_5⟩, ⟨t6_4.edge, t6_4⟩, ⟨t6_7.edge, t6_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, two h t5_4.edge t4_7.edge d4 (by decide), ⟨⟨t7_1.edge, t7_1⟩, ⟨t7_6.edge, t7_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_5.edge))), ⟨⟨t8_5.edge, t8_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, one h t5_9.edge, ⟨⟨t9_2.edge, t9_2⟩, ⟨t9_4.edge, t9_4⟩, ⟨t9_5.edge, t9_5⟩, ⟨t9_10.edge, t9_10⟩, ⟨t9_11.edge, t9_11⟩, trivial⟩⟩,
    ⟨d10, one h t5_10.edge, ⟨⟨t10_11.edge, t10_11⟩, ⟨t10_9.edge, t10_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, two h t5_10.edge t10_11.edge d10 (by decide), ⟨⟨t11_2.edge, t11_2⟩, ⟨t11_9.edge, t11_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_11.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1639 (active : Live h u v pc1639) :
    ∃ F, Glued h pc1639 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f20,h20⟩ := rule rule011_2 (active 20 (by decide +kernel)) rfl
  obtain ⟨f43,h43⟩ := rule rule023_1 (active 43 (by decide +kernel)) rfl
  obtain ⟨f52,h52⟩ := rule rule027_2 (active 52 (by decide +kernel)) rfl
  have e15_3 : f15 3 = (f13 3) := (Frame.forced (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e20_4 : f20 4 = (f13 3) := (Frame.forced (side h20 true 1 2 4 rfl (by decide) (by decide) h20.source h20.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e43_3 : f43 3 = (f13 3) := (Frame.forced (side h43 true 1 2 3 rfl (by decide) (by decide) h43.source h43.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e52_6 : f52 6 = (f13 3) := (Frame.forced (side h52 true 1 2 6 rfl (by decide) (by decide) h52.source h52.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e15_4 : f15 4 = (f13 4) := (Frame.forced (side h15 false 3 1 4 rfl (by decide) (by decide) e15_3 h15.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e43_4 : f43 4 = (f13 4) := (Frame.forced (side h43 false 3 1 4 rfl (by decide) (by decide) e43_3 h43.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e43_5 : f43 5 = (f15 5) := (Frame.forced (side h43 true 1 4 5 rfl (by decide) (by decide) h43.source e43_4) (side h15 true 1 4 5 rfl (by decide) (by decide) h15.source e15_4)).trans rfl
  have e52_3 : f52 3 = (f20 3) := (Frame.forced (side h52 false 1 2 3 rfl (by decide) (by decide) h52.source h52.target) (side h20 false 1 2 3 rfl (by decide) (by decide) h20.source h20.target)).trans rfl
  have e52_4 : f52 4 = (f20 5) := (Frame.forced (side h52 false 1 3 4 rfl (by decide) (by decide) h52.source e52_3) (side h20 false 1 3 5 rfl (by decide) (by decide) h20.source rfl)).trans rfl
  have e52_8 : f52 8 = (f43 6) := (align5 h52 h43 3 2 8 6 6 3 (by decide) (by decide) rfl rfl rfl (Eq.trans (show f52 6 = (f13 3) from e52_6) (Eq.symm e43_3)) (h52.exact 6 5 rfl rfl (by decide)))
  have d1 := interval h20 h20 6 6 rfl rfl 5 5 rfl rfl
  have d2 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d4 := interval h43 h43 6 6 rfl rfl 7 0 rfl rfl
  have d5 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d6 := interval h13 h52 2 2 h13.target h52.target 7 7 rfl rfl
  have d7 := interval h20 h20 3 3 rfl rfl 7 7 rfl rfl
  have d8 := interval h20 h20 5 5 rfl rfl 5 5 rfl rfl
  have d9 := interval h52 h52 5 5 rfl rfl 6 0 rfl rfl
  have d10 := interval h13 h20 3 4 rfl e20_4 5 5 rfl rfl
  have d11 := interval h52 h52 7 7 rfl rfl 6 6 rfl rfl
  have t5_2 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t5_10 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t6_5 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t10_6 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t10_5 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t2_10 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t5_3 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl e15_4
  have t2_5 := transport h15 4 1 5 rfl (by decide) (by decide) e15_4 h15.source rfl
  have t3_2 := transport h15 5 4 1 rfl (by decide) (by decide) rfl e15_4 h15.source
  have t5_6 := transport h20 1 2 3 rfl (by decide) (by decide) h20.source h20.target rfl
  have t5_7 := transport h20 1 3 5 rfl (by decide) (by decide) h20.source rfl rfl
  have t6_7 := transport h20 2 3 1 rfl (by decide) (by decide) h20.target rfl h20.source
  have t7_1 := transport h20 3 6 5 rfl (by decide) (by decide) rfl rfl rfl
  have t7_8 := transport h20 3 5 1 rfl (by decide) (by decide) rfl rfl h20.source
  have t7_5 := transport h20 3 1 2 rfl (by decide) (by decide) rfl h20.source h20.target
  have t8_5 := transport h20 5 1 3 rfl (by decide) (by decide) rfl h20.source rfl
  have t8_7 := transport h20 5 3 6 rfl (by decide) (by decide) rfl rfl rfl
  have t1_8 := transport h20 6 5 3 rfl (by decide) (by decide) rfl rfl rfl
  have t10_2 := transport h43 3 4 6 rfl (by decide) (by decide) e43_3 e43_4 rfl
  have t2_4 := transport h43 4 6 3 rfl (by decide) (by decide) e43_4 rfl e43_3
  have t4_10 := transport h43 6 3 4 rfl (by decide) (by decide) rfl e43_3 e43_4
  have t6_9 := transport h52 2 5 3 rfl (by decide) (by decide) h52.target rfl e52_3
  have t6_10 := transport h52 2 6 7 rfl (by decide) (by decide) h52.target e52_6 rfl
  have t7_6 := transport h52 3 2 5 rfl (by decide) (by decide) e52_3 h52.target rfl
  have t9_7 := transport h52 5 3 2 rfl (by decide) (by decide) rfl e52_3 h52.target
  have t10_4 := transport h52 6 8 7 rfl (by decide) (by decide) e52_6 e52_8 rfl
  have t10_11 := transport h52 6 7 2 rfl (by decide) (by decide) e52_6 rfl h52.target
  have t11_6 := transport h52 7 2 6 rfl (by decide) (by decide) rfl h52.target e52_6
  have t11_10 := transport h52 7 6 8 rfl (by decide) (by decide) rfl e52_6 e52_8
  have t4_11 := transport h52 8 7 6 rfl (by decide) (by decide) e52_8 rfl e52_6
  refine ⟨(fun i => ([u, (f20 6), (f13 4), (f15 5), (f43 6), u, v, (f20 3), (f20 5), (f52 5), (f13 3), (f52 7)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t6_7.edge t7_1.edge d7 (by decide), ⟨⟨t1_8.edge, t1_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t6_5.edge t5_2.edge d5 (by decide), ⟨⟨t2_4.edge, t2_4⟩, ⟨t2_10.edge, t2_10⟩, ⟨t2_5.edge, t2_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t6_5.edge t5_3.edge d5 (by decide), ⟨⟨t3_2.edge, t3_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t6_10.edge t10_4.edge d10 (by decide), ⟨⟨t4_11.edge, t4_11⟩, ⟨t4_10.edge, t4_10⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t6_5.edge, ⟨⟨t5_3.edge, t5_3⟩, ⟨t5_2.edge, t5_2⟩, ⟨t5_10.edge, t5_10⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_7.edge, t5_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, .self 2, ⟨⟨t6_9.edge, t6_9⟩, ⟨t6_7.edge, t6_7⟩, ⟨t6_5.edge, t6_5⟩, ⟨t6_10.edge, t6_10⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t6_7.edge, ⟨⟨t7_1.edge, t7_1⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_5.edge, t7_5⟩, ⟨t7_6.edge, t7_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t6_7.edge t7_8.edge d7 (by decide), ⟨⟨t8_5.edge, t8_5⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, one h t6_9.edge, ⟨⟨t9_7.edge, t9_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, one h t6_10.edge, ⟨⟨t10_2.edge, t10_2⟩, ⟨t10_4.edge, t10_4⟩, ⟨t10_11.edge, t10_11⟩, ⟨t10_6.edge, t10_6⟩, ⟨t10_5.edge, t10_5⟩, trivial⟩⟩,
    ⟨d11, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_6.edge))), ⟨⟨t11_6.edge, t11_6⟩, ⟨t11_10.edge, t11_10⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_11.edge))), trivial⟩, trivial⟩⟩, trivial⟩

end DFlat.Rules.Propagation
