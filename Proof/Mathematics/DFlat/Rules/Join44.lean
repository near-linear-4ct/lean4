import DFlat.Rules.Close

namespace DFlat.Rules.Propagation
open Plane Rotation
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
variable {n e f : Nat} {M : Plane.Rotation n e f}
    {u v : Fin (n+1)} (h : M.Triangulated)

theorem glue1545 (active : Live h u v pc1545) :
    ∃ F, Glued h pc1545 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f22,h22⟩ := rule rule012_2 (active 22 (by decide +kernel)) rfl
  obtain ⟨f46,h46⟩ := rule rule024_2 (active 46 (by decide +kernel)) rfl
  have e15_3 : f15 3 = (f13 3) := (Frame.forced (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e17_4 : f17 4 = (f13 3) := (Frame.forced (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e22_3 : f22 3 = (f13 3) := (Frame.forced (side h22 true 1 2 3 rfl (by decide) (by decide) h22.source h22.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e15_4 : f15 4 = (f13 4) := (Frame.forced (side h15 false 3 1 4 rfl (by decide) (by decide) e15_3 h15.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e17_5 : f17 5 = (f13 4) := (Frame.forced (side h17 false 4 1 5 rfl (by decide) (by decide) e17_4 h17.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e22_4 : f22 4 = (f13 4) := (Frame.forced (side h22 false 3 1 4 rfl (by decide) (by decide) e22_3 h22.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e22_5 : f22 5 = (f17 3) := (Frame.forced (side h22 false 1 2 5 rfl (by decide) (by decide) h22.source h22.target) (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target)).trans rfl
  have e46_3 : f46 3 = (f17 3) := (Frame.forced (side h46 false 1 2 3 rfl (by decide) (by decide) h46.source h46.target) (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target)).trans rfl
  have e46_4 : f46 4 = (f22 6) := (Frame.forced (side h46 false 1 3 4 rfl (by decide) (by decide) h46.source e46_3) (side h22 false 1 5 6 rfl (by decide) (by decide) h22.source e22_5)).trans rfl
  have e46_6 : f46 6 = (f15 5) := (align h15 h46 3 4 5 6 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h13.source ▸ h13.exact 1 7 rfl rfl (by decide))).symm.trans rfl
  have d1 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have d2 := interval h13 h22 3 3 rfl e22_3 5 5 rfl rfl
  have d3 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d4 := interval h22 h22 7 7 rfl rfl 5 5 rfl rfl
  have d5 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d6 := interval h22 h13 2 2 h22.target h13.target 8 0 rfl rfl
  have d7 := interval h17 h17 3 3 rfl rfl 5 5 rfl rfl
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
  have t5_6 := transport h17 1 2 3 rfl (by decide) (by decide) h17.source h17.target rfl
  have t6_7 := transport h17 2 3 1 rfl (by decide) (by decide) h17.target rfl h17.source
  have t7_5 := transport h17 3 1 2 rfl (by decide) (by decide) rfl h17.source h17.target
  have t2_3 := transport h17 4 5 6 rfl (by decide) (by decide) e17_4 e17_5 rfl
  have t3_1 := transport h17 5 6 4 rfl (by decide) (by decide) e17_5 rfl e17_4
  have t1_2 := transport h17 6 4 5 rfl (by decide) (by decide) rfl e17_4 e17_5
  have t5_7 := transport h22 1 5 6 rfl (by decide) (by decide) h22.source e22_5 rfl
  have t7_4 := transport h22 5 7 6 rfl (by decide) (by decide) e22_5 rfl rfl
  have t7_8 := transport h22 5 6 1 rfl (by decide) (by decide) e22_5 rfl h22.source
  have t8_5 := transport h22 6 1 5 rfl (by decide) (by decide) rfl h22.source e22_5
  have t8_7 := transport h22 6 5 7 rfl (by decide) (by decide) rfl e22_5 rfl
  have t4_8 := transport h22 7 6 5 rfl (by decide) (by decide) rfl rfl e22_5
  have t5_8 := transport h46 1 4 5 rfl (by decide) (by decide) h46.source e46_4 rfl
  have t5_9 := transport h46 1 5 6 rfl (by decide) (by decide) h46.source rfl e46_6
  have t8_9 := transport h46 4 5 1 rfl (by decide) (by decide) e46_4 rfl h46.source
  have t9_10 := transport h46 5 6 1 rfl (by decide) (by decide) rfl e46_6 h46.source
  have t9_5 := transport h46 5 1 4 rfl (by decide) (by decide) rfl h46.source e46_4
  have t10_5 := transport h46 6 1 5 rfl (by decide) (by decide) e46_6 h46.source rfl
  refine ⟨(fun i => ([u, (f17 6), (f13 3), (f13 4), (f22 7), u, v, (f17 3), (f22 6), (f46 5), (f15 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_6.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_2.edge))) d2 (by decide), ⟨⟨t1_2.edge, t1_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_6.edge))), ⟨⟨t2_6.edge, t2_6⟩, ⟨t2_5.edge, t2_5⟩, ⟨t2_3.edge, t2_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t6_5.edge t5_3.edge d5 (by decide), ⟨⟨t3_1.edge, t3_1⟩, ⟨t3_2.edge, t3_2⟩, ⟨t3_5.edge, t3_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t6_7.edge t7_4.edge d7 (by decide), ⟨⟨t4_8.edge, t4_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t6_5.edge, ⟨⟨t5_3.edge, t5_3⟩, ⟨t5_2.edge, t5_2⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_7.edge, t5_7⟩, ⟨t5_8.edge, t5_8⟩, ⟨t5_9.edge, t5_9⟩, ⟨t5_10.edge, t5_10⟩, trivial⟩⟩,
    ⟨d6, .self 2, ⟨⟨t6_7.edge, t6_7⟩, ⟨t6_5.edge, t6_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t6_7.edge, ⟨⟨t7_4.edge, t7_4⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_5.edge, t7_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t6_7.edge t7_8.edge d7 (by decide), ⟨⟨t8_9.edge, t8_9⟩, ⟨t8_5.edge, t8_5⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t6_5.edge t5_9.edge d5 (by decide), ⟨⟨t9_10.edge, t9_10⟩, ⟨t9_5.edge, t9_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t6_5.edge t5_10.edge d5 (by decide), ⟨⟨t10_3.edge, t10_3⟩, ⟨t10_5.edge, t10_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1549 (active : Live h u v pc1549) :
    ∃ F, Glued h pc1549 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f22,h22⟩ := rule rule012_2 (active 22 (by decide +kernel)) rfl
  obtain ⟨f46,h46⟩ := rule rule024_2 (active 46 (by decide +kernel)) rfl
  have e15_3 : f15 3 = (f13 3) := (Frame.forced (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e18_3 : f18 3 = (f13 3) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e22_3 : f22 3 = (f13 3) := (Frame.forced (side h22 true 1 2 3 rfl (by decide) (by decide) h22.source h22.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e15_4 : f15 4 = (f13 4) := (Frame.forced (side h15 false 3 1 4 rfl (by decide) (by decide) e15_3 h15.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e22_4 : f22 4 = (f13 4) := (Frame.forced (side h22 false 3 1 4 rfl (by decide) (by decide) e22_3 h22.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e22_5 : f22 5 = (f18 4) := (Frame.forced (side h22 false 1 2 5 rfl (by decide) (by decide) h22.source h22.target) (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target)).trans rfl
  have e46_3 : f46 3 = (f18 4) := (Frame.forced (side h46 false 1 2 3 rfl (by decide) (by decide) h46.source h46.target) (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target)).trans rfl
  have e22_6 : f22 6 = (f18 5) := (Frame.forced (side h22 false 1 5 6 rfl (by decide) (by decide) h22.source e22_5) (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source rfl)).trans rfl
  have e46_4 : f46 4 = (f18 5) := (Frame.forced (side h46 false 1 3 4 rfl (by decide) (by decide) h46.source e46_3) (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source rfl)).trans rfl
  have e22_7 : f22 7 = (f18 6) := (Frame.forced (side h22 true 5 6 7 rfl (by decide) (by decide) e22_5 e22_6) (side h18 true 4 5 6 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have e46_6 : f46 6 = (f15 5) := (align h15 h46 3 4 5 6 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h13.source ▸ h13.exact 1 7 rfl rfl (by decide))).symm.trans rfl
  have d1 := interval h13 h18 3 3 rfl e18_3 5 5 rfl rfl
  have d2 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d4 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d5 := interval h22 h13 2 2 h22.target h13.target 8 0 rfl rfl
  have d6 := interval h18 h22 4 5 rfl e22_5 5 5 rfl rfl
  have d7 := interval h22 h18 6 5 e22_6 rfl 6 6 rfl rfl
  have d8 := interval h46 h46 5 5 rfl rfl 6 6 rfl rfl
  have d9 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have t4_2 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t4_1 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t5_4 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t1_5 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t1_4 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t2_1 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t4_9 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl e15_4
  have t2_4 := transport h15 4 1 5 rfl (by decide) (by decide) e15_4 h15.source rfl
  have t9_2 := transport h15 5 4 1 rfl (by decide) (by decide) rfl e15_4 h15.source
  have t4_5 := transport h18 1 2 4 rfl (by decide) (by decide) h18.source h18.target rfl
  have t4_6 := transport h18 1 4 5 rfl (by decide) (by decide) h18.source rfl rfl
  have t5_6 := transport h18 2 4 1 rfl (by decide) (by decide) h18.target rfl h18.source
  have t6_3 := transport h18 4 6 5 rfl (by decide) (by decide) rfl rfl rfl
  have t6_7 := transport h18 4 5 1 rfl (by decide) (by decide) rfl rfl h18.source
  have t6_4 := transport h18 4 1 2 rfl (by decide) (by decide) rfl h18.source h18.target
  have t7_4 := transport h18 5 1 4 rfl (by decide) (by decide) rfl h18.source rfl
  have t7_6 := transport h18 5 4 6 rfl (by decide) (by decide) rfl rfl rfl
  have t3_7 := transport h18 6 5 4 rfl (by decide) (by decide) rfl rfl rfl
  have t4_7 := transport h46 1 4 5 rfl (by decide) (by decide) h46.source e46_4 rfl
  have t4_8 := transport h46 1 5 6 rfl (by decide) (by decide) h46.source rfl e46_6
  have t7_8 := transport h46 4 5 1 rfl (by decide) (by decide) e46_4 rfl h46.source
  have t8_9 := transport h46 5 6 1 rfl (by decide) (by decide) rfl e46_6 h46.source
  have t8_4 := transport h46 5 1 4 rfl (by decide) (by decide) rfl h46.source e46_4
  have t9_4 := transport h46 6 1 5 rfl (by decide) (by decide) e46_6 h46.source rfl
  refine ⟨(fun i => ([u, (f13 3), (f13 4), (f18 6), u, v, (f18 4), (f18 5), (f46 5), (f15 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), ⟨⟨t1_5.edge, t1_5⟩, ⟨t1_4.edge, t1_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t5_4.edge t4_2.edge d4 (by decide), ⟨⟨t2_1.edge, t2_1⟩, ⟨t2_4.edge, t2_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t5_6.edge t6_3.edge d6 (by decide), ⟨⟨t3_7.edge, t3_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t5_4.edge, ⟨⟨t4_2.edge, t4_2⟩, ⟨t4_1.edge, t4_1⟩, ⟨t4_5.edge, t4_5⟩, ⟨t4_6.edge, t4_6⟩, ⟨t4_7.edge, t4_7⟩, ⟨t4_8.edge, t4_8⟩, ⟨t4_9.edge, t4_9⟩, trivial⟩⟩,
    ⟨d5, .self 2, ⟨⟨t5_6.edge, t5_6⟩, ⟨t5_4.edge, t5_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t5_6.edge, ⟨⟨t6_3.edge, t6_3⟩, ⟨t6_7.edge, t6_7⟩, ⟨t6_4.edge, t6_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, two h t5_6.edge t6_7.edge d6 (by decide), ⟨⟨t7_8.edge, t7_8⟩, ⟨t7_4.edge, t7_4⟩, ⟨t7_6.edge, t7_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t5_4.edge t4_8.edge d4 (by decide), ⟨⟨t8_9.edge, t8_9⟩, ⟨t8_4.edge, t8_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t5_4.edge t4_9.edge d4 (by decide), ⟨⟨t9_2.edge, t9_2⟩, ⟨t9_4.edge, t9_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_9.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1551 (active : Live h u v pc1551) :
    ∃ F, Glued h pc1551 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f22,h22⟩ := rule rule012_2 (active 22 (by decide +kernel)) rfl
  obtain ⟨f46,h46⟩ := rule rule024_2 (active 46 (by decide +kernel)) rfl
  have e17_4 : f17 4 = (f13 3) := (Frame.forced (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e18_3 : f18 3 = (f13 3) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e22_3 : f22 3 = (f13 3) := (Frame.forced (side h22 true 1 2 3 rfl (by decide) (by decide) h22.source h22.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e17_5 : f17 5 = (f13 4) := (Frame.forced (side h17 false 4 1 5 rfl (by decide) (by decide) e17_4 h17.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e22_4 : f22 4 = (f13 4) := (Frame.forced (side h22 false 3 1 4 rfl (by decide) (by decide) e22_3 h22.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e18_4 : f18 4 = (f17 3) := (Frame.forced (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target) (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target)).trans rfl
  have e22_5 : f22 5 = (f17 3) := (Frame.forced (side h22 false 1 2 5 rfl (by decide) (by decide) h22.source h22.target) (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target)).trans rfl
  have e46_3 : f46 3 = (f17 3) := (Frame.forced (side h46 false 1 2 3 rfl (by decide) (by decide) h46.source h46.target) (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target)).trans rfl
  have e22_6 : f22 6 = (f18 5) := (Frame.forced (side h22 false 1 5 6 rfl (by decide) (by decide) h22.source e22_5) (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4)).trans rfl
  have e46_4 : f46 4 = (f18 5) := (Frame.forced (side h46 false 1 3 4 rfl (by decide) (by decide) h46.source e46_3) (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4)).trans rfl
  have e22_7 : f22 7 = (f18 6) := (Frame.forced (side h22 true 5 6 7 rfl (by decide) (by decide) e22_5 e22_6) (side h18 true 4 5 6 rfl (by decide) (by decide) e18_4 rfl)).trans rfl
  have d1 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have d2 := interval h13 h18 3 3 rfl e18_3 5 5 rfl rfl
  have d3 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d4 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d5 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d6 := interval h22 h13 2 2 h22.target h13.target 8 0 rfl rfl
  have d7 := interval h17 h17 3 3 rfl rfl 5 5 rfl rfl
  have d8 := interval h22 h18 6 5 e22_6 rfl 6 6 rfl rfl
  have d9 := interval h46 h46 5 5 rfl rfl 6 6 rfl rfl
  have d10 := interval h46 h46 6 6 rfl rfl 5 5 rfl rfl
  have t5_3 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t5_2 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t6_5 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t2_6 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t2_5 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t3_2 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t5_6 := transport h17 1 2 3 rfl (by decide) (by decide) h17.source h17.target rfl
  have t6_7 := transport h17 2 3 1 rfl (by decide) (by decide) h17.target rfl h17.source
  have t7_5 := transport h17 3 1 2 rfl (by decide) (by decide) rfl h17.source h17.target
  have t2_3 := transport h17 4 5 6 rfl (by decide) (by decide) e17_4 e17_5 rfl
  have t3_1 := transport h17 5 6 4 rfl (by decide) (by decide) e17_5 rfl e17_4
  have t1_2 := transport h17 6 4 5 rfl (by decide) (by decide) rfl e17_4 e17_5
  have t5_7 := transport h18 1 4 5 rfl (by decide) (by decide) h18.source e18_4 rfl
  have t7_4 := transport h18 4 6 5 rfl (by decide) (by decide) e18_4 rfl rfl
  have t7_8 := transport h18 4 5 1 rfl (by decide) (by decide) e18_4 rfl h18.source
  have t8_5 := transport h18 5 1 4 rfl (by decide) (by decide) rfl h18.source e18_4
  have t8_7 := transport h18 5 4 6 rfl (by decide) (by decide) rfl e18_4 rfl
  have t4_8 := transport h18 6 5 4 rfl (by decide) (by decide) rfl rfl e18_4
  have t5_8 := transport h46 1 4 5 rfl (by decide) (by decide) h46.source e46_4 rfl
  have t5_9 := transport h46 1 5 6 rfl (by decide) (by decide) h46.source rfl rfl
  have t8_9 := transport h46 4 5 1 rfl (by decide) (by decide) e46_4 rfl h46.source
  have t9_10 := transport h46 5 6 1 rfl (by decide) (by decide) rfl rfl h46.source
  have t9_5 := transport h46 5 1 4 rfl (by decide) (by decide) rfl h46.source e46_4
  have t10_5 := transport h46 6 1 5 rfl (by decide) (by decide) rfl h46.source rfl
  have t5_10 := close7 h (show h.graph.degree u = 7 by omega) t5_3 t5_2 t5_6 t5_7 t5_8 t5_9
  refine ⟨(fun i => ([u, (f17 6), (f13 3), (f13 4), (f18 6), u, v, (f17 3), (f18 5), (f46 5), (f46 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_6.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_2.edge))) d2 (by decide), ⟨⟨t1_2.edge, t1_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_6.edge))), ⟨⟨t2_6.edge, t2_6⟩, ⟨t2_5.edge, t2_5⟩, ⟨t2_3.edge, t2_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t6_5.edge t5_3.edge d5 (by decide), ⟨⟨t3_1.edge, t3_1⟩, ⟨t3_2.edge, t3_2⟩, ⟨(t5_10.rotate h).edge, (t5_10.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t5_10.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t6_7.edge t7_4.edge d7 (by decide), ⟨⟨t4_8.edge, t4_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t6_5.edge, ⟨⟨t5_3.edge, t5_3⟩, ⟨t5_2.edge, t5_2⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_7.edge, t5_7⟩, ⟨t5_8.edge, t5_8⟩, ⟨t5_9.edge, t5_9⟩, ⟨t5_10.edge, t5_10⟩, trivial⟩⟩,
    ⟨d6, .self 2, ⟨⟨t6_7.edge, t6_7⟩, ⟨t6_5.edge, t6_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t6_7.edge, ⟨⟨t7_4.edge, t7_4⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_5.edge, t7_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t6_7.edge t7_8.edge d7 (by decide), ⟨⟨t8_9.edge, t8_9⟩, ⟨t8_5.edge, t8_5⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t6_5.edge t5_9.edge d5 (by decide), ⟨⟨t9_10.edge, t9_10⟩, ⟨t9_5.edge, t9_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t6_5.edge t5_10.edge d5 (by decide), ⟨⟨((t5_10.rotate h).rotate h).edge, ((t5_10.rotate h).rotate h)⟩, ⟨t10_5.edge, t10_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1552 (active : Live h u v pc1552) :
    ∃ F, Glued h pc1552 u v F := by
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f22,h22⟩ := rule rule012_2 (active 22 (by decide +kernel)) rfl
  obtain ⟨f46,h46⟩ := rule rule024_2 (active 46 (by decide +kernel)) rfl
  have e17_4 : f17 4 = (f15 3) := (Frame.forced (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e18_3 : f18 3 = (f15 3) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e22_3 : f22 3 = (f15 3) := (Frame.forced (side h22 true 1 2 3 rfl (by decide) (by decide) h22.source h22.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e17_5 : f17 5 = (f15 4) := (Frame.forced (side h17 false 4 1 5 rfl (by decide) (by decide) e17_4 h17.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e22_4 : f22 4 = (f15 4) := (Frame.forced (side h22 false 3 1 4 rfl (by decide) (by decide) e22_3 h22.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e18_4 : f18 4 = (f17 3) := (Frame.forced (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target) (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target)).trans rfl
  have e22_5 : f22 5 = (f17 3) := (Frame.forced (side h22 false 1 2 5 rfl (by decide) (by decide) h22.source h22.target) (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target)).trans rfl
  have e46_3 : f46 3 = (f17 3) := (Frame.forced (side h46 false 1 2 3 rfl (by decide) (by decide) h46.source h46.target) (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target)).trans rfl
  have e22_6 : f22 6 = (f18 5) := (Frame.forced (side h22 false 1 5 6 rfl (by decide) (by decide) h22.source e22_5) (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4)).trans rfl
  have e46_4 : f46 4 = (f18 5) := (Frame.forced (side h46 false 1 3 4 rfl (by decide) (by decide) h46.source e46_3) (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4)).trans rfl
  have e22_7 : f22 7 = (f18 6) := (Frame.forced (side h22 true 5 6 7 rfl (by decide) (by decide) e22_5 e22_6) (side h18 true 4 5 6 rfl (by decide) (by decide) e18_4 rfl)).trans rfl
  have e46_6 : f46 6 = (f15 5) := (align h15 h46 3 4 5 6 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h15.source ▸ h15.exact 1 7 rfl rfl (by decide))).symm.trans rfl
  have d1 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have d2 := interval h15 h18 3 3 rfl e18_3 5 5 rfl rfl
  have d3 := interval h15 h22 4 4 rfl e22_4 5 5 rfl rfl
  have d4 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d5 := interval h15 h15 1 1 h15.source h15.source 7 7 rfl rfl
  have d6 := interval h22 h15 2 2 h22.target h15.target 8 0 rfl rfl
  have d7 := interval h17 h17 3 3 rfl rfl 5 5 rfl rfl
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
  have t5_6 := transport h17 1 2 3 rfl (by decide) (by decide) h17.source h17.target rfl
  have t6_7 := transport h17 2 3 1 rfl (by decide) (by decide) h17.target rfl h17.source
  have t7_5 := transport h17 3 1 2 rfl (by decide) (by decide) rfl h17.source h17.target
  have t2_3 := transport h17 4 5 6 rfl (by decide) (by decide) e17_4 e17_5 rfl
  have t3_1 := transport h17 5 6 4 rfl (by decide) (by decide) e17_5 rfl e17_4
  have t1_2 := transport h17 6 4 5 rfl (by decide) (by decide) rfl e17_4 e17_5
  have t5_7 := transport h18 1 4 5 rfl (by decide) (by decide) h18.source e18_4 rfl
  have t7_4 := transport h18 4 6 5 rfl (by decide) (by decide) e18_4 rfl rfl
  have t7_8 := transport h18 4 5 1 rfl (by decide) (by decide) e18_4 rfl h18.source
  have t8_5 := transport h18 5 1 4 rfl (by decide) (by decide) rfl h18.source e18_4
  have t8_7 := transport h18 5 4 6 rfl (by decide) (by decide) rfl e18_4 rfl
  have t4_8 := transport h18 6 5 4 rfl (by decide) (by decide) rfl rfl e18_4
  have t5_8 := transport h46 1 4 5 rfl (by decide) (by decide) h46.source e46_4 rfl
  have t5_9 := transport h46 1 5 6 rfl (by decide) (by decide) h46.source rfl e46_6
  have t8_9 := transport h46 4 5 1 rfl (by decide) (by decide) e46_4 rfl h46.source
  have t9_10 := transport h46 5 6 1 rfl (by decide) (by decide) rfl e46_6 h46.source
  have t9_5 := transport h46 5 1 4 rfl (by decide) (by decide) rfl h46.source e46_4
  have t10_5 := transport h46 6 1 5 rfl (by decide) (by decide) e46_6 h46.source rfl
  refine ⟨(fun i => ([u, (f17 6), (f15 3), (f15 4), (f18 6), u, v, (f17 3), (f18 5), (f46 5), (f15 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_6.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_2.edge))) d2 (by decide), ⟨⟨t1_2.edge, t1_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_6.edge))), ⟨⟨t2_6.edge, t2_6⟩, ⟨t2_5.edge, t2_5⟩, ⟨t2_3.edge, t2_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t6_5.edge t5_3.edge d5 (by decide), ⟨⟨t3_1.edge, t3_1⟩, ⟨t3_2.edge, t3_2⟩, ⟨t3_5.edge, t3_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t6_7.edge t7_4.edge d7 (by decide), ⟨⟨t4_8.edge, t4_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t6_5.edge, ⟨⟨t5_3.edge, t5_3⟩, ⟨t5_2.edge, t5_2⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_7.edge, t5_7⟩, ⟨t5_8.edge, t5_8⟩, ⟨t5_9.edge, t5_9⟩, ⟨t5_10.edge, t5_10⟩, trivial⟩⟩,
    ⟨d6, .self 2, ⟨⟨t6_7.edge, t6_7⟩, ⟨t6_5.edge, t6_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t6_7.edge, ⟨⟨t7_4.edge, t7_4⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_5.edge, t7_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t6_7.edge t7_8.edge d7 (by decide), ⟨⟨t8_9.edge, t8_9⟩, ⟨t8_5.edge, t8_5⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t6_5.edge t5_9.edge d5 (by decide), ⟨⟨t9_10.edge, t9_10⟩, ⟨t9_5.edge, t9_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t6_5.edge t5_10.edge d5 (by decide), ⟨⟨t10_3.edge, t10_3⟩, ⟨t10_5.edge, t10_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1561 (active : Live h u v pc1561) :
    ∃ F, Glued h pc1561 u v F := by
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f33,h33⟩ := rule rule018_1 (active 33 (by decide +kernel)) rfl
  obtain ⟨f46,h46⟩ := rule rule024_2 (active 46 (by decide +kernel)) rfl
  have e17_4 : f17 4 = (f15 3) := (Frame.forced (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e18_3 : f18 3 = (f15 3) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e33_3 : f33 3 = (f15 3) := (Frame.forced (side h33 true 1 2 3 rfl (by decide) (by decide) h33.source h33.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e17_5 : f17 5 = (f15 4) := (Frame.forced (side h17 false 4 1 5 rfl (by decide) (by decide) e17_4 h17.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e33_6 : f33 6 = (f15 4) := (Frame.forced (side h33 false 3 1 6 rfl (by decide) (by decide) e33_3 h33.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e33_7 : f33 7 = (f15 5) := (Frame.forced (side h33 false 6 1 7 rfl (by decide) (by decide) e33_6 h33.source) (side h15 false 4 1 5 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e18_4 : f18 4 = (f17 3) := (Frame.forced (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target) (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target)).trans rfl
  have e46_3 : f46 3 = (f17 3) := (Frame.forced (side h46 false 1 2 3 rfl (by decide) (by decide) h46.source h46.target) (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target)).trans rfl
  have e33_5 : f33 5 = (f17 6) := (Frame.forced (side h33 false 3 6 5 rfl (by decide) (by decide) e33_3 e33_6) (side h17 false 4 5 6 rfl (by decide) (by decide) e17_4 e17_5)).trans rfl
  have e46_4 : f46 4 = (f18 5) := (Frame.forced (side h46 false 1 3 4 rfl (by decide) (by decide) h46.source e46_3) (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4)).trans rfl
  have e46_6 : f46 6 = (f15 5) := (align h15 h46 3 4 5 6 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h15.source ▸ h15.exact 1 7 rfl rfl (by decide))).symm.trans rfl
  have d1 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d2 := interval h15 h18 3 3 rfl e18_3 5 5 rfl rfl
  have d3 := interval h33 h33 4 4 rfl rfl 5 5 rfl rfl
  have d4 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have d5 := interval h33 h15 6 4 e33_6 rfl 6 6 rfl rfl
  have d6 := interval h15 h15 1 1 h15.source h15.source 7 7 rfl rfl
  have d7 := interval h33 h15 2 2 h33.target h15.target 8 0 rfl rfl
  have d8 := interval h17 h17 3 3 rfl rfl 5 5 rfl rfl
  have d9 := interval h46 h18 4 5 e46_4 rfl 6 6 rfl rfl
  have d10 := interval h46 h46 5 5 rfl rfl 6 6 rfl rfl
  have d11 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have t6_11 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl rfl
  have t6_5 := transport h15 1 4 3 rfl (by decide) (by decide) h15.source rfl rfl
  have t6_2 := transport h15 1 3 2 rfl (by decide) (by decide) h15.source rfl h15.target
  have t7_6 := transport h15 2 1 3 rfl (by decide) (by decide) h15.target h15.source rfl
  have t2_7 := transport h15 3 2 1 rfl (by decide) (by decide) rfl h15.target h15.source
  have t2_6 := transport h15 3 1 4 rfl (by decide) (by decide) rfl h15.source rfl
  have t5_2 := transport h15 4 3 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t5_6 := transport h15 4 1 5 rfl (by decide) (by decide) rfl h15.source rfl
  have t11_5 := transport h15 5 4 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t6_7 := transport h17 1 2 3 rfl (by decide) (by decide) h17.source h17.target rfl
  have t7_8 := transport h17 2 3 1 rfl (by decide) (by decide) h17.target rfl h17.source
  have t8_6 := transport h17 3 1 2 rfl (by decide) (by decide) rfl h17.source h17.target
  have t2_5 := transport h17 4 5 6 rfl (by decide) (by decide) e17_4 e17_5 rfl
  have t5_4 := transport h17 5 6 4 rfl (by decide) (by decide) e17_5 rfl e17_4
  have t4_2 := transport h17 6 4 5 rfl (by decide) (by decide) rfl e17_4 e17_5
  have t6_8 := transport h18 1 4 5 rfl (by decide) (by decide) h18.source e18_4 rfl
  have t8_1 := transport h18 4 6 5 rfl (by decide) (by decide) e18_4 rfl rfl
  have t8_9 := transport h18 4 5 1 rfl (by decide) (by decide) e18_4 rfl h18.source
  have t9_6 := transport h18 5 1 4 rfl (by decide) (by decide) rfl h18.source e18_4
  have t9_8 := transport h18 5 4 6 rfl (by decide) (by decide) rfl e18_4 rfl
  have t1_9 := transport h18 6 5 4 rfl (by decide) (by decide) rfl rfl e18_4
  have t7_2 := transport h33 2 3 4 rfl (by decide) (by decide) h33.target e33_3 rfl
  have t2_4 := transport h33 3 5 4 rfl (by decide) (by decide) e33_3 e33_5 rfl
  have t2_3 := transport h33 3 4 2 rfl (by decide) (by decide) e33_3 rfl h33.target
  have t3_7 := transport h33 4 2 3 rfl (by decide) (by decide) rfl h33.target e33_3
  have t3_2 := transport h33 4 3 5 rfl (by decide) (by decide) rfl e33_3 e33_5
  have t4_3 := transport h33 5 4 3 rfl (by decide) (by decide) e33_5 rfl e33_3
  have t6_9 := transport h46 1 4 5 rfl (by decide) (by decide) h46.source e46_4 rfl
  have t6_10 := transport h46 1 5 6 rfl (by decide) (by decide) h46.source rfl e46_6
  have t9_10 := transport h46 4 5 1 rfl (by decide) (by decide) e46_4 rfl h46.source
  have t10_11 := transport h46 5 6 1 rfl (by decide) (by decide) rfl e46_6 h46.source
  have t10_6 := transport h46 5 1 4 rfl (by decide) (by decide) rfl h46.source e46_4
  have t11_6 := transport h46 6 1 5 rfl (by decide) (by decide) e46_6 h46.source rfl
  refine ⟨(fun i => ([u, (f18 6), (f15 3), (f33 4), (f17 6), (f15 4), u, v, (f17 3), (f18 5), (f46 5), (f15 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t7_8.edge t8_1.edge d8 (by decide), ⟨⟨t1_9.edge, t1_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t7_2.edge, ⟨⟨t2_7.edge, t2_7⟩, ⟨t2_6.edge, t2_6⟩, ⟨t2_5.edge, t2_5⟩, ⟨t2_4.edge, t2_4⟩, ⟨t2_3.edge, t2_3⟩, trivial⟩⟩,
    ⟨d3, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_7.edge))), ⟨⟨t3_7.edge, t3_7⟩, ⟨t3_2.edge, t3_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t7_2.edge t2_4.edge d2 (by decide), ⟨⟨t4_3.edge, t4_3⟩, ⟨t4_2.edge, t4_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t7_6.edge t6_5.edge d6 (by decide), ⟨⟨t5_4.edge, t5_4⟩, ⟨t5_2.edge, t5_2⟩, ⟨t5_6.edge, t5_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t7_6.edge, ⟨⟨t6_5.edge, t6_5⟩, ⟨t6_2.edge, t6_2⟩, ⟨t6_7.edge, t6_7⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_9.edge, t6_9⟩, ⟨t6_10.edge, t6_10⟩, ⟨t6_11.edge, t6_11⟩, trivial⟩⟩,
    ⟨d7, .self 2, ⟨⟨t7_8.edge, t7_8⟩, ⟨t7_6.edge, t7_6⟩, ⟨t7_2.edge, t7_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, one h t7_8.edge, ⟨⟨t8_1.edge, t8_1⟩, ⟨t8_9.edge, t8_9⟩, ⟨t8_6.edge, t8_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t7_8.edge t8_9.edge d8 (by decide), ⟨⟨t9_10.edge, t9_10⟩, ⟨t9_6.edge, t9_6⟩, ⟨t9_8.edge, t9_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t7_6.edge t6_10.edge d6 (by decide), ⟨⟨t10_11.edge, t10_11⟩, ⟨t10_6.edge, t10_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, two h t7_6.edge t6_11.edge d6 (by decide), ⟨⟨t11_5.edge, t11_5⟩, ⟨t11_6.edge, t11_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_11.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1569 (active : Live h u v pc1569) :
    ∃ F, Glued h pc1569 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f39,h39⟩ := rule rule021_1 (active 39 (by decide +kernel)) rfl
  obtain ⟨f46,h46⟩ := rule rule024_2 (active 46 (by decide +kernel)) rfl
  have e15_3 : f15 3 = (f13 3) := (Frame.forced (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e17_4 : f17 4 = (f13 3) := (Frame.forced (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e39_3 : f39 3 = (f13 3) := (Frame.forced (side h39 true 1 2 3 rfl (by decide) (by decide) h39.source h39.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e15_4 : f15 4 = (f13 4) := (Frame.forced (side h15 false 3 1 4 rfl (by decide) (by decide) e15_3 h15.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e17_5 : f17 5 = (f13 4) := (Frame.forced (side h17 false 4 1 5 rfl (by decide) (by decide) e17_4 h17.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e39_6 : f39 6 = (f13 4) := (Frame.forced (side h39 false 3 1 6 rfl (by decide) (by decide) e39_3 h39.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e46_3 : f46 3 = (f17 3) := (Frame.forced (side h46 false 1 2 3 rfl (by decide) (by decide) h46.source h46.target) (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target)).trans rfl
  have e46_6 : f46 6 = (f15 5) := (align h15 h46 3 4 5 6 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h13.source ▸ h13.exact 1 7 rfl rfl (by decide))).symm.trans rfl
  have d1 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have d2 := interval h39 h13 3 3 e39_3 rfl 6 6 rfl rfl
  have d3 := interval h39 h39 4 4 rfl rfl 6 6 rfl rfl
  have d4 := interval h39 h39 5 5 rfl rfl 5 5 rfl rfl
  have d5 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d6 := interval h39 h39 7 7 rfl rfl 6 0 rfl rfl
  have d7 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d8 := interval h13 h39 2 2 h13.target h39.target 7 7 rfl rfl
  have d9 := interval h17 h17 3 3 rfl rfl 5 5 rfl rfl
  have d10 := interval h46 h46 4 4 rfl rfl 6 6 rfl rfl
  have d11 := interval h46 h46 5 5 rfl rfl 6 6 rfl rfl
  have d12 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have t7_5 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t7_2 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t8_7 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t2_8 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t2_7 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t5_2 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t7_12 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl e15_4
  have t5_7 := transport h15 4 1 5 rfl (by decide) (by decide) e15_4 h15.source rfl
  have t12_5 := transport h15 5 4 1 rfl (by decide) (by decide) rfl e15_4 h15.source
  have t7_8 := transport h17 1 2 3 rfl (by decide) (by decide) h17.source h17.target rfl
  have t8_9 := transport h17 2 3 1 rfl (by decide) (by decide) h17.target rfl h17.source
  have t9_7 := transport h17 3 1 2 rfl (by decide) (by decide) rfl h17.source h17.target
  have t2_5 := transport h17 4 5 6 rfl (by decide) (by decide) e17_4 e17_5 rfl
  have t5_1 := transport h17 5 6 4 rfl (by decide) (by decide) e17_5 rfl e17_4
  have t1_2 := transport h17 6 4 5 rfl (by decide) (by decide) rfl e17_4 e17_5
  have t8_2 := transport h39 2 3 4 rfl (by decide) (by decide) h39.target e39_3 rfl
  have t8_3 := transport h39 2 4 5 rfl (by decide) (by decide) h39.target rfl rfl
  have t8_4 := transport h39 2 5 7 rfl (by decide) (by decide) h39.target rfl rfl
  have t2_3 := transport h39 3 4 2 rfl (by decide) (by decide) e39_3 rfl h39.target
  have t3_4 := transport h39 4 5 2 rfl (by decide) (by decide) rfl rfl h39.target
  have t3_8 := transport h39 4 2 3 rfl (by decide) (by decide) rfl h39.target e39_3
  have t4_6 := transport h39 5 7 2 rfl (by decide) (by decide) rfl rfl h39.target
  have t4_8 := transport h39 5 2 4 rfl (by decide) (by decide) rfl h39.target rfl
  have t6_8 := transport h39 7 2 5 rfl (by decide) (by decide) rfl h39.target rfl
  have t7_9 := transport h46 1 3 4 rfl (by decide) (by decide) h46.source e46_3 rfl
  have t7_10 := transport h46 1 4 5 rfl (by decide) (by decide) h46.source rfl rfl
  have t7_11 := transport h46 1 5 6 rfl (by decide) (by decide) h46.source rfl e46_6
  have t9_10 := transport h46 3 4 1 rfl (by decide) (by decide) e46_3 rfl h46.source
  have t10_11 := transport h46 4 5 1 rfl (by decide) (by decide) rfl rfl h46.source
  have t10_7 := transport h46 4 1 3 rfl (by decide) (by decide) rfl h46.source e46_3
  have t11_12 := transport h46 5 6 1 rfl (by decide) (by decide) rfl e46_6 h46.source
  have t11_7 := transport h46 5 1 4 rfl (by decide) (by decide) rfl h46.source rfl
  have t12_7 := transport h46 6 1 5 rfl (by decide) (by decide) e46_6 h46.source rfl
  refine ⟨(fun i => ([u, (f17 6), (f13 3), (f39 4), (f39 5), (f13 4), (f39 7), u, v, (f17 3), (f46 4), (f46 5), (f15 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t8_2.edge ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_2.edge))) d2 (by decide), ⟨⟨t1_2.edge, t1_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t8_2.edge, ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_8.edge, t2_8⟩, ⟨t2_7.edge, t2_7⟩, ⟨t2_5.edge, t2_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t8_3.edge, ⟨⟨t3_4.edge, t3_4⟩, ⟨t3_8.edge, t3_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t8_4.edge, ⟨⟨t4_6.edge, t4_6⟩, ⟨t4_8.edge, t4_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t8_7.edge t7_5.edge d7 (by decide), ⟨⟨t5_1.edge, t5_1⟩, ⟨t5_2.edge, t5_2⟩, ⟨t5_7.edge, t5_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_8.edge))), ⟨⟨t6_8.edge, t6_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t8_7.edge, ⟨⟨t7_5.edge, t7_5⟩, ⟨t7_2.edge, t7_2⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_10.edge, t7_10⟩, ⟨t7_11.edge, t7_11⟩, ⟨t7_12.edge, t7_12⟩, trivial⟩⟩,
    ⟨d8, .self 2, ⟨⟨t8_9.edge, t8_9⟩, ⟨t8_7.edge, t8_7⟩, ⟨t8_2.edge, t8_2⟩, ⟨t8_3.edge, t8_3⟩, ⟨t8_4.edge, t8_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, one h t8_9.edge, ⟨⟨t9_10.edge, t9_10⟩, ⟨t9_7.edge, t9_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t8_9.edge t9_10.edge d9 (by decide), ⟨⟨t10_11.edge, t10_11⟩, ⟨t10_7.edge, t10_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, two h t8_7.edge t7_11.edge d7 (by decide), ⟨⟨t11_12.edge, t11_12⟩, ⟨t11_7.edge, t11_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_11.edge))), trivial⟩, trivial⟩⟩,
    ⟨d12, two h t8_7.edge t7_12.edge d7 (by decide), ⟨⟨t12_5.edge, t12_5⟩, ⟨t12_7.edge, t12_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_12.edge))), trivial⟩, trivial⟩⟩, trivial⟩

end DFlat.Rules.Propagation
