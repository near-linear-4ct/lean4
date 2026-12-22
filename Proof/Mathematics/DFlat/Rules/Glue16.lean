import DFlat.Rules.Propagation

namespace DFlat.Rules.Propagation
open Plane Rotation
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
variable {n e f : Nat} {M : Plane.Rotation n e f}
    {u v : Fin (n+1)} (h : M.Triangulated)

theorem glue1520 (active : Live h u v pc1520) :
    ∃ F, Glued h pc1520 u v F := by
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f21,h21⟩ := rule rule012_1 (active 21 (by decide +kernel)) rfl
  obtain ⟨f44,h44⟩ := rule rule023_2 (active 44 (by decide +kernel)) rfl
  obtain ⟨f45,h45⟩ := rule rule024_1 (active 45 (by decide +kernel)) rfl
  have e16_3 : f16 3 = (f14 3) := (Frame.forced (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e17_3 : f17 3 = (f14 3) := (Frame.forced (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e21_3 : f21 3 = (f14 3) := (Frame.forced (side h21 false 1 2 3 rfl (by decide) (by decide) h21.source h21.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e44_3 : f44 3 = (f14 3) := (Frame.forced (side h44 false 1 2 3 rfl (by decide) (by decide) h44.source h44.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e16_4 : f16 4 = (f14 4) := (Frame.forced (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source e16_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e21_4 : f21 4 = (f14 4) := (Frame.forced (side h21 false 1 3 4 rfl (by decide) (by decide) h21.source e21_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e44_4 : f44 4 = (f14 4) := (Frame.forced (side h44 false 1 3 4 rfl (by decide) (by decide) h44.source e44_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e44_5 : f44 5 = (f16 5) := (Frame.forced (side h44 false 1 4 5 rfl (by decide) (by decide) h44.source e44_4) (side h16 false 1 4 5 rfl (by decide) (by decide) h16.source e16_4)).trans rfl
  have e21_5 : f21 5 = (f17 4) := (Frame.forced (side h21 true 1 2 5 rfl (by decide) (by decide) h21.source h21.target) (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target)).trans rfl
  have e45_3 : f45 3 = (f17 4) := (Frame.forced (side h45 true 1 2 3 rfl (by decide) (by decide) h45.source h45.target) (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target)).trans rfl
  have e21_6 : f21 6 = (f17 5) := (Frame.forced (side h21 false 5 1 6 rfl (by decide) (by decide) e21_5 h21.source) (side h17 false 4 1 5 rfl (by decide) (by decide) rfl h17.source)).trans rfl
  have e45_4 : f45 4 = (f17 5) := (Frame.forced (side h45 false 3 1 4 rfl (by decide) (by decide) e45_3 h45.source) (side h17 false 4 1 5 rfl (by decide) (by decide) rfl h17.source)).trans rfl
  have e21_7 : f21 7 = (f17 6) := (Frame.forced (side h21 false 5 6 7 rfl (by decide) (by decide) e21_5 e21_6) (side h17 false 4 5 6 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have e45_6 : f45 6 = (f16 5) := (align h45 h16 4 3 6 5 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h14.source ▸ h14.exact 1 7 rfl rfl (by decide))).trans rfl
  have d1 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have d2 := interval h14 h17 3 3 rfl e17_3 5 5 rfl rfl
  have d3 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d4 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d5 := interval h44 h44 6 6 rfl rfl 7 0 rfl rfl
  have d6 := interval h14 h14 1 1 h14.source h14.source 7 7 rfl rfl
  have d7 := interval h21 h14 2 2 h21.target h14.target 8 0 rfl rfl
  have d8 := interval h17 h21 4 5 rfl e21_5 5 5 rfl rfl
  have d9 := interval h21 h17 6 5 e21_6 rfl 6 6 rfl rfl
  have d10 := interval h45 h45 5 5 rfl rfl 6 6 rfl rfl
  have t6_7 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t6_2 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t7_2 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t2_3 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t2_6 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t3_6 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t6_3 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source e16_4 rfl
  have t3_4 := transport h16 4 5 1 rfl (by decide) (by decide) e16_4 rfl h16.source
  have t4_6 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source e16_4
  have t6_9 := transport h17 1 5 4 rfl (by decide) (by decide) h17.source rfl rfl
  have t6_8 := transport h17 1 4 2 rfl (by decide) (by decide) h17.source rfl h17.target
  have t7_6 := transport h17 2 1 4 rfl (by decide) (by decide) h17.target h17.source rfl
  have t8_7 := transport h17 4 2 1 rfl (by decide) (by decide) rfl h17.target h17.source
  have t8_6 := transport h17 4 1 5 rfl (by decide) (by decide) rfl h17.source rfl
  have t8_9 := transport h17 4 5 6 rfl (by decide) (by decide) rfl rfl rfl
  have t9_1 := transport h17 5 6 4 rfl (by decide) (by decide) rfl rfl rfl
  have t9_8 := transport h17 5 4 1 rfl (by decide) (by decide) rfl rfl h17.source
  have t1_8 := transport h17 6 4 5 rfl (by decide) (by decide) rfl rfl rfl
  have t2_5 := transport h44 3 6 4 rfl (by decide) (by decide) e44_3 rfl e44_4
  have t3_2 := transport h44 4 3 6 rfl (by decide) (by decide) e44_4 e44_3 rfl
  have t5_3 := transport h44 6 4 3 rfl (by decide) (by decide) rfl e44_4 e44_3
  have t6_4 := transport h45 1 6 5 rfl (by decide) (by decide) h45.source e45_6 rfl
  have t6_10 := transport h45 1 5 4 rfl (by decide) (by decide) h45.source rfl e45_4
  have t9_6 := transport h45 4 1 5 rfl (by decide) (by decide) e45_4 h45.source rfl
  have t10_9 := transport h45 5 4 1 rfl (by decide) (by decide) rfl e45_4 h45.source
  have t10_6 := transport h45 5 1 6 rfl (by decide) (by decide) rfl h45.source e45_6
  have t4_10 := transport h45 6 5 1 rfl (by decide) (by decide) e45_6 rfl h45.source
  refine ⟨(fun i => ([u, (f17 6), (f14 3), (f14 4), (f16 5), (f44 6), u, v, (f17 4), (f17 5), (f45 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_8.edge))) d8 (by decide), ⟨⟨t1_8.edge, t1_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t7_2.edge, ⟨⟨t2_5.edge, t2_5⟩, ⟨t2_3.edge, t2_3⟩, ⟨t2_6.edge, t2_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t7_2.edge t2_3.edge d2 (by decide), ⟨⟨t3_4.edge, t3_4⟩, ⟨t3_6.edge, t3_6⟩, ⟨t3_2.edge, t3_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t7_6.edge t6_4.edge d6 (by decide), ⟨⟨t4_10.edge, t4_10⟩, ⟨t4_6.edge, t4_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t7_2.edge t2_5.edge d2 (by decide), ⟨⟨t5_3.edge, t5_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t7_6.edge, ⟨⟨t6_2.edge, t6_2⟩, ⟨t6_3.edge, t6_3⟩, ⟨t6_4.edge, t6_4⟩, ⟨t6_10.edge, t6_10⟩, ⟨t6_9.edge, t6_9⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_7.edge, t6_7⟩, trivial⟩⟩,
    ⟨d7, .self 2, ⟨⟨t7_2.edge, t7_2⟩, ⟨t7_6.edge, t7_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), ⟨⟨t8_7.edge, t8_7⟩, ⟨t8_6.edge, t8_6⟩, ⟨t8_9.edge, t8_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t7_6.edge t6_9.edge d6 (by decide), ⟨⟨t9_1.edge, t9_1⟩, ⟨t9_8.edge, t9_8⟩, ⟨t9_6.edge, t9_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t7_6.edge t6_10.edge d6 (by decide), ⟨⟨t10_9.edge, t10_9⟩, ⟨t10_6.edge, t10_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1553 (active : Live h u v pc1553) :
    ∃ F, Glued h pc1553 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f22,h22⟩ := rule rule012_2 (active 22 (by decide +kernel)) rfl
  obtain ⟨f46,h46⟩ := rule rule024_2 (active 46 (by decide +kernel)) rfl
  have e15_3 : f15 3 = (f13 3) := (Frame.forced (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e17_4 : f17 4 = (f13 3) := (Frame.forced (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e18_3 : f18 3 = (f13 3) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e22_3 : f22 3 = (f13 3) := (Frame.forced (side h22 true 1 2 3 rfl (by decide) (by decide) h22.source h22.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e15_4 : f15 4 = (f13 4) := (Frame.forced (side h15 false 3 1 4 rfl (by decide) (by decide) e15_3 h15.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e17_5 : f17 5 = (f13 4) := (Frame.forced (side h17 false 4 1 5 rfl (by decide) (by decide) e17_4 h17.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e22_4 : f22 4 = (f13 4) := (Frame.forced (side h22 false 3 1 4 rfl (by decide) (by decide) e22_3 h22.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e18_4 : f18 4 = (f17 3) := (Frame.forced (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target) (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target)).trans rfl
  have e22_5 : f22 5 = (f17 3) := (Frame.forced (side h22 false 1 2 5 rfl (by decide) (by decide) h22.source h22.target) (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target)).trans rfl
  have e46_3 : f46 3 = (f17 3) := (Frame.forced (side h46 false 1 2 3 rfl (by decide) (by decide) h46.source h46.target) (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target)).trans rfl
  have e22_6 : f22 6 = (f18 5) := (Frame.forced (side h22 false 1 5 6 rfl (by decide) (by decide) h22.source e22_5) (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4)).trans rfl
  have e46_4 : f46 4 = (f18 5) := (Frame.forced (side h46 false 1 3 4 rfl (by decide) (by decide) h46.source e46_3) (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4)).trans rfl
  have e22_7 : f22 7 = (f18 6) := (Frame.forced (side h22 true 5 6 7 rfl (by decide) (by decide) e22_5 e22_6) (side h18 true 4 5 6 rfl (by decide) (by decide) e18_4 rfl)).trans rfl
  have e46_6 : f46 6 = (f15 5) := (align h15 h46 3 4 5 6 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h13.source ▸ h13.exact 1 7 rfl rfl (by decide))).symm.trans rfl
  have d1 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have d2 := interval h13 h18 3 3 rfl e18_3 5 5 rfl rfl
  have d3 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d4 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d5 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d6 := interval h22 h13 2 2 h22.target h13.target 8 0 rfl rfl
  have d7 := interval h17 h17 3 3 rfl rfl 5 5 rfl rfl
  have d8 := interval h22 h18 6 5 e22_6 rfl 6 6 rfl rfl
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
  refine ⟨(fun i => ([u, (f17 6), (f13 3), (f13 4), (f18 6), u, v, (f17 3), (f18 5), (f46 5), (f15 5)][i]?).getD u), certified rfl rfl ?_⟩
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

theorem glue1585 (active : Live h u v pc1585) :
    ∃ F, Glued h pc1585 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f22,h22⟩ := rule rule012_2 (active 22 (by decide +kernel)) rfl
  obtain ⟨f43,h43⟩ := rule rule023_1 (active 43 (by decide +kernel)) rfl
  obtain ⟨f46,h46⟩ := rule rule024_2 (active 46 (by decide +kernel)) rfl
  have e15_3 : f15 3 = (f13 3) := (Frame.forced (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e18_3 : f18 3 = (f13 3) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e22_3 : f22 3 = (f13 3) := (Frame.forced (side h22 true 1 2 3 rfl (by decide) (by decide) h22.source h22.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e43_3 : f43 3 = (f13 3) := (Frame.forced (side h43 true 1 2 3 rfl (by decide) (by decide) h43.source h43.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e15_4 : f15 4 = (f13 4) := (Frame.forced (side h15 false 3 1 4 rfl (by decide) (by decide) e15_3 h15.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e22_4 : f22 4 = (f13 4) := (Frame.forced (side h22 false 3 1 4 rfl (by decide) (by decide) e22_3 h22.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e43_4 : f43 4 = (f13 4) := (Frame.forced (side h43 false 3 1 4 rfl (by decide) (by decide) e43_3 h43.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e43_5 : f43 5 = (f15 5) := (Frame.forced (side h43 true 1 4 5 rfl (by decide) (by decide) h43.source e43_4) (side h15 true 1 4 5 rfl (by decide) (by decide) h15.source e15_4)).trans rfl
  have e22_5 : f22 5 = (f18 4) := (Frame.forced (side h22 false 1 2 5 rfl (by decide) (by decide) h22.source h22.target) (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target)).trans rfl
  have e46_3 : f46 3 = (f18 4) := (Frame.forced (side h46 false 1 2 3 rfl (by decide) (by decide) h46.source h46.target) (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target)).trans rfl
  have e22_6 : f22 6 = (f18 5) := (Frame.forced (side h22 false 1 5 6 rfl (by decide) (by decide) h22.source e22_5) (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source rfl)).trans rfl
  have e46_4 : f46 4 = (f18 5) := (Frame.forced (side h46 false 1 3 4 rfl (by decide) (by decide) h46.source e46_3) (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source rfl)).trans rfl
  have e22_7 : f22 7 = (f18 6) := (Frame.forced (side h22 true 5 6 7 rfl (by decide) (by decide) e22_5 e22_6) (side h18 true 4 5 6 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have e46_6 : f46 6 = (f15 5) := (align h15 h46 3 4 5 6 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h13.source ▸ h13.exact 1 7 rfl rfl (by decide))).symm.trans rfl
  have d1 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d2 := interval h13 h18 3 3 rfl e18_3 5 5 rfl rfl
  have d3 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d4 := interval h43 h43 6 6 rfl rfl 7 0 rfl rfl
  have d5 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d6 := interval h22 h13 2 2 h22.target h13.target 8 0 rfl rfl
  have d7 := interval h18 h22 4 5 rfl e22_5 5 5 rfl rfl
  have d8 := interval h22 h18 6 5 e22_6 rfl 6 6 rfl rfl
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

end DFlat.Rules.Propagation
