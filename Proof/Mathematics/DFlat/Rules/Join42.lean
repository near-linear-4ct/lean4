import DFlat.Rules.Close

namespace DFlat.Rules.Propagation
open Plane Rotation
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
variable {n e f : Nat} {M : Plane.Rotation n e f}
    {u v : Fin (n+1)} (h : M.Triangulated)

theorem glue1471 (active : Live h u v pc1471) :
    ∃ F, Glued h pc1471 u v F := by
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f45,h45⟩ := rule rule024_1 (active 45 (by decide +kernel)) rfl
  have e16_3 : f16 3 = (f14 3) := (Frame.forced (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e17_3 : f17 3 = (f14 3) := (Frame.forced (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e18_4 : f18 4 = (f14 3) := (Frame.forced (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e16_4 : f16 4 = (f14 4) := (Frame.forced (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source e16_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e18_5 : f18 5 = (f14 4) := (Frame.forced (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e18_3 : f18 3 = (f17 4) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target)).trans rfl
  have e45_3 : f45 3 = (f17 4) := (Frame.forced (side h45 true 1 2 3 rfl (by decide) (by decide) h45.source h45.target) (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target)).trans rfl
  have e45_4 : f45 4 = (f17 5) := (Frame.forced (side h45 false 3 1 4 rfl (by decide) (by decide) e45_3 h45.source) (side h17 false 4 1 5 rfl (by decide) (by decide) rfl h17.source)).trans rfl
  have e45_6 : f45 6 = (f16 5) := (align h45 h16 4 3 6 5 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h14.source ▸ h14.exact 1 7 rfl rfl (by decide))).trans rfl
  have d1 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have d3 := interval h14 h17 3 3 rfl e17_3 5 5 rfl rfl
  have d4 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d5 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d6 := interval h14 h14 1 1 h14.source h14.source 7 7 rfl rfl
  have d7 := interval h14 h14 2 2 h14.target h14.target 7 0 rfl rfl
  have d8 := interval h17 h18 4 3 rfl e18_3 5 5 rfl rfl
  have d9 := interval h45 h17 4 5 e45_4 rfl 6 6 rfl rfl
  have d10 := interval h45 h45 5 5 rfl rfl 6 6 rfl rfl
  have t6_7 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t6_3 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t7_3 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t3_4 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t3_6 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t4_6 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t6_4 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source e16_4 rfl
  have t4_1 := transport h16 4 5 1 rfl (by decide) (by decide) e16_4 rfl h16.source
  have t1_6 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source e16_4
  have t6_9 := transport h17 1 5 4 rfl (by decide) (by decide) h17.source rfl rfl
  have t6_8 := transport h17 1 4 2 rfl (by decide) (by decide) h17.source rfl h17.target
  have t7_6 := transport h17 2 1 4 rfl (by decide) (by decide) h17.target h17.source rfl
  have t8_7 := transport h17 4 2 1 rfl (by decide) (by decide) rfl h17.target h17.source
  have t8_6 := transport h17 4 1 5 rfl (by decide) (by decide) rfl h17.source rfl
  have t8_9 := transport h17 4 5 6 rfl (by decide) (by decide) rfl rfl rfl
  have t9_2 := transport h17 5 6 4 rfl (by decide) (by decide) rfl rfl rfl
  have t9_8 := transport h17 5 4 1 rfl (by decide) (by decide) rfl rfl h17.source
  have t2_8 := transport h17 6 4 5 rfl (by decide) (by decide) rfl rfl rfl
  have t3_5 := transport h18 4 6 5 rfl (by decide) (by decide) e18_4 rfl e18_5
  have t4_3 := transport h18 5 4 6 rfl (by decide) (by decide) e18_5 e18_4 rfl
  have t5_4 := transport h18 6 5 4 rfl (by decide) (by decide) rfl e18_5 e18_4
  have t6_1 := transport h45 1 6 5 rfl (by decide) (by decide) h45.source e45_6 rfl
  have t6_10 := transport h45 1 5 4 rfl (by decide) (by decide) h45.source rfl e45_4
  have t9_6 := transport h45 4 1 5 rfl (by decide) (by decide) e45_4 h45.source rfl
  have t10_9 := transport h45 5 4 1 rfl (by decide) (by decide) rfl e45_4 h45.source
  have t10_6 := transport h45 5 1 6 rfl (by decide) (by decide) rfl h45.source e45_6
  have t1_10 := transport h45 6 5 1 rfl (by decide) (by decide) e45_6 rfl h45.source
  refine ⟨(fun i => ([u, (f16 5), (f17 6), (f14 3), (f14 4), (f18 6), u, v, (f17 4), (f17 5), (f45 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t7_6.edge t6_1.edge d6 (by decide), ⟨⟨t1_10.edge, t1_10⟩, ⟨t1_6.edge, t1_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_8.edge))) d8 (by decide), ⟨⟨t2_8.edge, t2_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t7_3.edge, ⟨⟨t3_5.edge, t3_5⟩, ⟨t3_4.edge, t3_4⟩, ⟨t3_6.edge, t3_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t7_3.edge t3_4.edge d3 (by decide), ⟨⟨t4_1.edge, t4_1⟩, ⟨t4_6.edge, t4_6⟩, ⟨t4_3.edge, t4_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t7_3.edge t3_5.edge d3 (by decide), ⟨⟨t5_4.edge, t5_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t7_6.edge, ⟨⟨t6_1.edge, t6_1⟩, ⟨t6_10.edge, t6_10⟩, ⟨t6_9.edge, t6_9⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_7.edge, t6_7⟩, ⟨t6_3.edge, t6_3⟩, ⟨t6_4.edge, t6_4⟩, trivial⟩⟩,
    ⟨d7, .self 2, ⟨⟨t7_3.edge, t7_3⟩, ⟨t7_6.edge, t7_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), ⟨⟨t8_7.edge, t8_7⟩, ⟨t8_6.edge, t8_6⟩, ⟨t8_9.edge, t8_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t7_6.edge t6_9.edge d6 (by decide), ⟨⟨t9_2.edge, t9_2⟩, ⟨t9_8.edge, t9_8⟩, ⟨t9_6.edge, t9_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t7_6.edge t6_10.edge d6 (by decide), ⟨⟨t10_9.edge, t10_9⟩, ⟨t10_6.edge, t10_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1480 (active : Live h u v pc1480) :
    ∃ F, Glued h pc1480 u v F := by
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f21,h21⟩ := rule rule012_1 (active 21 (by decide +kernel)) rfl
  obtain ⟨f45,h45⟩ := rule rule024_1 (active 45 (by decide +kernel)) rfl
  have e16_3 : f16 3 = (f14 3) := (Frame.forced (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e17_3 : f17 3 = (f14 3) := (Frame.forced (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e21_3 : f21 3 = (f14 3) := (Frame.forced (side h21 false 1 2 3 rfl (by decide) (by decide) h21.source h21.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e16_4 : f16 4 = (f14 4) := (Frame.forced (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source e16_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e21_4 : f21 4 = (f14 4) := (Frame.forced (side h21 false 1 3 4 rfl (by decide) (by decide) h21.source e21_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e21_5 : f21 5 = (f17 4) := (Frame.forced (side h21 true 1 2 5 rfl (by decide) (by decide) h21.source h21.target) (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target)).trans rfl
  have e45_3 : f45 3 = (f17 4) := (Frame.forced (side h45 true 1 2 3 rfl (by decide) (by decide) h45.source h45.target) (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target)).trans rfl
  have e21_6 : f21 6 = (f17 5) := (Frame.forced (side h21 false 5 1 6 rfl (by decide) (by decide) e21_5 h21.source) (side h17 false 4 1 5 rfl (by decide) (by decide) rfl h17.source)).trans rfl
  have e45_4 : f45 4 = (f17 5) := (Frame.forced (side h45 false 3 1 4 rfl (by decide) (by decide) e45_3 h45.source) (side h17 false 4 1 5 rfl (by decide) (by decide) rfl h17.source)).trans rfl
  have e21_7 : f21 7 = (f17 6) := (Frame.forced (side h21 false 5 6 7 rfl (by decide) (by decide) e21_5 e21_6) (side h17 false 4 5 6 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have e45_6 : f45 6 = (f16 5) := (align h45 h16 4 3 6 5 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h14.source ▸ h14.exact 1 7 rfl rfl (by decide))).trans rfl
  have d1 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h14 h17 3 3 rfl e17_3 5 5 rfl rfl
  have d3 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d4 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have d5 := interval h14 h14 1 1 h14.source h14.source 7 7 rfl rfl
  have d6 := interval h21 h14 2 2 h21.target h14.target 8 0 rfl rfl
  have d7 := interval h17 h21 4 5 rfl e21_5 5 5 rfl rfl
  have d8 := interval h21 h17 6 5 e21_6 rfl 6 6 rfl rfl
  have d9 := interval h45 h45 5 5 rfl rfl 6 6 rfl rfl
  have t5_6 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t5_2 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t6_2 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t2_3 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t2_5 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t3_5 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t5_3 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source e16_4 rfl
  have t3_1 := transport h16 4 5 1 rfl (by decide) (by decide) e16_4 rfl h16.source
  have t1_5 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source e16_4
  have t5_8 := transport h17 1 5 4 rfl (by decide) (by decide) h17.source rfl rfl
  have t5_7 := transport h17 1 4 2 rfl (by decide) (by decide) h17.source rfl h17.target
  have t6_5 := transport h17 2 1 4 rfl (by decide) (by decide) h17.target h17.source rfl
  have t7_6 := transport h17 4 2 1 rfl (by decide) (by decide) rfl h17.target h17.source
  have t7_5 := transport h17 4 1 5 rfl (by decide) (by decide) rfl h17.source rfl
  have t7_8 := transport h17 4 5 6 rfl (by decide) (by decide) rfl rfl rfl
  have t8_4 := transport h17 5 6 4 rfl (by decide) (by decide) rfl rfl rfl
  have t8_7 := transport h17 5 4 1 rfl (by decide) (by decide) rfl rfl h17.source
  have t4_7 := transport h17 6 4 5 rfl (by decide) (by decide) rfl rfl rfl
  have t5_1 := transport h45 1 6 5 rfl (by decide) (by decide) h45.source e45_6 rfl
  have t5_9 := transport h45 1 5 4 rfl (by decide) (by decide) h45.source rfl e45_4
  have t8_5 := transport h45 4 1 5 rfl (by decide) (by decide) e45_4 h45.source rfl
  have t9_8 := transport h45 5 4 1 rfl (by decide) (by decide) rfl e45_4 h45.source
  have t9_5 := transport h45 5 1 6 rfl (by decide) (by decide) rfl h45.source e45_6
  have t1_9 := transport h45 6 5 1 rfl (by decide) (by decide) e45_6 rfl h45.source
  refine ⟨(fun i => ([u, (f16 5), (f14 3), (f14 4), (f17 6), u, v, (f17 4), (f17 5), (f45 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t6_5.edge t5_1.edge d5 (by decide), ⟨⟨t1_9.edge, t1_9⟩, ⟨t1_5.edge, t1_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t6_2.edge, ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_5.edge, t2_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t6_2.edge t2_3.edge d2 (by decide), ⟨⟨t3_1.edge, t3_1⟩, ⟨t3_5.edge, t3_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_7.edge))) d7 (by decide), ⟨⟨t4_7.edge, t4_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t6_5.edge, ⟨⟨t5_1.edge, t5_1⟩, ⟨t5_9.edge, t5_9⟩, ⟨t5_8.edge, t5_8⟩, ⟨t5_7.edge, t5_7⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_2.edge, t5_2⟩, ⟨t5_3.edge, t5_3⟩, trivial⟩⟩,
    ⟨d6, .self 2, ⟨⟨t6_2.edge, t6_2⟩, ⟨t6_5.edge, t6_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))), ⟨⟨t7_6.edge, t7_6⟩, ⟨t7_5.edge, t7_5⟩, ⟨t7_8.edge, t7_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t6_5.edge t5_8.edge d5 (by decide), ⟨⟨t8_4.edge, t8_4⟩, ⟨t8_7.edge, t8_7⟩, ⟨t8_5.edge, t8_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t6_5.edge t5_9.edge d5 (by decide), ⟨⟨t9_8.edge, t9_8⟩, ⟨t9_5.edge, t9_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_9.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1484 (active : Live h u v pc1484) :
    ∃ F, Glued h pc1484 u v F := by
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f21,h21⟩ := rule rule012_1 (active 21 (by decide +kernel)) rfl
  obtain ⟨f45,h45⟩ := rule rule024_1 (active 45 (by decide +kernel)) rfl
  have e16_3 : f16 3 = (f14 3) := (Frame.forced (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e18_4 : f18 4 = (f14 3) := (Frame.forced (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e21_3 : f21 3 = (f14 3) := (Frame.forced (side h21 false 1 2 3 rfl (by decide) (by decide) h21.source h21.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e16_4 : f16 4 = (f14 4) := (Frame.forced (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source e16_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e18_5 : f18 5 = (f14 4) := (Frame.forced (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e21_4 : f21 4 = (f14 4) := (Frame.forced (side h21 false 1 3 4 rfl (by decide) (by decide) h21.source e21_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e21_5 : f21 5 = (f18 3) := (Frame.forced (side h21 true 1 2 5 rfl (by decide) (by decide) h21.source h21.target) (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target)).trans rfl
  have e45_3 : f45 3 = (f18 3) := (Frame.forced (side h45 true 1 2 3 rfl (by decide) (by decide) h45.source h45.target) (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target)).trans rfl
  have e45_4 : f45 4 = (f21 6) := (Frame.forced (side h45 true 1 3 4 rfl (by decide) (by decide) h45.source e45_3) (side h21 true 1 5 6 rfl (by decide) (by decide) h21.source e21_5)).trans rfl
  have e45_6 : f45 6 = (f16 5) := (align h45 h16 4 3 6 5 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h14.source ▸ h14.exact 1 7 rfl rfl (by decide))).trans rfl
  have d1 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d3 := interval h14 h21 3 3 rfl e21_3 5 5 rfl rfl
  have d4 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d5 := interval h21 h21 7 7 rfl rfl 5 5 rfl rfl
  have d6 := interval h14 h14 1 1 h14.source h14.source 7 7 rfl rfl
  have d7 := interval h21 h14 2 2 h21.target h14.target 8 0 rfl rfl
  have d8 := interval h18 h18 3 3 rfl rfl 5 5 rfl rfl
  have d9 := interval h21 h21 6 6 rfl rfl 6 6 rfl rfl
  have d10 := interval h45 h45 5 5 rfl rfl 6 6 rfl rfl
  have t6_7 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t6_3 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t7_3 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t3_4 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t3_6 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t4_6 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t6_4 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source e16_4 rfl
  have t4_1 := transport h16 4 5 1 rfl (by decide) (by decide) e16_4 rfl h16.source
  have t1_6 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source e16_4
  have t6_8 := transport h18 1 3 2 rfl (by decide) (by decide) h18.source rfl h18.target
  have t7_6 := transport h18 2 1 3 rfl (by decide) (by decide) h18.target h18.source rfl
  have t8_7 := transport h18 3 2 1 rfl (by decide) (by decide) rfl h18.target h18.source
  have t3_2 := transport h18 4 6 5 rfl (by decide) (by decide) e18_4 rfl e18_5
  have t4_3 := transport h18 5 4 6 rfl (by decide) (by decide) e18_5 e18_4 rfl
  have t2_4 := transport h18 6 5 4 rfl (by decide) (by decide) rfl e18_5 e18_4
  have t6_9 := transport h21 1 6 5 rfl (by decide) (by decide) h21.source rfl e21_5
  have t8_6 := transport h21 5 1 6 rfl (by decide) (by decide) e21_5 h21.source rfl
  have t8_9 := transport h21 5 6 7 rfl (by decide) (by decide) e21_5 rfl rfl
  have t9_5 := transport h21 6 7 5 rfl (by decide) (by decide) rfl rfl e21_5
  have t9_8 := transport h21 6 5 1 rfl (by decide) (by decide) rfl e21_5 h21.source
  have t5_8 := transport h21 7 5 6 rfl (by decide) (by decide) rfl e21_5 rfl
  have t6_1 := transport h45 1 6 5 rfl (by decide) (by decide) h45.source e45_6 rfl
  have t6_10 := transport h45 1 5 4 rfl (by decide) (by decide) h45.source rfl e45_4
  have t9_6 := transport h45 4 1 5 rfl (by decide) (by decide) e45_4 h45.source rfl
  have t10_9 := transport h45 5 4 1 rfl (by decide) (by decide) rfl e45_4 h45.source
  have t10_6 := transport h45 5 1 6 rfl (by decide) (by decide) rfl h45.source e45_6
  have t1_10 := transport h45 6 5 1 rfl (by decide) (by decide) e45_6 rfl h45.source
  refine ⟨(fun i => ([u, (f16 5), (f18 6), (f14 3), (f14 4), (f21 7), u, v, (f18 3), (f21 6), (f45 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t7_6.edge t6_1.edge d6 (by decide), ⟨⟨t1_10.edge, t1_10⟩, ⟨t1_6.edge, t1_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t7_3.edge t3_2.edge d3 (by decide), ⟨⟨t2_4.edge, t2_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t7_3.edge, ⟨⟨t3_2.edge, t3_2⟩, ⟨t3_4.edge, t3_4⟩, ⟨t3_6.edge, t3_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t7_3.edge t3_4.edge d3 (by decide), ⟨⟨t4_1.edge, t4_1⟩, ⟨t4_6.edge, t4_6⟩, ⟨t4_3.edge, t4_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_8.edge))) d8 (by decide), ⟨⟨t5_8.edge, t5_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t7_6.edge, ⟨⟨t6_1.edge, t6_1⟩, ⟨t6_10.edge, t6_10⟩, ⟨t6_9.edge, t6_9⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_7.edge, t6_7⟩, ⟨t6_3.edge, t6_3⟩, ⟨t6_4.edge, t6_4⟩, trivial⟩⟩,
    ⟨d7, .self 2, ⟨⟨t7_3.edge, t7_3⟩, ⟨t7_6.edge, t7_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), ⟨⟨t8_7.edge, t8_7⟩, ⟨t8_6.edge, t8_6⟩, ⟨t8_9.edge, t8_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t7_6.edge t6_9.edge d6 (by decide), ⟨⟨t9_5.edge, t9_5⟩, ⟨t9_8.edge, t9_8⟩, ⟨t9_6.edge, t9_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t7_6.edge t6_10.edge d6 (by decide), ⟨⟨t10_9.edge, t10_9⟩, ⟨t10_6.edge, t10_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1486 (active : Live h u v pc1486) :
    ∃ F, Glued h pc1486 u v F := by
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f21,h21⟩ := rule rule012_1 (active 21 (by decide +kernel)) rfl
  obtain ⟨f45,h45⟩ := rule rule024_1 (active 45 (by decide +kernel)) rfl
  have e17_3 : f17 3 = (f14 3) := (Frame.forced (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e18_4 : f18 4 = (f14 3) := (Frame.forced (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e21_3 : f21 3 = (f14 3) := (Frame.forced (side h21 false 1 2 3 rfl (by decide) (by decide) h21.source h21.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e18_5 : f18 5 = (f14 4) := (Frame.forced (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e21_4 : f21 4 = (f14 4) := (Frame.forced (side h21 false 1 3 4 rfl (by decide) (by decide) h21.source e21_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e18_3 : f18 3 = (f17 4) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target)).trans rfl
  have e21_5 : f21 5 = (f17 4) := (Frame.forced (side h21 true 1 2 5 rfl (by decide) (by decide) h21.source h21.target) (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target)).trans rfl
  have e45_3 : f45 3 = (f17 4) := (Frame.forced (side h45 true 1 2 3 rfl (by decide) (by decide) h45.source h45.target) (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target)).trans rfl
  have e21_6 : f21 6 = (f17 5) := (Frame.forced (side h21 false 5 1 6 rfl (by decide) (by decide) e21_5 h21.source) (side h17 false 4 1 5 rfl (by decide) (by decide) rfl h17.source)).trans rfl
  have e45_4 : f45 4 = (f17 5) := (Frame.forced (side h45 false 3 1 4 rfl (by decide) (by decide) e45_3 h45.source) (side h17 false 4 1 5 rfl (by decide) (by decide) rfl h17.source)).trans rfl
  have e21_7 : f21 7 = (f17 6) := (Frame.forced (side h21 false 5 6 7 rfl (by decide) (by decide) e21_5 e21_6) (side h17 false 4 5 6 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have d1 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d2 := interval h14 h17 3 3 rfl e17_3 5 5 rfl rfl
  have d3 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d4 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have d5 := interval h14 h14 1 1 h14.source h14.source 7 7 rfl rfl
  have d6 := interval h21 h14 2 2 h21.target h14.target 8 0 rfl rfl
  have d7 := interval h17 h18 4 3 rfl e18_3 5 5 rfl rfl
  have d8 := interval h21 h17 6 5 e21_6 rfl 6 6 rfl rfl
  have d9 := interval h45 h45 5 5 rfl rfl 6 6 rfl rfl
  have d10 := interval h45 h45 6 6 rfl rfl 5 5 rfl rfl
  have t5_6 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t5_2 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t6_2 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t2_3 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t2_5 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t3_5 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t5_8 := transport h17 1 5 4 rfl (by decide) (by decide) h17.source rfl rfl
  have t5_7 := transport h17 1 4 2 rfl (by decide) (by decide) h17.source rfl h17.target
  have t6_5 := transport h17 2 1 4 rfl (by decide) (by decide) h17.target h17.source rfl
  have t7_6 := transport h17 4 2 1 rfl (by decide) (by decide) rfl h17.target h17.source
  have t7_5 := transport h17 4 1 5 rfl (by decide) (by decide) rfl h17.source rfl
  have t7_8 := transport h17 4 5 6 rfl (by decide) (by decide) rfl rfl rfl
  have t8_4 := transport h17 5 6 4 rfl (by decide) (by decide) rfl rfl rfl
  have t8_7 := transport h17 5 4 1 rfl (by decide) (by decide) rfl rfl h17.source
  have t4_7 := transport h17 6 4 5 rfl (by decide) (by decide) rfl rfl rfl
  have t2_1 := transport h18 4 6 5 rfl (by decide) (by decide) e18_4 rfl e18_5
  have t3_2 := transport h18 5 4 6 rfl (by decide) (by decide) e18_5 e18_4 rfl
  have t1_3 := transport h18 6 5 4 rfl (by decide) (by decide) rfl e18_5 e18_4
  have t5_10 := transport h45 1 6 5 rfl (by decide) (by decide) h45.source rfl rfl
  have t5_9 := transport h45 1 5 4 rfl (by decide) (by decide) h45.source rfl e45_4
  have t8_5 := transport h45 4 1 5 rfl (by decide) (by decide) e45_4 h45.source rfl
  have t9_8 := transport h45 5 4 1 rfl (by decide) (by decide) rfl e45_4 h45.source
  have t9_5 := transport h45 5 1 6 rfl (by decide) (by decide) rfl h45.source rfl
  have t10_9 := transport h45 6 5 1 rfl (by decide) (by decide) rfl rfl h45.source
  have t5_3 := close7 h (show h.graph.degree u = 7 by omega) t5_10 t5_9 t5_8 t5_7 t5_6 t5_2
  refine ⟨(fun i => ([u, (f18 6), (f14 3), (f14 4), (f17 6), u, v, (f17 4), (f17 5), (f45 5), (f45 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t6_2.edge t2_1.edge d2 (by decide), ⟨⟨t1_3.edge, t1_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t6_2.edge, ⟨⟨t2_1.edge, t2_1⟩, ⟨t2_3.edge, t2_3⟩, ⟨t2_5.edge, t2_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t6_2.edge t2_3.edge d2 (by decide), ⟨⟨((t5_3.rotate h).rotate h).edge, ((t5_3.rotate h).rotate h)⟩, ⟨t3_5.edge, t3_5⟩, ⟨t3_2.edge, t3_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_7.edge))) d7 (by decide), ⟨⟨t4_7.edge, t4_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t6_5.edge, ⟨⟨t5_2.edge, t5_2⟩, ⟨t5_3.edge, t5_3⟩, ⟨t5_10.edge, t5_10⟩, ⟨t5_9.edge, t5_9⟩, ⟨t5_8.edge, t5_8⟩, ⟨t5_7.edge, t5_7⟩, ⟨t5_6.edge, t5_6⟩, trivial⟩⟩,
    ⟨d6, .self 2, ⟨⟨t6_2.edge, t6_2⟩, ⟨t6_5.edge, t6_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))), ⟨⟨t7_6.edge, t7_6⟩, ⟨t7_5.edge, t7_5⟩, ⟨t7_8.edge, t7_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t6_5.edge t5_8.edge d5 (by decide), ⟨⟨t8_4.edge, t8_4⟩, ⟨t8_7.edge, t8_7⟩, ⟨t8_5.edge, t8_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t6_5.edge t5_9.edge d5 (by decide), ⟨⟨t9_8.edge, t9_8⟩, ⟨t9_5.edge, t9_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t6_5.edge t5_10.edge d5 (by decide), ⟨⟨t10_9.edge, t10_9⟩, ⟨(t5_3.rotate h).edge, (t5_3.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t5_3.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1487 (active : Live h u v pc1487) :
    ∃ F, Glued h pc1487 u v F := by
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f21,h21⟩ := rule rule012_1 (active 21 (by decide +kernel)) rfl
  obtain ⟨f45,h45⟩ := rule rule024_1 (active 45 (by decide +kernel)) rfl
  have e17_3 : f17 3 = (f16 3) := (Frame.forced (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e18_4 : f18 4 = (f16 3) := (Frame.forced (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e21_3 : f21 3 = (f16 3) := (Frame.forced (side h21 false 1 2 3 rfl (by decide) (by decide) h21.source h21.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e18_5 : f18 5 = (f16 4) := (Frame.forced (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4) (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e21_4 : f21 4 = (f16 4) := (Frame.forced (side h21 false 1 3 4 rfl (by decide) (by decide) h21.source e21_3) (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e18_3 : f18 3 = (f17 4) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target)).trans rfl
  have e21_5 : f21 5 = (f17 4) := (Frame.forced (side h21 true 1 2 5 rfl (by decide) (by decide) h21.source h21.target) (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target)).trans rfl
  have e45_3 : f45 3 = (f17 4) := (Frame.forced (side h45 true 1 2 3 rfl (by decide) (by decide) h45.source h45.target) (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target)).trans rfl
  have e21_6 : f21 6 = (f17 5) := (Frame.forced (side h21 false 5 1 6 rfl (by decide) (by decide) e21_5 h21.source) (side h17 false 4 1 5 rfl (by decide) (by decide) rfl h17.source)).trans rfl
  have e45_4 : f45 4 = (f17 5) := (Frame.forced (side h45 false 3 1 4 rfl (by decide) (by decide) e45_3 h45.source) (side h17 false 4 1 5 rfl (by decide) (by decide) rfl h17.source)).trans rfl
  have e21_7 : f21 7 = (f17 6) := (Frame.forced (side h21 false 5 6 7 rfl (by decide) (by decide) e21_5 e21_6) (side h17 false 4 5 6 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have e45_6 : f45 6 = (f16 5) := (align h45 h16 4 3 6 5 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h16.source ▸ h16.exact 1 7 rfl rfl (by decide))).trans rfl
  have d1 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d3 := interval h16 h17 3 3 rfl e17_3 5 5 rfl rfl
  have d4 := interval h16 h21 4 4 rfl e21_4 5 5 rfl rfl
  have d5 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have d6 := interval h16 h16 1 1 h16.source h16.source 7 7 rfl rfl
  have d7 := interval h21 h16 2 2 h21.target h16.target 8 0 rfl rfl
  have d8 := interval h17 h18 4 3 rfl e18_3 5 5 rfl rfl
  have d9 := interval h21 h17 6 5 e21_6 rfl 6 6 rfl rfl
  have d10 := interval h45 h45 5 5 rfl rfl 6 6 rfl rfl
  have t6_7 := transport h16 1 2 3 rfl (by decide) (by decide) h16.source h16.target rfl
  have t6_3 := transport h16 1 3 4 rfl (by decide) (by decide) h16.source rfl rfl
  have t6_4 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source rfl rfl
  have t7_3 := transport h16 2 3 1 rfl (by decide) (by decide) h16.target rfl h16.source
  have t3_4 := transport h16 3 4 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t3_6 := transport h16 3 1 2 rfl (by decide) (by decide) rfl h16.source h16.target
  have t4_1 := transport h16 4 5 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t4_6 := transport h16 4 1 3 rfl (by decide) (by decide) rfl h16.source rfl
  have t1_6 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source rfl
  have t6_9 := transport h17 1 5 4 rfl (by decide) (by decide) h17.source rfl rfl
  have t6_8 := transport h17 1 4 2 rfl (by decide) (by decide) h17.source rfl h17.target
  have t7_6 := transport h17 2 1 4 rfl (by decide) (by decide) h17.target h17.source rfl
  have t8_7 := transport h17 4 2 1 rfl (by decide) (by decide) rfl h17.target h17.source
  have t8_6 := transport h17 4 1 5 rfl (by decide) (by decide) rfl h17.source rfl
  have t8_9 := transport h17 4 5 6 rfl (by decide) (by decide) rfl rfl rfl
  have t9_5 := transport h17 5 6 4 rfl (by decide) (by decide) rfl rfl rfl
  have t9_8 := transport h17 5 4 1 rfl (by decide) (by decide) rfl rfl h17.source
  have t5_8 := transport h17 6 4 5 rfl (by decide) (by decide) rfl rfl rfl
  have t3_2 := transport h18 4 6 5 rfl (by decide) (by decide) e18_4 rfl e18_5
  have t4_3 := transport h18 5 4 6 rfl (by decide) (by decide) e18_5 e18_4 rfl
  have t2_4 := transport h18 6 5 4 rfl (by decide) (by decide) rfl e18_5 e18_4
  have t6_1 := transport h45 1 6 5 rfl (by decide) (by decide) h45.source e45_6 rfl
  have t6_10 := transport h45 1 5 4 rfl (by decide) (by decide) h45.source rfl e45_4
  have t9_6 := transport h45 4 1 5 rfl (by decide) (by decide) e45_4 h45.source rfl
  have t10_9 := transport h45 5 4 1 rfl (by decide) (by decide) rfl e45_4 h45.source
  have t10_6 := transport h45 5 1 6 rfl (by decide) (by decide) rfl h45.source e45_6
  have t1_10 := transport h45 6 5 1 rfl (by decide) (by decide) e45_6 rfl h45.source
  refine ⟨(fun i => ([u, (f16 5), (f18 6), (f16 3), (f16 4), (f17 6), u, v, (f17 4), (f17 5), (f45 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t7_6.edge t6_1.edge d6 (by decide), ⟨⟨t1_10.edge, t1_10⟩, ⟨t1_6.edge, t1_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t7_3.edge t3_2.edge d3 (by decide), ⟨⟨t2_4.edge, t2_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t7_3.edge, ⟨⟨t3_2.edge, t3_2⟩, ⟨t3_4.edge, t3_4⟩, ⟨t3_6.edge, t3_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t7_3.edge t3_4.edge d3 (by decide), ⟨⟨t4_1.edge, t4_1⟩, ⟨t4_6.edge, t4_6⟩, ⟨t4_3.edge, t4_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_8.edge))) d8 (by decide), ⟨⟨t5_8.edge, t5_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t7_6.edge, ⟨⟨t6_1.edge, t6_1⟩, ⟨t6_10.edge, t6_10⟩, ⟨t6_9.edge, t6_9⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_7.edge, t6_7⟩, ⟨t6_3.edge, t6_3⟩, ⟨t6_4.edge, t6_4⟩, trivial⟩⟩,
    ⟨d7, .self 2, ⟨⟨t7_3.edge, t7_3⟩, ⟨t7_6.edge, t7_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), ⟨⟨t8_7.edge, t8_7⟩, ⟨t8_6.edge, t8_6⟩, ⟨t8_9.edge, t8_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t7_6.edge t6_9.edge d6 (by decide), ⟨⟨t9_5.edge, t9_5⟩, ⟨t9_8.edge, t9_8⟩, ⟨t9_6.edge, t9_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t7_6.edge t6_10.edge d6 (by decide), ⟨⟨t10_9.edge, t10_9⟩, ⟨t10_6.edge, t10_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1496 (active : Live h u v pc1496) :
    ∃ F, Glued h pc1496 u v F := by
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f34,h34⟩ := rule rule018_2 (active 34 (by decide +kernel)) rfl
  obtain ⟨f45,h45⟩ := rule rule024_1 (active 45 (by decide +kernel)) rfl
  have e17_3 : f17 3 = (f16 3) := (Frame.forced (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e18_4 : f18 4 = (f16 3) := (Frame.forced (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e34_3 : f34 3 = (f16 3) := (Frame.forced (side h34 false 1 2 3 rfl (by decide) (by decide) h34.source h34.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e18_5 : f18 5 = (f16 4) := (Frame.forced (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4) (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e34_6 : f34 6 = (f16 4) := (Frame.forced (side h34 false 1 3 6 rfl (by decide) (by decide) h34.source e34_3) (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e34_7 : f34 7 = (f16 5) := (Frame.forced (side h34 false 1 6 7 rfl (by decide) (by decide) h34.source e34_6) (side h16 false 1 4 5 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e18_3 : f18 3 = (f17 4) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target)).trans rfl
  have e45_3 : f45 3 = (f17 4) := (Frame.forced (side h45 true 1 2 3 rfl (by decide) (by decide) h45.source h45.target) (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target)).trans rfl
  have e45_4 : f45 4 = (f17 5) := (Frame.forced (side h45 false 3 1 4 rfl (by decide) (by decide) e45_3 h45.source) (side h17 false 4 1 5 rfl (by decide) (by decide) rfl h17.source)).trans rfl
  have e34_5 : f34 5 = (f18 6) := (Frame.forced (side h34 true 3 6 5 rfl (by decide) (by decide) e34_3 e34_6) (side h18 true 4 5 6 rfl (by decide) (by decide) e18_4 e18_5)).trans rfl
  have e45_6 : f45 6 = (f16 5) := (align h45 h16 4 3 6 5 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h16.source ▸ h16.exact 1 7 rfl rfl (by decide))).trans rfl
  have d1 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have d2 := interval h16 h17 3 3 rfl e17_3 5 5 rfl rfl
  have d3 := interval h34 h34 4 4 rfl rfl 5 5 rfl rfl
  have d4 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d5 := interval h34 h16 6 4 e34_6 rfl 6 6 rfl rfl
  have d6 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d7 := interval h16 h16 1 1 h16.source h16.source 7 7 rfl rfl
  have d8 := interval h34 h16 2 2 h34.target h16.target 8 0 rfl rfl
  have d9 := interval h17 h18 4 3 rfl e18_3 5 5 rfl rfl
  have d10 := interval h45 h17 4 5 e45_4 rfl 6 6 rfl rfl
  have d11 := interval h45 h45 5 5 rfl rfl 6 6 rfl rfl
  have t7_8 := transport h16 1 2 3 rfl (by decide) (by decide) h16.source h16.target rfl
  have t7_2 := transport h16 1 3 4 rfl (by decide) (by decide) h16.source rfl rfl
  have t7_5 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source rfl rfl
  have t8_2 := transport h16 2 3 1 rfl (by decide) (by decide) h16.target rfl h16.source
  have t2_5 := transport h16 3 4 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t2_7 := transport h16 3 1 2 rfl (by decide) (by decide) rfl h16.source h16.target
  have t5_6 := transport h16 4 5 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t5_7 := transport h16 4 1 3 rfl (by decide) (by decide) rfl h16.source rfl
  have t6_7 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source rfl
  have t7_10 := transport h17 1 5 4 rfl (by decide) (by decide) h17.source rfl rfl
  have t7_9 := transport h17 1 4 2 rfl (by decide) (by decide) h17.source rfl h17.target
  have t8_7 := transport h17 2 1 4 rfl (by decide) (by decide) h17.target h17.source rfl
  have t9_8 := transport h17 4 2 1 rfl (by decide) (by decide) rfl h17.target h17.source
  have t9_7 := transport h17 4 1 5 rfl (by decide) (by decide) rfl h17.source rfl
  have t9_10 := transport h17 4 5 6 rfl (by decide) (by decide) rfl rfl rfl
  have t10_1 := transport h17 5 6 4 rfl (by decide) (by decide) rfl rfl rfl
  have t10_9 := transport h17 5 4 1 rfl (by decide) (by decide) rfl rfl h17.source
  have t1_9 := transport h17 6 4 5 rfl (by decide) (by decide) rfl rfl rfl
  have t2_4 := transport h18 4 6 5 rfl (by decide) (by decide) e18_4 rfl e18_5
  have t5_2 := transport h18 5 4 6 rfl (by decide) (by decide) e18_5 e18_4 rfl
  have t4_5 := transport h18 6 5 4 rfl (by decide) (by decide) rfl e18_5 e18_4
  have t8_3 := transport h34 2 4 3 rfl (by decide) (by decide) h34.target rfl e34_3
  have t2_8 := transport h34 3 2 4 rfl (by decide) (by decide) e34_3 h34.target rfl
  have t2_3 := transport h34 3 4 5 rfl (by decide) (by decide) e34_3 rfl e34_5
  have t3_4 := transport h34 4 5 3 rfl (by decide) (by decide) rfl e34_5 e34_3
  have t3_2 := transport h34 4 3 2 rfl (by decide) (by decide) rfl e34_3 h34.target
  have t4_2 := transport h34 5 3 4 rfl (by decide) (by decide) e34_5 e34_3 rfl
  have t7_6 := transport h45 1 6 5 rfl (by decide) (by decide) h45.source e45_6 rfl
  have t7_11 := transport h45 1 5 4 rfl (by decide) (by decide) h45.source rfl e45_4
  have t10_7 := transport h45 4 1 5 rfl (by decide) (by decide) e45_4 h45.source rfl
  have t11_10 := transport h45 5 4 1 rfl (by decide) (by decide) rfl e45_4 h45.source
  have t11_7 := transport h45 5 1 6 rfl (by decide) (by decide) rfl h45.source e45_6
  have t6_11 := transport h45 6 5 1 rfl (by decide) (by decide) e45_6 rfl h45.source
  refine ⟨(fun i => ([u, (f17 6), (f16 3), (f34 4), (f18 6), (f16 4), (f16 5), u, v, (f17 4), (f17 5), (f45 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_9.edge))) d9 (by decide), ⟨⟨t1_9.edge, t1_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t8_2.edge, ⟨⟨t2_7.edge, t2_7⟩, ⟨t2_8.edge, t2_8⟩, ⟨t2_3.edge, t2_3⟩, ⟨t2_4.edge, t2_4⟩, ⟨t2_5.edge, t2_5⟩, trivial⟩⟩,
    ⟨d3, one h t8_3.edge, ⟨⟨t3_4.edge, t3_4⟩, ⟨t3_2.edge, t3_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t8_3.edge t3_4.edge d3 (by decide), ⟨⟨t4_5.edge, t4_5⟩, ⟨t4_2.edge, t4_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t8_2.edge t2_5.edge d2 (by decide), ⟨⟨t5_6.edge, t5_6⟩, ⟨t5_7.edge, t5_7⟩, ⟨t5_2.edge, t5_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, two h t8_7.edge t7_6.edge d7 (by decide), ⟨⟨t6_11.edge, t6_11⟩, ⟨t6_7.edge, t6_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t8_7.edge, ⟨⟨t7_2.edge, t7_2⟩, ⟨t7_5.edge, t7_5⟩, ⟨t7_6.edge, t7_6⟩, ⟨t7_11.edge, t7_11⟩, ⟨t7_10.edge, t7_10⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_8.edge, t7_8⟩, trivial⟩⟩,
    ⟨d8, .self 2, ⟨⟨t8_3.edge, t8_3⟩, ⟨t8_2.edge, t8_2⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), ⟨⟨t9_8.edge, t9_8⟩, ⟨t9_7.edge, t9_7⟩, ⟨t9_10.edge, t9_10⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t8_7.edge t7_10.edge d7 (by decide), ⟨⟨t10_1.edge, t10_1⟩, ⟨t10_9.edge, t10_9⟩, ⟨t10_7.edge, t10_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, two h t8_7.edge t7_11.edge d7 (by decide), ⟨⟨t11_10.edge, t11_10⟩, ⟨t11_7.edge, t11_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_11.edge))), trivial⟩, trivial⟩⟩, trivial⟩

end DFlat.Rules.Propagation
