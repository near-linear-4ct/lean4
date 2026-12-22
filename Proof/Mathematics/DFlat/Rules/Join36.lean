import DFlat.Rules.Close

namespace DFlat.Rules.Propagation
open Plane Rotation
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
variable {n e f : Nat} {M : Plane.Rotation n e f}
    {u v : Fin (n+1)} (h : M.Triangulated)

theorem glue1302 (active : Live h u v pc1302) :
    ∃ F, Glued h pc1302 u v F := by
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f40,h40⟩ := rule rule021_2 (active 40 (by decide +kernel)) rfl
  obtain ⟨f43,h43⟩ := rule rule023_1 (active 43 (by decide +kernel)) rfl
  have e16_3 : f16 3 = (f14 3) := (Frame.forced (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e18_4 : f18 4 = (f14 3) := (Frame.forced (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e40_3 : f40 3 = (f14 3) := (Frame.forced (side h40 false 1 2 3 rfl (by decide) (by decide) h40.source h40.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e16_4 : f16 4 = (f14 4) := (Frame.forced (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source e16_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e18_5 : f18 5 = (f14 4) := (Frame.forced (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e40_6 : f40 6 = (f14 4) := (Frame.forced (side h40 false 1 3 6 rfl (by decide) (by decide) h40.source e40_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e43_3 : f43 3 = (f18 3) := (Frame.forced (side h43 true 1 2 3 rfl (by decide) (by decide) h43.source h43.target) (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target)).trans rfl
  have d1 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d3 := interval h40 h14 3 3 e40_3 rfl 6 6 rfl rfl
  have d4 := interval h40 h40 4 4 rfl rfl 6 6 rfl rfl
  have d5 := interval h40 h40 5 5 rfl rfl 5 5 rfl rfl
  have d6 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d7 := interval h40 h40 7 7 rfl rfl 6 0 rfl rfl
  have d8 := interval h14 h14 1 1 h14.source h14.source 7 7 rfl rfl
  have d9 := interval h14 h40 2 2 h14.target h40.target 7 7 rfl rfl
  have d10 := interval h18 h18 3 3 rfl rfl 5 5 rfl rfl
  have d11 := interval h43 h43 4 4 rfl rfl 5 5 rfl rfl
  have d12 := interval h43 h43 5 5 rfl rfl 5 5 rfl rfl
  have d13 := interval h43 h43 6 6 rfl rfl 7 0 rfl rfl
  have t8_9 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t8_3 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t9_3 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t3_6 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t3_8 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t6_8 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t8_6 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source e16_4 rfl
  have t6_1 := transport h16 4 5 1 rfl (by decide) (by decide) e16_4 rfl h16.source
  have t1_8 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source e16_4
  have t8_10 := transport h18 1 3 2 rfl (by decide) (by decide) h18.source rfl h18.target
  have t9_8 := transport h18 2 1 3 rfl (by decide) (by decide) h18.target h18.source rfl
  have t10_9 := transport h18 3 2 1 rfl (by decide) (by decide) rfl h18.target h18.source
  have t3_2 := transport h18 4 6 5 rfl (by decide) (by decide) e18_4 rfl e18_5
  have t6_3 := transport h18 5 4 6 rfl (by decide) (by decide) e18_5 e18_4 rfl
  have t2_6 := transport h18 6 5 4 rfl (by decide) (by decide) rfl e18_5 e18_4
  have t9_7 := transport h40 2 7 5 rfl (by decide) (by decide) h40.target rfl rfl
  have t9_5 := transport h40 2 5 4 rfl (by decide) (by decide) h40.target rfl rfl
  have t9_4 := transport h40 2 4 3 rfl (by decide) (by decide) h40.target rfl e40_3
  have t3_9 := transport h40 3 2 4 rfl (by decide) (by decide) e40_3 h40.target rfl
  have t4_3 := transport h40 4 3 2 rfl (by decide) (by decide) rfl e40_3 h40.target
  have t4_9 := transport h40 4 2 5 rfl (by decide) (by decide) rfl h40.target rfl
  have t5_4 := transport h40 5 4 2 rfl (by decide) (by decide) rfl rfl h40.target
  have t5_9 := transport h40 5 2 7 rfl (by decide) (by decide) rfl h40.target rfl
  have t7_5 := transport h40 7 5 2 rfl (by decide) (by decide) rfl rfl h40.target
  have t8_12 := transport h43 1 5 4 rfl (by decide) (by decide) h43.source rfl rfl
  have t8_11 := transport h43 1 4 3 rfl (by decide) (by decide) h43.source rfl e43_3
  have t10_8 := transport h43 3 1 4 rfl (by decide) (by decide) e43_3 h43.source rfl
  have t10_11 := transport h43 3 4 6 rfl (by decide) (by decide) e43_3 rfl rfl
  have t11_13 := transport h43 4 6 3 rfl (by decide) (by decide) rfl rfl e43_3
  have t11_10 := transport h43 4 3 1 rfl (by decide) (by decide) rfl e43_3 h43.source
  have t11_8 := transport h43 4 1 5 rfl (by decide) (by decide) rfl h43.source rfl
  have t12_11 := transport h43 5 4 1 rfl (by decide) (by decide) rfl rfl h43.source
  have t13_10 := transport h43 6 3 4 rfl (by decide) (by decide) rfl e43_3 rfl
  have t8_1 := close7 h (show h.graph.degree u = 7 by omega) t8_12 t8_11 t8_10 t8_9 t8_3 t8_6
  refine ⟨(fun i => ([u, (f16 5), (f18 6), (f14 3), (f40 4), (f40 5), (f14 4), (f40 7), u, v, (f18 3), (f43 4), (f43 5), (f43 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t9_8.edge t8_1.edge d8 (by decide), ⟨⟨((t8_1.rotate h).rotate h).edge, ((t8_1.rotate h).rotate h)⟩, ⟨t1_8.edge, t1_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t9_3.edge t3_2.edge d3 (by decide), ⟨⟨t2_6.edge, t2_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t9_3.edge, ⟨⟨t3_2.edge, t3_2⟩, ⟨t3_6.edge, t3_6⟩, ⟨t3_8.edge, t3_8⟩, ⟨t3_9.edge, t3_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t9_4.edge, ⟨⟨t4_3.edge, t4_3⟩, ⟨t4_9.edge, t4_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t9_5.edge, ⟨⟨t5_4.edge, t5_4⟩, ⟨t5_9.edge, t5_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, two h t9_3.edge t3_6.edge d3 (by decide), ⟨⟨t6_1.edge, t6_1⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_3.edge, t6_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t9_7.edge, ⟨⟨t7_5.edge, t7_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, one h t9_8.edge, ⟨⟨t8_1.edge, t8_1⟩, ⟨t8_12.edge, t8_12⟩, ⟨t8_11.edge, t8_11⟩, ⟨t8_10.edge, t8_10⟩, ⟨t8_9.edge, t8_9⟩, ⟨t8_3.edge, t8_3⟩, ⟨t8_6.edge, t8_6⟩, trivial⟩⟩,
    ⟨d9, .self 2, ⟨⟨t9_7.edge, t9_7⟩, ⟨t9_5.edge, t9_5⟩, ⟨t9_4.edge, t9_4⟩, ⟨t9_3.edge, t9_3⟩, ⟨t9_8.edge, t9_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))), ⟨⟨t10_9.edge, t10_9⟩, ⟨t10_8.edge, t10_8⟩, ⟨t10_11.edge, t10_11⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t13_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, two h t9_8.edge t8_11.edge d8 (by decide), ⟨⟨t11_13.edge, t11_13⟩, ⟨t11_10.edge, t11_10⟩, ⟨t11_8.edge, t11_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_11.edge))), trivial⟩, trivial⟩⟩,
    ⟨d12, two h t9_8.edge t8_12.edge d8 (by decide), ⟨⟨t12_11.edge, t12_11⟩, ⟨(t8_1.rotate h).edge, (t8_1.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t8_1.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d13, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t13_10.edge))) d10 (by decide), ⟨⟨t13_10.edge, t13_10⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_13.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1304 (active : Live h u v pc1304) :
    ∃ F, Glued h pc1304 u v F := by
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f40,h40⟩ := rule rule021_2 (active 40 (by decide +kernel)) rfl
  obtain ⟨f43,h43⟩ := rule rule023_1 (active 43 (by decide +kernel)) rfl
  have e18_3 : f18 3 = (f15 3) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e43_3 : f43 3 = (f15 3) := (Frame.forced (side h43 true 1 2 3 rfl (by decide) (by decide) h43.source h43.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e43_4 : f43 4 = (f15 4) := (Frame.forced (side h43 false 3 1 4 rfl (by decide) (by decide) e43_3 h43.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e43_5 : f43 5 = (f15 5) := (Frame.forced (side h43 false 4 1 5 rfl (by decide) (by decide) e43_4 h43.source) (side h15 false 4 1 5 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e18_4 : f18 4 = (f16 3) := (Frame.forced (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e40_3 : f40 3 = (f16 3) := (Frame.forced (side h40 false 1 2 3 rfl (by decide) (by decide) h40.source h40.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e18_5 : f18 5 = (f16 4) := (Frame.forced (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4) (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e40_6 : f40 6 = (f16 4) := (Frame.forced (side h40 false 1 3 6 rfl (by decide) (by decide) h40.source e40_3) (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have d1 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d3 := interval h40 h16 3 3 e40_3 rfl 6 6 rfl rfl
  have d4 := interval h40 h40 4 4 rfl rfl 6 6 rfl rfl
  have d5 := interval h40 h40 5 5 rfl rfl 5 5 rfl rfl
  have d6 := interval h16 h40 4 6 rfl e40_6 5 5 rfl rfl
  have d7 := interval h40 h40 7 7 rfl rfl 6 0 rfl rfl
  have d8 := interval h15 h15 1 1 h15.source h15.source 7 7 rfl rfl
  have d9 := interval h15 h40 2 2 h15.target h40.target 7 7 rfl rfl
  have d10 := interval h15 h18 3 3 rfl e18_3 5 5 rfl rfl
  have d11 := interval h15 h43 4 4 rfl e43_4 5 5 rfl rfl
  have d12 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d13 := interval h43 h43 6 6 rfl rfl 7 0 rfl rfl
  have t8_12 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl rfl
  have t8_11 := transport h15 1 4 3 rfl (by decide) (by decide) h15.source rfl rfl
  have t8_10 := transport h15 1 3 2 rfl (by decide) (by decide) h15.source rfl h15.target
  have t9_8 := transport h15 2 1 3 rfl (by decide) (by decide) h15.target h15.source rfl
  have t10_9 := transport h15 3 2 1 rfl (by decide) (by decide) rfl h15.target h15.source
  have t10_8 := transport h15 3 1 4 rfl (by decide) (by decide) rfl h15.source rfl
  have t11_10 := transport h15 4 3 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t11_8 := transport h15 4 1 5 rfl (by decide) (by decide) rfl h15.source rfl
  have t12_11 := transport h15 5 4 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t8_9 := transport h16 1 2 3 rfl (by decide) (by decide) h16.source h16.target rfl
  have t8_3 := transport h16 1 3 4 rfl (by decide) (by decide) h16.source rfl rfl
  have t8_6 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source rfl rfl
  have t9_3 := transport h16 2 3 1 rfl (by decide) (by decide) h16.target rfl h16.source
  have t3_6 := transport h16 3 4 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t3_8 := transport h16 3 1 2 rfl (by decide) (by decide) rfl h16.source h16.target
  have t6_1 := transport h16 4 5 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t6_8 := transport h16 4 1 3 rfl (by decide) (by decide) rfl h16.source rfl
  have t1_8 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source rfl
  have t3_2 := transport h18 4 6 5 rfl (by decide) (by decide) e18_4 rfl e18_5
  have t6_3 := transport h18 5 4 6 rfl (by decide) (by decide) e18_5 e18_4 rfl
  have t2_6 := transport h18 6 5 4 rfl (by decide) (by decide) rfl e18_5 e18_4
  have t9_7 := transport h40 2 7 5 rfl (by decide) (by decide) h40.target rfl rfl
  have t9_5 := transport h40 2 5 4 rfl (by decide) (by decide) h40.target rfl rfl
  have t9_4 := transport h40 2 4 3 rfl (by decide) (by decide) h40.target rfl e40_3
  have t3_9 := transport h40 3 2 4 rfl (by decide) (by decide) e40_3 h40.target rfl
  have t4_3 := transport h40 4 3 2 rfl (by decide) (by decide) rfl e40_3 h40.target
  have t4_9 := transport h40 4 2 5 rfl (by decide) (by decide) rfl h40.target rfl
  have t5_4 := transport h40 5 4 2 rfl (by decide) (by decide) rfl rfl h40.target
  have t5_9 := transport h40 5 2 7 rfl (by decide) (by decide) rfl h40.target rfl
  have t7_5 := transport h40 7 5 2 rfl (by decide) (by decide) rfl rfl h40.target
  have t10_11 := transport h43 3 4 6 rfl (by decide) (by decide) e43_3 e43_4 rfl
  have t11_13 := transport h43 4 6 3 rfl (by decide) (by decide) e43_4 rfl e43_3
  have t13_10 := transport h43 6 3 4 rfl (by decide) (by decide) rfl e43_3 e43_4
  have t8_1 := close7 h (show h.graph.degree u = 7 by omega) t8_12 t8_11 t8_10 t8_9 t8_3 t8_6
  refine ⟨(fun i => ([u, (f16 5), (f18 6), (f16 3), (f40 4), (f40 5), (f16 4), (f40 7), u, v, (f15 3), (f15 4), (f15 5), (f43 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t9_8.edge t8_1.edge d8 (by decide), ⟨⟨((t8_1.rotate h).rotate h).edge, ((t8_1.rotate h).rotate h)⟩, ⟨t1_8.edge, t1_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t9_3.edge t3_2.edge d3 (by decide), ⟨⟨t2_6.edge, t2_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t9_3.edge, ⟨⟨t3_2.edge, t3_2⟩, ⟨t3_6.edge, t3_6⟩, ⟨t3_8.edge, t3_8⟩, ⟨t3_9.edge, t3_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t9_4.edge, ⟨⟨t4_3.edge, t4_3⟩, ⟨t4_9.edge, t4_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t9_5.edge, ⟨⟨t5_4.edge, t5_4⟩, ⟨t5_9.edge, t5_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, two h t9_3.edge t3_6.edge d3 (by decide), ⟨⟨t6_1.edge, t6_1⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_3.edge, t6_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t9_7.edge, ⟨⟨t7_5.edge, t7_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, one h t9_8.edge, ⟨⟨t8_1.edge, t8_1⟩, ⟨t8_12.edge, t8_12⟩, ⟨t8_11.edge, t8_11⟩, ⟨t8_10.edge, t8_10⟩, ⟨t8_9.edge, t8_9⟩, ⟨t8_3.edge, t8_3⟩, ⟨t8_6.edge, t8_6⟩, trivial⟩⟩,
    ⟨d9, .self 2, ⟨⟨t9_7.edge, t9_7⟩, ⟨t9_5.edge, t9_5⟩, ⟨t9_4.edge, t9_4⟩, ⟨t9_3.edge, t9_3⟩, ⟨t9_8.edge, t9_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))), ⟨⟨t10_9.edge, t10_9⟩, ⟨t10_8.edge, t10_8⟩, ⟨t10_11.edge, t10_11⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t13_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, two h t9_8.edge t8_11.edge d8 (by decide), ⟨⟨t11_13.edge, t11_13⟩, ⟨t11_10.edge, t11_10⟩, ⟨t11_8.edge, t11_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_11.edge))), trivial⟩, trivial⟩⟩,
    ⟨d12, two h t9_8.edge t8_12.edge d8 (by decide), ⟨⟨t12_11.edge, t12_11⟩, ⟨(t8_1.rotate h).edge, (t8_1.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t8_1.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d13, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t13_10.edge))) d10 (by decide), ⟨⟨t13_10.edge, t13_10⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_13.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1323 (active : Live h u v pc1323) :
    ∃ F, Glued h pc1323 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f44,h44⟩ := rule rule023_2 (active 44 (by decide +kernel)) rfl
  have e15_3 : f15 3 = (f13 3) := (Frame.forced (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e15_4 : f15 4 = (f13 4) := (Frame.forced (side h15 false 3 1 4 rfl (by decide) (by decide) e15_3 h15.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e16_3 : f16 3 = (f14 3) := (Frame.forced (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e44_3 : f44 3 = (f14 3) := (Frame.forced (side h44 false 1 2 3 rfl (by decide) (by decide) h44.source h44.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e16_4 : f16 4 = (f14 4) := (Frame.forced (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source e16_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e44_4 : f44 4 = (f14 4) := (Frame.forced (side h44 false 1 3 4 rfl (by decide) (by decide) h44.source e44_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e44_5 : f44 5 = (f16 5) := (Frame.forced (side h44 false 1 4 5 rfl (by decide) (by decide) h44.source e44_4) (side h16 false 1 4 5 rfl (by decide) (by decide) h16.source e16_4)).trans rfl
  have d1 := interval h13 h13 3 3 rfl rfl 5 6 rfl rfl
  have d2 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d4 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d5 := interval h13 h13 2 2 h13.target h13.target 7 0 rfl rfl
  have d6 := interval h14 h44 3 3 rfl e44_3 5 5 rfl rfl
  have d7 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d8 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d9 := interval h44 h44 6 6 rfl rfl 7 0 rfl rfl
  have t4_2 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t4_1 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t5_4 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t1_5 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t1_4 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t2_1 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t4_5 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t4_6 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t5_6 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t6_7 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t6_4 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t7_4 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t4_3 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl e15_4
  have t2_4 := transport h15 4 1 5 rfl (by decide) (by decide) e15_4 h15.source rfl
  have t3_2 := transport h15 5 4 1 rfl (by decide) (by decide) rfl e15_4 h15.source
  have t4_7 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source e16_4 rfl
  have t7_8 := transport h16 4 5 1 rfl (by decide) (by decide) e16_4 rfl h16.source
  have t8_4 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source e16_4
  have t6_9 := transport h44 3 6 4 rfl (by decide) (by decide) e44_3 rfl e44_4
  have t7_6 := transport h44 4 3 6 rfl (by decide) (by decide) e44_4 e44_3 rfl
  have t9_7 := transport h44 6 4 3 rfl (by decide) (by decide) rfl e44_4 e44_3
  have t4_8 := close7 h (show h.graph.degree u = 7 by omega) t4_3 t4_2 t4_1 t4_5 t4_6 t4_7
  refine ⟨(fun i => ([u, (f13 3), (f13 4), (f15 5), u, v, (f14 3), (f14 4), (f16 5), (f44 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), ⟨⟨t1_5.edge, t1_5⟩, ⟨t1_4.edge, t1_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t5_4.edge t4_2.edge d4 (by decide), ⟨⟨t2_1.edge, t2_1⟩, ⟨t2_4.edge, t2_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t5_4.edge t4_3.edge d4 (by decide), ⟨⟨t3_2.edge, t3_2⟩, ⟨(t4_8.rotate h).edge, (t4_8.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t4_8.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t5_4.edge, ⟨⟨t4_3.edge, t4_3⟩, ⟨t4_2.edge, t4_2⟩, ⟨t4_1.edge, t4_1⟩, ⟨t4_5.edge, t4_5⟩, ⟨t4_6.edge, t4_6⟩, ⟨t4_7.edge, t4_7⟩, ⟨t4_8.edge, t4_8⟩, trivial⟩⟩,
    ⟨d5, .self 2, ⟨⟨t5_6.edge, t5_6⟩, ⟨t5_4.edge, t5_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t5_6.edge, ⟨⟨t6_9.edge, t6_9⟩, ⟨t6_7.edge, t6_7⟩, ⟨t6_4.edge, t6_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, two h t5_6.edge t6_7.edge d6 (by decide), ⟨⟨t7_8.edge, t7_8⟩, ⟨t7_4.edge, t7_4⟩, ⟨t7_6.edge, t7_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t5_4.edge t4_8.edge d4 (by decide), ⟨⟨((t4_8.rotate h).rotate h).edge, ((t4_8.rotate h).rotate h)⟩, ⟨t8_4.edge, t8_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t5_6.edge t6_9.edge d6 (by decide), ⟨⟨t9_7.edge, t9_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_9.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1331 (active : Live h u v pc1331) :
    ∃ F, Glued h pc1331 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f44,h44⟩ := rule rule023_2 (active 44 (by decide +kernel)) rfl
  have e15_3 : f15 3 = (f13 3) := (Frame.forced (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e17_4 : f17 4 = (f13 3) := (Frame.forced (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e15_4 : f15 4 = (f13 4) := (Frame.forced (side h15 false 3 1 4 rfl (by decide) (by decide) e15_3 h15.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e17_5 : f17 5 = (f13 4) := (Frame.forced (side h17 false 4 1 5 rfl (by decide) (by decide) e17_4 h17.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e17_3 : f17 3 = (f14 3) := (Frame.forced (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e44_3 : f44 3 = (f14 3) := (Frame.forced (side h44 false 1 2 3 rfl (by decide) (by decide) h44.source h44.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e44_4 : f44 4 = (f14 4) := (Frame.forced (side h44 false 1 3 4 rfl (by decide) (by decide) h44.source e44_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have d1 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h13 h13 3 3 rfl rfl 5 6 rfl rfl
  have d3 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d4 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have d5 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d6 := interval h13 h13 2 2 h13.target h13.target 7 0 rfl rfl
  have d7 := interval h14 h17 3 3 rfl e17_3 5 5 rfl rfl
  have d8 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d9 := interval h44 h44 5 5 rfl rfl 5 5 rfl rfl
  have d10 := interval h44 h44 6 6 rfl rfl 7 0 rfl rfl
  have t5_3 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t5_2 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t6_5 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t2_6 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t2_5 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t3_2 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t5_6 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t5_7 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t6_7 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t7_8 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t7_5 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t8_5 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t5_1 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl e15_4
  have t3_5 := transport h15 4 1 5 rfl (by decide) (by decide) e15_4 h15.source rfl
  have t1_3 := transport h15 5 4 1 rfl (by decide) (by decide) rfl e15_4 h15.source
  have t2_3 := transport h17 4 5 6 rfl (by decide) (by decide) e17_4 e17_5 rfl
  have t3_4 := transport h17 5 6 4 rfl (by decide) (by decide) e17_5 rfl e17_4
  have t4_2 := transport h17 6 4 5 rfl (by decide) (by decide) rfl e17_4 e17_5
  have t5_8 := transport h44 1 4 5 rfl (by decide) (by decide) h44.source e44_4 rfl
  have t7_10 := transport h44 3 6 4 rfl (by decide) (by decide) e44_3 rfl e44_4
  have t8_9 := transport h44 4 5 1 rfl (by decide) (by decide) e44_4 rfl h44.source
  have t8_7 := transport h44 4 3 6 rfl (by decide) (by decide) e44_4 e44_3 rfl
  have t9_5 := transport h44 5 1 4 rfl (by decide) (by decide) rfl h44.source e44_4
  have t10_8 := transport h44 6 4 3 rfl (by decide) (by decide) rfl e44_4 e44_3
  have t5_9 := close7 h (show h.graph.degree u = 7 by omega) t5_1 t5_3 t5_2 t5_6 t5_7 t5_8
  refine ⟨(fun i => ([u, (f15 5), (f13 3), (f13 4), (f17 6), u, v, (f14 3), (f14 4), (f44 5), (f44 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t6_5.edge t5_1.edge d5 (by decide), ⟨⟨t1_3.edge, t1_3⟩, ⟨(t5_9.rotate h).edge, (t5_9.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t5_9.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_6.edge))), ⟨⟨t2_6.edge, t2_6⟩, ⟨t2_5.edge, t2_5⟩, ⟨t2_3.edge, t2_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t6_5.edge t5_3.edge d5 (by decide), ⟨⟨t3_4.edge, t3_4⟩, ⟨t3_2.edge, t3_2⟩, ⟨t3_5.edge, t3_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_6.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_2.edge))) d2 (by decide), ⟨⟨t4_2.edge, t4_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t6_5.edge, ⟨⟨t5_1.edge, t5_1⟩, ⟨t5_3.edge, t5_3⟩, ⟨t5_2.edge, t5_2⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_7.edge, t5_7⟩, ⟨t5_8.edge, t5_8⟩, ⟨t5_9.edge, t5_9⟩, trivial⟩⟩,
    ⟨d6, .self 2, ⟨⟨t6_7.edge, t6_7⟩, ⟨t6_5.edge, t6_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t6_7.edge, ⟨⟨t7_10.edge, t7_10⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_5.edge, t7_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t6_7.edge t7_8.edge d7 (by decide), ⟨⟨t8_9.edge, t8_9⟩, ⟨t8_5.edge, t8_5⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t6_5.edge t5_9.edge d5 (by decide), ⟨⟨((t5_9.rotate h).rotate h).edge, ((t5_9.rotate h).rotate h)⟩, ⟨t9_5.edge, t9_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t6_7.edge t7_10.edge d7 (by decide), ⟨⟨t10_8.edge, t10_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1335 (active : Live h u v pc1335) :
    ∃ F, Glued h pc1335 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f44,h44⟩ := rule rule023_2 (active 44 (by decide +kernel)) rfl
  have e17_4 : f17 4 = (f13 3) := (Frame.forced (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e17_5 : f17 5 = (f13 4) := (Frame.forced (side h17 false 4 1 5 rfl (by decide) (by decide) e17_4 h17.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e16_3 : f16 3 = (f14 3) := (Frame.forced (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e17_3 : f17 3 = (f14 3) := (Frame.forced (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e44_3 : f44 3 = (f14 3) := (Frame.forced (side h44 false 1 2 3 rfl (by decide) (by decide) h44.source h44.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e16_4 : f16 4 = (f14 4) := (Frame.forced (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source e16_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e44_4 : f44 4 = (f14 4) := (Frame.forced (side h44 false 1 3 4 rfl (by decide) (by decide) h44.source e44_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e44_5 : f44 5 = (f16 5) := (Frame.forced (side h44 false 1 4 5 rfl (by decide) (by decide) h44.source e44_4) (side h16 false 1 4 5 rfl (by decide) (by decide) h16.source e16_4)).trans rfl
  have d1 := interval h13 h13 3 3 rfl rfl 5 6 rfl rfl
  have d2 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have d4 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d5 := interval h13 h13 2 2 h13.target h13.target 7 0 rfl rfl
  have d6 := interval h14 h17 3 3 rfl e17_3 5 5 rfl rfl
  have d7 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d8 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d9 := interval h44 h44 6 6 rfl rfl 7 0 rfl rfl
  have t4_2 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t4_1 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t5_4 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t1_5 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t1_4 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t2_1 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t4_5 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t4_6 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t5_6 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t6_7 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t6_4 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t7_4 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t4_7 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source e16_4 rfl
  have t7_8 := transport h16 4 5 1 rfl (by decide) (by decide) e16_4 rfl h16.source
  have t8_4 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source e16_4
  have t1_2 := transport h17 4 5 6 rfl (by decide) (by decide) e17_4 e17_5 rfl
  have t2_3 := transport h17 5 6 4 rfl (by decide) (by decide) e17_5 rfl e17_4
  have t3_1 := transport h17 6 4 5 rfl (by decide) (by decide) rfl e17_4 e17_5
  have t6_9 := transport h44 3 6 4 rfl (by decide) (by decide) e44_3 rfl e44_4
  have t7_6 := transport h44 4 3 6 rfl (by decide) (by decide) e44_4 e44_3 rfl
  have t9_7 := transport h44 6 4 3 rfl (by decide) (by decide) rfl e44_4 e44_3
  refine ⟨(fun i => ([u, (f13 3), (f13 4), (f17 6), u, v, (f14 3), (f14 4), (f16 5), (f44 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), ⟨⟨t1_5.edge, t1_5⟩, ⟨t1_4.edge, t1_4⟩, ⟨t1_2.edge, t1_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t5_4.edge t4_2.edge d4 (by decide), ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_1.edge, t2_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))) d1 (by decide), ⟨⟨t3_1.edge, t3_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t5_4.edge, ⟨⟨t4_2.edge, t4_2⟩, ⟨t4_1.edge, t4_1⟩, ⟨t4_5.edge, t4_5⟩, ⟨t4_6.edge, t4_6⟩, ⟨t4_7.edge, t4_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, .self 2, ⟨⟨t5_6.edge, t5_6⟩, ⟨t5_4.edge, t5_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t5_6.edge, ⟨⟨t6_9.edge, t6_9⟩, ⟨t6_7.edge, t6_7⟩, ⟨t6_4.edge, t6_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, two h t5_6.edge t6_7.edge d6 (by decide), ⟨⟨t7_8.edge, t7_8⟩, ⟨t7_4.edge, t7_4⟩, ⟨t7_6.edge, t7_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t5_4.edge ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_4.edge))) d4 (by decide), ⟨⟨t8_4.edge, t8_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t5_6.edge t6_9.edge d6 (by decide), ⟨⟨t9_7.edge, t9_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_9.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1337 (active : Live h u v pc1337) :
    ∃ F, Glued h pc1337 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f44,h44⟩ := rule rule023_2 (active 44 (by decide +kernel)) rfl
  have e15_3 : f15 3 = (f13 3) := (Frame.forced (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e17_4 : f17 4 = (f13 3) := (Frame.forced (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e15_4 : f15 4 = (f13 4) := (Frame.forced (side h15 false 3 1 4 rfl (by decide) (by decide) e15_3 h15.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e17_5 : f17 5 = (f13 4) := (Frame.forced (side h17 false 4 1 5 rfl (by decide) (by decide) e17_4 h17.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e17_3 : f17 3 = (f16 3) := (Frame.forced (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e44_3 : f44 3 = (f16 3) := (Frame.forced (side h44 false 1 2 3 rfl (by decide) (by decide) h44.source h44.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e44_4 : f44 4 = (f16 4) := (Frame.forced (side h44 false 1 3 4 rfl (by decide) (by decide) h44.source e44_3) (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e44_5 : f44 5 = (f16 5) := (Frame.forced (side h44 false 1 4 5 rfl (by decide) (by decide) h44.source e44_4) (side h16 false 1 4 5 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have d1 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h13 h13 3 3 rfl rfl 5 6 rfl rfl
  have d3 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d4 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have d5 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d6 := interval h13 h13 2 2 h13.target h13.target 7 0 rfl rfl
  have d7 := interval h16 h17 3 3 rfl e17_3 5 5 rfl rfl
  have d8 := interval h16 h44 4 4 rfl e44_4 5 5 rfl rfl
  have d9 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d10 := interval h44 h44 6 6 rfl rfl 7 0 rfl rfl
  have t5_3 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t5_2 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t6_5 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t2_6 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t2_5 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t3_2 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t5_1 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl e15_4
  have t3_5 := transport h15 4 1 5 rfl (by decide) (by decide) e15_4 h15.source rfl
  have t1_3 := transport h15 5 4 1 rfl (by decide) (by decide) rfl e15_4 h15.source
  have t5_6 := transport h16 1 2 3 rfl (by decide) (by decide) h16.source h16.target rfl
  have t5_7 := transport h16 1 3 4 rfl (by decide) (by decide) h16.source rfl rfl
  have t5_8 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source rfl rfl
  have t6_7 := transport h16 2 3 1 rfl (by decide) (by decide) h16.target rfl h16.source
  have t7_8 := transport h16 3 4 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t7_5 := transport h16 3 1 2 rfl (by decide) (by decide) rfl h16.source h16.target
  have t8_9 := transport h16 4 5 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t8_5 := transport h16 4 1 3 rfl (by decide) (by decide) rfl h16.source rfl
  have t9_5 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source rfl
  have t2_3 := transport h17 4 5 6 rfl (by decide) (by decide) e17_4 e17_5 rfl
  have t3_4 := transport h17 5 6 4 rfl (by decide) (by decide) e17_5 rfl e17_4
  have t4_2 := transport h17 6 4 5 rfl (by decide) (by decide) rfl e17_4 e17_5
  have t7_10 := transport h44 3 6 4 rfl (by decide) (by decide) e44_3 rfl e44_4
  have t8_7 := transport h44 4 3 6 rfl (by decide) (by decide) e44_4 e44_3 rfl
  have t10_8 := transport h44 6 4 3 rfl (by decide) (by decide) rfl e44_4 e44_3
  have t5_9 := close7 h (show h.graph.degree u = 7 by omega) t5_1 t5_3 t5_2 t5_6 t5_7 t5_8
  refine ⟨(fun i => ([u, (f15 5), (f13 3), (f13 4), (f17 6), u, v, (f16 3), (f16 4), (f16 5), (f44 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t6_5.edge t5_1.edge d5 (by decide), ⟨⟨t1_3.edge, t1_3⟩, ⟨(t5_9.rotate h).edge, (t5_9.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t5_9.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_6.edge))), ⟨⟨t2_6.edge, t2_6⟩, ⟨t2_5.edge, t2_5⟩, ⟨t2_3.edge, t2_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t6_5.edge t5_3.edge d5 (by decide), ⟨⟨t3_4.edge, t3_4⟩, ⟨t3_2.edge, t3_2⟩, ⟨t3_5.edge, t3_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_6.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_2.edge))) d2 (by decide), ⟨⟨t4_2.edge, t4_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t6_5.edge, ⟨⟨t5_1.edge, t5_1⟩, ⟨t5_3.edge, t5_3⟩, ⟨t5_2.edge, t5_2⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_7.edge, t5_7⟩, ⟨t5_8.edge, t5_8⟩, ⟨t5_9.edge, t5_9⟩, trivial⟩⟩,
    ⟨d6, .self 2, ⟨⟨t6_7.edge, t6_7⟩, ⟨t6_5.edge, t6_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t6_7.edge, ⟨⟨t7_10.edge, t7_10⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_5.edge, t7_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t6_7.edge t7_8.edge d7 (by decide), ⟨⟨t8_9.edge, t8_9⟩, ⟨t8_5.edge, t8_5⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t6_5.edge t5_9.edge d5 (by decide), ⟨⟨((t5_9.rotate h).rotate h).edge, ((t5_9.rotate h).rotate h)⟩, ⟨t9_5.edge, t9_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t6_7.edge t7_10.edge d7 (by decide), ⟨⟨t10_8.edge, t10_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

end DFlat.Rules.Propagation
