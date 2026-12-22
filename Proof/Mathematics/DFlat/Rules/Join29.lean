import DFlat.Rules.Close

namespace DFlat.Rules.Propagation
open Plane Rotation
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
variable {n e f : Nat} {M : Plane.Rotation n e f}
    {u v : Fin (n+1)} (h : M.Triangulated)

theorem glue1082 (active : Live h u v pc1082) :
    ∃ F, Glued h pc1082 u v F := by
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f40,h40⟩ := rule rule021_2 (active 40 (by decide +kernel)) rfl
  have e16_3 : f16 3 = (f14 3) := (Frame.forced (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e18_4 : f18 4 = (f14 3) := (Frame.forced (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e40_3 : f40 3 = (f14 3) := (Frame.forced (side h40 false 1 2 3 rfl (by decide) (by decide) h40.source h40.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e16_4 : f16 4 = (f14 4) := (Frame.forced (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source e16_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e18_5 : f18 5 = (f14 4) := (Frame.forced (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e40_6 : f40 6 = (f14 4) := (Frame.forced (side h40 false 1 3 6 rfl (by decide) (by decide) h40.source e40_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e18_3 : f18 3 = (f15 3) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have d1 := interval h15 h15 4 4 rfl rfl 5 6 rfl rfl
  have d2 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d3 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d4 := interval h15 h18 3 3 rfl e18_3 5 5 rfl rfl
  have d5 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d6 := interval h14 h14 1 1 h14.source h14.source 7 7 rfl rfl
  have d7 := interval h14 h40 2 2 h14.target h40.target 7 7 rfl rfl
  have d8 := interval h40 h14 3 3 e40_3 rfl 6 6 rfl rfl
  have d9 := interval h40 h40 4 4 rfl rfl 6 6 rfl rfl
  have d10 := interval h40 h40 5 5 rfl rfl 5 5 rfl rfl
  have d11 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d12 := interval h40 h40 7 7 rfl rfl 6 0 rfl rfl
  have t6_7 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t6_8 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t7_8 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t8_11 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t8_6 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t11_6 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t6_2 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl rfl
  have t6_1 := transport h15 1 4 3 rfl (by decide) (by decide) h15.source rfl rfl
  have t6_4 := transport h15 1 3 2 rfl (by decide) (by decide) h15.source rfl h15.target
  have t7_6 := transport h15 2 1 3 rfl (by decide) (by decide) h15.target h15.source rfl
  have t4_7 := transport h15 3 2 1 rfl (by decide) (by decide) rfl h15.target h15.source
  have t4_6 := transport h15 3 1 4 rfl (by decide) (by decide) rfl h15.source rfl
  have t1_4 := transport h15 4 3 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t1_6 := transport h15 4 1 5 rfl (by decide) (by decide) rfl h15.source rfl
  have t2_1 := transport h15 5 4 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t6_11 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source e16_4 rfl
  have t11_3 := transport h16 4 5 1 rfl (by decide) (by decide) e16_4 rfl h16.source
  have t3_6 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source e16_4
  have t8_5 := transport h18 4 6 5 rfl (by decide) (by decide) e18_4 rfl e18_5
  have t11_8 := transport h18 5 4 6 rfl (by decide) (by decide) e18_5 e18_4 rfl
  have t5_11 := transport h18 6 5 4 rfl (by decide) (by decide) rfl e18_5 e18_4
  have t7_12 := transport h40 2 7 5 rfl (by decide) (by decide) h40.target rfl rfl
  have t7_10 := transport h40 2 5 4 rfl (by decide) (by decide) h40.target rfl rfl
  have t7_9 := transport h40 2 4 3 rfl (by decide) (by decide) h40.target rfl e40_3
  have t8_7 := transport h40 3 2 4 rfl (by decide) (by decide) e40_3 h40.target rfl
  have t9_8 := transport h40 4 3 2 rfl (by decide) (by decide) rfl e40_3 h40.target
  have t9_7 := transport h40 4 2 5 rfl (by decide) (by decide) rfl h40.target rfl
  have t10_9 := transport h40 5 4 2 rfl (by decide) (by decide) rfl rfl h40.target
  have t10_7 := transport h40 5 2 7 rfl (by decide) (by decide) rfl h40.target rfl
  have t12_10 := transport h40 7 5 2 rfl (by decide) (by decide) rfl rfl h40.target
  have t6_3 := close7 h (show h.graph.degree u = 7 by omega) t6_2 t6_1 t6_4 t6_7 t6_8 t6_11
  refine ⟨(fun i => ([u, (f15 4), (f15 5), (f16 5), (f15 3), (f18 6), u, v, (f14 3), (f40 4), (f40 5), (f14 4), (f40 7)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t7_6.edge t6_1.edge d6 (by decide), ⟨⟨t1_4.edge, t1_4⟩, ⟨t1_6.edge, t1_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t7_6.edge t6_2.edge d6 (by decide), ⟨⟨t2_1.edge, t2_1⟩, ⟨(t6_3.rotate h).edge, (t6_3.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t6_3.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t7_6.edge t6_3.edge d6 (by decide), ⟨⟨((t6_3.rotate h).rotate h).edge, ((t6_3.rotate h).rotate h)⟩, ⟨t3_6.edge, t3_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_7.edge))), ⟨⟨t4_7.edge, t4_7⟩, ⟨t4_6.edge, t4_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t7_8.edge t8_5.edge d8 (by decide), ⟨⟨t5_11.edge, t5_11⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t7_6.edge, ⟨⟨t6_2.edge, t6_2⟩, ⟨t6_1.edge, t6_1⟩, ⟨t6_4.edge, t6_4⟩, ⟨t6_7.edge, t6_7⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_11.edge, t6_11⟩, ⟨t6_3.edge, t6_3⟩, trivial⟩⟩,
    ⟨d7, .self 2, ⟨⟨t7_12.edge, t7_12⟩, ⟨t7_10.edge, t7_10⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_6.edge, t7_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, one h t7_8.edge, ⟨⟨t8_5.edge, t8_5⟩, ⟨t8_11.edge, t8_11⟩, ⟨t8_6.edge, t8_6⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, one h t7_9.edge, ⟨⟨t9_8.edge, t9_8⟩, ⟨t9_7.edge, t9_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, one h t7_10.edge, ⟨⟨t10_9.edge, t10_9⟩, ⟨t10_7.edge, t10_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, two h t7_8.edge t8_11.edge d8 (by decide), ⟨⟨t11_3.edge, t11_3⟩, ⟨t11_6.edge, t11_6⟩, ⟨t11_8.edge, t11_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_11.edge))), trivial⟩, trivial⟩⟩,
    ⟨d12, one h t7_12.edge, ⟨⟨t12_10.edge, t12_10⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_12.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1091 (active : Live h u v pc1091) :
    ∃ F, Glued h pc1091 u v F := by
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f25,h25⟩ := rule rule014_1 (active 25 (by decide +kernel)) rfl
  obtain ⟨f40,h40⟩ := rule rule021_2 (active 40 (by decide +kernel)) rfl
  have e16_3 : f16 3 = (f14 3) := (Frame.forced (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e40_3 : f40 3 = (f14 3) := (Frame.forced (side h40 false 1 2 3 rfl (by decide) (by decide) h40.source h40.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e16_4 : f16 4 = (f14 4) := (Frame.forced (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source e16_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e40_6 : f40 6 = (f14 4) := (Frame.forced (side h40 false 1 3 6 rfl (by decide) (by decide) h40.source e40_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e25_3 : f25 3 = (f15 3) := (Frame.forced (side h25 true 1 2 3 rfl (by decide) (by decide) h25.source h25.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e25_4 : f25 4 = (f15 4) := (Frame.forced (side h25 false 3 1 4 rfl (by decide) (by decide) e25_3 h25.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e25_5 : f25 5 = (f15 5) := (Frame.forced (side h25 false 4 1 5 rfl (by decide) (by decide) e25_4 h25.source) (side h15 false 4 1 5 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e25_6 : f25 6 = (f16 5) := (align h25 h16 4 3 6 5 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h14.source ▸ h14.exact 1 7 rfl rfl (by decide))).trans rfl
  have d1 := interval h25 h15 3 3 e25_3 rfl 6 6 rfl rfl
  have d2 := interval h25 h15 4 4 e25_4 rfl 6 6 rfl rfl
  have d3 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d4 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d5 := interval h25 h25 7 7 rfl rfl 6 0 rfl rfl
  have d6 := interval h14 h14 1 1 h14.source h14.source 7 7 rfl rfl
  have d7 := interval h14 h40 2 2 h14.target h40.target 7 7 rfl rfl
  have d8 := interval h40 h14 3 3 e40_3 rfl 6 6 rfl rfl
  have d9 := interval h40 h40 4 4 rfl rfl 6 6 rfl rfl
  have d10 := interval h40 h40 5 5 rfl rfl 5 5 rfl rfl
  have d11 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d12 := interval h40 h40 7 7 rfl rfl 6 0 rfl rfl
  have t6_7 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t6_8 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t7_8 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t8_11 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t8_6 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t11_6 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t6_3 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl rfl
  have t6_2 := transport h15 1 4 3 rfl (by decide) (by decide) h15.source rfl rfl
  have t6_1 := transport h15 1 3 2 rfl (by decide) (by decide) h15.source rfl h15.target
  have t7_6 := transport h15 2 1 3 rfl (by decide) (by decide) h15.target h15.source rfl
  have t1_7 := transport h15 3 2 1 rfl (by decide) (by decide) rfl h15.target h15.source
  have t1_6 := transport h15 3 1 4 rfl (by decide) (by decide) rfl h15.source rfl
  have t2_1 := transport h15 4 3 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t2_6 := transport h15 4 1 5 rfl (by decide) (by decide) rfl h15.source rfl
  have t3_2 := transport h15 5 4 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t6_11 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source e16_4 rfl
  have t11_4 := transport h16 4 5 1 rfl (by decide) (by decide) e16_4 rfl h16.source
  have t4_6 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source e16_4
  have t6_4 := transport h25 1 6 5 rfl (by decide) (by decide) h25.source e25_6 e25_5
  have t1_2 := transport h25 3 4 7 rfl (by decide) (by decide) e25_3 e25_4 rfl
  have t2_5 := transport h25 4 7 3 rfl (by decide) (by decide) e25_4 rfl e25_3
  have t3_6 := transport h25 5 1 6 rfl (by decide) (by decide) e25_5 h25.source e25_6
  have t4_3 := transport h25 6 5 1 rfl (by decide) (by decide) e25_6 e25_5 h25.source
  have t5_1 := transport h25 7 3 4 rfl (by decide) (by decide) rfl e25_3 e25_4
  have t7_12 := transport h40 2 7 5 rfl (by decide) (by decide) h40.target rfl rfl
  have t7_10 := transport h40 2 5 4 rfl (by decide) (by decide) h40.target rfl rfl
  have t7_9 := transport h40 2 4 3 rfl (by decide) (by decide) h40.target rfl e40_3
  have t8_7 := transport h40 3 2 4 rfl (by decide) (by decide) e40_3 h40.target rfl
  have t9_8 := transport h40 4 3 2 rfl (by decide) (by decide) rfl e40_3 h40.target
  have t9_7 := transport h40 4 2 5 rfl (by decide) (by decide) rfl h40.target rfl
  have t10_9 := transport h40 5 4 2 rfl (by decide) (by decide) rfl rfl h40.target
  have t10_7 := transport h40 5 2 7 rfl (by decide) (by decide) rfl h40.target rfl
  have t12_10 := transport h40 7 5 2 rfl (by decide) (by decide) rfl rfl h40.target
  refine ⟨(fun i => ([u, (f15 3), (f15 4), (f15 5), (f16 5), (f25 7), u, v, (f14 3), (f40 4), (f40 5), (f14 4), (f40 7)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_7.edge))), ⟨⟨t1_7.edge, t1_7⟩, ⟨t1_6.edge, t1_6⟩, ⟨t1_2.edge, t1_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t7_6.edge t6_2.edge d6 (by decide), ⟨⟨t2_5.edge, t2_5⟩, ⟨t2_1.edge, t2_1⟩, ⟨t2_6.edge, t2_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t7_6.edge t6_3.edge d6 (by decide), ⟨⟨t3_2.edge, t3_2⟩, ⟨t3_6.edge, t3_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t7_6.edge t6_4.edge d6 (by decide), ⟨⟨t4_3.edge, t4_3⟩, ⟨t4_6.edge, t4_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_7.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_1.edge))) d1 (by decide), ⟨⟨t5_1.edge, t5_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t7_6.edge, ⟨⟨t6_4.edge, t6_4⟩, ⟨t6_3.edge, t6_3⟩, ⟨t6_2.edge, t6_2⟩, ⟨t6_1.edge, t6_1⟩, ⟨t6_7.edge, t6_7⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_11.edge, t6_11⟩, trivial⟩⟩,
    ⟨d7, .self 2, ⟨⟨t7_12.edge, t7_12⟩, ⟨t7_10.edge, t7_10⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_6.edge, t7_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, one h t7_8.edge, ⟨⟨t8_11.edge, t8_11⟩, ⟨t8_6.edge, t8_6⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, one h t7_9.edge, ⟨⟨t9_8.edge, t9_8⟩, ⟨t9_7.edge, t9_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, one h t7_10.edge, ⟨⟨t10_9.edge, t10_9⟩, ⟨t10_7.edge, t10_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, two h t7_8.edge t8_11.edge d8 (by decide), ⟨⟨t11_4.edge, t11_4⟩, ⟨t11_6.edge, t11_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_11.edge))), trivial⟩, trivial⟩⟩,
    ⟨d12, one h t7_12.edge, ⟨⟨t12_10.edge, t12_10⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_12.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1099 (active : Live h u v pc1099) :
    ∃ F, Glued h pc1099 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f29,h29⟩ := rule rule016_1 (active 29 (by decide +kernel)) rfl
  obtain ⟨f40,h40⟩ := rule rule021_2 (active 40 (by decide +kernel)) rfl
  have e15_3 : f15 3 = (f13 3) := (Frame.forced (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e29_3 : f29 3 = (f13 3) := (Frame.forced (side h29 true 1 2 3 rfl (by decide) (by decide) h29.source h29.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e15_4 : f15 4 = (f13 4) := (Frame.forced (side h15 false 3 1 4 rfl (by decide) (by decide) e15_3 h15.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e29_4 : f29 4 = (f13 4) := (Frame.forced (side h29 false 3 1 4 rfl (by decide) (by decide) e29_3 h29.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e40_3 : f40 3 = (f14 3) := (Frame.forced (side h40 false 1 2 3 rfl (by decide) (by decide) h40.source h40.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e40_6 : f40 6 = (f14 4) := (Frame.forced (side h40 false 1 3 6 rfl (by decide) (by decide) h40.source e40_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e29_5 : f29 5 = (f15 5) := (Frame.forced (side h29 true 1 4 5 rfl (by decide) (by decide) h29.source e29_4) (side h15 true 1 4 5 rfl (by decide) (by decide) h15.source e15_4)).trans rfl
  have e29_7 : f29 7 = (f14 4) := (align h29 h14 5 2 7 4 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h13.source ▸ h13.exact 1 7 rfl rfl (by decide))).trans rfl
  have d1 := interval h29 h13 3 3 e29_3 rfl 6 6 rfl rfl
  have d2 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d4 := interval h29 h29 6 6 rfl rfl 6 6 rfl rfl
  have d5 := interval h29 h29 8 8 rfl rfl 7 0 rfl rfl
  have d6 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d7 := interval h13 h40 2 2 h13.target h40.target 7 7 rfl rfl
  have d8 := interval h40 h14 3 3 e40_3 rfl 6 6 rfl rfl
  have d9 := interval h40 h40 4 4 rfl rfl 6 6 rfl rfl
  have d10 := interval h40 h40 5 5 rfl rfl 5 5 rfl rfl
  have d11 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d12 := interval h40 h40 7 7 rfl rfl 6 0 rfl rfl
  have t6_2 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t6_1 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t7_6 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t1_7 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t1_6 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t2_1 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t6_7 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t6_8 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t7_8 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t8_11 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t8_6 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t11_6 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t6_3 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl e15_4
  have t2_6 := transport h15 4 1 5 rfl (by decide) (by decide) e15_4 h15.source rfl
  have t3_2 := transport h15 5 4 1 rfl (by decide) (by decide) rfl e15_4 h15.source
  have t6_11 := transport h29 1 7 6 rfl (by decide) (by decide) h29.source e29_7 rfl
  have t6_4 := transport h29 1 6 5 rfl (by decide) (by decide) h29.source rfl e29_5
  have t1_2 := transport h29 3 4 8 rfl (by decide) (by decide) e29_3 e29_4 rfl
  have t2_5 := transport h29 4 8 3 rfl (by decide) (by decide) e29_4 rfl e29_3
  have t3_6 := transport h29 5 1 6 rfl (by decide) (by decide) e29_5 h29.source rfl
  have t4_3 := transport h29 6 5 1 rfl (by decide) (by decide) rfl e29_5 h29.source
  have t4_6 := transport h29 6 1 7 rfl (by decide) (by decide) rfl h29.source e29_7
  have t11_4 := transport h29 7 6 1 rfl (by decide) (by decide) e29_7 rfl h29.source
  have t5_1 := transport h29 8 3 4 rfl (by decide) (by decide) rfl e29_3 e29_4
  have t7_12 := transport h40 2 7 5 rfl (by decide) (by decide) h40.target rfl rfl
  have t7_10 := transport h40 2 5 4 rfl (by decide) (by decide) h40.target rfl rfl
  have t7_9 := transport h40 2 4 3 rfl (by decide) (by decide) h40.target rfl e40_3
  have t8_7 := transport h40 3 2 4 rfl (by decide) (by decide) e40_3 h40.target rfl
  have t9_8 := transport h40 4 3 2 rfl (by decide) (by decide) rfl e40_3 h40.target
  have t9_7 := transport h40 4 2 5 rfl (by decide) (by decide) rfl h40.target rfl
  have t10_9 := transport h40 5 4 2 rfl (by decide) (by decide) rfl rfl h40.target
  have t10_7 := transport h40 5 2 7 rfl (by decide) (by decide) rfl h40.target rfl
  have t12_10 := transport h40 7 5 2 rfl (by decide) (by decide) rfl rfl h40.target
  refine ⟨(fun i => ([u, (f13 3), (f13 4), (f15 5), (f29 6), (f29 8), u, v, (f14 3), (f40 4), (f40 5), (f14 4), (f40 7)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_7.edge))), ⟨⟨t1_7.edge, t1_7⟩, ⟨t1_6.edge, t1_6⟩, ⟨t1_2.edge, t1_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t7_6.edge t6_2.edge d6 (by decide), ⟨⟨t2_5.edge, t2_5⟩, ⟨t2_1.edge, t2_1⟩, ⟨t2_6.edge, t2_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t7_6.edge t6_3.edge d6 (by decide), ⟨⟨t3_2.edge, t3_2⟩, ⟨t3_6.edge, t3_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t7_6.edge t6_4.edge d6 (by decide), ⟨⟨t4_3.edge, t4_3⟩, ⟨t4_6.edge, t4_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_7.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_1.edge))) d1 (by decide), ⟨⟨t5_1.edge, t5_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t7_6.edge, ⟨⟨t6_4.edge, t6_4⟩, ⟨t6_3.edge, t6_3⟩, ⟨t6_2.edge, t6_2⟩, ⟨t6_1.edge, t6_1⟩, ⟨t6_7.edge, t6_7⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_11.edge, t6_11⟩, trivial⟩⟩,
    ⟨d7, .self 2, ⟨⟨t7_12.edge, t7_12⟩, ⟨t7_10.edge, t7_10⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_6.edge, t7_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, one h t7_8.edge, ⟨⟨t8_11.edge, t8_11⟩, ⟨t8_6.edge, t8_6⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, one h t7_9.edge, ⟨⟨t9_8.edge, t9_8⟩, ⟨t9_7.edge, t9_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, one h t7_10.edge, ⟨⟨t10_9.edge, t10_9⟩, ⟨t10_7.edge, t10_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, two h t7_8.edge t8_11.edge d8 (by decide), ⟨⟨t11_4.edge, t11_4⟩, ⟨t11_6.edge, t11_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_11.edge))), trivial⟩, trivial⟩⟩,
    ⟨d12, one h t7_12.edge, ⟨⟨t12_10.edge, t12_10⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_12.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1107 (active : Live h u v pc1107) :
    ∃ F, Glued h pc1107 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f30,h30⟩ := rule rule016_2 (active 30 (by decide +kernel)) rfl
  obtain ⟨f40,h40⟩ := rule rule021_2 (active 40 (by decide +kernel)) rfl
  have e16_3 : f16 3 = (f14 3) := (Frame.forced (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e30_3 : f30 3 = (f14 3) := (Frame.forced (side h30 false 1 2 3 rfl (by decide) (by decide) h30.source h30.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e40_3 : f40 3 = (f14 3) := (Frame.forced (side h40 false 1 2 3 rfl (by decide) (by decide) h40.source h40.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e16_4 : f16 4 = (f14 4) := (Frame.forced (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source e16_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e30_4 : f30 4 = (f14 4) := (Frame.forced (side h30 false 1 3 4 rfl (by decide) (by decide) h30.source e30_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e40_6 : f40 6 = (f14 4) := (Frame.forced (side h40 false 1 3 6 rfl (by decide) (by decide) h40.source e40_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e30_5 : f30 5 = (f16 5) := (Frame.forced (side h30 false 1 4 5 rfl (by decide) (by decide) h30.source e30_4) (side h16 false 1 4 5 rfl (by decide) (by decide) h16.source e16_4)).trans rfl
  have e30_7 : f30 7 = (f13 4) := (align h13 h30 2 5 4 7 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h13.source ▸ h13.exact 1 7 rfl rfl (by decide))).symm.trans rfl
  have d1 := interval h13 h13 3 3 rfl rfl 5 6 rfl rfl
  have d2 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d3 := interval h30 h30 6 6 rfl rfl 6 6 rfl rfl
  have d4 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d5 := interval h30 h30 8 8 rfl rfl 7 0 rfl rfl
  have d6 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d7 := interval h13 h40 2 2 h13.target h40.target 7 7 rfl rfl
  have d8 := interval h30 h14 3 3 e30_3 rfl 6 6 rfl rfl
  have d9 := interval h40 h40 4 4 rfl rfl 6 6 rfl rfl
  have d10 := interval h40 h40 5 5 rfl rfl 5 5 rfl rfl
  have d11 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d12 := interval h40 h40 7 7 rfl rfl 6 0 rfl rfl
  have t6_4 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t6_1 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t7_6 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t1_7 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t1_6 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t4_1 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t6_7 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t6_8 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t7_8 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t8_11 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t8_6 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t11_6 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t6_11 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source e16_4 rfl
  have t11_2 := transport h16 4 5 1 rfl (by decide) (by decide) e16_4 rfl h16.source
  have t2_6 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source e16_4
  have t6_2 := transport h30 1 5 6 rfl (by decide) (by decide) h30.source e30_5 rfl
  have t6_3 := transport h30 1 6 7 rfl (by decide) (by decide) h30.source rfl e30_7
  have t8_5 := transport h30 3 8 4 rfl (by decide) (by decide) e30_3 rfl e30_4
  have t11_8 := transport h30 4 3 8 rfl (by decide) (by decide) e30_4 e30_3 rfl
  have t2_3 := transport h30 5 6 1 rfl (by decide) (by decide) e30_5 rfl h30.source
  have t3_4 := transport h30 6 7 1 rfl (by decide) (by decide) rfl e30_7 h30.source
  have t3_6 := transport h30 6 1 5 rfl (by decide) (by decide) rfl h30.source e30_5
  have t4_6 := transport h30 7 1 6 rfl (by decide) (by decide) e30_7 h30.source rfl
  have t5_11 := transport h30 8 4 3 rfl (by decide) (by decide) rfl e30_4 e30_3
  have t7_12 := transport h40 2 7 5 rfl (by decide) (by decide) h40.target rfl rfl
  have t7_10 := transport h40 2 5 4 rfl (by decide) (by decide) h40.target rfl rfl
  have t7_9 := transport h40 2 4 3 rfl (by decide) (by decide) h40.target rfl e40_3
  have t8_7 := transport h40 3 2 4 rfl (by decide) (by decide) e40_3 h40.target rfl
  have t9_8 := transport h40 4 3 2 rfl (by decide) (by decide) rfl e40_3 h40.target
  have t9_7 := transport h40 4 2 5 rfl (by decide) (by decide) rfl h40.target rfl
  have t10_9 := transport h40 5 4 2 rfl (by decide) (by decide) rfl rfl h40.target
  have t10_7 := transport h40 5 2 7 rfl (by decide) (by decide) rfl h40.target rfl
  have t12_10 := transport h40 7 5 2 rfl (by decide) (by decide) rfl rfl h40.target
  refine ⟨(fun i => ([u, (f13 3), (f16 5), (f30 6), (f13 4), (f30 8), u, v, (f14 3), (f40 4), (f40 5), (f14 4), (f40 7)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_7.edge))), ⟨⟨t1_7.edge, t1_7⟩, ⟨t1_6.edge, t1_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t7_6.edge t6_2.edge d6 (by decide), ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_6.edge, t2_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t7_6.edge t6_3.edge d6 (by decide), ⟨⟨t3_4.edge, t3_4⟩, ⟨t3_6.edge, t3_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t7_6.edge t6_4.edge d6 (by decide), ⟨⟨t4_1.edge, t4_1⟩, ⟨t4_6.edge, t4_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t7_8.edge t8_5.edge d8 (by decide), ⟨⟨t5_11.edge, t5_11⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t7_6.edge, ⟨⟨t6_1.edge, t6_1⟩, ⟨t6_7.edge, t6_7⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_11.edge, t6_11⟩, ⟨t6_2.edge, t6_2⟩, ⟨t6_3.edge, t6_3⟩, ⟨t6_4.edge, t6_4⟩, trivial⟩⟩,
    ⟨d7, .self 2, ⟨⟨t7_12.edge, t7_12⟩, ⟨t7_10.edge, t7_10⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_6.edge, t7_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, one h t7_8.edge, ⟨⟨t8_5.edge, t8_5⟩, ⟨t8_11.edge, t8_11⟩, ⟨t8_6.edge, t8_6⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, one h t7_9.edge, ⟨⟨t9_8.edge, t9_8⟩, ⟨t9_7.edge, t9_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, one h t7_10.edge, ⟨⟨t10_9.edge, t10_9⟩, ⟨t10_7.edge, t10_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, two h t7_8.edge t8_11.edge d8 (by decide), ⟨⟨t11_2.edge, t11_2⟩, ⟨t11_6.edge, t11_6⟩, ⟨t11_8.edge, t11_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_11.edge))), trivial⟩, trivial⟩⟩,
    ⟨d12, one h t7_12.edge, ⟨⟨t12_10.edge, t12_10⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_12.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1115 (active : Live h u v pc1115) :
    ∃ F, Glued h pc1115 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f31,h31⟩ := rule rule017_1 (active 31 (by decide +kernel)) rfl
  obtain ⟨f40,h40⟩ := rule rule021_2 (active 40 (by decide +kernel)) rfl
  have e31_4 : f31 4 = (f13 3) := (Frame.forced (side h31 true 1 2 4 rfl (by decide) (by decide) h31.source h31.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e31_5 : f31 5 = (f13 4) := (Frame.forced (side h31 false 4 1 5 rfl (by decide) (by decide) e31_4 h31.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e16_3 : f16 3 = (f14 3) := (Frame.forced (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e31_3 : f31 3 = (f14 3) := (Frame.forced (side h31 false 1 2 3 rfl (by decide) (by decide) h31.source h31.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e40_3 : f40 3 = (f14 3) := (Frame.forced (side h40 false 1 2 3 rfl (by decide) (by decide) h40.source h40.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e16_4 : f16 4 = (f14 4) := (Frame.forced (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source e16_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e40_6 : f40 6 = (f14 4) := (Frame.forced (side h40 false 1 3 6 rfl (by decide) (by decide) h40.source e40_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e31_7 : f31 7 = (f16 5) := (align h31 h16 4 3 7 5 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h13.source ▸ h13.exact 1 7 rfl rfl (by decide))).trans rfl
  have d1 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h13 h31 3 4 rfl e31_4 5 5 rfl rfl
  have d3 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d4 := interval h31 h31 6 6 rfl rfl 6 6 rfl rfl
  have d5 := interval h31 h31 8 8 rfl rfl 6 0 rfl rfl
  have d6 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d7 := interval h13 h40 2 2 h13.target h40.target 7 7 rfl rfl
  have d8 := interval h31 h14 3 3 e31_3 rfl 6 6 rfl rfl
  have d9 := interval h40 h40 4 4 rfl rfl 6 6 rfl rfl
  have d10 := interval h40 h40 5 5 rfl rfl 5 5 rfl rfl
  have d11 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d12 := interval h40 h40 7 7 rfl rfl 6 0 rfl rfl
  have t6_3 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t6_2 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t7_6 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t2_7 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t2_6 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t3_2 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t6_7 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t6_8 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t7_8 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t8_11 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t8_6 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t11_6 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t6_11 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source e16_4 rfl
  have t11_1 := transport h16 4 5 1 rfl (by decide) (by decide) e16_4 rfl h16.source
  have t1_6 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source e16_4
  have t6_1 := transport h31 1 7 6 rfl (by decide) (by decide) h31.source e31_7 rfl
  have t6_4 := transport h31 1 6 5 rfl (by decide) (by decide) h31.source rfl e31_5
  have t7_2 := transport h31 2 4 8 rfl (by decide) (by decide) h31.target e31_4 rfl
  have t2_5 := transport h31 4 8 2 rfl (by decide) (by decide) e31_4 rfl h31.target
  have t3_6 := transport h31 5 1 6 rfl (by decide) (by decide) e31_5 h31.source rfl
  have t4_3 := transport h31 6 5 1 rfl (by decide) (by decide) rfl e31_5 h31.source
  have t4_6 := transport h31 6 1 7 rfl (by decide) (by decide) rfl h31.source e31_7
  have t1_4 := transport h31 7 6 1 rfl (by decide) (by decide) e31_7 rfl h31.source
  have t5_7 := transport h31 8 2 4 rfl (by decide) (by decide) rfl h31.target e31_4
  have t7_12 := transport h40 2 7 5 rfl (by decide) (by decide) h40.target rfl rfl
  have t7_10 := transport h40 2 5 4 rfl (by decide) (by decide) h40.target rfl rfl
  have t7_9 := transport h40 2 4 3 rfl (by decide) (by decide) h40.target rfl e40_3
  have t8_7 := transport h40 3 2 4 rfl (by decide) (by decide) e40_3 h40.target rfl
  have t9_8 := transport h40 4 3 2 rfl (by decide) (by decide) rfl e40_3 h40.target
  have t9_7 := transport h40 4 2 5 rfl (by decide) (by decide) rfl h40.target rfl
  have t10_9 := transport h40 5 4 2 rfl (by decide) (by decide) rfl rfl h40.target
  have t10_7 := transport h40 5 2 7 rfl (by decide) (by decide) rfl h40.target rfl
  have t12_10 := transport h40 7 5 2 rfl (by decide) (by decide) rfl rfl h40.target
  have t7_5 := close7 h (show h.graph.degree v = 7 by omega) t7_12 t7_10 t7_9 t7_8 t7_6 t7_2
  refine ⟨(fun i => ([u, (f16 5), (f13 3), (f13 4), (f31 6), (f31 8), u, v, (f14 3), (f40 4), (f40 5), (f14 4), (f40 7)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t7_6.edge t6_1.edge d6 (by decide), ⟨⟨t1_4.edge, t1_4⟩, ⟨t1_6.edge, t1_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t7_2.edge, ⟨⟨t2_5.edge, t2_5⟩, ⟨t2_7.edge, t2_7⟩, ⟨t2_6.edge, t2_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t7_2.edge ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))) d2 (by decide), ⟨⟨t3_2.edge, t3_2⟩, ⟨t3_6.edge, t3_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t7_6.edge t6_4.edge d6 (by decide), ⟨⟨t4_3.edge, t4_3⟩, ⟨t4_6.edge, t4_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t7_5.edge, ⟨⟨((t7_5.rotate h).rotate h).edge, ((t7_5.rotate h).rotate h)⟩, ⟨t5_7.edge, t5_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t7_6.edge, ⟨⟨t6_1.edge, t6_1⟩, ⟨t6_4.edge, t6_4⟩, ⟨t6_3.edge, t6_3⟩, ⟨t6_2.edge, t6_2⟩, ⟨t6_7.edge, t6_7⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_11.edge, t6_11⟩, trivial⟩⟩,
    ⟨d7, .self 2, ⟨⟨t7_2.edge, t7_2⟩, ⟨t7_5.edge, t7_5⟩, ⟨t7_12.edge, t7_12⟩, ⟨t7_10.edge, t7_10⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_6.edge, t7_6⟩, trivial⟩⟩,
    ⟨d8, one h t7_8.edge, ⟨⟨t8_11.edge, t8_11⟩, ⟨t8_6.edge, t8_6⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, one h t7_9.edge, ⟨⟨t9_8.edge, t9_8⟩, ⟨t9_7.edge, t9_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, one h t7_10.edge, ⟨⟨t10_9.edge, t10_9⟩, ⟨t10_7.edge, t10_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, two h t7_8.edge t8_11.edge d8 (by decide), ⟨⟨t11_1.edge, t11_1⟩, ⟨t11_6.edge, t11_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_11.edge))), trivial⟩, trivial⟩⟩,
    ⟨d12, one h t7_12.edge, ⟨⟨t12_10.edge, t12_10⟩, ⟨(t7_5.rotate h).edge, (t7_5.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t7_5.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1119 (active : Live h u v pc1119) :
    ∃ F, Glued h pc1119 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f31,h31⟩ := rule rule017_1 (active 31 (by decide +kernel)) rfl
  obtain ⟨f40,h40⟩ := rule rule021_2 (active 40 (by decide +kernel)) rfl
  have e18_3 : f18 3 = (f13 3) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e31_4 : f31 4 = (f13 3) := (Frame.forced (side h31 true 1 2 4 rfl (by decide) (by decide) h31.source h31.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e31_5 : f31 5 = (f13 4) := (Frame.forced (side h31 false 4 1 5 rfl (by decide) (by decide) e31_4 h31.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e18_4 : f18 4 = (f14 3) := (Frame.forced (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e31_3 : f31 3 = (f14 3) := (Frame.forced (side h31 false 1 2 3 rfl (by decide) (by decide) h31.source h31.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e40_3 : f40 3 = (f14 3) := (Frame.forced (side h40 false 1 2 3 rfl (by decide) (by decide) h40.source h40.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e18_5 : f18 5 = (f14 4) := (Frame.forced (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e40_6 : f40 6 = (f14 4) := (Frame.forced (side h40 false 1 3 6 rfl (by decide) (by decide) h40.source e40_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have d1 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d2 := interval h13 h18 3 3 rfl e18_3 5 5 rfl rfl
  have d3 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d4 := interval h31 h31 6 6 rfl rfl 6 6 rfl rfl
  have d5 := interval h31 h31 7 7 rfl rfl 5 5 rfl rfl
  have d6 := interval h31 h31 8 8 rfl rfl 6 0 rfl rfl
  have d7 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d8 := interval h13 h40 2 2 h13.target h40.target 7 7 rfl rfl
  have d9 := interval h31 h14 3 3 e31_3 rfl 6 6 rfl rfl
  have d10 := interval h40 h40 4 4 rfl rfl 6 6 rfl rfl
  have d11 := interval h40 h40 5 5 rfl rfl 5 5 rfl rfl
  have d12 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d13 := interval h40 h40 7 7 rfl rfl 6 0 rfl rfl
  have t7_3 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t7_2 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t8_7 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t2_8 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t2_7 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t3_2 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t7_8 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t7_9 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t8_9 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t9_12 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t9_7 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t12_7 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t9_1 := transport h18 4 6 5 rfl (by decide) (by decide) e18_4 rfl e18_5
  have t12_9 := transport h18 5 4 6 rfl (by decide) (by decide) e18_5 e18_4 rfl
  have t1_12 := transport h18 6 5 4 rfl (by decide) (by decide) rfl e18_5 e18_4
  have t7_5 := transport h31 1 7 6 rfl (by decide) (by decide) h31.source rfl rfl
  have t7_4 := transport h31 1 6 5 rfl (by decide) (by decide) h31.source rfl e31_5
  have t8_2 := transport h31 2 4 8 rfl (by decide) (by decide) h31.target e31_4 rfl
  have t2_6 := transport h31 4 8 2 rfl (by decide) (by decide) e31_4 rfl h31.target
  have t3_7 := transport h31 5 1 6 rfl (by decide) (by decide) e31_5 h31.source rfl
  have t4_3 := transport h31 6 5 1 rfl (by decide) (by decide) rfl e31_5 h31.source
  have t4_7 := transport h31 6 1 7 rfl (by decide) (by decide) rfl h31.source rfl
  have t5_4 := transport h31 7 6 1 rfl (by decide) (by decide) rfl rfl h31.source
  have t6_8 := transport h31 8 2 4 rfl (by decide) (by decide) rfl h31.target e31_4
  have t8_13 := transport h40 2 7 5 rfl (by decide) (by decide) h40.target rfl rfl
  have t8_11 := transport h40 2 5 4 rfl (by decide) (by decide) h40.target rfl rfl
  have t8_10 := transport h40 2 4 3 rfl (by decide) (by decide) h40.target rfl e40_3
  have t9_8 := transport h40 3 2 4 rfl (by decide) (by decide) e40_3 h40.target rfl
  have t10_9 := transport h40 4 3 2 rfl (by decide) (by decide) rfl e40_3 h40.target
  have t10_8 := transport h40 4 2 5 rfl (by decide) (by decide) rfl h40.target rfl
  have t11_10 := transport h40 5 4 2 rfl (by decide) (by decide) rfl rfl h40.target
  have t11_8 := transport h40 5 2 7 rfl (by decide) (by decide) rfl h40.target rfl
  have t13_11 := transport h40 7 5 2 rfl (by decide) (by decide) rfl rfl h40.target
  have t7_12 := close7 h (show h.graph.degree u = 7 by omega) t7_5 t7_4 t7_3 t7_2 t7_8 t7_9
  have t8_6 := close7 h (show h.graph.degree v = 7 by omega) t8_13 t8_11 t8_10 t8_9 t8_7 t8_2
  refine ⟨(fun i => ([u, (f18 6), (f13 3), (f13 4), (f31 6), (f31 7), (f31 8), u, v, (f14 3), (f40 4), (f40 5), (f14 4), (f40 7)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t8_9.edge t9_1.edge d9 (by decide), ⟨⟨t1_12.edge, t1_12⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t8_2.edge, ⟨⟨t2_6.edge, t2_6⟩, ⟨t2_8.edge, t2_8⟩, ⟨t2_7.edge, t2_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t8_2.edge ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))) d2 (by decide), ⟨⟨t3_2.edge, t3_2⟩, ⟨t3_7.edge, t3_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t8_7.edge t7_4.edge d7 (by decide), ⟨⟨t4_3.edge, t4_3⟩, ⟨t4_7.edge, t4_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t8_7.edge t7_5.edge d7 (by decide), ⟨⟨t5_4.edge, t5_4⟩, ⟨(t7_12.rotate h).edge, (t7_12.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t7_12.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t8_6.edge, ⟨⟨((t8_6.rotate h).rotate h).edge, ((t8_6.rotate h).rotate h)⟩, ⟨t6_8.edge, t6_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t8_7.edge, ⟨⟨t7_5.edge, t7_5⟩, ⟨t7_4.edge, t7_4⟩, ⟨t7_3.edge, t7_3⟩, ⟨t7_2.edge, t7_2⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_12.edge, t7_12⟩, trivial⟩⟩,
    ⟨d8, .self 2, ⟨⟨t8_2.edge, t8_2⟩, ⟨t8_6.edge, t8_6⟩, ⟨t8_13.edge, t8_13⟩, ⟨t8_11.edge, t8_11⟩, ⟨t8_10.edge, t8_10⟩, ⟨t8_9.edge, t8_9⟩, ⟨t8_7.edge, t8_7⟩, trivial⟩⟩,
    ⟨d9, one h t8_9.edge, ⟨⟨t9_1.edge, t9_1⟩, ⟨t9_12.edge, t9_12⟩, ⟨t9_7.edge, t9_7⟩, ⟨t9_8.edge, t9_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, one h t8_10.edge, ⟨⟨t10_9.edge, t10_9⟩, ⟨t10_8.edge, t10_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, one h t8_11.edge, ⟨⟨t11_10.edge, t11_10⟩, ⟨t11_8.edge, t11_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t13_11.edge))), trivial⟩, trivial⟩⟩,
    ⟨d12, two h t8_9.edge t9_12.edge d9 (by decide), ⟨⟨((t7_12.rotate h).rotate h).edge, ((t7_12.rotate h).rotate h)⟩, ⟨t12_7.edge, t12_7⟩, ⟨t12_9.edge, t12_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_12.edge))), trivial⟩, trivial⟩⟩,
    ⟨d13, one h t8_13.edge, ⟨⟨t13_11.edge, t13_11⟩, ⟨(t8_6.rotate h).edge, (t8_6.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t8_6.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩, trivial⟩

end DFlat.Rules.Propagation
