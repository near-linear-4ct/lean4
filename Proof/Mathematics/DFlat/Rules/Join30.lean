import DFlat.Rules.Close

namespace DFlat.Rules.Propagation
open Plane Rotation
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
variable {n e f : Nat} {M : Plane.Rotation n e f}
    {u v : Fin (n+1)} (h : M.Triangulated)

theorem glue1121 (active : Live h u v pc1121) :
    ∃ F, Glued h pc1121 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f31,h31⟩ := rule rule017_1 (active 31 (by decide +kernel)) rfl
  obtain ⟨f40,h40⟩ := rule rule021_2 (active 40 (by decide +kernel)) rfl
  have e18_3 : f18 3 = (f13 3) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e31_4 : f31 4 = (f13 3) := (Frame.forced (side h31 true 1 2 4 rfl (by decide) (by decide) h31.source h31.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e31_5 : f31 5 = (f13 4) := (Frame.forced (side h31 false 4 1 5 rfl (by decide) (by decide) e31_4 h31.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e18_4 : f18 4 = (f16 3) := (Frame.forced (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e31_3 : f31 3 = (f16 3) := (Frame.forced (side h31 false 1 2 3 rfl (by decide) (by decide) h31.source h31.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e40_3 : f40 3 = (f16 3) := (Frame.forced (side h40 false 1 2 3 rfl (by decide) (by decide) h40.source h40.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e18_5 : f18 5 = (f16 4) := (Frame.forced (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4) (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e40_6 : f40 6 = (f16 4) := (Frame.forced (side h40 false 1 3 6 rfl (by decide) (by decide) h40.source e40_3) (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e31_7 : f31 7 = (f16 5) := (align h31 h16 4 3 7 5 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h13.source ▸ h13.exact 1 7 rfl rfl (by decide))).trans rfl
  have d1 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d3 := interval h13 h18 3 3 rfl e18_3 5 5 rfl rfl
  have d4 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d5 := interval h31 h31 6 6 rfl rfl 6 6 rfl rfl
  have d6 := interval h31 h31 8 8 rfl rfl 6 0 rfl rfl
  have d7 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d8 := interval h13 h40 2 2 h13.target h40.target 7 7 rfl rfl
  have d9 := interval h31 h16 3 3 e31_3 rfl 6 6 rfl rfl
  have d10 := interval h40 h40 4 4 rfl rfl 6 6 rfl rfl
  have d11 := interval h40 h40 5 5 rfl rfl 5 5 rfl rfl
  have d12 := interval h16 h40 4 6 rfl e40_6 5 5 rfl rfl
  have d13 := interval h40 h40 7 7 rfl rfl 6 0 rfl rfl
  have t7_4 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t7_3 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t8_7 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t3_8 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t3_7 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t4_3 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t7_8 := transport h16 1 2 3 rfl (by decide) (by decide) h16.source h16.target rfl
  have t7_9 := transport h16 1 3 4 rfl (by decide) (by decide) h16.source rfl rfl
  have t7_12 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source rfl rfl
  have t8_9 := transport h16 2 3 1 rfl (by decide) (by decide) h16.target rfl h16.source
  have t9_12 := transport h16 3 4 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t9_7 := transport h16 3 1 2 rfl (by decide) (by decide) rfl h16.source h16.target
  have t12_1 := transport h16 4 5 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t12_7 := transport h16 4 1 3 rfl (by decide) (by decide) rfl h16.source rfl
  have t1_7 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source rfl
  have t9_2 := transport h18 4 6 5 rfl (by decide) (by decide) e18_4 rfl e18_5
  have t12_9 := transport h18 5 4 6 rfl (by decide) (by decide) e18_5 e18_4 rfl
  have t2_12 := transport h18 6 5 4 rfl (by decide) (by decide) rfl e18_5 e18_4
  have t7_1 := transport h31 1 7 6 rfl (by decide) (by decide) h31.source e31_7 rfl
  have t7_5 := transport h31 1 6 5 rfl (by decide) (by decide) h31.source rfl e31_5
  have t8_3 := transport h31 2 4 8 rfl (by decide) (by decide) h31.target e31_4 rfl
  have t3_6 := transport h31 4 8 2 rfl (by decide) (by decide) e31_4 rfl h31.target
  have t4_7 := transport h31 5 1 6 rfl (by decide) (by decide) e31_5 h31.source rfl
  have t5_4 := transport h31 6 5 1 rfl (by decide) (by decide) rfl e31_5 h31.source
  have t5_7 := transport h31 6 1 7 rfl (by decide) (by decide) rfl h31.source e31_7
  have t1_5 := transport h31 7 6 1 rfl (by decide) (by decide) e31_7 rfl h31.source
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
  have t8_6 := close7 h (show h.graph.degree v = 7 by omega) t8_13 t8_11 t8_10 t8_9 t8_7 t8_3
  refine ⟨(fun i => ([u, (f16 5), (f18 6), (f13 3), (f13 4), (f31 6), (f31 8), u, v, (f16 3), (f40 4), (f40 5), (f16 4), (f40 7)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t8_7.edge t7_1.edge d7 (by decide), ⟨⟨t1_5.edge, t1_5⟩, ⟨t1_7.edge, t1_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t8_9.edge t9_2.edge d9 (by decide), ⟨⟨t2_12.edge, t2_12⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t8_3.edge, ⟨⟨t3_6.edge, t3_6⟩, ⟨t3_8.edge, t3_8⟩, ⟨t3_7.edge, t3_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t8_3.edge ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_3.edge))) d3 (by decide), ⟨⟨t4_3.edge, t4_3⟩, ⟨t4_7.edge, t4_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t8_7.edge t7_5.edge d7 (by decide), ⟨⟨t5_4.edge, t5_4⟩, ⟨t5_7.edge, t5_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t8_6.edge, ⟨⟨((t8_6.rotate h).rotate h).edge, ((t8_6.rotate h).rotate h)⟩, ⟨t6_8.edge, t6_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t8_7.edge, ⟨⟨t7_1.edge, t7_1⟩, ⟨t7_5.edge, t7_5⟩, ⟨t7_4.edge, t7_4⟩, ⟨t7_3.edge, t7_3⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_12.edge, t7_12⟩, trivial⟩⟩,
    ⟨d8, .self 2, ⟨⟨t8_3.edge, t8_3⟩, ⟨t8_6.edge, t8_6⟩, ⟨t8_13.edge, t8_13⟩, ⟨t8_11.edge, t8_11⟩, ⟨t8_10.edge, t8_10⟩, ⟨t8_9.edge, t8_9⟩, ⟨t8_7.edge, t8_7⟩, trivial⟩⟩,
    ⟨d9, one h t8_9.edge, ⟨⟨t9_2.edge, t9_2⟩, ⟨t9_12.edge, t9_12⟩, ⟨t9_7.edge, t9_7⟩, ⟨t9_8.edge, t9_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, one h t8_10.edge, ⟨⟨t10_9.edge, t10_9⟩, ⟨t10_8.edge, t10_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, one h t8_11.edge, ⟨⟨t11_10.edge, t11_10⟩, ⟨t11_8.edge, t11_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t13_11.edge))), trivial⟩, trivial⟩⟩,
    ⟨d12, two h t8_9.edge t9_12.edge d9 (by decide), ⟨⟨t12_1.edge, t12_1⟩, ⟨t12_7.edge, t12_7⟩, ⟨t12_9.edge, t12_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_12.edge))), trivial⟩, trivial⟩⟩,
    ⟨d13, one h t8_13.edge, ⟨⟨t13_11.edge, t13_11⟩, ⟨(t8_6.rotate h).edge, (t8_6.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t8_6.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1122 (active : Live h u v pc1122) :
    ∃ F, Glued h pc1122 u v F := by
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f31,h31⟩ := rule rule017_1 (active 31 (by decide +kernel)) rfl
  obtain ⟨f40,h40⟩ := rule rule021_2 (active 40 (by decide +kernel)) rfl
  have e16_3 : f16 3 = (f14 3) := (Frame.forced (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e18_4 : f18 4 = (f14 3) := (Frame.forced (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e31_3 : f31 3 = (f14 3) := (Frame.forced (side h31 false 1 2 3 rfl (by decide) (by decide) h31.source h31.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e40_3 : f40 3 = (f14 3) := (Frame.forced (side h40 false 1 2 3 rfl (by decide) (by decide) h40.source h40.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e16_4 : f16 4 = (f14 4) := (Frame.forced (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source e16_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e18_5 : f18 5 = (f14 4) := (Frame.forced (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e40_6 : f40 6 = (f14 4) := (Frame.forced (side h40 false 1 3 6 rfl (by decide) (by decide) h40.source e40_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e31_4 : f31 4 = (f18 3) := (Frame.forced (side h31 true 1 2 4 rfl (by decide) (by decide) h31.source h31.target) (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target)).trans rfl
  have e31_7 : f31 7 = (f16 5) := (align h31 h16 4 3 7 5 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h14.source ▸ h14.exact 1 7 rfl rfl (by decide))).trans rfl
  have d1 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d3 := interval h18 h18 3 3 rfl rfl 5 5 rfl rfl
  have d4 := interval h31 h31 5 5 rfl rfl 5 5 rfl rfl
  have d5 := interval h31 h31 6 6 rfl rfl 6 6 rfl rfl
  have d6 := interval h31 h31 8 8 rfl rfl 6 0 rfl rfl
  have d7 := interval h14 h14 1 1 h14.source h14.source 7 7 rfl rfl
  have d8 := interval h14 h40 2 2 h14.target h40.target 7 7 rfl rfl
  have d9 := interval h31 h14 3 3 e31_3 rfl 6 6 rfl rfl
  have d10 := interval h40 h40 4 4 rfl rfl 6 6 rfl rfl
  have d11 := interval h40 h40 5 5 rfl rfl 5 5 rfl rfl
  have d12 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d13 := interval h40 h40 7 7 rfl rfl 6 0 rfl rfl
  have t7_8 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t7_9 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t8_9 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t9_12 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t9_7 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t12_7 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t7_12 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source e16_4 rfl
  have t12_1 := transport h16 4 5 1 rfl (by decide) (by decide) e16_4 rfl h16.source
  have t1_7 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source e16_4
  have t7_3 := transport h18 1 3 2 rfl (by decide) (by decide) h18.source rfl h18.target
  have t8_7 := transport h18 2 1 3 rfl (by decide) (by decide) h18.target h18.source rfl
  have t3_8 := transport h18 3 2 1 rfl (by decide) (by decide) rfl h18.target h18.source
  have t9_2 := transport h18 4 6 5 rfl (by decide) (by decide) e18_4 rfl e18_5
  have t12_9 := transport h18 5 4 6 rfl (by decide) (by decide) e18_5 e18_4 rfl
  have t2_12 := transport h18 6 5 4 rfl (by decide) (by decide) rfl e18_5 e18_4
  have t7_1 := transport h31 1 7 6 rfl (by decide) (by decide) h31.source e31_7 rfl
  have t7_5 := transport h31 1 6 5 rfl (by decide) (by decide) h31.source rfl rfl
  have t7_4 := transport h31 1 5 4 rfl (by decide) (by decide) h31.source rfl e31_4
  have t8_3 := transport h31 2 4 8 rfl (by decide) (by decide) h31.target e31_4 rfl
  have t3_6 := transport h31 4 8 2 rfl (by decide) (by decide) e31_4 rfl h31.target
  have t3_7 := transport h31 4 1 5 rfl (by decide) (by decide) e31_4 h31.source rfl
  have t4_3 := transport h31 5 4 1 rfl (by decide) (by decide) rfl e31_4 h31.source
  have t4_7 := transport h31 5 1 6 rfl (by decide) (by decide) rfl h31.source rfl
  have t5_4 := transport h31 6 5 1 rfl (by decide) (by decide) rfl rfl h31.source
  have t5_7 := transport h31 6 1 7 rfl (by decide) (by decide) rfl h31.source e31_7
  have t1_5 := transport h31 7 6 1 rfl (by decide) (by decide) e31_7 rfl h31.source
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
  have t8_6 := close7 h (show h.graph.degree v = 7 by omega) t8_13 t8_11 t8_10 t8_9 t8_7 t8_3
  refine ⟨(fun i => ([u, (f16 5), (f18 6), (f18 3), (f31 5), (f31 6), (f31 8), u, v, (f14 3), (f40 4), (f40 5), (f14 4), (f40 7)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t8_7.edge t7_1.edge d7 (by decide), ⟨⟨t1_5.edge, t1_5⟩, ⟨t1_7.edge, t1_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t8_9.edge t9_2.edge d9 (by decide), ⟨⟨t2_12.edge, t2_12⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t8_3.edge, ⟨⟨t3_6.edge, t3_6⟩, ⟨t3_8.edge, t3_8⟩, ⟨t3_7.edge, t3_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t8_3.edge ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_3.edge))) d3 (by decide), ⟨⟨t4_3.edge, t4_3⟩, ⟨t4_7.edge, t4_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t8_7.edge t7_5.edge d7 (by decide), ⟨⟨t5_4.edge, t5_4⟩, ⟨t5_7.edge, t5_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t8_6.edge, ⟨⟨((t8_6.rotate h).rotate h).edge, ((t8_6.rotate h).rotate h)⟩, ⟨t6_8.edge, t6_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t8_7.edge, ⟨⟨t7_1.edge, t7_1⟩, ⟨t7_5.edge, t7_5⟩, ⟨t7_4.edge, t7_4⟩, ⟨t7_3.edge, t7_3⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_12.edge, t7_12⟩, trivial⟩⟩,
    ⟨d8, .self 2, ⟨⟨t8_3.edge, t8_3⟩, ⟨t8_6.edge, t8_6⟩, ⟨t8_13.edge, t8_13⟩, ⟨t8_11.edge, t8_11⟩, ⟨t8_10.edge, t8_10⟩, ⟨t8_9.edge, t8_9⟩, ⟨t8_7.edge, t8_7⟩, trivial⟩⟩,
    ⟨d9, one h t8_9.edge, ⟨⟨t9_2.edge, t9_2⟩, ⟨t9_12.edge, t9_12⟩, ⟨t9_7.edge, t9_7⟩, ⟨t9_8.edge, t9_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, one h t8_10.edge, ⟨⟨t10_9.edge, t10_9⟩, ⟨t10_8.edge, t10_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, one h t8_11.edge, ⟨⟨t11_10.edge, t11_10⟩, ⟨t11_8.edge, t11_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t13_11.edge))), trivial⟩, trivial⟩⟩,
    ⟨d12, two h t8_9.edge t9_12.edge d9 (by decide), ⟨⟨t12_1.edge, t12_1⟩, ⟨t12_7.edge, t12_7⟩, ⟨t12_9.edge, t12_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_12.edge))), trivial⟩, trivial⟩⟩,
    ⟨d13, one h t8_13.edge, ⟨⟨t13_11.edge, t13_11⟩, ⟨(t8_6.rotate h).edge, (t8_6.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t8_6.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1127 (active : Live h u v pc1127) :
    ∃ F, Glued h pc1127 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f30,h30⟩ := rule rule016_2 (active 30 (by decide +kernel)) rfl
  obtain ⟨f31,h31⟩ := rule rule017_1 (active 31 (by decide +kernel)) rfl
  obtain ⟨f40,h40⟩ := rule rule021_2 (active 40 (by decide +kernel)) rfl
  have e31_4 : f31 4 = (f13 3) := (Frame.forced (side h31 true 1 2 4 rfl (by decide) (by decide) h31.source h31.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e31_5 : f31 5 = (f13 4) := (Frame.forced (side h31 false 4 1 5 rfl (by decide) (by decide) e31_4 h31.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e30_3 : f30 3 = (f14 3) := (Frame.forced (side h30 false 1 2 3 rfl (by decide) (by decide) h30.source h30.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e31_3 : f31 3 = (f14 3) := (Frame.forced (side h31 false 1 2 3 rfl (by decide) (by decide) h31.source h31.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e40_3 : f40 3 = (f14 3) := (Frame.forced (side h40 false 1 2 3 rfl (by decide) (by decide) h40.source h40.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e30_4 : f30 4 = (f14 4) := (Frame.forced (side h30 false 1 3 4 rfl (by decide) (by decide) h30.source e30_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e40_6 : f40 6 = (f14 4) := (Frame.forced (side h40 false 1 3 6 rfl (by decide) (by decide) h40.source e40_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e30_7 : f30 7 = (f13 4) := (align h13 h30 2 5 4 7 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h13.source ▸ h13.exact 1 7 rfl rfl (by decide))).symm.trans rfl
  have e31_7 : f31 7 = (f30 5) := (align h31 h30 4 3 7 5 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h13.source ▸ h13.exact 1 7 rfl rfl (by decide))).trans rfl
  have e31_6 : f31 6 = (f30 6) := (align h31 h30 3 4 6 6 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h13.source ▸ h13.exact 1 7 rfl rfl (by decide))).trans rfl
  have d1 := interval h30 h30 8 8 rfl rfl 7 0 rfl rfl
  have d2 := interval h13 h31 3 4 rfl e31_4 5 5 rfl rfl
  have d3 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d4 := interval h30 h30 6 6 rfl rfl 6 6 rfl rfl
  have d5 := interval h30 h30 5 5 rfl rfl 5 5 rfl rfl
  have d6 := interval h31 h31 8 8 rfl rfl 6 0 rfl rfl
  have d7 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d8 := interval h13 h40 2 2 h13.target h40.target 7 7 rfl rfl
  have d9 := interval h30 h14 3 3 e30_3 rfl 6 6 rfl rfl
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
  have t7_12 := transport h30 1 4 5 rfl (by decide) (by decide) h30.source e30_4 rfl
  have t7_5 := transport h30 1 5 6 rfl (by decide) (by decide) h30.source rfl rfl
  have t7_4 := transport h30 1 6 7 rfl (by decide) (by decide) h30.source rfl e30_7
  have t9_1 := transport h30 3 8 4 rfl (by decide) (by decide) e30_3 rfl e30_4
  have t12_5 := transport h30 4 5 1 rfl (by decide) (by decide) e30_4 rfl h30.source
  have t12_9 := transport h30 4 3 8 rfl (by decide) (by decide) e30_4 e30_3 rfl
  have t5_4 := transport h30 5 6 1 rfl (by decide) (by decide) rfl rfl h30.source
  have t5_7 := transport h30 5 1 4 rfl (by decide) (by decide) rfl h30.source e30_4
  have t4_3 := transport h30 6 7 1 rfl (by decide) (by decide) rfl e30_7 h30.source
  have t4_7 := transport h30 6 1 5 rfl (by decide) (by decide) rfl h30.source rfl
  have t3_7 := transport h30 7 1 6 rfl (by decide) (by decide) e30_7 h30.source rfl
  have t1_12 := transport h30 8 4 3 rfl (by decide) (by decide) rfl e30_4 e30_3
  have t8_2 := transport h31 2 4 8 rfl (by decide) (by decide) h31.target e31_4 rfl
  have t2_6 := transport h31 4 8 2 rfl (by decide) (by decide) e31_4 rfl h31.target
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
  have t8_6 := close7 h (show h.graph.degree v = 7 by omega) t8_13 t8_11 t8_10 t8_9 t8_7 t8_2
  refine ⟨(fun i => ([u, (f30 8), (f13 3), (f13 4), (f30 6), (f30 5), (f31 8), u, v, (f14 3), (f40 4), (f40 5), (f14 4), (f40 7)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t8_9.edge t9_1.edge d9 (by decide), ⟨⟨t1_12.edge, t1_12⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t8_2.edge, ⟨⟨t2_6.edge, t2_6⟩, ⟨t2_8.edge, t2_8⟩, ⟨t2_7.edge, t2_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t8_2.edge ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))) d2 (by decide), ⟨⟨t3_2.edge, t3_2⟩, ⟨t3_7.edge, t3_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t8_7.edge t7_4.edge d7 (by decide), ⟨⟨t4_3.edge, t4_3⟩, ⟨t4_7.edge, t4_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t8_7.edge t7_5.edge d7 (by decide), ⟨⟨t5_4.edge, t5_4⟩, ⟨t5_7.edge, t5_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t8_6.edge, ⟨⟨((t8_6.rotate h).rotate h).edge, ((t8_6.rotate h).rotate h)⟩, ⟨t6_8.edge, t6_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t8_7.edge, ⟨⟨t7_5.edge, t7_5⟩, ⟨t7_4.edge, t7_4⟩, ⟨t7_3.edge, t7_3⟩, ⟨t7_2.edge, t7_2⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_12.edge, t7_12⟩, trivial⟩⟩,
    ⟨d8, .self 2, ⟨⟨t8_2.edge, t8_2⟩, ⟨t8_6.edge, t8_6⟩, ⟨t8_13.edge, t8_13⟩, ⟨t8_11.edge, t8_11⟩, ⟨t8_10.edge, t8_10⟩, ⟨t8_9.edge, t8_9⟩, ⟨t8_7.edge, t8_7⟩, trivial⟩⟩,
    ⟨d9, one h t8_9.edge, ⟨⟨t9_1.edge, t9_1⟩, ⟨t9_12.edge, t9_12⟩, ⟨t9_7.edge, t9_7⟩, ⟨t9_8.edge, t9_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, one h t8_10.edge, ⟨⟨t10_9.edge, t10_9⟩, ⟨t10_8.edge, t10_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, one h t8_11.edge, ⟨⟨t11_10.edge, t11_10⟩, ⟨t11_8.edge, t11_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t13_11.edge))), trivial⟩, trivial⟩⟩,
    ⟨d12, two h t8_9.edge t9_12.edge d9 (by decide), ⟨⟨t12_5.edge, t12_5⟩, ⟨t12_7.edge, t12_7⟩, ⟨t12_9.edge, t12_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_12.edge))), trivial⟩, trivial⟩⟩,
    ⟨d13, one h t8_13.edge, ⟨⟨t13_11.edge, t13_11⟩, ⟨(t8_6.rotate h).edge, (t8_6.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t8_6.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1129 (active : Live h u v pc1129) :
    ∃ F, Glued h pc1129 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f30,h30⟩ := rule rule016_2 (active 30 (by decide +kernel)) rfl
  obtain ⟨f31,h31⟩ := rule rule017_1 (active 31 (by decide +kernel)) rfl
  obtain ⟨f40,h40⟩ := rule rule021_2 (active 40 (by decide +kernel)) rfl
  have e31_4 : f31 4 = (f13 3) := (Frame.forced (side h31 true 1 2 4 rfl (by decide) (by decide) h31.source h31.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e31_5 : f31 5 = (f13 4) := (Frame.forced (side h31 false 4 1 5 rfl (by decide) (by decide) e31_4 h31.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e30_3 : f30 3 = (f16 3) := (Frame.forced (side h30 false 1 2 3 rfl (by decide) (by decide) h30.source h30.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e31_3 : f31 3 = (f16 3) := (Frame.forced (side h31 false 1 2 3 rfl (by decide) (by decide) h31.source h31.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e40_3 : f40 3 = (f16 3) := (Frame.forced (side h40 false 1 2 3 rfl (by decide) (by decide) h40.source h40.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e30_4 : f30 4 = (f16 4) := (Frame.forced (side h30 false 1 3 4 rfl (by decide) (by decide) h30.source e30_3) (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e40_6 : f40 6 = (f16 4) := (Frame.forced (side h40 false 1 3 6 rfl (by decide) (by decide) h40.source e40_3) (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e30_5 : f30 5 = (f16 5) := (Frame.forced (side h30 false 1 4 5 rfl (by decide) (by decide) h30.source e30_4) (side h16 false 1 4 5 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e30_7 : f30 7 = (f13 4) := (align h13 h30 2 5 4 7 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h13.source ▸ h13.exact 1 7 rfl rfl (by decide))).symm.trans rfl
  have e31_7 : f31 7 = (f16 5) := (align h31 h16 4 3 7 5 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h13.source ▸ h13.exact 1 7 rfl rfl (by decide))).trans rfl
  have e31_6 : f31 6 = (f30 6) := (align h31 h30 3 4 6 6 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h13.source ▸ h13.exact 1 7 rfl rfl (by decide))).trans rfl
  have d1 := interval h30 h30 8 8 rfl rfl 7 0 rfl rfl
  have d2 := interval h13 h31 3 4 rfl e31_4 5 5 rfl rfl
  have d3 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d4 := interval h30 h30 6 6 rfl rfl 6 6 rfl rfl
  have d5 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d6 := interval h31 h31 8 8 rfl rfl 6 0 rfl rfl
  have d7 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d8 := interval h13 h40 2 2 h13.target h40.target 7 7 rfl rfl
  have d9 := interval h30 h16 3 3 e30_3 rfl 6 6 rfl rfl
  have d10 := interval h40 h40 4 4 rfl rfl 6 6 rfl rfl
  have d11 := interval h40 h40 5 5 rfl rfl 5 5 rfl rfl
  have d12 := interval h16 h30 4 4 rfl e30_4 5 5 rfl rfl
  have d13 := interval h40 h40 7 7 rfl rfl 6 0 rfl rfl
  have t7_3 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t7_2 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t8_7 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t2_8 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t2_7 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t3_2 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t7_8 := transport h16 1 2 3 rfl (by decide) (by decide) h16.source h16.target rfl
  have t7_9 := transport h16 1 3 4 rfl (by decide) (by decide) h16.source rfl rfl
  have t7_12 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source rfl rfl
  have t8_9 := transport h16 2 3 1 rfl (by decide) (by decide) h16.target rfl h16.source
  have t9_12 := transport h16 3 4 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t9_7 := transport h16 3 1 2 rfl (by decide) (by decide) rfl h16.source h16.target
  have t12_5 := transport h16 4 5 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t12_7 := transport h16 4 1 3 rfl (by decide) (by decide) rfl h16.source rfl
  have t5_7 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source rfl
  have t7_5 := transport h30 1 5 6 rfl (by decide) (by decide) h30.source e30_5 rfl
  have t7_4 := transport h30 1 6 7 rfl (by decide) (by decide) h30.source rfl e30_7
  have t9_1 := transport h30 3 8 4 rfl (by decide) (by decide) e30_3 rfl e30_4
  have t12_9 := transport h30 4 3 8 rfl (by decide) (by decide) e30_4 e30_3 rfl
  have t5_4 := transport h30 5 6 1 rfl (by decide) (by decide) e30_5 rfl h30.source
  have t4_3 := transport h30 6 7 1 rfl (by decide) (by decide) rfl e30_7 h30.source
  have t4_7 := transport h30 6 1 5 rfl (by decide) (by decide) rfl h30.source e30_5
  have t3_7 := transport h30 7 1 6 rfl (by decide) (by decide) e30_7 h30.source rfl
  have t1_12 := transport h30 8 4 3 rfl (by decide) (by decide) rfl e30_4 e30_3
  have t8_2 := transport h31 2 4 8 rfl (by decide) (by decide) h31.target e31_4 rfl
  have t2_6 := transport h31 4 8 2 rfl (by decide) (by decide) e31_4 rfl h31.target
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
  have t8_6 := close7 h (show h.graph.degree v = 7 by omega) t8_13 t8_11 t8_10 t8_9 t8_7 t8_2
  refine ⟨(fun i => ([u, (f30 8), (f13 3), (f13 4), (f30 6), (f16 5), (f31 8), u, v, (f16 3), (f40 4), (f40 5), (f16 4), (f40 7)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t8_9.edge t9_1.edge d9 (by decide), ⟨⟨t1_12.edge, t1_12⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t8_2.edge, ⟨⟨t2_6.edge, t2_6⟩, ⟨t2_8.edge, t2_8⟩, ⟨t2_7.edge, t2_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t8_2.edge ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))) d2 (by decide), ⟨⟨t3_2.edge, t3_2⟩, ⟨t3_7.edge, t3_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t8_7.edge t7_4.edge d7 (by decide), ⟨⟨t4_3.edge, t4_3⟩, ⟨t4_7.edge, t4_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t8_7.edge t7_5.edge d7 (by decide), ⟨⟨t5_4.edge, t5_4⟩, ⟨t5_7.edge, t5_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t8_6.edge, ⟨⟨((t8_6.rotate h).rotate h).edge, ((t8_6.rotate h).rotate h)⟩, ⟨t6_8.edge, t6_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t8_7.edge, ⟨⟨t7_5.edge, t7_5⟩, ⟨t7_4.edge, t7_4⟩, ⟨t7_3.edge, t7_3⟩, ⟨t7_2.edge, t7_2⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_12.edge, t7_12⟩, trivial⟩⟩,
    ⟨d8, .self 2, ⟨⟨t8_2.edge, t8_2⟩, ⟨t8_6.edge, t8_6⟩, ⟨t8_13.edge, t8_13⟩, ⟨t8_11.edge, t8_11⟩, ⟨t8_10.edge, t8_10⟩, ⟨t8_9.edge, t8_9⟩, ⟨t8_7.edge, t8_7⟩, trivial⟩⟩,
    ⟨d9, one h t8_9.edge, ⟨⟨t9_1.edge, t9_1⟩, ⟨t9_12.edge, t9_12⟩, ⟨t9_7.edge, t9_7⟩, ⟨t9_8.edge, t9_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, one h t8_10.edge, ⟨⟨t10_9.edge, t10_9⟩, ⟨t10_8.edge, t10_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, one h t8_11.edge, ⟨⟨t11_10.edge, t11_10⟩, ⟨t11_8.edge, t11_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t13_11.edge))), trivial⟩, trivial⟩⟩,
    ⟨d12, two h t8_9.edge t9_12.edge d9 (by decide), ⟨⟨t12_5.edge, t12_5⟩, ⟨t12_7.edge, t12_7⟩, ⟨t12_9.edge, t12_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_12.edge))), trivial⟩, trivial⟩⟩,
    ⟨d13, one h t8_13.edge, ⟨⟨t13_11.edge, t13_11⟩, ⟨(t8_6.rotate h).edge, (t8_6.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t8_6.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1130 (active : Live h u v pc1130) :
    ∃ F, Glued h pc1130 u v F := by
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f30,h30⟩ := rule rule016_2 (active 30 (by decide +kernel)) rfl
  obtain ⟨f31,h31⟩ := rule rule017_1 (active 31 (by decide +kernel)) rfl
  obtain ⟨f40,h40⟩ := rule rule021_2 (active 40 (by decide +kernel)) rfl
  have e16_3 : f16 3 = (f14 3) := (Frame.forced (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e30_3 : f30 3 = (f14 3) := (Frame.forced (side h30 false 1 2 3 rfl (by decide) (by decide) h30.source h30.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e31_3 : f31 3 = (f14 3) := (Frame.forced (side h31 false 1 2 3 rfl (by decide) (by decide) h31.source h31.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e40_3 : f40 3 = (f14 3) := (Frame.forced (side h40 false 1 2 3 rfl (by decide) (by decide) h40.source h40.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e16_4 : f16 4 = (f14 4) := (Frame.forced (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source e16_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e30_4 : f30 4 = (f14 4) := (Frame.forced (side h30 false 1 3 4 rfl (by decide) (by decide) h30.source e30_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e40_6 : f40 6 = (f14 4) := (Frame.forced (side h40 false 1 3 6 rfl (by decide) (by decide) h40.source e40_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e30_5 : f30 5 = (f16 5) := (Frame.forced (side h30 false 1 4 5 rfl (by decide) (by decide) h30.source e30_4) (side h16 false 1 4 5 rfl (by decide) (by decide) h16.source e16_4)).trans rfl
  have e31_7 : f31 7 = (f16 5) := (align h31 h16 4 3 7 5 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h14.source ▸ h14.exact 1 7 rfl rfl (by decide))).trans rfl
  have e31_6 : f31 6 = (f30 6) := (align h31 h30 3 4 6 6 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h14.source ▸ h14.exact 1 7 rfl rfl (by decide))).trans rfl
  have e31_5 : f31 5 = (f30 7) := (align h31 h30 2 5 5 7 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h14.source ▸ h14.exact 1 7 rfl rfl (by decide))).trans rfl
  have d1 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h30 h30 6 6 rfl rfl 6 6 rfl rfl
  have d3 := interval h30 h30 7 7 rfl rfl 5 5 rfl rfl
  have d4 := interval h30 h30 8 8 rfl rfl 7 0 rfl rfl
  have d5 := interval h31 h31 4 4 rfl rfl 5 5 rfl rfl
  have d6 := interval h31 h31 8 8 rfl rfl 6 0 rfl rfl
  have d7 := interval h14 h14 1 1 h14.source h14.source 7 7 rfl rfl
  have d8 := interval h14 h40 2 2 h14.target h40.target 7 7 rfl rfl
  have d9 := interval h30 h14 3 3 e30_3 rfl 6 6 rfl rfl
  have d10 := interval h40 h40 4 4 rfl rfl 6 6 rfl rfl
  have d11 := interval h40 h40 5 5 rfl rfl 5 5 rfl rfl
  have d12 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d13 := interval h40 h40 7 7 rfl rfl 6 0 rfl rfl
  have t7_8 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t7_9 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t8_9 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t9_12 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t9_7 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t12_7 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t7_12 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source e16_4 rfl
  have t12_1 := transport h16 4 5 1 rfl (by decide) (by decide) e16_4 rfl h16.source
  have t1_7 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source e16_4
  have t7_1 := transport h30 1 5 6 rfl (by decide) (by decide) h30.source e30_5 rfl
  have t7_2 := transport h30 1 6 7 rfl (by decide) (by decide) h30.source rfl rfl
  have t9_4 := transport h30 3 8 4 rfl (by decide) (by decide) e30_3 rfl e30_4
  have t12_9 := transport h30 4 3 8 rfl (by decide) (by decide) e30_4 e30_3 rfl
  have t1_2 := transport h30 5 6 1 rfl (by decide) (by decide) e30_5 rfl h30.source
  have t2_3 := transport h30 6 7 1 rfl (by decide) (by decide) rfl rfl h30.source
  have t2_7 := transport h30 6 1 5 rfl (by decide) (by decide) rfl h30.source e30_5
  have t3_7 := transport h30 7 1 6 rfl (by decide) (by decide) rfl h30.source rfl
  have t4_12 := transport h30 8 4 3 rfl (by decide) (by decide) rfl e30_4 e30_3
  have t7_3 := transport h31 1 5 4 rfl (by decide) (by decide) h31.source e31_5 rfl
  have t7_5 := transport h31 1 4 2 rfl (by decide) (by decide) h31.source rfl h31.target
  have t8_7 := transport h31 2 1 4 rfl (by decide) (by decide) h31.target h31.source rfl
  have t8_5 := transport h31 2 4 8 rfl (by decide) (by decide) h31.target rfl rfl
  have t5_6 := transport h31 4 8 2 rfl (by decide) (by decide) rfl rfl h31.target
  have t5_8 := transport h31 4 2 1 rfl (by decide) (by decide) rfl h31.target h31.source
  have t5_7 := transport h31 4 1 5 rfl (by decide) (by decide) rfl h31.source e31_5
  have t3_5 := transport h31 5 4 1 rfl (by decide) (by decide) e31_5 rfl h31.source
  have t6_8 := transport h31 8 2 4 rfl (by decide) (by decide) rfl h31.target rfl
  have t8_13 := transport h40 2 7 5 rfl (by decide) (by decide) h40.target rfl rfl
  have t8_11 := transport h40 2 5 4 rfl (by decide) (by decide) h40.target rfl rfl
  have t8_10 := transport h40 2 4 3 rfl (by decide) (by decide) h40.target rfl e40_3
  have t9_8 := transport h40 3 2 4 rfl (by decide) (by decide) e40_3 h40.target rfl
  have t10_9 := transport h40 4 3 2 rfl (by decide) (by decide) rfl e40_3 h40.target
  have t10_8 := transport h40 4 2 5 rfl (by decide) (by decide) rfl h40.target rfl
  have t11_10 := transport h40 5 4 2 rfl (by decide) (by decide) rfl rfl h40.target
  have t11_8 := transport h40 5 2 7 rfl (by decide) (by decide) rfl h40.target rfl
  have t13_11 := transport h40 7 5 2 rfl (by decide) (by decide) rfl rfl h40.target
  have t8_6 := close7 h (show h.graph.degree v = 7 by omega) t8_13 t8_11 t8_10 t8_9 t8_7 t8_5
  refine ⟨(fun i => ([u, (f16 5), (f30 6), (f30 7), (f30 8), (f31 4), (f31 8), u, v, (f14 3), (f40 4), (f40 5), (f14 4), (f40 7)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t8_7.edge t7_1.edge d7 (by decide), ⟨⟨t1_2.edge, t1_2⟩, ⟨t1_7.edge, t1_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t8_7.edge t7_2.edge d7 (by decide), ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_7.edge, t2_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t8_5.edge ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_5.edge))) d5 (by decide), ⟨⟨t3_5.edge, t3_5⟩, ⟨t3_7.edge, t3_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t8_9.edge t9_4.edge d9 (by decide), ⟨⟨t4_12.edge, t4_12⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t8_5.edge, ⟨⟨t5_6.edge, t5_6⟩, ⟨t5_8.edge, t5_8⟩, ⟨t5_7.edge, t5_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t8_6.edge, ⟨⟨((t8_6.rotate h).rotate h).edge, ((t8_6.rotate h).rotate h)⟩, ⟨t6_8.edge, t6_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t8_7.edge, ⟨⟨t7_1.edge, t7_1⟩, ⟨t7_2.edge, t7_2⟩, ⟨t7_3.edge, t7_3⟩, ⟨t7_5.edge, t7_5⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_12.edge, t7_12⟩, trivial⟩⟩,
    ⟨d8, .self 2, ⟨⟨t8_5.edge, t8_5⟩, ⟨t8_6.edge, t8_6⟩, ⟨t8_13.edge, t8_13⟩, ⟨t8_11.edge, t8_11⟩, ⟨t8_10.edge, t8_10⟩, ⟨t8_9.edge, t8_9⟩, ⟨t8_7.edge, t8_7⟩, trivial⟩⟩,
    ⟨d9, one h t8_9.edge, ⟨⟨t9_4.edge, t9_4⟩, ⟨t9_12.edge, t9_12⟩, ⟨t9_7.edge, t9_7⟩, ⟨t9_8.edge, t9_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, one h t8_10.edge, ⟨⟨t10_9.edge, t10_9⟩, ⟨t10_8.edge, t10_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, one h t8_11.edge, ⟨⟨t11_10.edge, t11_10⟩, ⟨t11_8.edge, t11_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t13_11.edge))), trivial⟩, trivial⟩⟩,
    ⟨d12, two h t8_9.edge t9_12.edge d9 (by decide), ⟨⟨t12_1.edge, t12_1⟩, ⟨t12_7.edge, t12_7⟩, ⟨t12_9.edge, t12_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_12.edge))), trivial⟩, trivial⟩⟩,
    ⟨d13, one h t8_13.edge, ⟨⟨t13_11.edge, t13_11⟩, ⟨(t8_6.rotate h).edge, (t8_6.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t8_6.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1139 (active : Live h u v pc1139) :
    ∃ F, Glued h pc1139 u v F := by
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f36,h36⟩ := rule rule019_2 (active 36 (by decide +kernel)) rfl
  obtain ⟨f40,h40⟩ := rule rule021_2 (active 40 (by decide +kernel)) rfl
  have e18_4 : f18 4 = (f14 3) := (Frame.forced (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e36_3 : f36 3 = (f14 3) := (Frame.forced (side h36 false 1 2 3 rfl (by decide) (by decide) h36.source h36.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e40_3 : f40 3 = (f14 3) := (Frame.forced (side h40 false 1 2 3 rfl (by decide) (by decide) h40.source h40.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e18_5 : f18 5 = (f14 4) := (Frame.forced (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e36_4 : f36 4 = (f14 4) := (Frame.forced (side h36 false 1 3 4 rfl (by decide) (by decide) h36.source e36_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e40_6 : f40 6 = (f14 4) := (Frame.forced (side h40 false 1 3 6 rfl (by decide) (by decide) h40.source e40_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e18_3 : f18 3 = (f15 3) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e36_7 : f36 7 = (f15 4) := (align h15 h36 2 5 4 7 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h14.source ▸ h14.exact 1 7 rfl rfl (by decide))).symm.trans rfl
  have e36_6 : f36 6 = (f15 5) := (align h15 h36 3 4 5 6 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h14.source ▸ h14.exact 1 7 rfl rfl (by decide))).symm.trans rfl
  have d1 := interval h15 h18 3 3 rfl e18_3 5 5 rfl rfl
  have d2 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d3 := interval h36 h36 5 5 rfl rfl 6 6 rfl rfl
  have d4 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d5 := interval h36 h15 7 4 e36_7 rfl 6 6 rfl rfl
  have d6 := interval h14 h14 1 1 h14.source h14.source 7 7 rfl rfl
  have d7 := interval h14 h40 2 2 h14.target h40.target 7 7 rfl rfl
  have d8 := interval h36 h14 3 3 e36_3 rfl 6 6 rfl rfl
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
  have t6_4 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl rfl
  have t6_5 := transport h15 1 4 3 rfl (by decide) (by decide) h15.source rfl rfl
  have t6_1 := transport h15 1 3 2 rfl (by decide) (by decide) h15.source rfl h15.target
  have t7_6 := transport h15 2 1 3 rfl (by decide) (by decide) h15.target h15.source rfl
  have t1_7 := transport h15 3 2 1 rfl (by decide) (by decide) rfl h15.target h15.source
  have t1_6 := transport h15 3 1 4 rfl (by decide) (by decide) rfl h15.source rfl
  have t5_1 := transport h15 4 3 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t5_6 := transport h15 4 1 5 rfl (by decide) (by decide) rfl h15.source rfl
  have t4_5 := transport h15 5 4 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t8_2 := transport h18 4 6 5 rfl (by decide) (by decide) e18_4 rfl e18_5
  have t11_8 := transport h18 5 4 6 rfl (by decide) (by decide) e18_5 e18_4 rfl
  have t2_11 := transport h18 6 5 4 rfl (by decide) (by decide) rfl e18_5 e18_4
  have t6_11 := transport h36 1 4 5 rfl (by decide) (by decide) h36.source e36_4 rfl
  have t6_3 := transport h36 1 5 6 rfl (by decide) (by decide) h36.source rfl e36_6
  have t11_3 := transport h36 4 5 1 rfl (by decide) (by decide) e36_4 rfl h36.source
  have t3_4 := transport h36 5 6 1 rfl (by decide) (by decide) rfl e36_6 h36.source
  have t3_6 := transport h36 5 1 4 rfl (by decide) (by decide) rfl h36.source e36_4
  have t4_6 := transport h36 6 1 5 rfl (by decide) (by decide) e36_6 h36.source rfl
  have t7_12 := transport h40 2 7 5 rfl (by decide) (by decide) h40.target rfl rfl
  have t7_10 := transport h40 2 5 4 rfl (by decide) (by decide) h40.target rfl rfl
  have t7_9 := transport h40 2 4 3 rfl (by decide) (by decide) h40.target rfl e40_3
  have t8_7 := transport h40 3 2 4 rfl (by decide) (by decide) e40_3 h40.target rfl
  have t9_8 := transport h40 4 3 2 rfl (by decide) (by decide) rfl e40_3 h40.target
  have t9_7 := transport h40 4 2 5 rfl (by decide) (by decide) rfl h40.target rfl
  have t10_9 := transport h40 5 4 2 rfl (by decide) (by decide) rfl rfl h40.target
  have t10_7 := transport h40 5 2 7 rfl (by decide) (by decide) rfl h40.target rfl
  have t12_10 := transport h40 7 5 2 rfl (by decide) (by decide) rfl rfl h40.target
  refine ⟨(fun i => ([u, (f15 3), (f18 6), (f36 5), (f15 5), (f15 4), u, v, (f14 3), (f40 4), (f40 5), (f14 4), (f40 7)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_7.edge))), ⟨⟨t1_7.edge, t1_7⟩, ⟨t1_6.edge, t1_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t7_8.edge t8_2.edge d8 (by decide), ⟨⟨t2_11.edge, t2_11⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t7_6.edge t6_3.edge d6 (by decide), ⟨⟨t3_4.edge, t3_4⟩, ⟨t3_6.edge, t3_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t7_6.edge t6_4.edge d6 (by decide), ⟨⟨t4_5.edge, t4_5⟩, ⟨t4_6.edge, t4_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t7_6.edge t6_5.edge d6 (by decide), ⟨⟨t5_1.edge, t5_1⟩, ⟨t5_6.edge, t5_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t7_6.edge, ⟨⟨t6_1.edge, t6_1⟩, ⟨t6_7.edge, t6_7⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_11.edge, t6_11⟩, ⟨t6_3.edge, t6_3⟩, ⟨t6_4.edge, t6_4⟩, ⟨t6_5.edge, t6_5⟩, trivial⟩⟩,
    ⟨d7, .self 2, ⟨⟨t7_12.edge, t7_12⟩, ⟨t7_10.edge, t7_10⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_6.edge, t7_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, one h t7_8.edge, ⟨⟨t8_2.edge, t8_2⟩, ⟨t8_11.edge, t8_11⟩, ⟨t8_6.edge, t8_6⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, one h t7_9.edge, ⟨⟨t9_8.edge, t9_8⟩, ⟨t9_7.edge, t9_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, one h t7_10.edge, ⟨⟨t10_9.edge, t10_9⟩, ⟨t10_7.edge, t10_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, two h t7_8.edge t8_11.edge d8 (by decide), ⟨⟨t11_3.edge, t11_3⟩, ⟨t11_6.edge, t11_6⟩, ⟨t11_8.edge, t11_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_11.edge))), trivial⟩, trivial⟩⟩,
    ⟨d12, one h t7_12.edge, ⟨⟨t12_10.edge, t12_10⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_12.edge))), trivial⟩, trivial⟩⟩, trivial⟩

end DFlat.Rules.Propagation
