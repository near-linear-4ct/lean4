import DFlat.Rules.Close

namespace DFlat.Rules.Propagation
open Plane Rotation
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
variable {n e f : Nat} {M : Plane.Rotation n e f}
    {u v : Fin (n+1)} (h : M.Triangulated)

theorem glue727 (active : Live h u v pc727) :
    ∃ F, Glued h pc727 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f31,h31⟩ := rule rule017_1 (active 31 (by decide +kernel)) rfl
  have e18_3 : f18 3 = (f13 3) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e31_4 : f31 4 = (f13 3) := (Frame.forced (side h31 true 1 2 4 rfl (by decide) (by decide) h31.source h31.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e31_5 : f31 5 = (f13 4) := (Frame.forced (side h31 false 4 1 5 rfl (by decide) (by decide) e31_4 h31.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e16_3 : f16 3 = (f14 3) := (Frame.forced (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e18_4 : f18 4 = (f14 3) := (Frame.forced (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e31_3 : f31 3 = (f14 3) := (Frame.forced (side h31 false 1 2 3 rfl (by decide) (by decide) h31.source h31.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e16_4 : f16 4 = (f14 4) := (Frame.forced (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source e16_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e18_5 : f18 5 = (f14 4) := (Frame.forced (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e31_7 : f31 7 = (f16 5) := (align h31 h16 4 3 7 5 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h13.source ▸ h13.exact 1 7 rfl rfl (by decide))).trans rfl
  have d1 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d4 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d5 := interval h13 h13 2 2 h13.target h13.target 7 0 rfl rfl
  have d6 := interval h31 h14 3 3 e31_3 rfl 6 6 rfl rfl
  have d7 := interval h13 h18 3 3 rfl e18_3 5 5 rfl rfl
  have d8 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d9 := interval h31 h31 6 6 rfl rfl 6 6 rfl rfl
  have d10 := interval h31 h31 8 8 rfl rfl 6 0 rfl rfl
  have t4_8 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t4_7 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t5_4 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t7_5 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t7_4 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t8_7 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t4_5 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t4_6 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t5_6 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t6_2 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t6_4 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t2_4 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t4_2 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source e16_4 rfl
  have t2_1 := transport h16 4 5 1 rfl (by decide) (by decide) e16_4 rfl h16.source
  have t1_4 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source e16_4
  have t6_3 := transport h18 4 6 5 rfl (by decide) (by decide) e18_4 rfl e18_5
  have t2_6 := transport h18 5 4 6 rfl (by decide) (by decide) e18_5 e18_4 rfl
  have t3_2 := transport h18 6 5 4 rfl (by decide) (by decide) rfl e18_5 e18_4
  have t4_1 := transport h31 1 7 6 rfl (by decide) (by decide) h31.source e31_7 rfl
  have t4_9 := transport h31 1 6 5 rfl (by decide) (by decide) h31.source rfl e31_5
  have t5_7 := transport h31 2 4 8 rfl (by decide) (by decide) h31.target e31_4 rfl
  have t7_10 := transport h31 4 8 2 rfl (by decide) (by decide) e31_4 rfl h31.target
  have t8_4 := transport h31 5 1 6 rfl (by decide) (by decide) e31_5 h31.source rfl
  have t9_8 := transport h31 6 5 1 rfl (by decide) (by decide) rfl e31_5 h31.source
  have t9_4 := transport h31 6 1 7 rfl (by decide) (by decide) rfl h31.source e31_7
  have t1_9 := transport h31 7 6 1 rfl (by decide) (by decide) e31_7 rfl h31.source
  have t10_5 := transport h31 8 2 4 rfl (by decide) (by decide) rfl h31.target e31_4
  refine ⟨(fun i => ([u, (f16 5), (f14 4), (f18 6), u, v, (f14 3), (f13 3), (f13 4), (f31 6), (f31 8)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t5_4.edge t4_1.edge d4 (by decide), ⟨⟨t1_9.edge, t1_9⟩, ⟨t1_4.edge, t1_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t5_6.edge t6_2.edge d6 (by decide), ⟨⟨t2_1.edge, t2_1⟩, ⟨t2_4.edge, t2_4⟩, ⟨t2_6.edge, t2_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t5_6.edge t6_3.edge d6 (by decide), ⟨⟨t3_2.edge, t3_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t5_4.edge, ⟨⟨t4_1.edge, t4_1⟩, ⟨t4_9.edge, t4_9⟩, ⟨t4_8.edge, t4_8⟩, ⟨t4_7.edge, t4_7⟩, ⟨t4_5.edge, t4_5⟩, ⟨t4_6.edge, t4_6⟩, ⟨t4_2.edge, t4_2⟩, trivial⟩⟩,
    ⟨d5, .self 2, ⟨⟨t5_6.edge, t5_6⟩, ⟨t5_4.edge, t5_4⟩, ⟨t5_7.edge, t5_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t5_6.edge, ⟨⟨t6_3.edge, t6_3⟩, ⟨t6_2.edge, t6_2⟩, ⟨t6_4.edge, t6_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t5_7.edge, ⟨⟨t7_10.edge, t7_10⟩, ⟨t7_5.edge, t7_5⟩, ⟨t7_4.edge, t7_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t5_4.edge t4_8.edge d4 (by decide), ⟨⟨t8_7.edge, t8_7⟩, ⟨t8_4.edge, t8_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t5_4.edge t4_9.edge d4 (by decide), ⟨⟨t9_8.edge, t9_8⟩, ⟨t9_4.edge, t9_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_5.edge))), ⟨⟨t10_5.edge, t10_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue737 (active : Live h u v pc737) :
    ∃ F, Glued h pc737 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f30,h30⟩ := rule rule016_2 (active 30 (by decide +kernel)) rfl
  obtain ⟨f31,h31⟩ := rule rule017_1 (active 31 (by decide +kernel)) rfl
  have e31_4 : f31 4 = (f13 3) := (Frame.forced (side h31 true 1 2 4 rfl (by decide) (by decide) h31.source h31.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e31_5 : f31 5 = (f13 4) := (Frame.forced (side h31 false 4 1 5 rfl (by decide) (by decide) e31_4 h31.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e16_3 : f16 3 = (f14 3) := (Frame.forced (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e30_3 : f30 3 = (f14 3) := (Frame.forced (side h30 false 1 2 3 rfl (by decide) (by decide) h30.source h30.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e31_3 : f31 3 = (f14 3) := (Frame.forced (side h31 false 1 2 3 rfl (by decide) (by decide) h31.source h31.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e16_4 : f16 4 = (f14 4) := (Frame.forced (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source e16_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e30_4 : f30 4 = (f14 4) := (Frame.forced (side h30 false 1 3 4 rfl (by decide) (by decide) h30.source e30_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e30_5 : f30 5 = (f16 5) := (Frame.forced (side h30 false 1 4 5 rfl (by decide) (by decide) h30.source e30_4) (side h16 false 1 4 5 rfl (by decide) (by decide) h16.source e16_4)).trans rfl
  have e30_7 : f30 7 = (f13 4) := (align h13 h30 2 5 4 7 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h13.source ▸ h13.exact 1 7 rfl rfl (by decide))).symm.trans rfl
  have e31_7 : f31 7 = (f16 5) := (align h31 h16 4 3 7 5 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h13.source ▸ h13.exact 1 7 rfl rfl (by decide))).trans rfl
  have e31_6 : f31 6 = (f30 6) := (align h31 h30 3 4 6 6 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h13.source ▸ h13.exact 1 7 rfl rfl (by decide))).trans rfl
  have d1 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d2 := interval h30 h30 8 8 rfl rfl 7 0 rfl rfl
  have d3 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d4 := interval h13 h13 2 2 h13.target h13.target 7 0 rfl rfl
  have d5 := interval h30 h14 3 3 e30_3 rfl 6 6 rfl rfl
  have d6 := interval h13 h31 3 4 rfl e31_4 5 5 rfl rfl
  have d7 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d8 := interval h30 h30 6 6 rfl rfl 6 6 rfl rfl
  have d9 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d10 := interval h31 h31 8 8 rfl rfl 6 0 rfl rfl
  have t3_7 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t3_6 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t4_3 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t6_4 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t6_3 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t7_6 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t3_4 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t3_5 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t4_5 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t5_1 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t5_3 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t1_3 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t3_1 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source e16_4 rfl
  have t1_9 := transport h16 4 5 1 rfl (by decide) (by decide) e16_4 rfl h16.source
  have t9_3 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source e16_4
  have t3_9 := transport h30 1 5 6 rfl (by decide) (by decide) h30.source e30_5 rfl
  have t3_8 := transport h30 1 6 7 rfl (by decide) (by decide) h30.source rfl e30_7
  have t5_2 := transport h30 3 8 4 rfl (by decide) (by decide) e30_3 rfl e30_4
  have t1_5 := transport h30 4 3 8 rfl (by decide) (by decide) e30_4 e30_3 rfl
  have t9_8 := transport h30 5 6 1 rfl (by decide) (by decide) e30_5 rfl h30.source
  have t8_7 := transport h30 6 7 1 rfl (by decide) (by decide) rfl e30_7 h30.source
  have t8_3 := transport h30 6 1 5 rfl (by decide) (by decide) rfl h30.source e30_5
  have t7_3 := transport h30 7 1 6 rfl (by decide) (by decide) e30_7 h30.source rfl
  have t2_1 := transport h30 8 4 3 rfl (by decide) (by decide) rfl e30_4 e30_3
  have t4_6 := transport h31 2 4 8 rfl (by decide) (by decide) h31.target e31_4 rfl
  have t6_10 := transport h31 4 8 2 rfl (by decide) (by decide) e31_4 rfl h31.target
  have t10_4 := transport h31 8 2 4 rfl (by decide) (by decide) rfl h31.target e31_4
  refine ⟨(fun i => ([u, (f14 4), (f30 8), u, v, (f14 3), (f13 3), (f13 4), (f30 6), (f16 5), (f31 8)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t4_5.edge t5_1.edge d5 (by decide), ⟨⟨t1_9.edge, t1_9⟩, ⟨t1_3.edge, t1_3⟩, ⟨t1_5.edge, t1_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t4_5.edge t5_2.edge d5 (by decide), ⟨⟨t2_1.edge, t2_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t4_3.edge, ⟨⟨t3_1.edge, t3_1⟩, ⟨t3_9.edge, t3_9⟩, ⟨t3_8.edge, t3_8⟩, ⟨t3_7.edge, t3_7⟩, ⟨t3_6.edge, t3_6⟩, ⟨t3_4.edge, t3_4⟩, ⟨t3_5.edge, t3_5⟩, trivial⟩⟩,
    ⟨d4, .self 2, ⟨⟨t4_5.edge, t4_5⟩, ⟨t4_3.edge, t4_3⟩, ⟨t4_6.edge, t4_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t4_5.edge, ⟨⟨t5_2.edge, t5_2⟩, ⟨t5_1.edge, t5_1⟩, ⟨t5_3.edge, t5_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t4_6.edge, ⟨⟨t6_10.edge, t6_10⟩, ⟨t6_4.edge, t6_4⟩, ⟨t6_3.edge, t6_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, two h t4_3.edge t3_7.edge d3 (by decide), ⟨⟨t7_6.edge, t7_6⟩, ⟨t7_3.edge, t7_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t4_3.edge t3_8.edge d3 (by decide), ⟨⟨t8_7.edge, t8_7⟩, ⟨t8_3.edge, t8_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t4_3.edge t3_9.edge d3 (by decide), ⟨⟨t9_8.edge, t9_8⟩, ⟨t9_3.edge, t9_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_4.edge))), ⟨⟨t10_4.edge, t10_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue753 (active : Live h u v pc753) :
    ∃ F, Glued h pc753 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f32,h32⟩ := rule rule017_2 (active 32 (by decide +kernel)) rfl
  have e15_3 : f15 3 = (f13 3) := (Frame.forced (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e17_4 : f17 4 = (f13 3) := (Frame.forced (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e32_3 : f32 3 = (f13 3) := (Frame.forced (side h32 true 1 2 3 rfl (by decide) (by decide) h32.source h32.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e15_4 : f15 4 = (f13 4) := (Frame.forced (side h15 false 3 1 4 rfl (by decide) (by decide) e15_3 h15.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e17_5 : f17 5 = (f13 4) := (Frame.forced (side h17 false 4 1 5 rfl (by decide) (by decide) e17_4 h17.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e17_3 : f17 3 = (f14 3) := (Frame.forced (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e32_4 : f32 4 = (f14 3) := (Frame.forced (side h32 false 1 2 4 rfl (by decide) (by decide) h32.source h32.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e32_5 : f32 5 = (f14 4) := (Frame.forced (side h32 false 1 4 5 rfl (by decide) (by decide) h32.source e32_4) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e32_7 : f32 7 = (f15 5) := (align h15 h32 3 4 5 7 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h13.source ▸ h13.exact 1 7 rfl rfl (by decide))).symm.trans rfl
  have d1 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d2 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have d3 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d4 := interval h13 h13 2 2 h13.target h13.target 7 0 rfl rfl
  have d5 := interval h32 h13 3 3 e32_3 rfl 6 6 rfl rfl
  have d6 := interval h14 h17 3 3 rfl e17_3 5 5 rfl rfl
  have d7 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d8 := interval h32 h32 6 6 rfl rfl 6 6 rfl rfl
  have d9 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d10 := interval h32 h32 8 8 rfl rfl 6 0 rfl rfl
  have t3_1 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t3_5 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t4_3 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t5_4 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t5_3 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t1_5 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t3_4 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t3_6 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t4_6 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t6_7 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t6_3 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t7_3 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t3_9 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl e15_4
  have t1_3 := transport h15 4 1 5 rfl (by decide) (by decide) e15_4 h15.source rfl
  have t9_1 := transport h15 5 4 1 rfl (by decide) (by decide) rfl e15_4 h15.source
  have t5_1 := transport h17 4 5 6 rfl (by decide) (by decide) e17_4 e17_5 rfl
  have t1_2 := transport h17 5 6 4 rfl (by decide) (by decide) e17_5 rfl e17_4
  have t2_5 := transport h17 6 4 5 rfl (by decide) (by decide) rfl e17_4 e17_5
  have t3_7 := transport h32 1 5 6 rfl (by decide) (by decide) h32.source e32_5 rfl
  have t3_8 := transport h32 1 6 7 rfl (by decide) (by decide) h32.source rfl e32_7
  have t4_10 := transport h32 2 8 4 rfl (by decide) (by decide) h32.target rfl e32_4
  have t6_4 := transport h32 4 2 8 rfl (by decide) (by decide) e32_4 h32.target rfl
  have t7_8 := transport h32 5 6 1 rfl (by decide) (by decide) e32_5 rfl h32.source
  have t8_9 := transport h32 6 7 1 rfl (by decide) (by decide) rfl e32_7 h32.source
  have t8_3 := transport h32 6 1 5 rfl (by decide) (by decide) rfl h32.source e32_5
  have t9_3 := transport h32 7 1 6 rfl (by decide) (by decide) e32_7 h32.source rfl
  have t10_6 := transport h32 8 4 2 rfl (by decide) (by decide) rfl e32_4 h32.target
  refine ⟨(fun i => ([u, (f13 4), (f17 6), u, v, (f13 3), (f14 3), (f14 4), (f32 6), (f15 5), (f32 8)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t4_3.edge t3_1.edge d3 (by decide), ⟨⟨t1_2.edge, t1_2⟩, ⟨t1_5.edge, t1_5⟩, ⟨t1_3.edge, t1_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_4.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_5.edge))) d5 (by decide), ⟨⟨t2_5.edge, t2_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t4_3.edge, ⟨⟨t3_1.edge, t3_1⟩, ⟨t3_5.edge, t3_5⟩, ⟨t3_4.edge, t3_4⟩, ⟨t3_6.edge, t3_6⟩, ⟨t3_7.edge, t3_7⟩, ⟨t3_8.edge, t3_8⟩, ⟨t3_9.edge, t3_9⟩, trivial⟩⟩,
    ⟨d4, .self 2, ⟨⟨t4_10.edge, t4_10⟩, ⟨t4_6.edge, t4_6⟩, ⟨t4_3.edge, t4_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_4.edge))), ⟨⟨t5_4.edge, t5_4⟩, ⟨t5_3.edge, t5_3⟩, ⟨t5_1.edge, t5_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t4_6.edge, ⟨⟨t6_7.edge, t6_7⟩, ⟨t6_3.edge, t6_3⟩, ⟨t6_4.edge, t6_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, two h t4_6.edge t6_7.edge d6 (by decide), ⟨⟨t7_8.edge, t7_8⟩, ⟨t7_3.edge, t7_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t4_3.edge t3_8.edge d3 (by decide), ⟨⟨t8_9.edge, t8_9⟩, ⟨t8_3.edge, t8_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t4_3.edge t3_9.edge d3 (by decide), ⟨⟨t9_1.edge, t9_1⟩, ⟨t9_3.edge, t9_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, one h t4_10.edge, ⟨⟨t10_6.edge, t10_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue763 (active : Live h u v pc763) :
    ∃ F, Glued h pc763 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f29,h29⟩ := rule rule016_1 (active 29 (by decide +kernel)) rfl
  obtain ⟨f32,h32⟩ := rule rule017_2 (active 32 (by decide +kernel)) rfl
  have e15_3 : f15 3 = (f13 3) := (Frame.forced (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e29_3 : f29 3 = (f13 3) := (Frame.forced (side h29 true 1 2 3 rfl (by decide) (by decide) h29.source h29.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e32_3 : f32 3 = (f13 3) := (Frame.forced (side h32 true 1 2 3 rfl (by decide) (by decide) h32.source h32.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e15_4 : f15 4 = (f13 4) := (Frame.forced (side h15 false 3 1 4 rfl (by decide) (by decide) e15_3 h15.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e29_4 : f29 4 = (f13 4) := (Frame.forced (side h29 false 3 1 4 rfl (by decide) (by decide) e29_3 h29.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e32_4 : f32 4 = (f14 3) := (Frame.forced (side h32 false 1 2 4 rfl (by decide) (by decide) h32.source h32.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e32_5 : f32 5 = (f14 4) := (Frame.forced (side h32 false 1 4 5 rfl (by decide) (by decide) h32.source e32_4) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e29_5 : f29 5 = (f15 5) := (Frame.forced (side h29 true 1 4 5 rfl (by decide) (by decide) h29.source e29_4) (side h15 true 1 4 5 rfl (by decide) (by decide) h15.source e15_4)).trans rfl
  have e29_7 : f29 7 = (f14 4) := (align h29 h14 5 2 7 4 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h13.source ▸ h13.exact 1 7 rfl rfl (by decide))).trans rfl
  have e32_7 : f32 7 = (f15 5) := (align h15 h32 3 4 5 7 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h13.source ▸ h13.exact 1 7 rfl rfl (by decide))).symm.trans rfl
  have e29_6 : f29 6 = (f32 6) := (align h29 h32 4 3 6 6 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h13.source ▸ h13.exact 1 7 rfl rfl (by decide))).trans rfl
  have d1 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d2 := interval h29 h29 8 8 rfl rfl 7 0 rfl rfl
  have d3 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d4 := interval h13 h13 2 2 h13.target h13.target 7 0 rfl rfl
  have d5 := interval h29 h13 3 3 e29_3 rfl 6 6 rfl rfl
  have d6 := interval h14 h32 3 4 rfl e32_4 5 5 rfl rfl
  have d7 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d8 := interval h29 h29 6 6 e29_6 e29_6 6 6 rfl rfl
  have d9 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d10 := interval h32 h32 8 8 rfl rfl 6 0 rfl rfl
  have t3_1 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t3_5 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t4_3 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t5_4 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t5_3 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t1_5 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t3_4 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t3_6 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t4_6 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t6_7 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t6_3 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t7_3 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t3_9 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl e15_4
  have t1_3 := transport h15 4 1 5 rfl (by decide) (by decide) e15_4 h15.source rfl
  have t9_1 := transport h15 5 4 1 rfl (by decide) (by decide) rfl e15_4 h15.source
  have t3_7 := transport h29 1 7 6 rfl (by decide) (by decide) h29.source e29_7 e29_6
  have t3_8 := transport h29 1 6 5 rfl (by decide) (by decide) h29.source e29_6 e29_5
  have t5_1 := transport h29 3 4 8 rfl (by decide) (by decide) e29_3 e29_4 rfl
  have t1_2 := transport h29 4 8 3 rfl (by decide) (by decide) e29_4 rfl e29_3
  have t9_3 := transport h29 5 1 6 rfl (by decide) (by decide) e29_5 h29.source e29_6
  have t8_9 := transport h29 6 5 1 rfl (by decide) (by decide) e29_6 e29_5 h29.source
  have t8_3 := transport h29 6 1 7 rfl (by decide) (by decide) e29_6 h29.source e29_7
  have t7_8 := transport h29 7 6 1 rfl (by decide) (by decide) e29_7 e29_6 h29.source
  have t2_5 := transport h29 8 3 4 rfl (by decide) (by decide) rfl e29_3 e29_4
  have t4_10 := transport h32 2 8 4 rfl (by decide) (by decide) h32.target rfl e32_4
  have t6_4 := transport h32 4 2 8 rfl (by decide) (by decide) e32_4 h32.target rfl
  have t10_6 := transport h32 8 4 2 rfl (by decide) (by decide) rfl e32_4 h32.target
  refine ⟨(fun i => ([u, (f13 4), (f29 8), u, v, (f13 3), (f14 3), (f14 4), (f32 6), (f15 5), (f32 8)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t4_3.edge t3_1.edge d3 (by decide), ⟨⟨t1_2.edge, t1_2⟩, ⟨t1_5.edge, t1_5⟩, ⟨t1_3.edge, t1_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_4.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_5.edge))) d5 (by decide), ⟨⟨t2_5.edge, t2_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t4_3.edge, ⟨⟨t3_1.edge, t3_1⟩, ⟨t3_5.edge, t3_5⟩, ⟨t3_4.edge, t3_4⟩, ⟨t3_6.edge, t3_6⟩, ⟨t3_7.edge, t3_7⟩, ⟨t3_8.edge, t3_8⟩, ⟨t3_9.edge, t3_9⟩, trivial⟩⟩,
    ⟨d4, .self 2, ⟨⟨t4_10.edge, t4_10⟩, ⟨t4_6.edge, t4_6⟩, ⟨t4_3.edge, t4_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_4.edge))), ⟨⟨t5_4.edge, t5_4⟩, ⟨t5_3.edge, t5_3⟩, ⟨t5_1.edge, t5_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t4_6.edge, ⟨⟨t6_7.edge, t6_7⟩, ⟨t6_3.edge, t6_3⟩, ⟨t6_4.edge, t6_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, two h t4_6.edge t6_7.edge d6 (by decide), ⟨⟨t7_8.edge, t7_8⟩, ⟨t7_3.edge, t7_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t4_3.edge t3_8.edge d3 (by decide), ⟨⟨t8_9.edge, t8_9⟩, ⟨t8_3.edge, t8_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t4_3.edge t3_9.edge d3 (by decide), ⟨⟨t9_1.edge, t9_1⟩, ⟨t9_3.edge, t9_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, one h t4_10.edge, ⟨⟨t10_6.edge, t10_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue779 (active : Live h u v pc779) :
    ∃ F, Glued h pc779 u v F := by
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f33,h33⟩ := rule rule018_1 (active 33 (by decide +kernel)) rfl
  have e16_3 : f16 3 = (f14 3) := (Frame.forced (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e17_3 : f17 3 = (f14 3) := (Frame.forced (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e16_4 : f16 4 = (f14 4) := (Frame.forced (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source e16_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e17_4 : f17 4 = (f15 3) := (Frame.forced (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e33_3 : f33 3 = (f15 3) := (Frame.forced (side h33 true 1 2 3 rfl (by decide) (by decide) h33.source h33.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e17_5 : f17 5 = (f15 4) := (Frame.forced (side h17 false 4 1 5 rfl (by decide) (by decide) e17_4 h17.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e33_6 : f33 6 = (f15 4) := (Frame.forced (side h33 false 3 1 6 rfl (by decide) (by decide) e33_3 h33.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e33_7 : f33 7 = (f15 5) := (Frame.forced (side h33 false 6 1 7 rfl (by decide) (by decide) e33_6 h33.source) (side h15 false 4 1 5 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e33_5 : f33 5 = (f17 6) := (Frame.forced (side h33 false 3 6 5 rfl (by decide) (by decide) e33_3 e33_6) (side h17 false 4 5 6 rfl (by decide) (by decide) e17_4 e17_5)).trans rfl
  have d1 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d2 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d3 := interval h14 h17 3 3 rfl e17_3 5 5 rfl rfl
  have d4 := interval h14 h14 1 1 h14.source h14.source 7 7 rfl rfl
  have d5 := interval h33 h14 2 2 h33.target h14.target 8 0 rfl rfl
  have d6 := interval h15 h33 3 3 rfl e33_3 5 5 rfl rfl
  have d7 := interval h33 h33 4 4 rfl rfl 5 5 rfl rfl
  have d8 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have d9 := interval h33 h15 6 4 e33_6 rfl 6 6 rfl rfl
  have d10 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have t4_5 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t4_3 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t5_3 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t3_1 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t3_4 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t1_4 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t4_10 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl rfl
  have t4_9 := transport h15 1 4 3 rfl (by decide) (by decide) h15.source rfl rfl
  have t4_6 := transport h15 1 3 2 rfl (by decide) (by decide) h15.source rfl h15.target
  have t5_4 := transport h15 2 1 3 rfl (by decide) (by decide) h15.target h15.source rfl
  have t6_5 := transport h15 3 2 1 rfl (by decide) (by decide) rfl h15.target h15.source
  have t6_4 := transport h15 3 1 4 rfl (by decide) (by decide) rfl h15.source rfl
  have t9_6 := transport h15 4 3 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t9_4 := transport h15 4 1 5 rfl (by decide) (by decide) rfl h15.source rfl
  have t10_9 := transport h15 5 4 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t4_1 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source e16_4 rfl
  have t1_2 := transport h16 4 5 1 rfl (by decide) (by decide) e16_4 rfl h16.source
  have t2_4 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source e16_4
  have t6_9 := transport h17 4 5 6 rfl (by decide) (by decide) e17_4 e17_5 rfl
  have t9_8 := transport h17 5 6 4 rfl (by decide) (by decide) e17_5 rfl e17_4
  have t8_6 := transport h17 6 4 5 rfl (by decide) (by decide) rfl e17_4 e17_5
  have t5_6 := transport h33 2 3 4 rfl (by decide) (by decide) h33.target e33_3 rfl
  have t6_8 := transport h33 3 5 4 rfl (by decide) (by decide) e33_3 e33_5 rfl
  have t6_7 := transport h33 3 4 2 rfl (by decide) (by decide) e33_3 rfl h33.target
  have t7_5 := transport h33 4 2 3 rfl (by decide) (by decide) rfl h33.target e33_3
  have t7_6 := transport h33 4 3 5 rfl (by decide) (by decide) rfl e33_3 e33_5
  have t8_7 := transport h33 5 4 3 rfl (by decide) (by decide) e33_5 rfl e33_3
  have t4_2 := close7 h (show h.graph.degree u = 7 by omega) t4_10 t4_9 t4_6 t4_5 t4_3 t4_1
  refine ⟨(fun i => ([u, (f14 4), (f16 5), (f14 3), u, v, (f15 3), (f33 4), (f17 6), (f15 4), (f15 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t5_3.edge t3_1.edge d3 (by decide), ⟨⟨t1_2.edge, t1_2⟩, ⟨t1_4.edge, t1_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t5_4.edge t4_2.edge d4 (by decide), ⟨⟨((t4_2.rotate h).rotate h).edge, ((t4_2.rotate h).rotate h)⟩, ⟨t2_4.edge, t2_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t5_3.edge, ⟨⟨t3_1.edge, t3_1⟩, ⟨t3_4.edge, t3_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t5_4.edge, ⟨⟨t4_1.edge, t4_1⟩, ⟨t4_2.edge, t4_2⟩, ⟨t4_10.edge, t4_10⟩, ⟨t4_9.edge, t4_9⟩, ⟨t4_6.edge, t4_6⟩, ⟨t4_5.edge, t4_5⟩, ⟨t4_3.edge, t4_3⟩, trivial⟩⟩,
    ⟨d5, .self 2, ⟨⟨t5_3.edge, t5_3⟩, ⟨t5_4.edge, t5_4⟩, ⟨t5_6.edge, t5_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t5_6.edge, ⟨⟨t6_5.edge, t6_5⟩, ⟨t6_4.edge, t6_4⟩, ⟨t6_9.edge, t6_9⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_7.edge, t6_7⟩, trivial⟩⟩,
    ⟨d7, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_5.edge))), ⟨⟨t7_5.edge, t7_5⟩, ⟨t7_6.edge, t7_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t5_6.edge t6_8.edge d6 (by decide), ⟨⟨t8_7.edge, t8_7⟩, ⟨t8_6.edge, t8_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t5_4.edge t4_9.edge d4 (by decide), ⟨⟨t9_8.edge, t9_8⟩, ⟨t9_6.edge, t9_6⟩, ⟨t9_4.edge, t9_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t5_4.edge t4_10.edge d4 (by decide), ⟨⟨t10_9.edge, t10_9⟩, ⟨(t4_2.rotate h).edge, (t4_2.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t4_2.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue787 (active : Live h u v pc787) :
    ∃ F, Glued h pc787 u v F := by
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f33,h33⟩ := rule rule018_1 (active 33 (by decide +kernel)) rfl
  have e16_3 : f16 3 = (f14 3) := (Frame.forced (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e18_4 : f18 4 = (f14 3) := (Frame.forced (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e16_4 : f16 4 = (f14 4) := (Frame.forced (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source e16_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e18_5 : f18 5 = (f14 4) := (Frame.forced (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e18_3 : f18 3 = (f15 3) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e33_3 : f33 3 = (f15 3) := (Frame.forced (side h33 true 1 2 3 rfl (by decide) (by decide) h33.source h33.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e33_6 : f33 6 = (f15 4) := (Frame.forced (side h33 false 3 1 6 rfl (by decide) (by decide) e33_3 h33.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e33_7 : f33 7 = (f15 5) := (Frame.forced (side h33 false 6 1 7 rfl (by decide) (by decide) e33_6 h33.source) (side h15 false 4 1 5 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have d1 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h14 h14 3 3 rfl rfl 5 6 rfl rfl
  have d3 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d4 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d5 := interval h14 h14 1 1 h14.source h14.source 7 7 rfl rfl
  have d6 := interval h33 h14 2 2 h33.target h14.target 8 0 rfl rfl
  have d7 := interval h15 h18 3 3 rfl e18_3 5 5 rfl rfl
  have d8 := interval h33 h33 4 4 rfl rfl 5 5 rfl rfl
  have d9 := interval h33 h33 5 5 rfl rfl 5 5 rfl rfl
  have d10 := interval h33 h15 6 4 e33_6 rfl 6 6 rfl rfl
  have d11 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have t5_6 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t5_2 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t6_2 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t2_3 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t2_5 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t3_5 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t5_11 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl rfl
  have t5_10 := transport h15 1 4 3 rfl (by decide) (by decide) h15.source rfl rfl
  have t5_7 := transport h15 1 3 2 rfl (by decide) (by decide) h15.source rfl h15.target
  have t6_5 := transport h15 2 1 3 rfl (by decide) (by decide) h15.target h15.source rfl
  have t7_6 := transport h15 3 2 1 rfl (by decide) (by decide) rfl h15.target h15.source
  have t7_5 := transport h15 3 1 4 rfl (by decide) (by decide) rfl h15.source rfl
  have t10_7 := transport h15 4 3 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t10_5 := transport h15 4 1 5 rfl (by decide) (by decide) rfl h15.source rfl
  have t11_10 := transport h15 5 4 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t5_3 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source e16_4 rfl
  have t3_1 := transport h16 4 5 1 rfl (by decide) (by decide) e16_4 rfl h16.source
  have t1_5 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source e16_4
  have t2_4 := transport h18 4 6 5 rfl (by decide) (by decide) e18_4 rfl e18_5
  have t3_2 := transport h18 5 4 6 rfl (by decide) (by decide) e18_5 e18_4 rfl
  have t4_3 := transport h18 6 5 4 rfl (by decide) (by decide) rfl e18_5 e18_4
  have t6_7 := transport h33 2 3 4 rfl (by decide) (by decide) h33.target e33_3 rfl
  have t7_10 := transport h33 3 6 5 rfl (by decide) (by decide) e33_3 e33_6 rfl
  have t7_9 := transport h33 3 5 4 rfl (by decide) (by decide) e33_3 rfl rfl
  have t7_8 := transport h33 3 4 2 rfl (by decide) (by decide) e33_3 rfl h33.target
  have t8_6 := transport h33 4 2 3 rfl (by decide) (by decide) rfl h33.target e33_3
  have t8_7 := transport h33 4 3 5 rfl (by decide) (by decide) rfl e33_3 rfl
  have t9_8 := transport h33 5 4 3 rfl (by decide) (by decide) rfl rfl e33_3
  have t9_7 := transport h33 5 3 6 rfl (by decide) (by decide) rfl e33_3 e33_6
  have t10_9 := transport h33 6 5 3 rfl (by decide) (by decide) e33_6 rfl e33_3
  have t5_1 := close7 h (show h.graph.degree u = 7 by omega) t5_11 t5_10 t5_7 t5_6 t5_2 t5_3
  refine ⟨(fun i => ([u, (f16 5), (f14 3), (f14 4), (f18 6), u, v, (f15 3), (f33 4), (f33 5), (f15 4), (f15 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t6_5.edge t5_1.edge d5 (by decide), ⟨⟨((t5_1.rotate h).rotate h).edge, ((t5_1.rotate h).rotate h)⟩, ⟨t1_5.edge, t1_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t6_2.edge, ⟨⟨t2_4.edge, t2_4⟩, ⟨t2_3.edge, t2_3⟩, ⟨t2_5.edge, t2_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t6_2.edge t2_3.edge d2 (by decide), ⟨⟨t3_1.edge, t3_1⟩, ⟨t3_5.edge, t3_5⟩, ⟨t3_2.edge, t3_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t6_2.edge t2_4.edge d2 (by decide), ⟨⟨t4_3.edge, t4_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t6_5.edge, ⟨⟨t5_1.edge, t5_1⟩, ⟨t5_11.edge, t5_11⟩, ⟨t5_10.edge, t5_10⟩, ⟨t5_7.edge, t5_7⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_2.edge, t5_2⟩, ⟨t5_3.edge, t5_3⟩, trivial⟩⟩,
    ⟨d6, .self 2, ⟨⟨t6_2.edge, t6_2⟩, ⟨t6_5.edge, t6_5⟩, ⟨t6_7.edge, t6_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t6_7.edge, ⟨⟨t7_6.edge, t7_6⟩, ⟨t7_5.edge, t7_5⟩, ⟨t7_10.edge, t7_10⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_8.edge, t7_8⟩, trivial⟩⟩,
    ⟨d8, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_6.edge))), ⟨⟨t8_6.edge, t8_6⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t6_7.edge t7_9.edge d7 (by decide), ⟨⟨t9_8.edge, t9_8⟩, ⟨t9_7.edge, t9_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t6_5.edge t5_10.edge d5 (by decide), ⟨⟨t10_9.edge, t10_9⟩, ⟨t10_7.edge, t10_7⟩, ⟨t10_5.edge, t10_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, two h t6_5.edge t5_11.edge d5 (by decide), ⟨⟨t11_10.edge, t11_10⟩, ⟨(t5_1.rotate h).edge, (t5_1.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t5_1.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩, trivial⟩

end DFlat.Rules.Propagation
