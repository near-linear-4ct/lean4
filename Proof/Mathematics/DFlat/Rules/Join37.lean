import DFlat.Rules.Close

namespace DFlat.Rules.Propagation
open Plane Rotation
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
variable {n e f : Nat} {M : Plane.Rotation n e f}
    {u v : Fin (n+1)} (h : M.Triangulated)

theorem glue1338 (active : Live h u v pc1338) :
    ∃ F, Glued h pc1338 u v F := by
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f44,h44⟩ := rule rule023_2 (active 44 (by decide +kernel)) rfl
  have e16_3 : f16 3 = (f14 3) := (Frame.forced (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e17_3 : f17 3 = (f14 3) := (Frame.forced (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e44_3 : f44 3 = (f14 3) := (Frame.forced (side h44 false 1 2 3 rfl (by decide) (by decide) h44.source h44.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e16_4 : f16 4 = (f14 4) := (Frame.forced (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source e16_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e44_4 : f44 4 = (f14 4) := (Frame.forced (side h44 false 1 3 4 rfl (by decide) (by decide) h44.source e44_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e17_4 : f17 4 = (f15 3) := (Frame.forced (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e17_5 : f17 5 = (f15 4) := (Frame.forced (side h17 false 4 1 5 rfl (by decide) (by decide) e17_4 h17.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e44_5 : f44 5 = (f16 5) := (Frame.forced (side h44 false 1 4 5 rfl (by decide) (by decide) h44.source e44_4) (side h16 false 1 4 5 rfl (by decide) (by decide) h16.source e16_4)).trans rfl
  have d1 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h15 h15 3 3 rfl rfl 5 6 rfl rfl
  have d3 := interval h15 h15 4 4 rfl rfl 5 6 rfl rfl
  have d4 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have d5 := interval h14 h14 1 1 h14.source h14.source 7 7 rfl rfl
  have d6 := interval h14 h14 2 2 h14.target h14.target 7 0 rfl rfl
  have d7 := interval h14 h17 3 3 rfl e17_3 5 5 rfl rfl
  have d8 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d9 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d10 := interval h44 h44 6 6 rfl rfl 7 0 rfl rfl
  have t5_6 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t5_7 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t6_7 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t7_8 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t7_5 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t8_5 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t5_1 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl rfl
  have t5_3 := transport h15 1 4 3 rfl (by decide) (by decide) h15.source rfl rfl
  have t5_2 := transport h15 1 3 2 rfl (by decide) (by decide) h15.source rfl h15.target
  have t6_5 := transport h15 2 1 3 rfl (by decide) (by decide) h15.target h15.source rfl
  have t2_6 := transport h15 3 2 1 rfl (by decide) (by decide) rfl h15.target h15.source
  have t2_5 := transport h15 3 1 4 rfl (by decide) (by decide) rfl h15.source rfl
  have t3_2 := transport h15 4 3 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t3_5 := transport h15 4 1 5 rfl (by decide) (by decide) rfl h15.source rfl
  have t1_3 := transport h15 5 4 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t5_8 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source e16_4 rfl
  have t8_9 := transport h16 4 5 1 rfl (by decide) (by decide) e16_4 rfl h16.source
  have t9_5 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source e16_4
  have t2_3 := transport h17 4 5 6 rfl (by decide) (by decide) e17_4 e17_5 rfl
  have t3_4 := transport h17 5 6 4 rfl (by decide) (by decide) e17_5 rfl e17_4
  have t4_2 := transport h17 6 4 5 rfl (by decide) (by decide) rfl e17_4 e17_5
  have t7_10 := transport h44 3 6 4 rfl (by decide) (by decide) e44_3 rfl e44_4
  have t8_7 := transport h44 4 3 6 rfl (by decide) (by decide) e44_4 e44_3 rfl
  have t10_8 := transport h44 6 4 3 rfl (by decide) (by decide) rfl e44_4 e44_3
  have t5_9 := close7 h (show h.graph.degree u = 7 by omega) t5_1 t5_3 t5_2 t5_6 t5_7 t5_8
  refine ⟨(fun i => ([u, (f15 5), (f15 3), (f15 4), (f17 6), u, v, (f14 3), (f14 4), (f16 5), (f44 6)][i]?).getD u), certified rfl rfl ?_⟩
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

theorem glue1351 (active : Live h u v pc1351) :
    ∃ F, Glued h pc1351 u v F := by
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f21,h21⟩ := rule rule012_1 (active 21 (by decide +kernel)) rfl
  obtain ⟨f44,h44⟩ := rule rule023_2 (active 44 (by decide +kernel)) rfl
  have e16_3 : f16 3 = (f14 3) := (Frame.forced (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e21_3 : f21 3 = (f14 3) := (Frame.forced (side h21 false 1 2 3 rfl (by decide) (by decide) h21.source h21.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e44_3 : f44 3 = (f14 3) := (Frame.forced (side h44 false 1 2 3 rfl (by decide) (by decide) h44.source h44.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e16_4 : f16 4 = (f14 4) := (Frame.forced (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source e16_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e21_4 : f21 4 = (f14 4) := (Frame.forced (side h21 false 1 3 4 rfl (by decide) (by decide) h21.source e21_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e44_4 : f44 4 = (f14 4) := (Frame.forced (side h44 false 1 3 4 rfl (by decide) (by decide) h44.source e44_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e21_5 : f21 5 = (f15 3) := (Frame.forced (side h21 true 1 2 5 rfl (by decide) (by decide) h21.source h21.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e21_6 : f21 6 = (f15 4) := (Frame.forced (side h21 false 5 1 6 rfl (by decide) (by decide) e21_5 h21.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e44_5 : f44 5 = (f16 5) := (Frame.forced (side h44 false 1 4 5 rfl (by decide) (by decide) h44.source e44_4) (side h16 false 1 4 5 rfl (by decide) (by decide) h16.source e16_4)).trans rfl
  have d1 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h15 h21 3 5 rfl e21_5 5 5 rfl rfl
  have d3 := interval h21 h15 6 4 e21_6 rfl 6 6 rfl rfl
  have d4 := interval h21 h21 7 7 rfl rfl 5 5 rfl rfl
  have d5 := interval h14 h14 1 1 h14.source h14.source 7 7 rfl rfl
  have d6 := interval h21 h14 2 2 h21.target h14.target 8 0 rfl rfl
  have d7 := interval h14 h21 3 3 rfl e21_3 5 5 rfl rfl
  have d8 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d9 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d10 := interval h44 h44 6 6 rfl rfl 7 0 rfl rfl
  have t5_6 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t5_7 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t6_7 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t7_8 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t7_5 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t8_5 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t5_1 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl rfl
  have t5_3 := transport h15 1 4 3 rfl (by decide) (by decide) h15.source rfl rfl
  have t5_2 := transport h15 1 3 2 rfl (by decide) (by decide) h15.source rfl h15.target
  have t6_5 := transport h15 2 1 3 rfl (by decide) (by decide) h15.target h15.source rfl
  have t2_6 := transport h15 3 2 1 rfl (by decide) (by decide) rfl h15.target h15.source
  have t2_5 := transport h15 3 1 4 rfl (by decide) (by decide) rfl h15.source rfl
  have t3_2 := transport h15 4 3 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t3_5 := transport h15 4 1 5 rfl (by decide) (by decide) rfl h15.source rfl
  have t1_3 := transport h15 5 4 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t5_8 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source e16_4 rfl
  have t8_9 := transport h16 4 5 1 rfl (by decide) (by decide) e16_4 rfl h16.source
  have t9_5 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source e16_4
  have t2_3 := transport h21 5 6 7 rfl (by decide) (by decide) e21_5 e21_6 rfl
  have t3_4 := transport h21 6 7 5 rfl (by decide) (by decide) e21_6 rfl e21_5
  have t4_2 := transport h21 7 5 6 rfl (by decide) (by decide) rfl e21_5 e21_6
  have t7_10 := transport h44 3 6 4 rfl (by decide) (by decide) e44_3 rfl e44_4
  have t8_7 := transport h44 4 3 6 rfl (by decide) (by decide) e44_4 e44_3 rfl
  have t10_8 := transport h44 6 4 3 rfl (by decide) (by decide) rfl e44_4 e44_3
  have t5_9 := close7 h (show h.graph.degree u = 7 by omega) t5_1 t5_3 t5_2 t5_6 t5_7 t5_8
  refine ⟨(fun i => ([u, (f15 5), (f15 3), (f15 4), (f21 7), u, v, (f14 3), (f14 4), (f16 5), (f44 6)][i]?).getD u), certified rfl rfl ?_⟩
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

theorem glue1355 (active : Live h u v pc1355) :
    ∃ F, Glued h pc1355 u v F := by
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f21,h21⟩ := rule rule012_1 (active 21 (by decide +kernel)) rfl
  obtain ⟨f44,h44⟩ := rule rule023_2 (active 44 (by decide +kernel)) rfl
  have e17_3 : f17 3 = (f14 3) := (Frame.forced (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e21_3 : f21 3 = (f14 3) := (Frame.forced (side h21 false 1 2 3 rfl (by decide) (by decide) h21.source h21.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e44_3 : f44 3 = (f14 3) := (Frame.forced (side h44 false 1 2 3 rfl (by decide) (by decide) h44.source h44.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e21_4 : f21 4 = (f14 4) := (Frame.forced (side h21 false 1 3 4 rfl (by decide) (by decide) h21.source e21_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e44_4 : f44 4 = (f14 4) := (Frame.forced (side h44 false 1 3 4 rfl (by decide) (by decide) h44.source e44_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e17_4 : f17 4 = (f15 3) := (Frame.forced (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e21_5 : f21 5 = (f15 3) := (Frame.forced (side h21 true 1 2 5 rfl (by decide) (by decide) h21.source h21.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e17_5 : f17 5 = (f15 4) := (Frame.forced (side h17 false 4 1 5 rfl (by decide) (by decide) e17_4 h17.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e21_6 : f21 6 = (f15 4) := (Frame.forced (side h21 false 5 1 6 rfl (by decide) (by decide) e21_5 h21.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e21_7 : f21 7 = (f17 6) := (Frame.forced (side h21 false 5 6 7 rfl (by decide) (by decide) e21_5 e21_6) (side h17 false 4 5 6 rfl (by decide) (by decide) e17_4 e17_5)).trans rfl
  have d1 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h15 h21 3 5 rfl e21_5 5 5 rfl rfl
  have d3 := interval h21 h15 6 4 e21_6 rfl 6 6 rfl rfl
  have d4 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have d5 := interval h14 h14 1 1 h14.source h14.source 7 7 rfl rfl
  have d6 := interval h21 h14 2 2 h21.target h14.target 8 0 rfl rfl
  have d7 := interval h14 h17 3 3 rfl e17_3 5 5 rfl rfl
  have d8 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d9 := interval h44 h44 5 5 rfl rfl 5 5 rfl rfl
  have d10 := interval h44 h44 6 6 rfl rfl 7 0 rfl rfl
  have t5_6 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t5_7 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t6_7 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t7_8 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t7_5 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t8_5 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t5_1 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl rfl
  have t5_3 := transport h15 1 4 3 rfl (by decide) (by decide) h15.source rfl rfl
  have t5_2 := transport h15 1 3 2 rfl (by decide) (by decide) h15.source rfl h15.target
  have t6_5 := transport h15 2 1 3 rfl (by decide) (by decide) h15.target h15.source rfl
  have t2_6 := transport h15 3 2 1 rfl (by decide) (by decide) rfl h15.target h15.source
  have t2_5 := transport h15 3 1 4 rfl (by decide) (by decide) rfl h15.source rfl
  have t3_2 := transport h15 4 3 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t3_5 := transport h15 4 1 5 rfl (by decide) (by decide) rfl h15.source rfl
  have t1_3 := transport h15 5 4 1 rfl (by decide) (by decide) rfl rfl h15.source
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
  refine ⟨(fun i => ([u, (f15 5), (f15 3), (f15 4), (f17 6), u, v, (f14 3), (f14 4), (f44 5), (f44 6)][i]?).getD u), certified rfl rfl ?_⟩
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

theorem glue1357 (active : Live h u v pc1357) :
    ∃ F, Glued h pc1357 u v F := by
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f21,h21⟩ := rule rule012_1 (active 21 (by decide +kernel)) rfl
  obtain ⟨f44,h44⟩ := rule rule023_2 (active 44 (by decide +kernel)) rfl
  have e16_3 : f16 3 = (f14 3) := (Frame.forced (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e17_3 : f17 3 = (f14 3) := (Frame.forced (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e21_3 : f21 3 = (f14 3) := (Frame.forced (side h21 false 1 2 3 rfl (by decide) (by decide) h21.source h21.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e44_3 : f44 3 = (f14 3) := (Frame.forced (side h44 false 1 2 3 rfl (by decide) (by decide) h44.source h44.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e16_4 : f16 4 = (f14 4) := (Frame.forced (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source e16_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e21_4 : f21 4 = (f14 4) := (Frame.forced (side h21 false 1 3 4 rfl (by decide) (by decide) h21.source e21_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e44_4 : f44 4 = (f14 4) := (Frame.forced (side h44 false 1 3 4 rfl (by decide) (by decide) h44.source e44_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e44_5 : f44 5 = (f16 5) := (Frame.forced (side h44 false 1 4 5 rfl (by decide) (by decide) h44.source e44_4) (side h16 false 1 4 5 rfl (by decide) (by decide) h16.source e16_4)).trans rfl
  have e21_5 : f21 5 = (f17 4) := (Frame.forced (side h21 true 1 2 5 rfl (by decide) (by decide) h21.source h21.target) (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target)).trans rfl
  have e21_6 : f21 6 = (f17 5) := (Frame.forced (side h21 false 5 1 6 rfl (by decide) (by decide) e21_5 h21.source) (side h17 false 4 1 5 rfl (by decide) (by decide) rfl h17.source)).trans rfl
  have e21_7 : f21 7 = (f17 6) := (Frame.forced (side h21 false 5 6 7 rfl (by decide) (by decide) e21_5 e21_6) (side h17 false 4 5 6 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have d1 := interval h17 h21 4 5 rfl e21_5 5 5 rfl rfl
  have d2 := interval h21 h17 6 5 e21_6 rfl 6 6 rfl rfl
  have d3 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have d4 := interval h14 h14 1 1 h14.source h14.source 7 7 rfl rfl
  have d5 := interval h21 h14 2 2 h21.target h14.target 8 0 rfl rfl
  have d6 := interval h14 h17 3 3 rfl e17_3 5 5 rfl rfl
  have d7 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d8 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d9 := interval h44 h44 6 6 rfl rfl 7 0 rfl rfl
  have t4_5 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t4_6 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t5_6 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t6_7 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t6_4 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t7_4 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t4_7 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source e16_4 rfl
  have t7_8 := transport h16 4 5 1 rfl (by decide) (by decide) e16_4 rfl h16.source
  have t8_4 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source e16_4
  have t4_2 := transport h17 1 5 4 rfl (by decide) (by decide) h17.source rfl rfl
  have t4_1 := transport h17 1 4 2 rfl (by decide) (by decide) h17.source rfl h17.target
  have t5_4 := transport h17 2 1 4 rfl (by decide) (by decide) h17.target h17.source rfl
  have t1_5 := transport h17 4 2 1 rfl (by decide) (by decide) rfl h17.target h17.source
  have t1_4 := transport h17 4 1 5 rfl (by decide) (by decide) rfl h17.source rfl
  have t1_2 := transport h17 4 5 6 rfl (by decide) (by decide) rfl rfl rfl
  have t2_3 := transport h17 5 6 4 rfl (by decide) (by decide) rfl rfl rfl
  have t2_1 := transport h17 5 4 1 rfl (by decide) (by decide) rfl rfl h17.source
  have t3_1 := transport h17 6 4 5 rfl (by decide) (by decide) rfl rfl rfl
  have t6_9 := transport h44 3 6 4 rfl (by decide) (by decide) e44_3 rfl e44_4
  have t7_6 := transport h44 4 3 6 rfl (by decide) (by decide) e44_4 e44_3 rfl
  have t9_7 := transport h44 6 4 3 rfl (by decide) (by decide) rfl e44_4 e44_3
  refine ⟨(fun i => ([u, (f17 4), (f17 5), (f17 6), u, v, (f14 3), (f14 4), (f16 5), (f44 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), ⟨⟨t1_5.edge, t1_5⟩, ⟨t1_4.edge, t1_4⟩, ⟨t1_2.edge, t1_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t5_4.edge t4_2.edge d4 (by decide), ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_1.edge, t2_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))) d1 (by decide), ⟨⟨t3_1.edge, t3_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t5_4.edge, ⟨⟨t4_2.edge, t4_2⟩, ⟨t4_1.edge, t4_1⟩, ⟨t4_5.edge, t4_5⟩, ⟨t4_6.edge, t4_6⟩, ⟨t4_7.edge, t4_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, .self 2, ⟨⟨t5_6.edge, t5_6⟩, ⟨t5_4.edge, t5_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t5_6.edge, ⟨⟨t6_9.edge, t6_9⟩, ⟨t6_7.edge, t6_7⟩, ⟨t6_4.edge, t6_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, two h t5_6.edge t6_7.edge d6 (by decide), ⟨⟨t7_8.edge, t7_8⟩, ⟨t7_4.edge, t7_4⟩, ⟨t7_6.edge, t7_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t5_4.edge ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_4.edge))) d4 (by decide), ⟨⟨t8_4.edge, t8_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t5_6.edge t6_9.edge d6 (by decide), ⟨⟨t9_7.edge, t9_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_9.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1358 (active : Live h u v pc1358) :
    ∃ F, Glued h pc1358 u v F := by
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f21,h21⟩ := rule rule012_1 (active 21 (by decide +kernel)) rfl
  obtain ⟨f44,h44⟩ := rule rule023_2 (active 44 (by decide +kernel)) rfl
  have e17_4 : f17 4 = (f15 3) := (Frame.forced (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e21_5 : f21 5 = (f15 3) := (Frame.forced (side h21 true 1 2 5 rfl (by decide) (by decide) h21.source h21.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e17_5 : f17 5 = (f15 4) := (Frame.forced (side h17 false 4 1 5 rfl (by decide) (by decide) e17_4 h17.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e21_6 : f21 6 = (f15 4) := (Frame.forced (side h21 false 5 1 6 rfl (by decide) (by decide) e21_5 h21.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e17_3 : f17 3 = (f16 3) := (Frame.forced (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e21_3 : f21 3 = (f16 3) := (Frame.forced (side h21 false 1 2 3 rfl (by decide) (by decide) h21.source h21.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e44_3 : f44 3 = (f16 3) := (Frame.forced (side h44 false 1 2 3 rfl (by decide) (by decide) h44.source h44.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e21_4 : f21 4 = (f16 4) := (Frame.forced (side h21 false 1 3 4 rfl (by decide) (by decide) h21.source e21_3) (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e44_4 : f44 4 = (f16 4) := (Frame.forced (side h44 false 1 3 4 rfl (by decide) (by decide) h44.source e44_3) (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e44_5 : f44 5 = (f16 5) := (Frame.forced (side h44 false 1 4 5 rfl (by decide) (by decide) h44.source e44_4) (side h16 false 1 4 5 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e21_7 : f21 7 = (f17 6) := (Frame.forced (side h21 false 5 6 7 rfl (by decide) (by decide) e21_5 e21_6) (side h17 false 4 5 6 rfl (by decide) (by decide) e17_4 e17_5)).trans rfl
  have d1 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h15 h21 3 5 rfl e21_5 5 5 rfl rfl
  have d3 := interval h21 h15 6 4 e21_6 rfl 6 6 rfl rfl
  have d4 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have d5 := interval h15 h15 1 1 h15.source h15.source 7 7 rfl rfl
  have d6 := interval h21 h15 2 2 h21.target h15.target 8 0 rfl rfl
  have d7 := interval h16 h17 3 3 rfl e17_3 5 5 rfl rfl
  have d8 := interval h16 h21 4 4 rfl e21_4 5 5 rfl rfl
  have d9 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d10 := interval h44 h44 6 6 rfl rfl 7 0 rfl rfl
  have t5_1 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl rfl
  have t5_3 := transport h15 1 4 3 rfl (by decide) (by decide) h15.source rfl rfl
  have t5_2 := transport h15 1 3 2 rfl (by decide) (by decide) h15.source rfl h15.target
  have t6_5 := transport h15 2 1 3 rfl (by decide) (by decide) h15.target h15.source rfl
  have t2_6 := transport h15 3 2 1 rfl (by decide) (by decide) rfl h15.target h15.source
  have t2_5 := transport h15 3 1 4 rfl (by decide) (by decide) rfl h15.source rfl
  have t3_2 := transport h15 4 3 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t3_5 := transport h15 4 1 5 rfl (by decide) (by decide) rfl h15.source rfl
  have t1_3 := transport h15 5 4 1 rfl (by decide) (by decide) rfl rfl h15.source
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
  refine ⟨(fun i => ([u, (f15 5), (f15 3), (f15 4), (f17 6), u, v, (f16 3), (f16 4), (f16 5), (f44 6)][i]?).getD u), certified rfl rfl ?_⟩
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

theorem glue1371 (active : Live h u v pc1371) :
    ∃ F, Glued h pc1371 u v F := by
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f25,h25⟩ := rule rule014_1 (active 25 (by decide +kernel)) rfl
  obtain ⟨f44,h44⟩ := rule rule023_2 (active 44 (by decide +kernel)) rfl
  have e16_3 : f16 3 = (f14 3) := (Frame.forced (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e44_3 : f44 3 = (f14 3) := (Frame.forced (side h44 false 1 2 3 rfl (by decide) (by decide) h44.source h44.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e16_4 : f16 4 = (f14 4) := (Frame.forced (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source e16_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e44_4 : f44 4 = (f14 4) := (Frame.forced (side h44 false 1 3 4 rfl (by decide) (by decide) h44.source e44_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e25_3 : f25 3 = (f15 3) := (Frame.forced (side h25 true 1 2 3 rfl (by decide) (by decide) h25.source h25.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e25_4 : f25 4 = (f15 4) := (Frame.forced (side h25 false 3 1 4 rfl (by decide) (by decide) e25_3 h25.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e25_5 : f25 5 = (f15 5) := (Frame.forced (side h25 false 4 1 5 rfl (by decide) (by decide) e25_4 h25.source) (side h15 false 4 1 5 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e44_5 : f44 5 = (f16 5) := (Frame.forced (side h44 false 1 4 5 rfl (by decide) (by decide) h44.source e44_4) (side h16 false 1 4 5 rfl (by decide) (by decide) h16.source e16_4)).trans rfl
  have e25_6 : f25 6 = (f16 5) := (align h25 h16 4 3 6 5 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h14.source ▸ h14.exact 1 7 rfl rfl (by decide))).trans rfl
  have d1 := interval h25 h15 3 3 e25_3 rfl 6 6 rfl rfl
  have d2 := interval h25 h15 4 4 e25_4 rfl 6 6 rfl rfl
  have d3 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d4 := interval h25 h25 7 7 rfl rfl 6 0 rfl rfl
  have d5 := interval h14 h14 1 1 h14.source h14.source 7 7 rfl rfl
  have d6 := interval h14 h14 2 2 h14.target h14.target 7 0 rfl rfl
  have d7 := interval h14 h44 3 3 rfl e44_3 5 5 rfl rfl
  have d8 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d9 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d10 := interval h44 h44 6 6 rfl rfl 7 0 rfl rfl
  have t5_6 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t5_7 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t6_7 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t7_8 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t7_5 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t8_5 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t5_3 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl rfl
  have t5_2 := transport h15 1 4 3 rfl (by decide) (by decide) h15.source rfl rfl
  have t5_1 := transport h15 1 3 2 rfl (by decide) (by decide) h15.source rfl h15.target
  have t6_5 := transport h15 2 1 3 rfl (by decide) (by decide) h15.target h15.source rfl
  have t1_6 := transport h15 3 2 1 rfl (by decide) (by decide) rfl h15.target h15.source
  have t1_5 := transport h15 3 1 4 rfl (by decide) (by decide) rfl h15.source rfl
  have t2_1 := transport h15 4 3 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t2_5 := transport h15 4 1 5 rfl (by decide) (by decide) rfl h15.source rfl
  have t3_2 := transport h15 5 4 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t5_8 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source e16_4 rfl
  have t8_9 := transport h16 4 5 1 rfl (by decide) (by decide) e16_4 rfl h16.source
  have t9_5 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source e16_4
  have t5_9 := transport h25 1 6 5 rfl (by decide) (by decide) h25.source e25_6 e25_5
  have t1_2 := transport h25 3 4 7 rfl (by decide) (by decide) e25_3 e25_4 rfl
  have t2_4 := transport h25 4 7 3 rfl (by decide) (by decide) e25_4 rfl e25_3
  have t3_5 := transport h25 5 1 6 rfl (by decide) (by decide) e25_5 h25.source e25_6
  have t9_3 := transport h25 6 5 1 rfl (by decide) (by decide) e25_6 e25_5 h25.source
  have t4_1 := transport h25 7 3 4 rfl (by decide) (by decide) rfl e25_3 e25_4
  have t7_10 := transport h44 3 6 4 rfl (by decide) (by decide) e44_3 rfl e44_4
  have t8_7 := transport h44 4 3 6 rfl (by decide) (by decide) e44_4 e44_3 rfl
  have t10_8 := transport h44 6 4 3 rfl (by decide) (by decide) rfl e44_4 e44_3
  refine ⟨(fun i => ([u, (f15 3), (f15 4), (f15 5), (f25 7), u, v, (f14 3), (f14 4), (f16 5), (f44 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_6.edge))), ⟨⟨t1_6.edge, t1_6⟩, ⟨t1_5.edge, t1_5⟩, ⟨t1_2.edge, t1_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t6_5.edge t5_2.edge d5 (by decide), ⟨⟨t2_4.edge, t2_4⟩, ⟨t2_1.edge, t2_1⟩, ⟨t2_5.edge, t2_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t6_5.edge t5_3.edge d5 (by decide), ⟨⟨t3_2.edge, t3_2⟩, ⟨t3_5.edge, t3_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_6.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_1.edge))) d1 (by decide), ⟨⟨t4_1.edge, t4_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t6_5.edge, ⟨⟨t5_3.edge, t5_3⟩, ⟨t5_2.edge, t5_2⟩, ⟨t5_1.edge, t5_1⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_7.edge, t5_7⟩, ⟨t5_8.edge, t5_8⟩, ⟨t5_9.edge, t5_9⟩, trivial⟩⟩,
    ⟨d6, .self 2, ⟨⟨t6_7.edge, t6_7⟩, ⟨t6_5.edge, t6_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t6_7.edge, ⟨⟨t7_10.edge, t7_10⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_5.edge, t7_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t6_7.edge t7_8.edge d7 (by decide), ⟨⟨t8_9.edge, t8_9⟩, ⟨t8_5.edge, t8_5⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t6_5.edge t5_9.edge d5 (by decide), ⟨⟨t9_3.edge, t9_3⟩, ⟨t9_5.edge, t9_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t6_7.edge t7_10.edge d7 (by decide), ⟨⟨t10_8.edge, t10_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

end DFlat.Rules.Propagation
