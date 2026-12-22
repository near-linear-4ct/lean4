import DFlat.Rules.Close

namespace DFlat.Rules.Propagation
open Plane Rotation
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
variable {n e f : Nat} {M : Plane.Rotation n e f}
    {u v : Fin (n+1)} (h : M.Triangulated)

theorem glue1421 (active : Live h u v pc1421) :
    ∃ F, Glued h pc1421 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f39,h39⟩ := rule rule021_1 (active 39 (by decide +kernel)) rfl
  obtain ⟨f44,h44⟩ := rule rule023_2 (active 44 (by decide +kernel)) rfl
  have e15_3 : f15 3 = (f13 3) := (Frame.forced (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e39_3 : f39 3 = (f13 3) := (Frame.forced (side h39 true 1 2 3 rfl (by decide) (by decide) h39.source h39.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e15_4 : f15 4 = (f13 4) := (Frame.forced (side h15 false 3 1 4 rfl (by decide) (by decide) e15_3 h15.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e39_6 : f39 6 = (f13 4) := (Frame.forced (side h39 false 3 1 6 rfl (by decide) (by decide) e39_3 h39.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e44_3 : f44 3 = (f16 3) := (Frame.forced (side h44 false 1 2 3 rfl (by decide) (by decide) h44.source h44.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e44_4 : f44 4 = (f16 4) := (Frame.forced (side h44 false 1 3 4 rfl (by decide) (by decide) h44.source e44_3) (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e44_5 : f44 5 = (f16 5) := (Frame.forced (side h44 false 1 4 5 rfl (by decide) (by decide) h44.source e44_4) (side h16 false 1 4 5 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have d1 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h39 h13 3 3 e39_3 rfl 6 6 rfl rfl
  have d3 := interval h39 h39 4 4 rfl rfl 6 6 rfl rfl
  have d4 := interval h39 h39 5 5 rfl rfl 5 5 rfl rfl
  have d5 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d6 := interval h39 h39 7 7 rfl rfl 6 0 rfl rfl
  have d7 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d8 := interval h13 h39 2 2 h13.target h39.target 7 7 rfl rfl
  have d9 := interval h16 h44 3 3 rfl e44_3 5 5 rfl rfl
  have d10 := interval h16 h44 4 4 rfl e44_4 5 5 rfl rfl
  have d11 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d12 := interval h44 h44 6 6 rfl rfl 7 0 rfl rfl
  have t7_5 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t7_2 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t8_7 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t2_8 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t2_7 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t5_2 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t7_1 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl e15_4
  have t5_7 := transport h15 4 1 5 rfl (by decide) (by decide) e15_4 h15.source rfl
  have t1_5 := transport h15 5 4 1 rfl (by decide) (by decide) rfl e15_4 h15.source
  have t7_8 := transport h16 1 2 3 rfl (by decide) (by decide) h16.source h16.target rfl
  have t7_9 := transport h16 1 3 4 rfl (by decide) (by decide) h16.source rfl rfl
  have t7_10 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source rfl rfl
  have t8_9 := transport h16 2 3 1 rfl (by decide) (by decide) h16.target rfl h16.source
  have t9_10 := transport h16 3 4 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t9_7 := transport h16 3 1 2 rfl (by decide) (by decide) rfl h16.source h16.target
  have t10_11 := transport h16 4 5 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t10_7 := transport h16 4 1 3 rfl (by decide) (by decide) rfl h16.source rfl
  have t11_7 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source rfl
  have t8_2 := transport h39 2 3 4 rfl (by decide) (by decide) h39.target e39_3 rfl
  have t8_3 := transport h39 2 4 5 rfl (by decide) (by decide) h39.target rfl rfl
  have t8_4 := transport h39 2 5 7 rfl (by decide) (by decide) h39.target rfl rfl
  have t2_3 := transport h39 3 4 2 rfl (by decide) (by decide) e39_3 rfl h39.target
  have t3_4 := transport h39 4 5 2 rfl (by decide) (by decide) rfl rfl h39.target
  have t3_8 := transport h39 4 2 3 rfl (by decide) (by decide) rfl h39.target e39_3
  have t4_6 := transport h39 5 7 2 rfl (by decide) (by decide) rfl rfl h39.target
  have t4_8 := transport h39 5 2 4 rfl (by decide) (by decide) rfl h39.target rfl
  have t6_8 := transport h39 7 2 5 rfl (by decide) (by decide) rfl h39.target rfl
  have t9_12 := transport h44 3 6 4 rfl (by decide) (by decide) e44_3 rfl e44_4
  have t10_9 := transport h44 4 3 6 rfl (by decide) (by decide) e44_4 e44_3 rfl
  have t12_10 := transport h44 6 4 3 rfl (by decide) (by decide) rfl e44_4 e44_3
  have t7_11 := close7 h (show h.graph.degree u = 7 by omega) t7_1 t7_5 t7_2 t7_8 t7_9 t7_10
  refine ⟨(fun i => ([u, (f15 5), (f13 3), (f39 4), (f39 5), (f13 4), (f39 7), u, v, (f16 3), (f16 4), (f16 5), (f44 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t8_7.edge t7_1.edge d7 (by decide), ⟨⟨t1_5.edge, t1_5⟩, ⟨(t7_11.rotate h).edge, (t7_11.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t7_11.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t8_2.edge, ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_8.edge, t2_8⟩, ⟨t2_7.edge, t2_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t8_3.edge, ⟨⟨t3_4.edge, t3_4⟩, ⟨t3_8.edge, t3_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t8_4.edge, ⟨⟨t4_6.edge, t4_6⟩, ⟨t4_8.edge, t4_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t8_7.edge t7_5.edge d7 (by decide), ⟨⟨t5_2.edge, t5_2⟩, ⟨t5_7.edge, t5_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_8.edge))), ⟨⟨t6_8.edge, t6_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t8_7.edge, ⟨⟨t7_1.edge, t7_1⟩, ⟨t7_5.edge, t7_5⟩, ⟨t7_2.edge, t7_2⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_10.edge, t7_10⟩, ⟨t7_11.edge, t7_11⟩, trivial⟩⟩,
    ⟨d8, .self 2, ⟨⟨t8_9.edge, t8_9⟩, ⟨t8_7.edge, t8_7⟩, ⟨t8_2.edge, t8_2⟩, ⟨t8_3.edge, t8_3⟩, ⟨t8_4.edge, t8_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, one h t8_9.edge, ⟨⟨t9_12.edge, t9_12⟩, ⟨t9_10.edge, t9_10⟩, ⟨t9_7.edge, t9_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t8_9.edge t9_10.edge d9 (by decide), ⟨⟨t10_11.edge, t10_11⟩, ⟨t10_7.edge, t10_7⟩, ⟨t10_9.edge, t10_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, two h t8_7.edge t7_11.edge d7 (by decide), ⟨⟨((t7_11.rotate h).rotate h).edge, ((t7_11.rotate h).rotate h)⟩, ⟨t11_7.edge, t11_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_11.edge))), trivial⟩, trivial⟩⟩,
    ⟨d12, two h t8_9.edge t9_12.edge d9 (by decide), ⟨⟨t12_10.edge, t12_10⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_12.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1422 (active : Live h u v pc1422) :
    ∃ F, Glued h pc1422 u v F := by
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f39,h39⟩ := rule rule021_1 (active 39 (by decide +kernel)) rfl
  obtain ⟨f44,h44⟩ := rule rule023_2 (active 44 (by decide +kernel)) rfl
  have e16_3 : f16 3 = (f14 3) := (Frame.forced (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e44_3 : f44 3 = (f14 3) := (Frame.forced (side h44 false 1 2 3 rfl (by decide) (by decide) h44.source h44.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e16_4 : f16 4 = (f14 4) := (Frame.forced (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source e16_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e44_4 : f44 4 = (f14 4) := (Frame.forced (side h44 false 1 3 4 rfl (by decide) (by decide) h44.source e44_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e39_3 : f39 3 = (f15 3) := (Frame.forced (side h39 true 1 2 3 rfl (by decide) (by decide) h39.source h39.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e39_6 : f39 6 = (f15 4) := (Frame.forced (side h39 false 3 1 6 rfl (by decide) (by decide) e39_3 h39.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e44_5 : f44 5 = (f16 5) := (Frame.forced (side h44 false 1 4 5 rfl (by decide) (by decide) h44.source e44_4) (side h16 false 1 4 5 rfl (by decide) (by decide) h16.source e16_4)).trans rfl
  have d1 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h39 h15 3 3 e39_3 rfl 6 6 rfl rfl
  have d3 := interval h39 h39 4 4 rfl rfl 6 6 rfl rfl
  have d4 := interval h39 h39 5 5 rfl rfl 5 5 rfl rfl
  have d5 := interval h15 h39 4 6 rfl e39_6 5 5 rfl rfl
  have d6 := interval h39 h39 7 7 rfl rfl 6 0 rfl rfl
  have d7 := interval h14 h14 1 1 h14.source h14.source 7 7 rfl rfl
  have d8 := interval h14 h39 2 2 h14.target h39.target 7 7 rfl rfl
  have d9 := interval h14 h44 3 3 rfl e44_3 5 5 rfl rfl
  have d10 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d11 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d12 := interval h44 h44 6 6 rfl rfl 7 0 rfl rfl
  have t7_8 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t7_9 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t8_9 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t9_10 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t9_7 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t10_7 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t7_1 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl rfl
  have t7_5 := transport h15 1 4 3 rfl (by decide) (by decide) h15.source rfl rfl
  have t7_2 := transport h15 1 3 2 rfl (by decide) (by decide) h15.source rfl h15.target
  have t8_7 := transport h15 2 1 3 rfl (by decide) (by decide) h15.target h15.source rfl
  have t2_8 := transport h15 3 2 1 rfl (by decide) (by decide) rfl h15.target h15.source
  have t2_7 := transport h15 3 1 4 rfl (by decide) (by decide) rfl h15.source rfl
  have t5_2 := transport h15 4 3 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t5_7 := transport h15 4 1 5 rfl (by decide) (by decide) rfl h15.source rfl
  have t1_5 := transport h15 5 4 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t7_10 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source e16_4 rfl
  have t10_11 := transport h16 4 5 1 rfl (by decide) (by decide) e16_4 rfl h16.source
  have t11_7 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source e16_4
  have t8_2 := transport h39 2 3 4 rfl (by decide) (by decide) h39.target e39_3 rfl
  have t8_3 := transport h39 2 4 5 rfl (by decide) (by decide) h39.target rfl rfl
  have t8_4 := transport h39 2 5 7 rfl (by decide) (by decide) h39.target rfl rfl
  have t2_3 := transport h39 3 4 2 rfl (by decide) (by decide) e39_3 rfl h39.target
  have t3_4 := transport h39 4 5 2 rfl (by decide) (by decide) rfl rfl h39.target
  have t3_8 := transport h39 4 2 3 rfl (by decide) (by decide) rfl h39.target e39_3
  have t4_6 := transport h39 5 7 2 rfl (by decide) (by decide) rfl rfl h39.target
  have t4_8 := transport h39 5 2 4 rfl (by decide) (by decide) rfl h39.target rfl
  have t6_8 := transport h39 7 2 5 rfl (by decide) (by decide) rfl h39.target rfl
  have t9_12 := transport h44 3 6 4 rfl (by decide) (by decide) e44_3 rfl e44_4
  have t10_9 := transport h44 4 3 6 rfl (by decide) (by decide) e44_4 e44_3 rfl
  have t12_10 := transport h44 6 4 3 rfl (by decide) (by decide) rfl e44_4 e44_3
  have t7_11 := close7 h (show h.graph.degree u = 7 by omega) t7_1 t7_5 t7_2 t7_8 t7_9 t7_10
  refine ⟨(fun i => ([u, (f15 5), (f15 3), (f39 4), (f39 5), (f15 4), (f39 7), u, v, (f14 3), (f14 4), (f16 5), (f44 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t8_7.edge t7_1.edge d7 (by decide), ⟨⟨t1_5.edge, t1_5⟩, ⟨(t7_11.rotate h).edge, (t7_11.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t7_11.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t8_2.edge, ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_8.edge, t2_8⟩, ⟨t2_7.edge, t2_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t8_3.edge, ⟨⟨t3_4.edge, t3_4⟩, ⟨t3_8.edge, t3_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t8_4.edge, ⟨⟨t4_6.edge, t4_6⟩, ⟨t4_8.edge, t4_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t8_7.edge t7_5.edge d7 (by decide), ⟨⟨t5_2.edge, t5_2⟩, ⟨t5_7.edge, t5_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_8.edge))), ⟨⟨t6_8.edge, t6_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t8_7.edge, ⟨⟨t7_1.edge, t7_1⟩, ⟨t7_5.edge, t7_5⟩, ⟨t7_2.edge, t7_2⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_10.edge, t7_10⟩, ⟨t7_11.edge, t7_11⟩, trivial⟩⟩,
    ⟨d8, .self 2, ⟨⟨t8_9.edge, t8_9⟩, ⟨t8_7.edge, t8_7⟩, ⟨t8_2.edge, t8_2⟩, ⟨t8_3.edge, t8_3⟩, ⟨t8_4.edge, t8_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, one h t8_9.edge, ⟨⟨t9_12.edge, t9_12⟩, ⟨t9_10.edge, t9_10⟩, ⟨t9_7.edge, t9_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t8_9.edge t9_10.edge d9 (by decide), ⟨⟨t10_11.edge, t10_11⟩, ⟨t10_7.edge, t10_7⟩, ⟨t10_9.edge, t10_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, two h t8_7.edge t7_11.edge d7 (by decide), ⟨⟨((t7_11.rotate h).rotate h).edge, ((t7_11.rotate h).rotate h)⟩, ⟨t11_7.edge, t11_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_11.edge))), trivial⟩, trivial⟩⟩,
    ⟨d12, two h t8_9.edge t9_12.edge d9 (by decide), ⟨⟨t12_10.edge, t12_10⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_12.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1427 (active : Live h u v pc1427) :
    ∃ F, Glued h pc1427 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f39,h39⟩ := rule rule021_1 (active 39 (by decide +kernel)) rfl
  obtain ⟨f44,h44⟩ := rule rule023_2 (active 44 (by decide +kernel)) rfl
  have e17_4 : f17 4 = (f13 3) := (Frame.forced (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e39_3 : f39 3 = (f13 3) := (Frame.forced (side h39 true 1 2 3 rfl (by decide) (by decide) h39.source h39.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e17_5 : f17 5 = (f13 4) := (Frame.forced (side h17 false 4 1 5 rfl (by decide) (by decide) e17_4 h17.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e39_6 : f39 6 = (f13 4) := (Frame.forced (side h39 false 3 1 6 rfl (by decide) (by decide) e39_3 h39.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e17_3 : f17 3 = (f14 3) := (Frame.forced (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e44_3 : f44 3 = (f14 3) := (Frame.forced (side h44 false 1 2 3 rfl (by decide) (by decide) h44.source h44.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e44_4 : f44 4 = (f14 4) := (Frame.forced (side h44 false 1 3 4 rfl (by decide) (by decide) h44.source e44_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have d1 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have d2 := interval h39 h13 3 3 e39_3 rfl 6 6 rfl rfl
  have d3 := interval h39 h39 4 4 rfl rfl 6 6 rfl rfl
  have d4 := interval h39 h39 5 5 rfl rfl 5 5 rfl rfl
  have d5 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d6 := interval h39 h39 7 7 rfl rfl 6 0 rfl rfl
  have d7 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d8 := interval h13 h39 2 2 h13.target h39.target 7 7 rfl rfl
  have d9 := interval h14 h17 3 3 rfl e17_3 5 5 rfl rfl
  have d10 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d11 := interval h44 h44 5 5 rfl rfl 5 5 rfl rfl
  have d12 := interval h44 h44 6 6 rfl rfl 7 0 rfl rfl
  have t7_5 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t7_2 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t8_7 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t2_8 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t2_7 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t5_2 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t7_8 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t7_9 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t8_9 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t9_10 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t9_7 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t10_7 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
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
  have t7_10 := transport h44 1 4 5 rfl (by decide) (by decide) h44.source e44_4 rfl
  have t9_12 := transport h44 3 6 4 rfl (by decide) (by decide) e44_3 rfl e44_4
  have t10_11 := transport h44 4 5 1 rfl (by decide) (by decide) e44_4 rfl h44.source
  have t10_9 := transport h44 4 3 6 rfl (by decide) (by decide) e44_4 e44_3 rfl
  have t11_7 := transport h44 5 1 4 rfl (by decide) (by decide) rfl h44.source e44_4
  have t12_10 := transport h44 6 4 3 rfl (by decide) (by decide) rfl e44_4 e44_3
  refine ⟨(fun i => ([u, (f17 6), (f13 3), (f39 4), (f39 5), (f13 4), (f39 7), u, v, (f14 3), (f14 4), (f44 5), (f44 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t8_2.edge ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_2.edge))) d2 (by decide), ⟨⟨t1_2.edge, t1_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t8_2.edge, ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_8.edge, t2_8⟩, ⟨t2_7.edge, t2_7⟩, ⟨t2_5.edge, t2_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t8_3.edge, ⟨⟨t3_4.edge, t3_4⟩, ⟨t3_8.edge, t3_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t8_4.edge, ⟨⟨t4_6.edge, t4_6⟩, ⟨t4_8.edge, t4_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t8_7.edge t7_5.edge d7 (by decide), ⟨⟨t5_1.edge, t5_1⟩, ⟨t5_2.edge, t5_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_8.edge))), ⟨⟨t6_8.edge, t6_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t8_7.edge, ⟨⟨t7_5.edge, t7_5⟩, ⟨t7_2.edge, t7_2⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_10.edge, t7_10⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, .self 2, ⟨⟨t8_9.edge, t8_9⟩, ⟨t8_7.edge, t8_7⟩, ⟨t8_2.edge, t8_2⟩, ⟨t8_3.edge, t8_3⟩, ⟨t8_4.edge, t8_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, one h t8_9.edge, ⟨⟨t9_12.edge, t9_12⟩, ⟨t9_10.edge, t9_10⟩, ⟨t9_7.edge, t9_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t8_9.edge t9_10.edge d9 (by decide), ⟨⟨t10_11.edge, t10_11⟩, ⟨t10_7.edge, t10_7⟩, ⟨t10_9.edge, t10_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, two h t8_7.edge ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_7.edge))) d7 (by decide), ⟨⟨t11_7.edge, t11_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_11.edge))), trivial⟩, trivial⟩⟩,
    ⟨d12, two h t8_9.edge t9_12.edge d9 (by decide), ⟨⟨t12_10.edge, t12_10⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_12.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1429 (active : Live h u v pc1429) :
    ∃ F, Glued h pc1429 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f39,h39⟩ := rule rule021_1 (active 39 (by decide +kernel)) rfl
  obtain ⟨f44,h44⟩ := rule rule023_2 (active 44 (by decide +kernel)) rfl
  have e15_3 : f15 3 = (f13 3) := (Frame.forced (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e17_4 : f17 4 = (f13 3) := (Frame.forced (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e39_3 : f39 3 = (f13 3) := (Frame.forced (side h39 true 1 2 3 rfl (by decide) (by decide) h39.source h39.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e15_4 : f15 4 = (f13 4) := (Frame.forced (side h15 false 3 1 4 rfl (by decide) (by decide) e15_3 h15.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e17_5 : f17 5 = (f13 4) := (Frame.forced (side h17 false 4 1 5 rfl (by decide) (by decide) e17_4 h17.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e39_6 : f39 6 = (f13 4) := (Frame.forced (side h39 false 3 1 6 rfl (by decide) (by decide) e39_3 h39.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e44_3 : f44 3 = (f17 3) := (Frame.forced (side h44 false 1 2 3 rfl (by decide) (by decide) h44.source h44.target) (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target)).trans rfl
  have d1 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have d3 := interval h39 h13 3 3 e39_3 rfl 6 6 rfl rfl
  have d4 := interval h39 h39 4 4 rfl rfl 6 6 rfl rfl
  have d5 := interval h39 h39 5 5 rfl rfl 5 5 rfl rfl
  have d6 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d7 := interval h39 h39 7 7 rfl rfl 6 0 rfl rfl
  have d8 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d9 := interval h13 h39 2 2 h13.target h39.target 7 7 rfl rfl
  have d10 := interval h17 h17 3 3 rfl rfl 5 5 rfl rfl
  have d11 := interval h44 h44 4 4 rfl rfl 5 5 rfl rfl
  have d12 := interval h44 h44 5 5 rfl rfl 5 5 rfl rfl
  have d13 := interval h44 h44 6 6 rfl rfl 7 0 rfl rfl
  have t8_6 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t8_3 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t9_8 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t3_9 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t3_8 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t6_3 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t8_1 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl e15_4
  have t6_8 := transport h15 4 1 5 rfl (by decide) (by decide) e15_4 h15.source rfl
  have t1_6 := transport h15 5 4 1 rfl (by decide) (by decide) rfl e15_4 h15.source
  have t8_9 := transport h17 1 2 3 rfl (by decide) (by decide) h17.source h17.target rfl
  have t9_10 := transport h17 2 3 1 rfl (by decide) (by decide) h17.target rfl h17.source
  have t10_8 := transport h17 3 1 2 rfl (by decide) (by decide) rfl h17.source h17.target
  have t3_6 := transport h17 4 5 6 rfl (by decide) (by decide) e17_4 e17_5 rfl
  have t6_2 := transport h17 5 6 4 rfl (by decide) (by decide) e17_5 rfl e17_4
  have t2_3 := transport h17 6 4 5 rfl (by decide) (by decide) rfl e17_4 e17_5
  have t9_3 := transport h39 2 3 4 rfl (by decide) (by decide) h39.target e39_3 rfl
  have t9_4 := transport h39 2 4 5 rfl (by decide) (by decide) h39.target rfl rfl
  have t9_5 := transport h39 2 5 7 rfl (by decide) (by decide) h39.target rfl rfl
  have t3_4 := transport h39 3 4 2 rfl (by decide) (by decide) e39_3 rfl h39.target
  have t4_5 := transport h39 4 5 2 rfl (by decide) (by decide) rfl rfl h39.target
  have t4_9 := transport h39 4 2 3 rfl (by decide) (by decide) rfl h39.target e39_3
  have t5_7 := transport h39 5 7 2 rfl (by decide) (by decide) rfl rfl h39.target
  have t5_9 := transport h39 5 2 4 rfl (by decide) (by decide) rfl h39.target rfl
  have t7_9 := transport h39 7 2 5 rfl (by decide) (by decide) rfl h39.target rfl
  have t8_10 := transport h44 1 3 4 rfl (by decide) (by decide) h44.source e44_3 rfl
  have t8_11 := transport h44 1 4 5 rfl (by decide) (by decide) h44.source rfl rfl
  have t10_13 := transport h44 3 6 4 rfl (by decide) (by decide) e44_3 rfl rfl
  have t10_11 := transport h44 3 4 1 rfl (by decide) (by decide) e44_3 rfl h44.source
  have t11_12 := transport h44 4 5 1 rfl (by decide) (by decide) rfl rfl h44.source
  have t11_8 := transport h44 4 1 3 rfl (by decide) (by decide) rfl h44.source e44_3
  have t11_10 := transport h44 4 3 6 rfl (by decide) (by decide) rfl e44_3 rfl
  have t12_8 := transport h44 5 1 4 rfl (by decide) (by decide) rfl h44.source rfl
  have t13_11 := transport h44 6 4 3 rfl (by decide) (by decide) rfl rfl e44_3
  have t8_12 := close7 h (show h.graph.degree u = 7 by omega) t8_1 t8_6 t8_3 t8_9 t8_10 t8_11
  refine ⟨(fun i => ([u, (f15 5), (f17 6), (f13 3), (f39 4), (f39 5), (f13 4), (f39 7), u, v, (f17 3), (f44 4), (f44 5), (f44 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t9_8.edge t8_1.edge d8 (by decide), ⟨⟨t1_6.edge, t1_6⟩, ⟨(t8_12.rotate h).edge, (t8_12.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t8_12.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t9_3.edge ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))) d3 (by decide), ⟨⟨t2_3.edge, t2_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t9_3.edge, ⟨⟨t3_4.edge, t3_4⟩, ⟨t3_9.edge, t3_9⟩, ⟨t3_8.edge, t3_8⟩, ⟨t3_6.edge, t3_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t9_4.edge, ⟨⟨t4_5.edge, t4_5⟩, ⟨t4_9.edge, t4_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t9_5.edge, ⟨⟨t5_7.edge, t5_7⟩, ⟨t5_9.edge, t5_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, two h t9_8.edge t8_6.edge d8 (by decide), ⟨⟨t6_2.edge, t6_2⟩, ⟨t6_3.edge, t6_3⟩, ⟨t6_8.edge, t6_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_9.edge))), ⟨⟨t7_9.edge, t7_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, one h t9_8.edge, ⟨⟨t8_1.edge, t8_1⟩, ⟨t8_6.edge, t8_6⟩, ⟨t8_3.edge, t8_3⟩, ⟨t8_9.edge, t8_9⟩, ⟨t8_10.edge, t8_10⟩, ⟨t8_11.edge, t8_11⟩, ⟨t8_12.edge, t8_12⟩, trivial⟩⟩,
    ⟨d9, .self 2, ⟨⟨t9_10.edge, t9_10⟩, ⟨t9_8.edge, t9_8⟩, ⟨t9_3.edge, t9_3⟩, ⟨t9_4.edge, t9_4⟩, ⟨t9_5.edge, t9_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, one h t9_10.edge, ⟨⟨t10_13.edge, t10_13⟩, ⟨t10_11.edge, t10_11⟩, ⟨t10_8.edge, t10_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, two h t9_10.edge t10_11.edge d10 (by decide), ⟨⟨t11_12.edge, t11_12⟩, ⟨t11_8.edge, t11_8⟩, ⟨t11_10.edge, t11_10⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t13_11.edge))), trivial⟩, trivial⟩⟩,
    ⟨d12, two h t9_8.edge t8_12.edge d8 (by decide), ⟨⟨((t8_12.rotate h).rotate h).edge, ((t8_12.rotate h).rotate h)⟩, ⟨t12_8.edge, t12_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_12.edge))), trivial⟩, trivial⟩⟩,
    ⟨d13, two h t9_10.edge t10_13.edge d10 (by decide), ⟨⟨t13_11.edge, t13_11⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_13.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1430 (active : Live h u v pc1430) :
    ∃ F, Glued h pc1430 u v F := by
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f39,h39⟩ := rule rule021_1 (active 39 (by decide +kernel)) rfl
  obtain ⟨f44,h44⟩ := rule rule023_2 (active 44 (by decide +kernel)) rfl
  have e17_3 : f17 3 = (f14 3) := (Frame.forced (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e44_3 : f44 3 = (f14 3) := (Frame.forced (side h44 false 1 2 3 rfl (by decide) (by decide) h44.source h44.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e44_4 : f44 4 = (f14 4) := (Frame.forced (side h44 false 1 3 4 rfl (by decide) (by decide) h44.source e44_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e17_4 : f17 4 = (f15 3) := (Frame.forced (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e39_3 : f39 3 = (f15 3) := (Frame.forced (side h39 true 1 2 3 rfl (by decide) (by decide) h39.source h39.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e17_5 : f17 5 = (f15 4) := (Frame.forced (side h17 false 4 1 5 rfl (by decide) (by decide) e17_4 h17.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e39_6 : f39 6 = (f15 4) := (Frame.forced (side h39 false 3 1 6 rfl (by decide) (by decide) e39_3 h39.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have d1 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have d3 := interval h39 h15 3 3 e39_3 rfl 6 6 rfl rfl
  have d4 := interval h39 h39 4 4 rfl rfl 6 6 rfl rfl
  have d5 := interval h39 h39 5 5 rfl rfl 5 5 rfl rfl
  have d6 := interval h15 h39 4 6 rfl e39_6 5 5 rfl rfl
  have d7 := interval h39 h39 7 7 rfl rfl 6 0 rfl rfl
  have d8 := interval h14 h14 1 1 h14.source h14.source 7 7 rfl rfl
  have d9 := interval h14 h39 2 2 h14.target h39.target 7 7 rfl rfl
  have d10 := interval h14 h17 3 3 rfl e17_3 5 5 rfl rfl
  have d11 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d12 := interval h44 h44 5 5 rfl rfl 5 5 rfl rfl
  have d13 := interval h44 h44 6 6 rfl rfl 7 0 rfl rfl
  have t8_9 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t8_10 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t9_10 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t10_11 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t10_8 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t11_8 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t8_1 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl rfl
  have t8_6 := transport h15 1 4 3 rfl (by decide) (by decide) h15.source rfl rfl
  have t8_3 := transport h15 1 3 2 rfl (by decide) (by decide) h15.source rfl h15.target
  have t9_8 := transport h15 2 1 3 rfl (by decide) (by decide) h15.target h15.source rfl
  have t3_9 := transport h15 3 2 1 rfl (by decide) (by decide) rfl h15.target h15.source
  have t3_8 := transport h15 3 1 4 rfl (by decide) (by decide) rfl h15.source rfl
  have t6_3 := transport h15 4 3 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t6_8 := transport h15 4 1 5 rfl (by decide) (by decide) rfl h15.source rfl
  have t1_6 := transport h15 5 4 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t3_6 := transport h17 4 5 6 rfl (by decide) (by decide) e17_4 e17_5 rfl
  have t6_2 := transport h17 5 6 4 rfl (by decide) (by decide) e17_5 rfl e17_4
  have t2_3 := transport h17 6 4 5 rfl (by decide) (by decide) rfl e17_4 e17_5
  have t9_3 := transport h39 2 3 4 rfl (by decide) (by decide) h39.target e39_3 rfl
  have t9_4 := transport h39 2 4 5 rfl (by decide) (by decide) h39.target rfl rfl
  have t9_5 := transport h39 2 5 7 rfl (by decide) (by decide) h39.target rfl rfl
  have t3_4 := transport h39 3 4 2 rfl (by decide) (by decide) e39_3 rfl h39.target
  have t4_5 := transport h39 4 5 2 rfl (by decide) (by decide) rfl rfl h39.target
  have t4_9 := transport h39 4 2 3 rfl (by decide) (by decide) rfl h39.target e39_3
  have t5_7 := transport h39 5 7 2 rfl (by decide) (by decide) rfl rfl h39.target
  have t5_9 := transport h39 5 2 4 rfl (by decide) (by decide) rfl h39.target rfl
  have t7_9 := transport h39 7 2 5 rfl (by decide) (by decide) rfl h39.target rfl
  have t8_11 := transport h44 1 4 5 rfl (by decide) (by decide) h44.source e44_4 rfl
  have t10_13 := transport h44 3 6 4 rfl (by decide) (by decide) e44_3 rfl e44_4
  have t11_12 := transport h44 4 5 1 rfl (by decide) (by decide) e44_4 rfl h44.source
  have t11_10 := transport h44 4 3 6 rfl (by decide) (by decide) e44_4 e44_3 rfl
  have t12_8 := transport h44 5 1 4 rfl (by decide) (by decide) rfl h44.source e44_4
  have t13_11 := transport h44 6 4 3 rfl (by decide) (by decide) rfl e44_4 e44_3
  have t8_12 := close7 h (show h.graph.degree u = 7 by omega) t8_1 t8_6 t8_3 t8_9 t8_10 t8_11
  refine ⟨(fun i => ([u, (f15 5), (f17 6), (f15 3), (f39 4), (f39 5), (f15 4), (f39 7), u, v, (f14 3), (f14 4), (f44 5), (f44 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t9_8.edge t8_1.edge d8 (by decide), ⟨⟨t1_6.edge, t1_6⟩, ⟨(t8_12.rotate h).edge, (t8_12.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t8_12.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t9_3.edge ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))) d3 (by decide), ⟨⟨t2_3.edge, t2_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t9_3.edge, ⟨⟨t3_4.edge, t3_4⟩, ⟨t3_9.edge, t3_9⟩, ⟨t3_8.edge, t3_8⟩, ⟨t3_6.edge, t3_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t9_4.edge, ⟨⟨t4_5.edge, t4_5⟩, ⟨t4_9.edge, t4_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t9_5.edge, ⟨⟨t5_7.edge, t5_7⟩, ⟨t5_9.edge, t5_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, two h t9_8.edge t8_6.edge d8 (by decide), ⟨⟨t6_2.edge, t6_2⟩, ⟨t6_3.edge, t6_3⟩, ⟨t6_8.edge, t6_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_9.edge))), ⟨⟨t7_9.edge, t7_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, one h t9_8.edge, ⟨⟨t8_1.edge, t8_1⟩, ⟨t8_6.edge, t8_6⟩, ⟨t8_3.edge, t8_3⟩, ⟨t8_9.edge, t8_9⟩, ⟨t8_10.edge, t8_10⟩, ⟨t8_11.edge, t8_11⟩, ⟨t8_12.edge, t8_12⟩, trivial⟩⟩,
    ⟨d9, .self 2, ⟨⟨t9_10.edge, t9_10⟩, ⟨t9_8.edge, t9_8⟩, ⟨t9_3.edge, t9_3⟩, ⟨t9_4.edge, t9_4⟩, ⟨t9_5.edge, t9_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, one h t9_10.edge, ⟨⟨t10_13.edge, t10_13⟩, ⟨t10_11.edge, t10_11⟩, ⟨t10_8.edge, t10_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, two h t9_10.edge t10_11.edge d10 (by decide), ⟨⟨t11_12.edge, t11_12⟩, ⟨t11_8.edge, t11_8⟩, ⟨t11_10.edge, t11_10⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t13_11.edge))), trivial⟩, trivial⟩⟩,
    ⟨d12, two h t9_8.edge t8_12.edge d8 (by decide), ⟨⟨((t8_12.rotate h).rotate h).edge, ((t8_12.rotate h).rotate h)⟩, ⟨t12_8.edge, t12_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_12.edge))), trivial⟩, trivial⟩⟩,
    ⟨d13, two h t9_10.edge t10_13.edge d10 (by decide), ⟨⟨t13_11.edge, t13_11⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_13.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1433 (active : Live h u v pc1433) :
    ∃ F, Glued h pc1433 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f39,h39⟩ := rule rule021_1 (active 39 (by decide +kernel)) rfl
  obtain ⟨f44,h44⟩ := rule rule023_2 (active 44 (by decide +kernel)) rfl
  have e17_4 : f17 4 = (f13 3) := (Frame.forced (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e39_3 : f39 3 = (f13 3) := (Frame.forced (side h39 true 1 2 3 rfl (by decide) (by decide) h39.source h39.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e17_5 : f17 5 = (f13 4) := (Frame.forced (side h17 false 4 1 5 rfl (by decide) (by decide) e17_4 h17.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e39_6 : f39 6 = (f13 4) := (Frame.forced (side h39 false 3 1 6 rfl (by decide) (by decide) e39_3 h39.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e17_3 : f17 3 = (f16 3) := (Frame.forced (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e44_3 : f44 3 = (f16 3) := (Frame.forced (side h44 false 1 2 3 rfl (by decide) (by decide) h44.source h44.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e44_4 : f44 4 = (f16 4) := (Frame.forced (side h44 false 1 3 4 rfl (by decide) (by decide) h44.source e44_3) (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e44_5 : f44 5 = (f16 5) := (Frame.forced (side h44 false 1 4 5 rfl (by decide) (by decide) h44.source e44_4) (side h16 false 1 4 5 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have d1 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have d2 := interval h39 h13 3 3 e39_3 rfl 6 6 rfl rfl
  have d3 := interval h39 h39 4 4 rfl rfl 6 6 rfl rfl
  have d4 := interval h39 h39 5 5 rfl rfl 5 5 rfl rfl
  have d5 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d6 := interval h39 h39 7 7 rfl rfl 6 0 rfl rfl
  have d7 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d8 := interval h13 h39 2 2 h13.target h39.target 7 7 rfl rfl
  have d9 := interval h16 h17 3 3 rfl e17_3 5 5 rfl rfl
  have d10 := interval h16 h44 4 4 rfl e44_4 5 5 rfl rfl
  have d11 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d12 := interval h44 h44 6 6 rfl rfl 7 0 rfl rfl
  have t7_5 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t7_2 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t8_7 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t2_8 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t2_7 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t5_2 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t7_8 := transport h16 1 2 3 rfl (by decide) (by decide) h16.source h16.target rfl
  have t7_9 := transport h16 1 3 4 rfl (by decide) (by decide) h16.source rfl rfl
  have t7_10 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source rfl rfl
  have t8_9 := transport h16 2 3 1 rfl (by decide) (by decide) h16.target rfl h16.source
  have t9_10 := transport h16 3 4 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t9_7 := transport h16 3 1 2 rfl (by decide) (by decide) rfl h16.source h16.target
  have t10_11 := transport h16 4 5 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t10_7 := transport h16 4 1 3 rfl (by decide) (by decide) rfl h16.source rfl
  have t11_7 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source rfl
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
  have t9_12 := transport h44 3 6 4 rfl (by decide) (by decide) e44_3 rfl e44_4
  have t10_9 := transport h44 4 3 6 rfl (by decide) (by decide) e44_4 e44_3 rfl
  have t12_10 := transport h44 6 4 3 rfl (by decide) (by decide) rfl e44_4 e44_3
  refine ⟨(fun i => ([u, (f17 6), (f13 3), (f39 4), (f39 5), (f13 4), (f39 7), u, v, (f16 3), (f16 4), (f16 5), (f44 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t8_2.edge ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_2.edge))) d2 (by decide), ⟨⟨t1_2.edge, t1_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t8_2.edge, ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_8.edge, t2_8⟩, ⟨t2_7.edge, t2_7⟩, ⟨t2_5.edge, t2_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t8_3.edge, ⟨⟨t3_4.edge, t3_4⟩, ⟨t3_8.edge, t3_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t8_4.edge, ⟨⟨t4_6.edge, t4_6⟩, ⟨t4_8.edge, t4_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t8_7.edge t7_5.edge d7 (by decide), ⟨⟨t5_1.edge, t5_1⟩, ⟨t5_2.edge, t5_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_8.edge))), ⟨⟨t6_8.edge, t6_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t8_7.edge, ⟨⟨t7_5.edge, t7_5⟩, ⟨t7_2.edge, t7_2⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_10.edge, t7_10⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, .self 2, ⟨⟨t8_9.edge, t8_9⟩, ⟨t8_7.edge, t8_7⟩, ⟨t8_2.edge, t8_2⟩, ⟨t8_3.edge, t8_3⟩, ⟨t8_4.edge, t8_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, one h t8_9.edge, ⟨⟨t9_12.edge, t9_12⟩, ⟨t9_10.edge, t9_10⟩, ⟨t9_7.edge, t9_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t8_9.edge t9_10.edge d9 (by decide), ⟨⟨t10_11.edge, t10_11⟩, ⟨t10_7.edge, t10_7⟩, ⟨t10_9.edge, t10_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, two h t8_7.edge ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_7.edge))) d7 (by decide), ⟨⟨t11_7.edge, t11_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_11.edge))), trivial⟩, trivial⟩⟩,
    ⟨d12, two h t8_9.edge t9_12.edge d9 (by decide), ⟨⟨t12_10.edge, t12_10⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_12.edge))), trivial⟩, trivial⟩⟩, trivial⟩

end DFlat.Rules.Propagation
