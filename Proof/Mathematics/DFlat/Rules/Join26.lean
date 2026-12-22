import DFlat.Rules.Close

namespace DFlat.Rules.Propagation
open Plane Rotation
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
variable {n e f : Nat} {M : Plane.Rotation n e f}
    {u v : Fin (n+1)} (h : M.Triangulated)

theorem glue987 (active : Live h u v pc987) :
    ∃ F, Glued h pc987 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f39,h39⟩ := rule rule021_1 (active 39 (by decide +kernel)) rfl
  have e17_4 : f17 4 = (f13 3) := (Frame.forced (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e39_3 : f39 3 = (f13 3) := (Frame.forced (side h39 true 1 2 3 rfl (by decide) (by decide) h39.source h39.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e17_5 : f17 5 = (f13 4) := (Frame.forced (side h17 false 4 1 5 rfl (by decide) (by decide) e17_4 h17.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e39_6 : f39 6 = (f13 4) := (Frame.forced (side h39 false 3 1 6 rfl (by decide) (by decide) e39_3 h39.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e16_3 : f16 3 = (f14 3) := (Frame.forced (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e17_3 : f17 3 = (f14 3) := (Frame.forced (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e16_4 : f16 4 = (f14 4) := (Frame.forced (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source e16_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have d1 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d2 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d3 := interval h14 h17 3 3 rfl e17_3 5 5 rfl rfl
  have d4 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have d5 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d6 := interval h13 h39 2 2 h13.target h39.target 7 7 rfl rfl
  have d7 := interval h39 h13 3 3 e39_3 rfl 6 6 rfl rfl
  have d8 := interval h39 h39 4 4 rfl rfl 6 6 rfl rfl
  have d9 := interval h39 h39 5 5 rfl rfl 5 5 rfl rfl
  have d10 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d11 := interval h39 h39 7 7 rfl rfl 6 0 rfl rfl
  have t5_10 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t5_7 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t6_5 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t7_6 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t7_5 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t10_7 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t5_6 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t5_3 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t6_3 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t3_1 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t3_5 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t1_5 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t5_1 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source e16_4 rfl
  have t1_2 := transport h16 4 5 1 rfl (by decide) (by decide) e16_4 rfl h16.source
  have t2_5 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source e16_4
  have t7_10 := transport h17 4 5 6 rfl (by decide) (by decide) e17_4 e17_5 rfl
  have t10_4 := transport h17 5 6 4 rfl (by decide) (by decide) e17_5 rfl e17_4
  have t4_7 := transport h17 6 4 5 rfl (by decide) (by decide) rfl e17_4 e17_5
  have t6_7 := transport h39 2 3 4 rfl (by decide) (by decide) h39.target e39_3 rfl
  have t6_8 := transport h39 2 4 5 rfl (by decide) (by decide) h39.target rfl rfl
  have t6_9 := transport h39 2 5 7 rfl (by decide) (by decide) h39.target rfl rfl
  have t7_8 := transport h39 3 4 2 rfl (by decide) (by decide) e39_3 rfl h39.target
  have t8_9 := transport h39 4 5 2 rfl (by decide) (by decide) rfl rfl h39.target
  have t8_6 := transport h39 4 2 3 rfl (by decide) (by decide) rfl h39.target e39_3
  have t9_11 := transport h39 5 7 2 rfl (by decide) (by decide) rfl rfl h39.target
  have t9_6 := transport h39 5 2 4 rfl (by decide) (by decide) rfl h39.target rfl
  have t11_6 := transport h39 7 2 5 rfl (by decide) (by decide) rfl h39.target rfl
  refine ⟨(fun i => ([u, (f14 4), (f16 5), (f14 3), (f17 6), u, v, (f13 3), (f39 4), (f39 5), (f13 4), (f39 7)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t6_3.edge t3_1.edge d3 (by decide), ⟨⟨t1_2.edge, t1_2⟩, ⟨t1_5.edge, t1_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t6_5.edge ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_5.edge))) d5 (by decide), ⟨⟨t2_5.edge, t2_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t6_3.edge, ⟨⟨t3_1.edge, t3_1⟩, ⟨t3_5.edge, t3_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t6_7.edge ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_7.edge))) d7 (by decide), ⟨⟨t4_7.edge, t4_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t6_5.edge, ⟨⟨t5_10.edge, t5_10⟩, ⟨t5_7.edge, t5_7⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_3.edge, t5_3⟩, ⟨t5_1.edge, t5_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, .self 2, ⟨⟨t6_3.edge, t6_3⟩, ⟨t6_5.edge, t6_5⟩, ⟨t6_7.edge, t6_7⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_9.edge, t6_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t6_7.edge, ⟨⟨t7_8.edge, t7_8⟩, ⟨t7_6.edge, t7_6⟩, ⟨t7_5.edge, t7_5⟩, ⟨t7_10.edge, t7_10⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, one h t6_8.edge, ⟨⟨t8_9.edge, t8_9⟩, ⟨t8_6.edge, t8_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, one h t6_9.edge, ⟨⟨t9_11.edge, t9_11⟩, ⟨t9_6.edge, t9_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t6_5.edge t5_10.edge d5 (by decide), ⟨⟨t10_4.edge, t10_4⟩, ⟨t10_7.edge, t10_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_6.edge))), ⟨⟨t11_6.edge, t11_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_11.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue989 (active : Live h u v pc989) :
    ∃ F, Glued h pc989 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f39,h39⟩ := rule rule021_1 (active 39 (by decide +kernel)) rfl
  have e15_3 : f15 3 = (f13 3) := (Frame.forced (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e17_4 : f17 4 = (f13 3) := (Frame.forced (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e39_3 : f39 3 = (f13 3) := (Frame.forced (side h39 true 1 2 3 rfl (by decide) (by decide) h39.source h39.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e15_4 : f15 4 = (f13 4) := (Frame.forced (side h15 false 3 1 4 rfl (by decide) (by decide) e15_3 h15.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e17_5 : f17 5 = (f13 4) := (Frame.forced (side h17 false 4 1 5 rfl (by decide) (by decide) e17_4 h17.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e39_6 : f39 6 = (f13 4) := (Frame.forced (side h39 false 3 1 6 rfl (by decide) (by decide) e39_3 h39.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e17_3 : f17 3 = (f16 3) := (Frame.forced (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have d1 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h16 h16 4 4 rfl rfl 5 6 rfl rfl
  have d3 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d4 := interval h16 h17 3 3 rfl e17_3 5 5 rfl rfl
  have d5 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have d6 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d7 := interval h13 h39 2 2 h13.target h39.target 7 7 rfl rfl
  have d8 := interval h39 h13 3 3 e39_3 rfl 6 6 rfl rfl
  have d9 := interval h39 h39 4 4 rfl rfl 6 6 rfl rfl
  have d10 := interval h39 h39 5 5 rfl rfl 5 5 rfl rfl
  have d11 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d12 := interval h39 h39 7 7 rfl rfl 6 0 rfl rfl
  have t6_11 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t6_8 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t7_6 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t8_7 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t8_6 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t11_8 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t6_1 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl e15_4
  have t11_6 := transport h15 4 1 5 rfl (by decide) (by decide) e15_4 h15.source rfl
  have t1_11 := transport h15 5 4 1 rfl (by decide) (by decide) rfl e15_4 h15.source
  have t6_7 := transport h16 1 2 3 rfl (by decide) (by decide) h16.source h16.target rfl
  have t6_4 := transport h16 1 3 4 rfl (by decide) (by decide) h16.source rfl rfl
  have t6_2 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source rfl rfl
  have t7_4 := transport h16 2 3 1 rfl (by decide) (by decide) h16.target rfl h16.source
  have t4_2 := transport h16 3 4 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t4_6 := transport h16 3 1 2 rfl (by decide) (by decide) rfl h16.source h16.target
  have t2_3 := transport h16 4 5 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t2_6 := transport h16 4 1 3 rfl (by decide) (by decide) rfl h16.source rfl
  have t3_6 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source rfl
  have t8_11 := transport h17 4 5 6 rfl (by decide) (by decide) e17_4 e17_5 rfl
  have t11_5 := transport h17 5 6 4 rfl (by decide) (by decide) e17_5 rfl e17_4
  have t5_8 := transport h17 6 4 5 rfl (by decide) (by decide) rfl e17_4 e17_5
  have t7_8 := transport h39 2 3 4 rfl (by decide) (by decide) h39.target e39_3 rfl
  have t7_9 := transport h39 2 4 5 rfl (by decide) (by decide) h39.target rfl rfl
  have t7_10 := transport h39 2 5 7 rfl (by decide) (by decide) h39.target rfl rfl
  have t8_9 := transport h39 3 4 2 rfl (by decide) (by decide) e39_3 rfl h39.target
  have t9_10 := transport h39 4 5 2 rfl (by decide) (by decide) rfl rfl h39.target
  have t9_7 := transport h39 4 2 3 rfl (by decide) (by decide) rfl h39.target e39_3
  have t10_12 := transport h39 5 7 2 rfl (by decide) (by decide) rfl rfl h39.target
  have t10_7 := transport h39 5 2 4 rfl (by decide) (by decide) rfl h39.target rfl
  have t12_7 := transport h39 7 2 5 rfl (by decide) (by decide) rfl h39.target rfl
  have t6_3 := close7 h (show h.graph.degree u = 7 by omega) t6_1 t6_11 t6_8 t6_7 t6_4 t6_2
  refine ⟨(fun i => ([u, (f15 5), (f16 4), (f16 5), (f16 3), (f17 6), u, v, (f13 3), (f39 4), (f39 5), (f13 4), (f39 7)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t7_6.edge t6_1.edge d6 (by decide), ⟨⟨t1_11.edge, t1_11⟩, ⟨(t6_3.rotate h).edge, (t6_3.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t6_3.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t7_4.edge t4_2.edge d4 (by decide), ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_6.edge, t2_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t7_6.edge t6_3.edge d6 (by decide), ⟨⟨((t6_3.rotate h).rotate h).edge, ((t6_3.rotate h).rotate h)⟩, ⟨t3_6.edge, t3_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t7_4.edge, ⟨⟨t4_2.edge, t4_2⟩, ⟨t4_6.edge, t4_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t7_8.edge ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_8.edge))) d8 (by decide), ⟨⟨t5_8.edge, t5_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t7_6.edge, ⟨⟨t6_1.edge, t6_1⟩, ⟨t6_11.edge, t6_11⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_7.edge, t6_7⟩, ⟨t6_4.edge, t6_4⟩, ⟨t6_2.edge, t6_2⟩, ⟨t6_3.edge, t6_3⟩, trivial⟩⟩,
    ⟨d7, .self 2, ⟨⟨t7_4.edge, t7_4⟩, ⟨t7_6.edge, t7_6⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_10.edge, t7_10⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, one h t7_8.edge, ⟨⟨t8_9.edge, t8_9⟩, ⟨t8_7.edge, t8_7⟩, ⟨t8_6.edge, t8_6⟩, ⟨t8_11.edge, t8_11⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, one h t7_9.edge, ⟨⟨t9_10.edge, t9_10⟩, ⟨t9_7.edge, t9_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, one h t7_10.edge, ⟨⟨t10_12.edge, t10_12⟩, ⟨t10_7.edge, t10_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, two h t7_6.edge t6_11.edge d6 (by decide), ⟨⟨t11_5.edge, t11_5⟩, ⟨t11_8.edge, t11_8⟩, ⟨t11_6.edge, t11_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_11.edge))), trivial⟩, trivial⟩⟩,
    ⟨d12, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_7.edge))), ⟨⟨t12_7.edge, t12_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_12.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue990 (active : Live h u v pc990) :
    ∃ F, Glued h pc990 u v F := by
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f39,h39⟩ := rule rule021_1 (active 39 (by decide +kernel)) rfl
  have e16_3 : f16 3 = (f14 3) := (Frame.forced (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e17_3 : f17 3 = (f14 3) := (Frame.forced (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e16_4 : f16 4 = (f14 4) := (Frame.forced (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source e16_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e17_4 : f17 4 = (f15 3) := (Frame.forced (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e39_3 : f39 3 = (f15 3) := (Frame.forced (side h39 true 1 2 3 rfl (by decide) (by decide) h39.source h39.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e17_5 : f17 5 = (f15 4) := (Frame.forced (side h17 false 4 1 5 rfl (by decide) (by decide) e17_4 h17.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e39_6 : f39 6 = (f15 4) := (Frame.forced (side h39 false 3 1 6 rfl (by decide) (by decide) e39_3 h39.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have d1 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d4 := interval h14 h17 3 3 rfl e17_3 5 5 rfl rfl
  have d5 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have d6 := interval h14 h14 1 1 h14.source h14.source 7 7 rfl rfl
  have d7 := interval h14 h39 2 2 h14.target h39.target 7 7 rfl rfl
  have d8 := interval h39 h15 3 3 e39_3 rfl 6 6 rfl rfl
  have d9 := interval h39 h39 4 4 rfl rfl 6 6 rfl rfl
  have d10 := interval h39 h39 5 5 rfl rfl 5 5 rfl rfl
  have d11 := interval h15 h39 4 6 rfl e39_6 5 5 rfl rfl
  have d12 := interval h39 h39 7 7 rfl rfl 6 0 rfl rfl
  have t6_7 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t6_4 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t7_4 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t4_2 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t4_6 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t2_6 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t6_1 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl rfl
  have t6_11 := transport h15 1 4 3 rfl (by decide) (by decide) h15.source rfl rfl
  have t6_8 := transport h15 1 3 2 rfl (by decide) (by decide) h15.source rfl h15.target
  have t7_6 := transport h15 2 1 3 rfl (by decide) (by decide) h15.target h15.source rfl
  have t8_7 := transport h15 3 2 1 rfl (by decide) (by decide) rfl h15.target h15.source
  have t8_6 := transport h15 3 1 4 rfl (by decide) (by decide) rfl h15.source rfl
  have t11_8 := transport h15 4 3 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t11_6 := transport h15 4 1 5 rfl (by decide) (by decide) rfl h15.source rfl
  have t1_11 := transport h15 5 4 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t6_2 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source e16_4 rfl
  have t2_3 := transport h16 4 5 1 rfl (by decide) (by decide) e16_4 rfl h16.source
  have t3_6 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source e16_4
  have t8_11 := transport h17 4 5 6 rfl (by decide) (by decide) e17_4 e17_5 rfl
  have t11_5 := transport h17 5 6 4 rfl (by decide) (by decide) e17_5 rfl e17_4
  have t5_8 := transport h17 6 4 5 rfl (by decide) (by decide) rfl e17_4 e17_5
  have t7_8 := transport h39 2 3 4 rfl (by decide) (by decide) h39.target e39_3 rfl
  have t7_9 := transport h39 2 4 5 rfl (by decide) (by decide) h39.target rfl rfl
  have t7_10 := transport h39 2 5 7 rfl (by decide) (by decide) h39.target rfl rfl
  have t8_9 := transport h39 3 4 2 rfl (by decide) (by decide) e39_3 rfl h39.target
  have t9_10 := transport h39 4 5 2 rfl (by decide) (by decide) rfl rfl h39.target
  have t9_7 := transport h39 4 2 3 rfl (by decide) (by decide) rfl h39.target e39_3
  have t10_12 := transport h39 5 7 2 rfl (by decide) (by decide) rfl rfl h39.target
  have t10_7 := transport h39 5 2 4 rfl (by decide) (by decide) rfl h39.target rfl
  have t12_7 := transport h39 7 2 5 rfl (by decide) (by decide) rfl h39.target rfl
  have t6_3 := close7 h (show h.graph.degree u = 7 by omega) t6_1 t6_11 t6_8 t6_7 t6_4 t6_2
  refine ⟨(fun i => ([u, (f15 5), (f14 4), (f16 5), (f14 3), (f17 6), u, v, (f15 3), (f39 4), (f39 5), (f15 4), (f39 7)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t7_6.edge t6_1.edge d6 (by decide), ⟨⟨t1_11.edge, t1_11⟩, ⟨(t6_3.rotate h).edge, (t6_3.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t6_3.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t7_4.edge t4_2.edge d4 (by decide), ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_6.edge, t2_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t7_6.edge t6_3.edge d6 (by decide), ⟨⟨((t6_3.rotate h).rotate h).edge, ((t6_3.rotate h).rotate h)⟩, ⟨t3_6.edge, t3_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t7_4.edge, ⟨⟨t4_2.edge, t4_2⟩, ⟨t4_6.edge, t4_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t7_8.edge ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_8.edge))) d8 (by decide), ⟨⟨t5_8.edge, t5_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t7_6.edge, ⟨⟨t6_1.edge, t6_1⟩, ⟨t6_11.edge, t6_11⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_7.edge, t6_7⟩, ⟨t6_4.edge, t6_4⟩, ⟨t6_2.edge, t6_2⟩, ⟨t6_3.edge, t6_3⟩, trivial⟩⟩,
    ⟨d7, .self 2, ⟨⟨t7_4.edge, t7_4⟩, ⟨t7_6.edge, t7_6⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_10.edge, t7_10⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, one h t7_8.edge, ⟨⟨t8_9.edge, t8_9⟩, ⟨t8_7.edge, t8_7⟩, ⟨t8_6.edge, t8_6⟩, ⟨t8_11.edge, t8_11⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, one h t7_9.edge, ⟨⟨t9_10.edge, t9_10⟩, ⟨t9_7.edge, t9_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, one h t7_10.edge, ⟨⟨t10_12.edge, t10_12⟩, ⟨t10_7.edge, t10_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, two h t7_6.edge t6_11.edge d6 (by decide), ⟨⟨t11_5.edge, t11_5⟩, ⟨t11_8.edge, t11_8⟩, ⟨t11_6.edge, t11_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_11.edge))), trivial⟩, trivial⟩⟩,
    ⟨d12, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_7.edge))), ⟨⟨t12_7.edge, t12_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_12.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue999 (active : Live h u v pc999) :
    ∃ F, Glued h pc999 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f26,h26⟩ := rule rule014_2 (active 26 (by decide +kernel)) rfl
  obtain ⟨f39,h39⟩ := rule rule021_1 (active 39 (by decide +kernel)) rfl
  have e15_3 : f15 3 = (f13 3) := (Frame.forced (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e39_3 : f39 3 = (f13 3) := (Frame.forced (side h39 true 1 2 3 rfl (by decide) (by decide) h39.source h39.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e15_4 : f15 4 = (f13 4) := (Frame.forced (side h15 false 3 1 4 rfl (by decide) (by decide) e15_3 h15.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e39_6 : f39 6 = (f13 4) := (Frame.forced (side h39 false 3 1 6 rfl (by decide) (by decide) e39_3 h39.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e26_3 : f26 3 = (f16 3) := (Frame.forced (side h26 false 1 2 3 rfl (by decide) (by decide) h26.source h26.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e26_4 : f26 4 = (f16 4) := (Frame.forced (side h26 false 1 3 4 rfl (by decide) (by decide) h26.source e26_3) (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e26_5 : f26 5 = (f16 5) := (Frame.forced (side h26 false 1 4 5 rfl (by decide) (by decide) h26.source e26_4) (side h16 false 1 4 5 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e26_6 : f26 6 = (f15 5) := (align h15 h26 3 4 5 6 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h13.source ▸ h13.exact 1 7 rfl rfl (by decide))).symm.trans rfl
  have d1 := interval h26 h16 3 3 e26_3 rfl 6 6 rfl rfl
  have d2 := interval h26 h16 4 4 e26_4 rfl 6 6 rfl rfl
  have d3 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d4 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d5 := interval h26 h26 7 7 rfl rfl 6 0 rfl rfl
  have d6 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d7 := interval h13 h39 2 2 h13.target h39.target 7 7 rfl rfl
  have d8 := interval h39 h13 3 3 e39_3 rfl 6 6 rfl rfl
  have d9 := interval h39 h39 4 4 rfl rfl 6 6 rfl rfl
  have d10 := interval h39 h39 5 5 rfl rfl 5 5 rfl rfl
  have d11 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d12 := interval h39 h39 7 7 rfl rfl 6 0 rfl rfl
  have t6_11 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t6_8 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t7_6 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t8_7 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t8_6 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t11_8 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t6_4 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl e15_4
  have t11_6 := transport h15 4 1 5 rfl (by decide) (by decide) e15_4 h15.source rfl
  have t4_11 := transport h15 5 4 1 rfl (by decide) (by decide) rfl e15_4 h15.source
  have t6_7 := transport h16 1 2 3 rfl (by decide) (by decide) h16.source h16.target rfl
  have t6_1 := transport h16 1 3 4 rfl (by decide) (by decide) h16.source rfl rfl
  have t6_2 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source rfl rfl
  have t7_1 := transport h16 2 3 1 rfl (by decide) (by decide) h16.target rfl h16.source
  have t1_2 := transport h16 3 4 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t1_6 := transport h16 3 1 2 rfl (by decide) (by decide) rfl h16.source h16.target
  have t2_3 := transport h16 4 5 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t2_6 := transport h16 4 1 3 rfl (by decide) (by decide) rfl h16.source rfl
  have t3_6 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source rfl
  have t6_3 := transport h26 1 5 6 rfl (by decide) (by decide) h26.source e26_5 e26_6
  have t1_5 := transport h26 3 7 4 rfl (by decide) (by decide) e26_3 rfl e26_4
  have t2_1 := transport h26 4 3 7 rfl (by decide) (by decide) e26_4 e26_3 rfl
  have t3_4 := transport h26 5 6 1 rfl (by decide) (by decide) e26_5 e26_6 h26.source
  have t4_6 := transport h26 6 1 5 rfl (by decide) (by decide) e26_6 h26.source e26_5
  have t5_2 := transport h26 7 4 3 rfl (by decide) (by decide) rfl e26_4 e26_3
  have t7_8 := transport h39 2 3 4 rfl (by decide) (by decide) h39.target e39_3 rfl
  have t7_9 := transport h39 2 4 5 rfl (by decide) (by decide) h39.target rfl rfl
  have t7_10 := transport h39 2 5 7 rfl (by decide) (by decide) h39.target rfl rfl
  have t8_9 := transport h39 3 4 2 rfl (by decide) (by decide) e39_3 rfl h39.target
  have t9_10 := transport h39 4 5 2 rfl (by decide) (by decide) rfl rfl h39.target
  have t9_7 := transport h39 4 2 3 rfl (by decide) (by decide) rfl h39.target e39_3
  have t10_12 := transport h39 5 7 2 rfl (by decide) (by decide) rfl rfl h39.target
  have t10_7 := transport h39 5 2 4 rfl (by decide) (by decide) rfl h39.target rfl
  have t12_7 := transport h39 7 2 5 rfl (by decide) (by decide) rfl h39.target rfl
  refine ⟨(fun i => ([u, (f16 3), (f16 4), (f16 5), (f15 5), (f26 7), u, v, (f13 3), (f39 4), (f39 5), (f13 4), (f39 7)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h t7_1.edge, ⟨⟨t1_5.edge, t1_5⟩, ⟨t1_2.edge, t1_2⟩, ⟨t1_6.edge, t1_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t7_1.edge t1_2.edge d1 (by decide), ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_6.edge, t2_6⟩, ⟨t2_1.edge, t2_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t7_6.edge t6_3.edge d6 (by decide), ⟨⟨t3_4.edge, t3_4⟩, ⟨t3_6.edge, t3_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t7_6.edge t6_4.edge d6 (by decide), ⟨⟨t4_11.edge, t4_11⟩, ⟨t4_6.edge, t4_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t7_1.edge t1_5.edge d1 (by decide), ⟨⟨t5_2.edge, t5_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t7_6.edge, ⟨⟨t6_1.edge, t6_1⟩, ⟨t6_2.edge, t6_2⟩, ⟨t6_3.edge, t6_3⟩, ⟨t6_4.edge, t6_4⟩, ⟨t6_11.edge, t6_11⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_7.edge, t6_7⟩, trivial⟩⟩,
    ⟨d7, .self 2, ⟨⟨t7_1.edge, t7_1⟩, ⟨t7_6.edge, t7_6⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_10.edge, t7_10⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, one h t7_8.edge, ⟨⟨t8_9.edge, t8_9⟩, ⟨t8_7.edge, t8_7⟩, ⟨t8_6.edge, t8_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, one h t7_9.edge, ⟨⟨t9_10.edge, t9_10⟩, ⟨t9_7.edge, t9_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, one h t7_10.edge, ⟨⟨t10_12.edge, t10_12⟩, ⟨t10_7.edge, t10_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, two h t7_6.edge t6_11.edge d6 (by decide), ⟨⟨t11_8.edge, t11_8⟩, ⟨t11_6.edge, t11_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_11.edge))), trivial⟩, trivial⟩⟩,
    ⟨d12, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_7.edge))), ⟨⟨t12_7.edge, t12_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_12.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1007 (active : Live h u v pc1007) :
    ∃ F, Glued h pc1007 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f29,h29⟩ := rule rule016_1 (active 29 (by decide +kernel)) rfl
  obtain ⟨f39,h39⟩ := rule rule021_1 (active 39 (by decide +kernel)) rfl
  have e15_3 : f15 3 = (f13 3) := (Frame.forced (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e29_3 : f29 3 = (f13 3) := (Frame.forced (side h29 true 1 2 3 rfl (by decide) (by decide) h29.source h29.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e39_3 : f39 3 = (f13 3) := (Frame.forced (side h39 true 1 2 3 rfl (by decide) (by decide) h39.source h39.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e15_4 : f15 4 = (f13 4) := (Frame.forced (side h15 false 3 1 4 rfl (by decide) (by decide) e15_3 h15.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e29_4 : f29 4 = (f13 4) := (Frame.forced (side h29 false 3 1 4 rfl (by decide) (by decide) e29_3 h29.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e39_6 : f39 6 = (f13 4) := (Frame.forced (side h39 false 3 1 6 rfl (by decide) (by decide) e39_3 h39.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e29_5 : f29 5 = (f15 5) := (Frame.forced (side h29 true 1 4 5 rfl (by decide) (by decide) h29.source e29_4) (side h15 true 1 4 5 rfl (by decide) (by decide) h15.source e15_4)).trans rfl
  have e29_7 : f29 7 = (f14 4) := (align h29 h14 5 2 7 4 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h13.source ▸ h13.exact 1 7 rfl rfl (by decide))).trans rfl
  have d1 := interval h14 h14 3 3 rfl rfl 5 6 rfl rfl
  have d2 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d4 := interval h29 h29 6 6 rfl rfl 6 6 rfl rfl
  have d5 := interval h29 h29 8 8 rfl rfl 7 0 rfl rfl
  have d6 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d7 := interval h13 h39 2 2 h13.target h39.target 7 7 rfl rfl
  have d8 := interval h29 h13 3 3 e29_3 rfl 6 6 rfl rfl
  have d9 := interval h39 h39 4 4 rfl rfl 6 6 rfl rfl
  have d10 := interval h39 h39 5 5 rfl rfl 5 5 rfl rfl
  have d11 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d12 := interval h39 h39 7 7 rfl rfl 6 0 rfl rfl
  have t6_11 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t6_8 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t7_6 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t8_7 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t8_6 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t11_8 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t6_7 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t6_1 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t7_1 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t1_2 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t1_6 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t2_6 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t6_3 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl e15_4
  have t11_6 := transport h15 4 1 5 rfl (by decide) (by decide) e15_4 h15.source rfl
  have t3_11 := transport h15 5 4 1 rfl (by decide) (by decide) rfl e15_4 h15.source
  have t6_2 := transport h29 1 7 6 rfl (by decide) (by decide) h29.source e29_7 rfl
  have t6_4 := transport h29 1 6 5 rfl (by decide) (by decide) h29.source rfl e29_5
  have t8_11 := transport h29 3 4 8 rfl (by decide) (by decide) e29_3 e29_4 rfl
  have t11_5 := transport h29 4 8 3 rfl (by decide) (by decide) e29_4 rfl e29_3
  have t3_6 := transport h29 5 1 6 rfl (by decide) (by decide) e29_5 h29.source rfl
  have t4_3 := transport h29 6 5 1 rfl (by decide) (by decide) rfl e29_5 h29.source
  have t4_6 := transport h29 6 1 7 rfl (by decide) (by decide) rfl h29.source e29_7
  have t2_4 := transport h29 7 6 1 rfl (by decide) (by decide) e29_7 rfl h29.source
  have t5_8 := transport h29 8 3 4 rfl (by decide) (by decide) rfl e29_3 e29_4
  have t7_8 := transport h39 2 3 4 rfl (by decide) (by decide) h39.target e39_3 rfl
  have t7_9 := transport h39 2 4 5 rfl (by decide) (by decide) h39.target rfl rfl
  have t7_10 := transport h39 2 5 7 rfl (by decide) (by decide) h39.target rfl rfl
  have t8_9 := transport h39 3 4 2 rfl (by decide) (by decide) e39_3 rfl h39.target
  have t9_10 := transport h39 4 5 2 rfl (by decide) (by decide) rfl rfl h39.target
  have t9_7 := transport h39 4 2 3 rfl (by decide) (by decide) rfl h39.target e39_3
  have t10_12 := transport h39 5 7 2 rfl (by decide) (by decide) rfl rfl h39.target
  have t10_7 := transport h39 5 2 4 rfl (by decide) (by decide) rfl h39.target rfl
  have t12_7 := transport h39 7 2 5 rfl (by decide) (by decide) rfl h39.target rfl
  refine ⟨(fun i => ([u, (f14 3), (f14 4), (f15 5), (f29 6), (f29 8), u, v, (f13 3), (f39 4), (f39 5), (f13 4), (f39 7)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h t7_1.edge, ⟨⟨t1_2.edge, t1_2⟩, ⟨t1_6.edge, t1_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t7_1.edge t1_2.edge d1 (by decide), ⟨⟨t2_4.edge, t2_4⟩, ⟨t2_6.edge, t2_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t7_6.edge t6_3.edge d6 (by decide), ⟨⟨t3_11.edge, t3_11⟩, ⟨t3_6.edge, t3_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t7_6.edge t6_4.edge d6 (by decide), ⟨⟨t4_3.edge, t4_3⟩, ⟨t4_6.edge, t4_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t7_8.edge ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_8.edge))) d8 (by decide), ⟨⟨t5_8.edge, t5_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t7_6.edge, ⟨⟨t6_1.edge, t6_1⟩, ⟨t6_2.edge, t6_2⟩, ⟨t6_4.edge, t6_4⟩, ⟨t6_3.edge, t6_3⟩, ⟨t6_11.edge, t6_11⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_7.edge, t6_7⟩, trivial⟩⟩,
    ⟨d7, .self 2, ⟨⟨t7_1.edge, t7_1⟩, ⟨t7_6.edge, t7_6⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_10.edge, t7_10⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, one h t7_8.edge, ⟨⟨t8_9.edge, t8_9⟩, ⟨t8_7.edge, t8_7⟩, ⟨t8_6.edge, t8_6⟩, ⟨t8_11.edge, t8_11⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, one h t7_9.edge, ⟨⟨t9_10.edge, t9_10⟩, ⟨t9_7.edge, t9_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, one h t7_10.edge, ⟨⟨t10_12.edge, t10_12⟩, ⟨t10_7.edge, t10_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, two h t7_6.edge t6_11.edge d6 (by decide), ⟨⟨t11_5.edge, t11_5⟩, ⟨t11_8.edge, t11_8⟩, ⟨t11_6.edge, t11_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_11.edge))), trivial⟩, trivial⟩⟩,
    ⟨d12, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_7.edge))), ⟨⟨t12_7.edge, t12_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_12.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1015 (active : Live h u v pc1015) :
    ∃ F, Glued h pc1015 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f30,h30⟩ := rule rule016_2 (active 30 (by decide +kernel)) rfl
  obtain ⟨f39,h39⟩ := rule rule021_1 (active 39 (by decide +kernel)) rfl
  have e39_3 : f39 3 = (f13 3) := (Frame.forced (side h39 true 1 2 3 rfl (by decide) (by decide) h39.source h39.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e39_6 : f39 6 = (f13 4) := (Frame.forced (side h39 false 3 1 6 rfl (by decide) (by decide) e39_3 h39.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e16_3 : f16 3 = (f14 3) := (Frame.forced (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e30_3 : f30 3 = (f14 3) := (Frame.forced (side h30 false 1 2 3 rfl (by decide) (by decide) h30.source h30.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e16_4 : f16 4 = (f14 4) := (Frame.forced (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source e16_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e30_4 : f30 4 = (f14 4) := (Frame.forced (side h30 false 1 3 4 rfl (by decide) (by decide) h30.source e30_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e30_5 : f30 5 = (f16 5) := (Frame.forced (side h30 false 1 4 5 rfl (by decide) (by decide) h30.source e30_4) (side h16 false 1 4 5 rfl (by decide) (by decide) h16.source e16_4)).trans rfl
  have e30_7 : f30 7 = (f13 4) := (align h13 h30 2 5 4 7 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h13.source ▸ h13.exact 1 7 rfl rfl (by decide))).symm.trans rfl
  have d1 := interval h30 h14 3 3 e30_3 rfl 6 6 rfl rfl
  have d2 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d4 := interval h30 h30 6 6 rfl rfl 6 6 rfl rfl
  have d5 := interval h30 h30 8 8 rfl rfl 7 0 rfl rfl
  have d6 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d7 := interval h13 h39 2 2 h13.target h39.target 7 7 rfl rfl
  have d8 := interval h39 h13 3 3 e39_3 rfl 6 6 rfl rfl
  have d9 := interval h39 h39 4 4 rfl rfl 6 6 rfl rfl
  have d10 := interval h39 h39 5 5 rfl rfl 5 5 rfl rfl
  have d11 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d12 := interval h39 h39 7 7 rfl rfl 6 0 rfl rfl
  have t6_11 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t6_8 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t7_6 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t8_7 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t8_6 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t11_8 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t6_7 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t6_1 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t7_1 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t1_2 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t1_6 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t2_6 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t6_2 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source e16_4 rfl
  have t2_3 := transport h16 4 5 1 rfl (by decide) (by decide) e16_4 rfl h16.source
  have t3_6 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source e16_4
  have t6_3 := transport h30 1 5 6 rfl (by decide) (by decide) h30.source e30_5 rfl
  have t6_4 := transport h30 1 6 7 rfl (by decide) (by decide) h30.source rfl e30_7
  have t1_5 := transport h30 3 8 4 rfl (by decide) (by decide) e30_3 rfl e30_4
  have t2_1 := transport h30 4 3 8 rfl (by decide) (by decide) e30_4 e30_3 rfl
  have t3_4 := transport h30 5 6 1 rfl (by decide) (by decide) e30_5 rfl h30.source
  have t4_11 := transport h30 6 7 1 rfl (by decide) (by decide) rfl e30_7 h30.source
  have t4_6 := transport h30 6 1 5 rfl (by decide) (by decide) rfl h30.source e30_5
  have t11_6 := transport h30 7 1 6 rfl (by decide) (by decide) e30_7 h30.source rfl
  have t5_2 := transport h30 8 4 3 rfl (by decide) (by decide) rfl e30_4 e30_3
  have t7_8 := transport h39 2 3 4 rfl (by decide) (by decide) h39.target e39_3 rfl
  have t7_9 := transport h39 2 4 5 rfl (by decide) (by decide) h39.target rfl rfl
  have t7_10 := transport h39 2 5 7 rfl (by decide) (by decide) h39.target rfl rfl
  have t8_9 := transport h39 3 4 2 rfl (by decide) (by decide) e39_3 rfl h39.target
  have t9_10 := transport h39 4 5 2 rfl (by decide) (by decide) rfl rfl h39.target
  have t9_7 := transport h39 4 2 3 rfl (by decide) (by decide) rfl h39.target e39_3
  have t10_12 := transport h39 5 7 2 rfl (by decide) (by decide) rfl rfl h39.target
  have t10_7 := transport h39 5 2 4 rfl (by decide) (by decide) rfl h39.target rfl
  have t12_7 := transport h39 7 2 5 rfl (by decide) (by decide) rfl h39.target rfl
  refine ⟨(fun i => ([u, (f14 3), (f14 4), (f16 5), (f30 6), (f30 8), u, v, (f13 3), (f39 4), (f39 5), (f13 4), (f39 7)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h t7_1.edge, ⟨⟨t1_5.edge, t1_5⟩, ⟨t1_2.edge, t1_2⟩, ⟨t1_6.edge, t1_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t7_1.edge t1_2.edge d1 (by decide), ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_6.edge, t2_6⟩, ⟨t2_1.edge, t2_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t7_6.edge t6_3.edge d6 (by decide), ⟨⟨t3_4.edge, t3_4⟩, ⟨t3_6.edge, t3_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t7_6.edge t6_4.edge d6 (by decide), ⟨⟨t4_11.edge, t4_11⟩, ⟨t4_6.edge, t4_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t7_1.edge t1_5.edge d1 (by decide), ⟨⟨t5_2.edge, t5_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t7_6.edge, ⟨⟨t6_1.edge, t6_1⟩, ⟨t6_2.edge, t6_2⟩, ⟨t6_3.edge, t6_3⟩, ⟨t6_4.edge, t6_4⟩, ⟨t6_11.edge, t6_11⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_7.edge, t6_7⟩, trivial⟩⟩,
    ⟨d7, .self 2, ⟨⟨t7_1.edge, t7_1⟩, ⟨t7_6.edge, t7_6⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_10.edge, t7_10⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, one h t7_8.edge, ⟨⟨t8_9.edge, t8_9⟩, ⟨t8_7.edge, t8_7⟩, ⟨t8_6.edge, t8_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, one h t7_9.edge, ⟨⟨t9_10.edge, t9_10⟩, ⟨t9_7.edge, t9_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, one h t7_10.edge, ⟨⟨t10_12.edge, t10_12⟩, ⟨t10_7.edge, t10_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, two h t7_6.edge t6_11.edge d6 (by decide), ⟨⟨t11_8.edge, t11_8⟩, ⟨t11_6.edge, t11_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_11.edge))), trivial⟩, trivial⟩⟩,
    ⟨d12, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_7.edge))), ⟨⟨t12_7.edge, t12_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_12.edge))), trivial⟩, trivial⟩⟩, trivial⟩

end DFlat.Rules.Propagation
