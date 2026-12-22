import DFlat.Rules.Close

namespace DFlat.Rules.Propagation
open Plane Rotation
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
variable {n e f : Nat} {M : Plane.Rotation n e f}
    {u v : Fin (n+1)} (h : M.Triangulated)

theorem glue1023 (active : Live h u v pc1023) :
    ∃ F, Glued h pc1023 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f32,h32⟩ := rule rule017_2 (active 32 (by decide +kernel)) rfl
  obtain ⟨f39,h39⟩ := rule rule021_1 (active 39 (by decide +kernel)) rfl
  have e15_3 : f15 3 = (f13 3) := (Frame.forced (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e32_3 : f32 3 = (f13 3) := (Frame.forced (side h32 true 1 2 3 rfl (by decide) (by decide) h32.source h32.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e39_3 : f39 3 = (f13 3) := (Frame.forced (side h39 true 1 2 3 rfl (by decide) (by decide) h39.source h39.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e15_4 : f15 4 = (f13 4) := (Frame.forced (side h15 false 3 1 4 rfl (by decide) (by decide) e15_3 h15.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e39_6 : f39 6 = (f13 4) := (Frame.forced (side h39 false 3 1 6 rfl (by decide) (by decide) e39_3 h39.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e32_4 : f32 4 = (f14 3) := (Frame.forced (side h32 false 1 2 4 rfl (by decide) (by decide) h32.source h32.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e32_5 : f32 5 = (f14 4) := (Frame.forced (side h32 false 1 4 5 rfl (by decide) (by decide) h32.source e32_4) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e32_7 : f32 7 = (f15 5) := (align h15 h32 3 4 5 7 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h13.source ▸ h13.exact 1 7 rfl rfl (by decide))).symm.trans rfl
  have d1 := interval h14 h32 3 4 rfl e32_4 5 5 rfl rfl
  have d2 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h32 h32 6 6 rfl rfl 6 6 rfl rfl
  have d4 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d5 := interval h32 h32 8 8 rfl rfl 6 0 rfl rfl
  have d6 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d7 := interval h13 h39 2 2 h13.target h39.target 7 7 rfl rfl
  have d8 := interval h32 h13 3 3 e32_3 rfl 6 6 rfl rfl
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
  have t6_4 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl e15_4
  have t11_6 := transport h15 4 1 5 rfl (by decide) (by decide) e15_4 h15.source rfl
  have t4_11 := transport h15 5 4 1 rfl (by decide) (by decide) rfl e15_4 h15.source
  have t6_2 := transport h32 1 5 6 rfl (by decide) (by decide) h32.source e32_5 rfl
  have t6_3 := transport h32 1 6 7 rfl (by decide) (by decide) h32.source rfl e32_7
  have t7_5 := transport h32 2 8 4 rfl (by decide) (by decide) h32.target rfl e32_4
  have t1_7 := transport h32 4 2 8 rfl (by decide) (by decide) e32_4 h32.target rfl
  have t2_3 := transport h32 5 6 1 rfl (by decide) (by decide) e32_5 rfl h32.source
  have t3_4 := transport h32 6 7 1 rfl (by decide) (by decide) rfl e32_7 h32.source
  have t3_6 := transport h32 6 1 5 rfl (by decide) (by decide) rfl h32.source e32_5
  have t4_6 := transport h32 7 1 6 rfl (by decide) (by decide) e32_7 h32.source rfl
  have t5_1 := transport h32 8 4 2 rfl (by decide) (by decide) rfl e32_4 h32.target
  have t7_8 := transport h39 2 3 4 rfl (by decide) (by decide) h39.target e39_3 rfl
  have t7_9 := transport h39 2 4 5 rfl (by decide) (by decide) h39.target rfl rfl
  have t7_10 := transport h39 2 5 7 rfl (by decide) (by decide) h39.target rfl rfl
  have t8_9 := transport h39 3 4 2 rfl (by decide) (by decide) e39_3 rfl h39.target
  have t9_10 := transport h39 4 5 2 rfl (by decide) (by decide) rfl rfl h39.target
  have t9_7 := transport h39 4 2 3 rfl (by decide) (by decide) rfl h39.target e39_3
  have t10_12 := transport h39 5 7 2 rfl (by decide) (by decide) rfl rfl h39.target
  have t10_7 := transport h39 5 2 4 rfl (by decide) (by decide) rfl h39.target rfl
  have t12_7 := transport h39 7 2 5 rfl (by decide) (by decide) rfl h39.target rfl
  have t7_12 := close7 h (show h.graph.degree v = 7 by omega) t7_5 t7_1 t7_6 t7_8 t7_9 t7_10
  refine ⟨(fun i => ([u, (f14 3), (f14 4), (f32 6), (f15 5), (f32 8), u, v, (f13 3), (f39 4), (f39 5), (f13 4), (f39 7)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h t7_1.edge, ⟨⟨t1_2.edge, t1_2⟩, ⟨t1_6.edge, t1_6⟩, ⟨t1_7.edge, t1_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t7_1.edge t1_2.edge d1 (by decide), ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_6.edge, t2_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t7_6.edge t6_3.edge d6 (by decide), ⟨⟨t3_4.edge, t3_4⟩, ⟨t3_6.edge, t3_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t7_6.edge t6_4.edge d6 (by decide), ⟨⟨t4_11.edge, t4_11⟩, ⟨t4_6.edge, t4_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t7_5.edge, ⟨⟨t5_1.edge, t5_1⟩, ⟨(t7_12.rotate h).edge, (t7_12.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t7_12.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t7_6.edge, ⟨⟨t6_1.edge, t6_1⟩, ⟨t6_2.edge, t6_2⟩, ⟨t6_3.edge, t6_3⟩, ⟨t6_4.edge, t6_4⟩, ⟨t6_11.edge, t6_11⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_7.edge, t6_7⟩, trivial⟩⟩,
    ⟨d7, .self 2, ⟨⟨t7_5.edge, t7_5⟩, ⟨t7_1.edge, t7_1⟩, ⟨t7_6.edge, t7_6⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_10.edge, t7_10⟩, ⟨t7_12.edge, t7_12⟩, trivial⟩⟩,
    ⟨d8, one h t7_8.edge, ⟨⟨t8_9.edge, t8_9⟩, ⟨t8_7.edge, t8_7⟩, ⟨t8_6.edge, t8_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, one h t7_9.edge, ⟨⟨t9_10.edge, t9_10⟩, ⟨t9_7.edge, t9_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, one h t7_10.edge, ⟨⟨t10_12.edge, t10_12⟩, ⟨t10_7.edge, t10_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, two h t7_6.edge t6_11.edge d6 (by decide), ⟨⟨t11_8.edge, t11_8⟩, ⟨t11_6.edge, t11_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_11.edge))), trivial⟩, trivial⟩⟩,
    ⟨d12, one h t7_12.edge, ⟨⟨((t7_12.rotate h).rotate h).edge, ((t7_12.rotate h).rotate h)⟩, ⟨t12_7.edge, t12_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_12.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1027 (active : Live h u v pc1027) :
    ∃ F, Glued h pc1027 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f32,h32⟩ := rule rule017_2 (active 32 (by decide +kernel)) rfl
  obtain ⟨f39,h39⟩ := rule rule021_1 (active 39 (by decide +kernel)) rfl
  have e17_4 : f17 4 = (f13 3) := (Frame.forced (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e32_3 : f32 3 = (f13 3) := (Frame.forced (side h32 true 1 2 3 rfl (by decide) (by decide) h32.source h32.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e39_3 : f39 3 = (f13 3) := (Frame.forced (side h39 true 1 2 3 rfl (by decide) (by decide) h39.source h39.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e17_5 : f17 5 = (f13 4) := (Frame.forced (side h17 false 4 1 5 rfl (by decide) (by decide) e17_4 h17.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e39_6 : f39 6 = (f13 4) := (Frame.forced (side h39 false 3 1 6 rfl (by decide) (by decide) e39_3 h39.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e17_3 : f17 3 = (f14 3) := (Frame.forced (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e32_4 : f32 4 = (f14 3) := (Frame.forced (side h32 false 1 2 4 rfl (by decide) (by decide) h32.source h32.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e32_5 : f32 5 = (f14 4) := (Frame.forced (side h32 false 1 4 5 rfl (by decide) (by decide) h32.source e32_4) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have d1 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have d2 := interval h14 h17 3 3 rfl e17_3 5 5 rfl rfl
  have d3 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d4 := interval h32 h32 6 6 rfl rfl 6 6 rfl rfl
  have d5 := interval h32 h32 7 7 rfl rfl 5 5 rfl rfl
  have d6 := interval h32 h32 8 8 rfl rfl 6 0 rfl rfl
  have d7 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d8 := interval h13 h39 2 2 h13.target h39.target 7 7 rfl rfl
  have d9 := interval h32 h13 3 3 e32_3 rfl 6 6 rfl rfl
  have d10 := interval h39 h39 4 4 rfl rfl 6 6 rfl rfl
  have d11 := interval h39 h39 5 5 rfl rfl 5 5 rfl rfl
  have d12 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d13 := interval h39 h39 7 7 rfl rfl 6 0 rfl rfl
  have t7_12 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t7_9 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t8_7 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t9_8 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t9_7 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t12_9 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t7_8 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t7_2 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t8_2 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t2_3 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t2_7 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t3_7 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t9_12 := transport h17 4 5 6 rfl (by decide) (by decide) e17_4 e17_5 rfl
  have t12_1 := transport h17 5 6 4 rfl (by decide) (by decide) e17_5 rfl e17_4
  have t1_9 := transport h17 6 4 5 rfl (by decide) (by decide) rfl e17_4 e17_5
  have t7_3 := transport h32 1 5 6 rfl (by decide) (by decide) h32.source e32_5 rfl
  have t7_4 := transport h32 1 6 7 rfl (by decide) (by decide) h32.source rfl rfl
  have t8_6 := transport h32 2 8 4 rfl (by decide) (by decide) h32.target rfl e32_4
  have t2_8 := transport h32 4 2 8 rfl (by decide) (by decide) e32_4 h32.target rfl
  have t3_4 := transport h32 5 6 1 rfl (by decide) (by decide) e32_5 rfl h32.source
  have t4_5 := transport h32 6 7 1 rfl (by decide) (by decide) rfl rfl h32.source
  have t4_7 := transport h32 6 1 5 rfl (by decide) (by decide) rfl h32.source e32_5
  have t5_7 := transport h32 7 1 6 rfl (by decide) (by decide) rfl h32.source rfl
  have t6_2 := transport h32 8 4 2 rfl (by decide) (by decide) rfl e32_4 h32.target
  have t8_9 := transport h39 2 3 4 rfl (by decide) (by decide) h39.target e39_3 rfl
  have t8_10 := transport h39 2 4 5 rfl (by decide) (by decide) h39.target rfl rfl
  have t8_11 := transport h39 2 5 7 rfl (by decide) (by decide) h39.target rfl rfl
  have t9_10 := transport h39 3 4 2 rfl (by decide) (by decide) e39_3 rfl h39.target
  have t10_11 := transport h39 4 5 2 rfl (by decide) (by decide) rfl rfl h39.target
  have t10_8 := transport h39 4 2 3 rfl (by decide) (by decide) rfl h39.target e39_3
  have t11_13 := transport h39 5 7 2 rfl (by decide) (by decide) rfl rfl h39.target
  have t11_8 := transport h39 5 2 4 rfl (by decide) (by decide) rfl h39.target rfl
  have t13_8 := transport h39 7 2 5 rfl (by decide) (by decide) rfl h39.target rfl
  have t7_5 := close7 h (show h.graph.degree u = 7 by omega) t7_12 t7_9 t7_8 t7_2 t7_3 t7_4
  have t8_13 := close7 h (show h.graph.degree v = 7 by omega) t8_6 t8_2 t8_7 t8_9 t8_10 t8_11
  refine ⟨(fun i => ([u, (f17 6), (f14 3), (f14 4), (f32 6), (f32 7), (f32 8), u, v, (f13 3), (f39 4), (f39 5), (f13 4), (f39 7)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t8_9.edge ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_9.edge))) d9 (by decide), ⟨⟨t1_9.edge, t1_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t8_2.edge, ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_7.edge, t2_7⟩, ⟨t2_8.edge, t2_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t8_2.edge t2_3.edge d2 (by decide), ⟨⟨t3_4.edge, t3_4⟩, ⟨t3_7.edge, t3_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t8_7.edge t7_4.edge d7 (by decide), ⟨⟨t4_5.edge, t4_5⟩, ⟨t4_7.edge, t4_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t8_7.edge t7_5.edge d7 (by decide), ⟨⟨((t7_5.rotate h).rotate h).edge, ((t7_5.rotate h).rotate h)⟩, ⟨t5_7.edge, t5_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t8_6.edge, ⟨⟨t6_2.edge, t6_2⟩, ⟨(t8_13.rotate h).edge, (t8_13.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t8_13.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t8_7.edge, ⟨⟨t7_2.edge, t7_2⟩, ⟨t7_3.edge, t7_3⟩, ⟨t7_4.edge, t7_4⟩, ⟨t7_5.edge, t7_5⟩, ⟨t7_12.edge, t7_12⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_8.edge, t7_8⟩, trivial⟩⟩,
    ⟨d8, .self 2, ⟨⟨t8_6.edge, t8_6⟩, ⟨t8_2.edge, t8_2⟩, ⟨t8_7.edge, t8_7⟩, ⟨t8_9.edge, t8_9⟩, ⟨t8_10.edge, t8_10⟩, ⟨t8_11.edge, t8_11⟩, ⟨t8_13.edge, t8_13⟩, trivial⟩⟩,
    ⟨d9, one h t8_9.edge, ⟨⟨t9_10.edge, t9_10⟩, ⟨t9_8.edge, t9_8⟩, ⟨t9_7.edge, t9_7⟩, ⟨t9_12.edge, t9_12⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, one h t8_10.edge, ⟨⟨t10_11.edge, t10_11⟩, ⟨t10_8.edge, t10_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, one h t8_11.edge, ⟨⟨t11_13.edge, t11_13⟩, ⟨t11_8.edge, t11_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_11.edge))), trivial⟩, trivial⟩⟩,
    ⟨d12, two h t8_7.edge t7_12.edge d7 (by decide), ⟨⟨t12_1.edge, t12_1⟩, ⟨t12_9.edge, t12_9⟩, ⟨(t7_5.rotate h).edge, (t7_5.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t7_5.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d13, one h t8_13.edge, ⟨⟨((t8_13.rotate h).rotate h).edge, ((t8_13.rotate h).rotate h)⟩, ⟨t13_8.edge, t13_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_13.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1029 (active : Live h u v pc1029) :
    ∃ F, Glued h pc1029 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f32,h32⟩ := rule rule017_2 (active 32 (by decide +kernel)) rfl
  obtain ⟨f39,h39⟩ := rule rule021_1 (active 39 (by decide +kernel)) rfl
  have e15_3 : f15 3 = (f13 3) := (Frame.forced (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e17_4 : f17 4 = (f13 3) := (Frame.forced (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e32_3 : f32 3 = (f13 3) := (Frame.forced (side h32 true 1 2 3 rfl (by decide) (by decide) h32.source h32.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e39_3 : f39 3 = (f13 3) := (Frame.forced (side h39 true 1 2 3 rfl (by decide) (by decide) h39.source h39.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e15_4 : f15 4 = (f13 4) := (Frame.forced (side h15 false 3 1 4 rfl (by decide) (by decide) e15_3 h15.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e17_5 : f17 5 = (f13 4) := (Frame.forced (side h17 false 4 1 5 rfl (by decide) (by decide) e17_4 h17.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e39_6 : f39 6 = (f13 4) := (Frame.forced (side h39 false 3 1 6 rfl (by decide) (by decide) e39_3 h39.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e32_4 : f32 4 = (f17 3) := (Frame.forced (side h32 false 1 2 4 rfl (by decide) (by decide) h32.source h32.target) (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target)).trans rfl
  have e32_7 : f32 7 = (f15 5) := (align h15 h32 3 4 5 7 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h13.source ▸ h13.exact 1 7 rfl rfl (by decide))).symm.trans rfl
  have d1 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have d2 := interval h17 h17 3 3 rfl rfl 5 5 rfl rfl
  have d3 := interval h32 h32 5 5 rfl rfl 5 5 rfl rfl
  have d4 := interval h32 h32 6 6 rfl rfl 6 6 rfl rfl
  have d5 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d6 := interval h32 h32 8 8 rfl rfl 6 0 rfl rfl
  have d7 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d8 := interval h13 h39 2 2 h13.target h39.target 7 7 rfl rfl
  have d9 := interval h32 h13 3 3 e32_3 rfl 6 6 rfl rfl
  have d10 := interval h39 h39 4 4 rfl rfl 6 6 rfl rfl
  have d11 := interval h39 h39 5 5 rfl rfl 5 5 rfl rfl
  have d12 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d13 := interval h39 h39 7 7 rfl rfl 6 0 rfl rfl
  have t7_12 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t7_9 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t8_7 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t9_8 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t9_7 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t12_9 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t7_5 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl e15_4
  have t12_7 := transport h15 4 1 5 rfl (by decide) (by decide) e15_4 h15.source rfl
  have t5_12 := transport h15 5 4 1 rfl (by decide) (by decide) rfl e15_4 h15.source
  have t7_8 := transport h17 1 2 3 rfl (by decide) (by decide) h17.source h17.target rfl
  have t8_2 := transport h17 2 3 1 rfl (by decide) (by decide) h17.target rfl h17.source
  have t2_7 := transport h17 3 1 2 rfl (by decide) (by decide) rfl h17.source h17.target
  have t9_12 := transport h17 4 5 6 rfl (by decide) (by decide) e17_4 e17_5 rfl
  have t12_1 := transport h17 5 6 4 rfl (by decide) (by decide) e17_5 rfl e17_4
  have t1_9 := transport h17 6 4 5 rfl (by decide) (by decide) rfl e17_4 e17_5
  have t7_2 := transport h32 1 4 5 rfl (by decide) (by decide) h32.source e32_4 rfl
  have t7_3 := transport h32 1 5 6 rfl (by decide) (by decide) h32.source rfl rfl
  have t7_4 := transport h32 1 6 7 rfl (by decide) (by decide) h32.source rfl e32_7
  have t8_6 := transport h32 2 8 4 rfl (by decide) (by decide) h32.target rfl e32_4
  have t2_3 := transport h32 4 5 1 rfl (by decide) (by decide) e32_4 rfl h32.source
  have t2_8 := transport h32 4 2 8 rfl (by decide) (by decide) e32_4 h32.target rfl
  have t3_4 := transport h32 5 6 1 rfl (by decide) (by decide) rfl rfl h32.source
  have t3_7 := transport h32 5 1 4 rfl (by decide) (by decide) rfl h32.source e32_4
  have t4_5 := transport h32 6 7 1 rfl (by decide) (by decide) rfl e32_7 h32.source
  have t4_7 := transport h32 6 1 5 rfl (by decide) (by decide) rfl h32.source rfl
  have t5_7 := transport h32 7 1 6 rfl (by decide) (by decide) e32_7 h32.source rfl
  have t6_2 := transport h32 8 4 2 rfl (by decide) (by decide) rfl e32_4 h32.target
  have t8_9 := transport h39 2 3 4 rfl (by decide) (by decide) h39.target e39_3 rfl
  have t8_10 := transport h39 2 4 5 rfl (by decide) (by decide) h39.target rfl rfl
  have t8_11 := transport h39 2 5 7 rfl (by decide) (by decide) h39.target rfl rfl
  have t9_10 := transport h39 3 4 2 rfl (by decide) (by decide) e39_3 rfl h39.target
  have t10_11 := transport h39 4 5 2 rfl (by decide) (by decide) rfl rfl h39.target
  have t10_8 := transport h39 4 2 3 rfl (by decide) (by decide) rfl h39.target e39_3
  have t11_13 := transport h39 5 7 2 rfl (by decide) (by decide) rfl rfl h39.target
  have t11_8 := transport h39 5 2 4 rfl (by decide) (by decide) rfl h39.target rfl
  have t13_8 := transport h39 7 2 5 rfl (by decide) (by decide) rfl h39.target rfl
  have t8_13 := close7 h (show h.graph.degree v = 7 by omega) t8_6 t8_2 t8_7 t8_9 t8_10 t8_11
  refine ⟨(fun i => ([u, (f17 6), (f17 3), (f32 5), (f32 6), (f15 5), (f32 8), u, v, (f13 3), (f39 4), (f39 5), (f13 4), (f39 7)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t8_9.edge ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_9.edge))) d9 (by decide), ⟨⟨t1_9.edge, t1_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t8_2.edge, ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_7.edge, t2_7⟩, ⟨t2_8.edge, t2_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t8_2.edge t2_3.edge d2 (by decide), ⟨⟨t3_4.edge, t3_4⟩, ⟨t3_7.edge, t3_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t8_7.edge t7_4.edge d7 (by decide), ⟨⟨t4_5.edge, t4_5⟩, ⟨t4_7.edge, t4_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t8_7.edge t7_5.edge d7 (by decide), ⟨⟨t5_12.edge, t5_12⟩, ⟨t5_7.edge, t5_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t8_6.edge, ⟨⟨t6_2.edge, t6_2⟩, ⟨(t8_13.rotate h).edge, (t8_13.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t8_13.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t8_7.edge, ⟨⟨t7_2.edge, t7_2⟩, ⟨t7_3.edge, t7_3⟩, ⟨t7_4.edge, t7_4⟩, ⟨t7_5.edge, t7_5⟩, ⟨t7_12.edge, t7_12⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_8.edge, t7_8⟩, trivial⟩⟩,
    ⟨d8, .self 2, ⟨⟨t8_6.edge, t8_6⟩, ⟨t8_2.edge, t8_2⟩, ⟨t8_7.edge, t8_7⟩, ⟨t8_9.edge, t8_9⟩, ⟨t8_10.edge, t8_10⟩, ⟨t8_11.edge, t8_11⟩, ⟨t8_13.edge, t8_13⟩, trivial⟩⟩,
    ⟨d9, one h t8_9.edge, ⟨⟨t9_10.edge, t9_10⟩, ⟨t9_8.edge, t9_8⟩, ⟨t9_7.edge, t9_7⟩, ⟨t9_12.edge, t9_12⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, one h t8_10.edge, ⟨⟨t10_11.edge, t10_11⟩, ⟨t10_8.edge, t10_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, one h t8_11.edge, ⟨⟨t11_13.edge, t11_13⟩, ⟨t11_8.edge, t11_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_11.edge))), trivial⟩, trivial⟩⟩,
    ⟨d12, two h t8_7.edge t7_12.edge d7 (by decide), ⟨⟨t12_1.edge, t12_1⟩, ⟨t12_9.edge, t12_9⟩, ⟨t12_7.edge, t12_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_12.edge))), trivial⟩, trivial⟩⟩,
    ⟨d13, one h t8_13.edge, ⟨⟨((t8_13.rotate h).rotate h).edge, ((t8_13.rotate h).rotate h)⟩, ⟨t13_8.edge, t13_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_13.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1030 (active : Live h u v pc1030) :
    ∃ F, Glued h pc1030 u v F := by
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f32,h32⟩ := rule rule017_2 (active 32 (by decide +kernel)) rfl
  obtain ⟨f39,h39⟩ := rule rule021_1 (active 39 (by decide +kernel)) rfl
  have e17_3 : f17 3 = (f14 3) := (Frame.forced (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e32_4 : f32 4 = (f14 3) := (Frame.forced (side h32 false 1 2 4 rfl (by decide) (by decide) h32.source h32.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e32_5 : f32 5 = (f14 4) := (Frame.forced (side h32 false 1 4 5 rfl (by decide) (by decide) h32.source e32_4) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e17_4 : f17 4 = (f15 3) := (Frame.forced (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e32_3 : f32 3 = (f15 3) := (Frame.forced (side h32 true 1 2 3 rfl (by decide) (by decide) h32.source h32.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e39_3 : f39 3 = (f15 3) := (Frame.forced (side h39 true 1 2 3 rfl (by decide) (by decide) h39.source h39.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e17_5 : f17 5 = (f15 4) := (Frame.forced (side h17 false 4 1 5 rfl (by decide) (by decide) e17_4 h17.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e39_6 : f39 6 = (f15 4) := (Frame.forced (side h39 false 3 1 6 rfl (by decide) (by decide) e39_3 h39.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e32_7 : f32 7 = (f15 5) := (align h15 h32 3 4 5 7 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h14.source ▸ h14.exact 1 7 rfl rfl (by decide))).symm.trans rfl
  have d1 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have d2 := interval h14 h17 3 3 rfl e17_3 5 5 rfl rfl
  have d3 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d4 := interval h32 h32 6 6 rfl rfl 6 6 rfl rfl
  have d5 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d6 := interval h32 h32 8 8 rfl rfl 6 0 rfl rfl
  have d7 := interval h14 h14 1 1 h14.source h14.source 7 7 rfl rfl
  have d8 := interval h14 h39 2 2 h14.target h39.target 7 7 rfl rfl
  have d9 := interval h32 h15 3 3 e32_3 rfl 6 6 rfl rfl
  have d10 := interval h39 h39 4 4 rfl rfl 6 6 rfl rfl
  have d11 := interval h39 h39 5 5 rfl rfl 5 5 rfl rfl
  have d12 := interval h15 h39 4 6 rfl e39_6 5 5 rfl rfl
  have d13 := interval h39 h39 7 7 rfl rfl 6 0 rfl rfl
  have t7_8 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t7_2 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t8_2 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t2_3 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t2_7 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t3_7 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t7_5 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl rfl
  have t7_12 := transport h15 1 4 3 rfl (by decide) (by decide) h15.source rfl rfl
  have t7_9 := transport h15 1 3 2 rfl (by decide) (by decide) h15.source rfl h15.target
  have t8_7 := transport h15 2 1 3 rfl (by decide) (by decide) h15.target h15.source rfl
  have t9_8 := transport h15 3 2 1 rfl (by decide) (by decide) rfl h15.target h15.source
  have t9_7 := transport h15 3 1 4 rfl (by decide) (by decide) rfl h15.source rfl
  have t12_9 := transport h15 4 3 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t12_7 := transport h15 4 1 5 rfl (by decide) (by decide) rfl h15.source rfl
  have t5_12 := transport h15 5 4 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t9_12 := transport h17 4 5 6 rfl (by decide) (by decide) e17_4 e17_5 rfl
  have t12_1 := transport h17 5 6 4 rfl (by decide) (by decide) e17_5 rfl e17_4
  have t1_9 := transport h17 6 4 5 rfl (by decide) (by decide) rfl e17_4 e17_5
  have t7_3 := transport h32 1 5 6 rfl (by decide) (by decide) h32.source e32_5 rfl
  have t7_4 := transport h32 1 6 7 rfl (by decide) (by decide) h32.source rfl e32_7
  have t8_6 := transport h32 2 8 4 rfl (by decide) (by decide) h32.target rfl e32_4
  have t2_8 := transport h32 4 2 8 rfl (by decide) (by decide) e32_4 h32.target rfl
  have t3_4 := transport h32 5 6 1 rfl (by decide) (by decide) e32_5 rfl h32.source
  have t4_5 := transport h32 6 7 1 rfl (by decide) (by decide) rfl e32_7 h32.source
  have t4_7 := transport h32 6 1 5 rfl (by decide) (by decide) rfl h32.source e32_5
  have t5_7 := transport h32 7 1 6 rfl (by decide) (by decide) e32_7 h32.source rfl
  have t6_2 := transport h32 8 4 2 rfl (by decide) (by decide) rfl e32_4 h32.target
  have t8_9 := transport h39 2 3 4 rfl (by decide) (by decide) h39.target e39_3 rfl
  have t8_10 := transport h39 2 4 5 rfl (by decide) (by decide) h39.target rfl rfl
  have t8_11 := transport h39 2 5 7 rfl (by decide) (by decide) h39.target rfl rfl
  have t9_10 := transport h39 3 4 2 rfl (by decide) (by decide) e39_3 rfl h39.target
  have t10_11 := transport h39 4 5 2 rfl (by decide) (by decide) rfl rfl h39.target
  have t10_8 := transport h39 4 2 3 rfl (by decide) (by decide) rfl h39.target e39_3
  have t11_13 := transport h39 5 7 2 rfl (by decide) (by decide) rfl rfl h39.target
  have t11_8 := transport h39 5 2 4 rfl (by decide) (by decide) rfl h39.target rfl
  have t13_8 := transport h39 7 2 5 rfl (by decide) (by decide) rfl h39.target rfl
  have t8_13 := close7 h (show h.graph.degree v = 7 by omega) t8_6 t8_2 t8_7 t8_9 t8_10 t8_11
  refine ⟨(fun i => ([u, (f17 6), (f14 3), (f14 4), (f32 6), (f15 5), (f32 8), u, v, (f15 3), (f39 4), (f39 5), (f15 4), (f39 7)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t8_9.edge ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_9.edge))) d9 (by decide), ⟨⟨t1_9.edge, t1_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t8_2.edge, ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_7.edge, t2_7⟩, ⟨t2_8.edge, t2_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t8_2.edge t2_3.edge d2 (by decide), ⟨⟨t3_4.edge, t3_4⟩, ⟨t3_7.edge, t3_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t8_7.edge t7_4.edge d7 (by decide), ⟨⟨t4_5.edge, t4_5⟩, ⟨t4_7.edge, t4_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t8_7.edge t7_5.edge d7 (by decide), ⟨⟨t5_12.edge, t5_12⟩, ⟨t5_7.edge, t5_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t8_6.edge, ⟨⟨t6_2.edge, t6_2⟩, ⟨(t8_13.rotate h).edge, (t8_13.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t8_13.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t8_7.edge, ⟨⟨t7_2.edge, t7_2⟩, ⟨t7_3.edge, t7_3⟩, ⟨t7_4.edge, t7_4⟩, ⟨t7_5.edge, t7_5⟩, ⟨t7_12.edge, t7_12⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_8.edge, t7_8⟩, trivial⟩⟩,
    ⟨d8, .self 2, ⟨⟨t8_6.edge, t8_6⟩, ⟨t8_2.edge, t8_2⟩, ⟨t8_7.edge, t8_7⟩, ⟨t8_9.edge, t8_9⟩, ⟨t8_10.edge, t8_10⟩, ⟨t8_11.edge, t8_11⟩, ⟨t8_13.edge, t8_13⟩, trivial⟩⟩,
    ⟨d9, one h t8_9.edge, ⟨⟨t9_10.edge, t9_10⟩, ⟨t9_8.edge, t9_8⟩, ⟨t9_7.edge, t9_7⟩, ⟨t9_12.edge, t9_12⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, one h t8_10.edge, ⟨⟨t10_11.edge, t10_11⟩, ⟨t10_8.edge, t10_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, one h t8_11.edge, ⟨⟨t11_13.edge, t11_13⟩, ⟨t11_8.edge, t11_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_11.edge))), trivial⟩, trivial⟩⟩,
    ⟨d12, two h t8_7.edge t7_12.edge d7 (by decide), ⟨⟨t12_1.edge, t12_1⟩, ⟨t12_9.edge, t12_9⟩, ⟨t12_7.edge, t12_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_12.edge))), trivial⟩, trivial⟩⟩,
    ⟨d13, one h t8_13.edge, ⟨⟨((t8_13.rotate h).rotate h).edge, ((t8_13.rotate h).rotate h)⟩, ⟨t13_8.edge, t13_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_13.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1035 (active : Live h u v pc1035) :
    ∃ F, Glued h pc1035 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f29,h29⟩ := rule rule016_1 (active 29 (by decide +kernel)) rfl
  obtain ⟨f32,h32⟩ := rule rule017_2 (active 32 (by decide +kernel)) rfl
  obtain ⟨f39,h39⟩ := rule rule021_1 (active 39 (by decide +kernel)) rfl
  have e29_3 : f29 3 = (f13 3) := (Frame.forced (side h29 true 1 2 3 rfl (by decide) (by decide) h29.source h29.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e32_3 : f32 3 = (f13 3) := (Frame.forced (side h32 true 1 2 3 rfl (by decide) (by decide) h32.source h32.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e39_3 : f39 3 = (f13 3) := (Frame.forced (side h39 true 1 2 3 rfl (by decide) (by decide) h39.source h39.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e29_4 : f29 4 = (f13 4) := (Frame.forced (side h29 false 3 1 4 rfl (by decide) (by decide) e29_3 h29.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e39_6 : f39 6 = (f13 4) := (Frame.forced (side h39 false 3 1 6 rfl (by decide) (by decide) e39_3 h39.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e32_4 : f32 4 = (f14 3) := (Frame.forced (side h32 false 1 2 4 rfl (by decide) (by decide) h32.source h32.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e32_5 : f32 5 = (f14 4) := (Frame.forced (side h32 false 1 4 5 rfl (by decide) (by decide) h32.source e32_4) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e29_7 : f29 7 = (f14 4) := (align h29 h14 5 2 7 4 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h13.source ▸ h13.exact 1 7 rfl rfl (by decide))).trans rfl
  have e29_5 : f29 5 = (f32 7) := (align h29 h32 3 4 5 7 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h13.source ▸ h13.exact 1 7 rfl rfl (by decide))).trans rfl
  have e29_6 : f29 6 = (f32 6) := (align h29 h32 4 3 6 6 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h13.source ▸ h13.exact 1 7 rfl rfl (by decide))).trans rfl
  have d1 := interval h29 h29 8 8 rfl rfl 7 0 rfl rfl
  have d2 := interval h14 h32 3 4 rfl e32_4 5 5 rfl rfl
  have d3 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d4 := interval h29 h29 6 6 e29_6 e29_6 6 6 rfl rfl
  have d5 := interval h29 h29 5 5 e29_5 e29_5 5 5 rfl rfl
  have d6 := interval h32 h32 8 8 rfl rfl 6 0 rfl rfl
  have d7 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d8 := interval h13 h39 2 2 h13.target h39.target 7 7 rfl rfl
  have d9 := interval h29 h13 3 3 e29_3 rfl 6 6 rfl rfl
  have d10 := interval h39 h39 4 4 rfl rfl 6 6 rfl rfl
  have d11 := interval h39 h39 5 5 rfl rfl 5 5 rfl rfl
  have d12 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d13 := interval h39 h39 7 7 rfl rfl 6 0 rfl rfl
  have t7_12 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t7_9 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t8_7 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t9_8 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t9_7 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t12_9 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t7_8 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t7_2 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t8_2 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t2_3 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t2_7 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t3_7 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t7_3 := transport h29 1 7 6 rfl (by decide) (by decide) h29.source e29_7 e29_6
  have t7_4 := transport h29 1 6 5 rfl (by decide) (by decide) h29.source e29_6 e29_5
  have t7_5 := transport h29 1 5 4 rfl (by decide) (by decide) h29.source e29_5 e29_4
  have t9_12 := transport h29 3 4 8 rfl (by decide) (by decide) e29_3 e29_4 rfl
  have t12_1 := transport h29 4 8 3 rfl (by decide) (by decide) e29_4 rfl e29_3
  have t12_7 := transport h29 4 1 5 rfl (by decide) (by decide) e29_4 h29.source e29_5
  have t5_12 := transport h29 5 4 1 rfl (by decide) (by decide) e29_5 e29_4 h29.source
  have t5_7 := transport h29 5 1 6 rfl (by decide) (by decide) e29_5 h29.source e29_6
  have t4_5 := transport h29 6 5 1 rfl (by decide) (by decide) e29_6 e29_5 h29.source
  have t4_7 := transport h29 6 1 7 rfl (by decide) (by decide) e29_6 h29.source e29_7
  have t3_4 := transport h29 7 6 1 rfl (by decide) (by decide) e29_7 e29_6 h29.source
  have t1_9 := transport h29 8 3 4 rfl (by decide) (by decide) rfl e29_3 e29_4
  have t8_6 := transport h32 2 8 4 rfl (by decide) (by decide) h32.target rfl e32_4
  have t2_8 := transport h32 4 2 8 rfl (by decide) (by decide) e32_4 h32.target rfl
  have t6_2 := transport h32 8 4 2 rfl (by decide) (by decide) rfl e32_4 h32.target
  have t8_9 := transport h39 2 3 4 rfl (by decide) (by decide) h39.target e39_3 rfl
  have t8_10 := transport h39 2 4 5 rfl (by decide) (by decide) h39.target rfl rfl
  have t8_11 := transport h39 2 5 7 rfl (by decide) (by decide) h39.target rfl rfl
  have t9_10 := transport h39 3 4 2 rfl (by decide) (by decide) e39_3 rfl h39.target
  have t10_11 := transport h39 4 5 2 rfl (by decide) (by decide) rfl rfl h39.target
  have t10_8 := transport h39 4 2 3 rfl (by decide) (by decide) rfl h39.target e39_3
  have t11_13 := transport h39 5 7 2 rfl (by decide) (by decide) rfl rfl h39.target
  have t11_8 := transport h39 5 2 4 rfl (by decide) (by decide) rfl h39.target rfl
  have t13_8 := transport h39 7 2 5 rfl (by decide) (by decide) rfl h39.target rfl
  have t8_13 := close7 h (show h.graph.degree v = 7 by omega) t8_6 t8_2 t8_7 t8_9 t8_10 t8_11
  refine ⟨(fun i => ([u, (f29 8), (f14 3), (f14 4), (f32 6), (f32 7), (f32 8), u, v, (f13 3), (f39 4), (f39 5), (f13 4), (f39 7)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t8_9.edge ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_9.edge))) d9 (by decide), ⟨⟨t1_9.edge, t1_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t8_2.edge, ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_7.edge, t2_7⟩, ⟨t2_8.edge, t2_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t8_2.edge t2_3.edge d2 (by decide), ⟨⟨t3_4.edge, t3_4⟩, ⟨t3_7.edge, t3_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t8_7.edge t7_4.edge d7 (by decide), ⟨⟨t4_5.edge, t4_5⟩, ⟨t4_7.edge, t4_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t8_7.edge t7_5.edge d7 (by decide), ⟨⟨t5_12.edge, t5_12⟩, ⟨t5_7.edge, t5_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t8_6.edge, ⟨⟨t6_2.edge, t6_2⟩, ⟨(t8_13.rotate h).edge, (t8_13.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t8_13.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t8_7.edge, ⟨⟨t7_2.edge, t7_2⟩, ⟨t7_3.edge, t7_3⟩, ⟨t7_4.edge, t7_4⟩, ⟨t7_5.edge, t7_5⟩, ⟨t7_12.edge, t7_12⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_8.edge, t7_8⟩, trivial⟩⟩,
    ⟨d8, .self 2, ⟨⟨t8_6.edge, t8_6⟩, ⟨t8_2.edge, t8_2⟩, ⟨t8_7.edge, t8_7⟩, ⟨t8_9.edge, t8_9⟩, ⟨t8_10.edge, t8_10⟩, ⟨t8_11.edge, t8_11⟩, ⟨t8_13.edge, t8_13⟩, trivial⟩⟩,
    ⟨d9, one h t8_9.edge, ⟨⟨t9_10.edge, t9_10⟩, ⟨t9_8.edge, t9_8⟩, ⟨t9_7.edge, t9_7⟩, ⟨t9_12.edge, t9_12⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, one h t8_10.edge, ⟨⟨t10_11.edge, t10_11⟩, ⟨t10_8.edge, t10_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, one h t8_11.edge, ⟨⟨t11_13.edge, t11_13⟩, ⟨t11_8.edge, t11_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_11.edge))), trivial⟩, trivial⟩⟩,
    ⟨d12, two h t8_7.edge t7_12.edge d7 (by decide), ⟨⟨t12_1.edge, t12_1⟩, ⟨t12_9.edge, t12_9⟩, ⟨t12_7.edge, t12_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_12.edge))), trivial⟩, trivial⟩⟩,
    ⟨d13, one h t8_13.edge, ⟨⟨((t8_13.rotate h).rotate h).edge, ((t8_13.rotate h).rotate h)⟩, ⟨t13_8.edge, t13_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_13.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1037 (active : Live h u v pc1037) :
    ∃ F, Glued h pc1037 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f29,h29⟩ := rule rule016_1 (active 29 (by decide +kernel)) rfl
  obtain ⟨f32,h32⟩ := rule rule017_2 (active 32 (by decide +kernel)) rfl
  obtain ⟨f39,h39⟩ := rule rule021_1 (active 39 (by decide +kernel)) rfl
  have e15_3 : f15 3 = (f13 3) := (Frame.forced (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e29_3 : f29 3 = (f13 3) := (Frame.forced (side h29 true 1 2 3 rfl (by decide) (by decide) h29.source h29.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e32_3 : f32 3 = (f13 3) := (Frame.forced (side h32 true 1 2 3 rfl (by decide) (by decide) h32.source h32.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e39_3 : f39 3 = (f13 3) := (Frame.forced (side h39 true 1 2 3 rfl (by decide) (by decide) h39.source h39.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e15_4 : f15 4 = (f13 4) := (Frame.forced (side h15 false 3 1 4 rfl (by decide) (by decide) e15_3 h15.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e29_4 : f29 4 = (f13 4) := (Frame.forced (side h29 false 3 1 4 rfl (by decide) (by decide) e29_3 h29.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e39_6 : f39 6 = (f13 4) := (Frame.forced (side h39 false 3 1 6 rfl (by decide) (by decide) e39_3 h39.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e29_5 : f29 5 = (f15 5) := (Frame.forced (side h29 true 1 4 5 rfl (by decide) (by decide) h29.source e29_4) (side h15 true 1 4 5 rfl (by decide) (by decide) h15.source e15_4)).trans rfl
  have e32_7 : f32 7 = (f15 5) := (align h15 h32 3 4 5 7 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h13.source ▸ h13.exact 1 7 rfl rfl (by decide))).symm.trans rfl
  have e32_6 : f32 6 = (f29 6) := (align h29 h32 4 3 6 6 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h13.source ▸ h13.exact 1 7 rfl rfl (by decide))).symm.trans rfl
  have e32_5 : f32 5 = (f29 7) := (align h29 h32 5 2 7 5 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h13.source ▸ h13.exact 1 7 rfl rfl (by decide))).symm.trans rfl
  have d1 := interval h29 h29 8 8 rfl rfl 7 0 rfl rfl
  have d2 := interval h32 h32 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h29 h29 7 7 rfl rfl 5 5 rfl rfl
  have d4 := interval h29 h29 6 6 rfl rfl 6 6 rfl rfl
  have d5 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d6 := interval h32 h32 8 8 rfl rfl 6 0 rfl rfl
  have d7 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d8 := interval h13 h39 2 2 h13.target h39.target 7 7 rfl rfl
  have d9 := interval h29 h13 3 3 e29_3 rfl 6 6 rfl rfl
  have d10 := interval h39 h39 4 4 rfl rfl 6 6 rfl rfl
  have d11 := interval h39 h39 5 5 rfl rfl 5 5 rfl rfl
  have d12 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d13 := interval h39 h39 7 7 rfl rfl 6 0 rfl rfl
  have t7_12 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t7_9 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t8_7 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t9_8 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t9_7 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t12_9 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t7_5 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl e15_4
  have t12_7 := transport h15 4 1 5 rfl (by decide) (by decide) e15_4 h15.source rfl
  have t5_12 := transport h15 5 4 1 rfl (by decide) (by decide) rfl e15_4 h15.source
  have t7_3 := transport h29 1 7 6 rfl (by decide) (by decide) h29.source rfl rfl
  have t7_4 := transport h29 1 6 5 rfl (by decide) (by decide) h29.source rfl e29_5
  have t9_12 := transport h29 3 4 8 rfl (by decide) (by decide) e29_3 e29_4 rfl
  have t12_1 := transport h29 4 8 3 rfl (by decide) (by decide) e29_4 rfl e29_3
  have t5_7 := transport h29 5 1 6 rfl (by decide) (by decide) e29_5 h29.source rfl
  have t4_5 := transport h29 6 5 1 rfl (by decide) (by decide) rfl e29_5 h29.source
  have t4_7 := transport h29 6 1 7 rfl (by decide) (by decide) rfl h29.source rfl
  have t3_4 := transport h29 7 6 1 rfl (by decide) (by decide) rfl rfl h29.source
  have t1_9 := transport h29 8 3 4 rfl (by decide) (by decide) rfl e29_3 e29_4
  have t7_8 := transport h32 1 2 4 rfl (by decide) (by decide) h32.source h32.target rfl
  have t7_2 := transport h32 1 4 5 rfl (by decide) (by decide) h32.source rfl e32_5
  have t8_6 := transport h32 2 8 4 rfl (by decide) (by decide) h32.target rfl rfl
  have t8_2 := transport h32 2 4 1 rfl (by decide) (by decide) h32.target rfl h32.source
  have t2_3 := transport h32 4 5 1 rfl (by decide) (by decide) rfl e32_5 h32.source
  have t2_7 := transport h32 4 1 2 rfl (by decide) (by decide) rfl h32.source h32.target
  have t2_8 := transport h32 4 2 8 rfl (by decide) (by decide) rfl h32.target rfl
  have t3_7 := transport h32 5 1 4 rfl (by decide) (by decide) e32_5 h32.source rfl
  have t6_2 := transport h32 8 4 2 rfl (by decide) (by decide) rfl rfl h32.target
  have t8_9 := transport h39 2 3 4 rfl (by decide) (by decide) h39.target e39_3 rfl
  have t8_10 := transport h39 2 4 5 rfl (by decide) (by decide) h39.target rfl rfl
  have t8_11 := transport h39 2 5 7 rfl (by decide) (by decide) h39.target rfl rfl
  have t9_10 := transport h39 3 4 2 rfl (by decide) (by decide) e39_3 rfl h39.target
  have t10_11 := transport h39 4 5 2 rfl (by decide) (by decide) rfl rfl h39.target
  have t10_8 := transport h39 4 2 3 rfl (by decide) (by decide) rfl h39.target e39_3
  have t11_13 := transport h39 5 7 2 rfl (by decide) (by decide) rfl rfl h39.target
  have t11_8 := transport h39 5 2 4 rfl (by decide) (by decide) rfl h39.target rfl
  have t13_8 := transport h39 7 2 5 rfl (by decide) (by decide) rfl h39.target rfl
  have t8_13 := close7 h (show h.graph.degree v = 7 by omega) t8_6 t8_2 t8_7 t8_9 t8_10 t8_11
  refine ⟨(fun i => ([u, (f29 8), (f32 4), (f29 7), (f29 6), (f15 5), (f32 8), u, v, (f13 3), (f39 4), (f39 5), (f13 4), (f39 7)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t8_9.edge ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_9.edge))) d9 (by decide), ⟨⟨t1_9.edge, t1_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t8_2.edge, ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_7.edge, t2_7⟩, ⟨t2_8.edge, t2_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t8_2.edge t2_3.edge d2 (by decide), ⟨⟨t3_4.edge, t3_4⟩, ⟨t3_7.edge, t3_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t8_7.edge t7_4.edge d7 (by decide), ⟨⟨t4_5.edge, t4_5⟩, ⟨t4_7.edge, t4_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t8_7.edge t7_5.edge d7 (by decide), ⟨⟨t5_12.edge, t5_12⟩, ⟨t5_7.edge, t5_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t8_6.edge, ⟨⟨t6_2.edge, t6_2⟩, ⟨(t8_13.rotate h).edge, (t8_13.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t8_13.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t8_7.edge, ⟨⟨t7_2.edge, t7_2⟩, ⟨t7_3.edge, t7_3⟩, ⟨t7_4.edge, t7_4⟩, ⟨t7_5.edge, t7_5⟩, ⟨t7_12.edge, t7_12⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_8.edge, t7_8⟩, trivial⟩⟩,
    ⟨d8, .self 2, ⟨⟨t8_6.edge, t8_6⟩, ⟨t8_2.edge, t8_2⟩, ⟨t8_7.edge, t8_7⟩, ⟨t8_9.edge, t8_9⟩, ⟨t8_10.edge, t8_10⟩, ⟨t8_11.edge, t8_11⟩, ⟨t8_13.edge, t8_13⟩, trivial⟩⟩,
    ⟨d9, one h t8_9.edge, ⟨⟨t9_10.edge, t9_10⟩, ⟨t9_8.edge, t9_8⟩, ⟨t9_7.edge, t9_7⟩, ⟨t9_12.edge, t9_12⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, one h t8_10.edge, ⟨⟨t10_11.edge, t10_11⟩, ⟨t10_8.edge, t10_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, one h t8_11.edge, ⟨⟨t11_13.edge, t11_13⟩, ⟨t11_8.edge, t11_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_11.edge))), trivial⟩, trivial⟩⟩,
    ⟨d12, two h t8_7.edge t7_12.edge d7 (by decide), ⟨⟨t12_1.edge, t12_1⟩, ⟨t12_9.edge, t12_9⟩, ⟨t12_7.edge, t12_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_12.edge))), trivial⟩, trivial⟩⟩,
    ⟨d13, one h t8_13.edge, ⟨⟨((t8_13.rotate h).rotate h).edge, ((t8_13.rotate h).rotate h)⟩, ⟨t13_8.edge, t13_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_13.edge))), trivial⟩, trivial⟩⟩, trivial⟩

end DFlat.Rules.Propagation
