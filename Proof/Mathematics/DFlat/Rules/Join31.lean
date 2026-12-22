import DFlat.Rules.Close

namespace DFlat.Rules.Propagation
open Plane Rotation
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
variable {n e f : Nat} {M : Plane.Rotation n e f}
    {u v : Fin (n+1)} (h : M.Triangulated)

theorem glue1159 (active : Live h u v pc1159) :
    ∃ F, Glued h pc1159 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f39,h39⟩ := rule rule021_1 (active 39 (by decide +kernel)) rfl
  obtain ⟨f41,h41⟩ := rule rule022_1 (active 41 (by decide +kernel)) rfl
  have e15_3 : f15 3 = (f13 3) := (Frame.forced (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e39_3 : f39 3 = (f13 3) := (Frame.forced (side h39 true 1 2 3 rfl (by decide) (by decide) h39.source h39.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e41_3 : f41 3 = (f13 3) := (Frame.forced (side h41 true 1 2 3 rfl (by decide) (by decide) h41.source h41.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e15_4 : f15 4 = (f13 4) := (Frame.forced (side h15 false 3 1 4 rfl (by decide) (by decide) e15_3 h15.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e39_6 : f39 6 = (f13 4) := (Frame.forced (side h39 false 3 1 6 rfl (by decide) (by decide) e39_3 h39.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e41_4 : f41 4 = (f13 4) := (Frame.forced (side h41 false 3 1 4 rfl (by decide) (by decide) e41_3 h41.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e41_8 : f41 8 = (f14 3) := (Frame.forced (side h41 false 1 2 8 rfl (by decide) (by decide) h41.source h41.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e41_7 : f41 7 = (f14 4) := (Frame.forced (side h41 false 1 8 7 rfl (by decide) (by decide) h41.source e41_8) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e41_5 : f41 5 = (f15 5) := (Frame.forced (side h41 true 1 4 5 rfl (by decide) (by decide) h41.source e41_4) (side h15 true 1 4 5 rfl (by decide) (by decide) h15.source e15_4)).trans rfl
  have d1 := interval h39 h39 4 4 rfl rfl 6 6 rfl rfl
  have d2 := interval h39 h39 5 5 rfl rfl 5 5 rfl rfl
  have d3 := interval h39 h39 7 7 rfl rfl 6 0 rfl rfl
  have d4 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d5 := interval h13 h39 2 2 h13.target h39.target 7 7 rfl rfl
  have d6 := interval h39 h13 3 3 e39_3 rfl 6 6 rfl rfl
  have d7 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d8 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d9 := interval h41 h41 6 6 rfl rfl 7 0 rfl rfl
  have d10 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d11 := interval h14 h41 3 8 rfl e41_8 5 5 rfl rfl
  have d12 := interval h41 h41 9 9 rfl rfl 6 0 rfl rfl
  have d13 := interval h41 h41 10 10 rfl rfl 6 6 rfl rfl
  have d14 := interval h41 h41 11 11 rfl rfl 6 0 rfl rfl
  have t4_7 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t4_6 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t5_4 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t6_5 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t6_4 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t7_6 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t4_5 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t4_11 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t5_11 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t11_10 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t11_4 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t10_4 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t4_8 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl e15_4
  have t7_4 := transport h15 4 1 5 rfl (by decide) (by decide) e15_4 h15.source rfl
  have t8_7 := transport h15 5 4 1 rfl (by decide) (by decide) rfl e15_4 h15.source
  have t5_6 := transport h39 2 3 4 rfl (by decide) (by decide) h39.target e39_3 rfl
  have t5_1 := transport h39 2 4 5 rfl (by decide) (by decide) h39.target rfl rfl
  have t5_2 := transport h39 2 5 7 rfl (by decide) (by decide) h39.target rfl rfl
  have t6_1 := transport h39 3 4 2 rfl (by decide) (by decide) e39_3 rfl h39.target
  have t1_2 := transport h39 4 5 2 rfl (by decide) (by decide) rfl rfl h39.target
  have t1_5 := transport h39 4 2 3 rfl (by decide) (by decide) rfl h39.target e39_3
  have t2_3 := transport h39 5 7 2 rfl (by decide) (by decide) rfl rfl h39.target
  have t2_5 := transport h39 5 2 4 rfl (by decide) (by decide) rfl h39.target rfl
  have t3_5 := transport h39 7 2 5 rfl (by decide) (by decide) rfl h39.target rfl
  have t4_10 := transport h41 1 7 6 rfl (by decide) (by decide) h41.source e41_7 rfl
  have t4_9 := transport h41 1 6 5 rfl (by decide) (by decide) h41.source rfl e41_5
  have t6_7 := transport h41 3 4 10 rfl (by decide) (by decide) e41_3 e41_4 rfl
  have t6_13 := transport h41 3 10 11 rfl (by decide) (by decide) e41_3 rfl rfl
  have t7_13 := transport h41 4 10 3 rfl (by decide) (by decide) e41_4 rfl e41_3
  have t8_4 := transport h41 5 1 6 rfl (by decide) (by decide) e41_5 h41.source rfl
  have t9_8 := transport h41 6 5 1 rfl (by decide) (by decide) rfl e41_5 h41.source
  have t9_4 := transport h41 6 1 7 rfl (by decide) (by decide) rfl h41.source e41_7
  have t10_9 := transport h41 7 6 1 rfl (by decide) (by decide) e41_7 rfl h41.source
  have t10_11 := transport h41 7 8 9 rfl (by decide) (by decide) e41_7 e41_8 rfl
  have t11_12 := transport h41 8 9 7 rfl (by decide) (by decide) e41_8 rfl e41_7
  have t12_10 := transport h41 9 7 8 rfl (by decide) (by decide) rfl e41_7 e41_8
  have t13_14 := transport h41 10 11 3 rfl (by decide) (by decide) rfl rfl e41_3
  have t13_6 := transport h41 10 3 4 rfl (by decide) (by decide) rfl e41_3 e41_4
  have t14_6 := transport h41 11 3 10 rfl (by decide) (by decide) rfl e41_3 rfl
  have t6_14 := close6 h (show h.graph.degree (f13 3) = 6 by omega) t6_1 t6_5 t6_4 t6_7 t6_13
  refine ⟨(fun i => ([u, (f39 4), (f39 5), (f39 7), u, v, (f13 3), (f13 4), (f15 5), (f41 6), (f14 4), (f14 3), (f41 9), (f41 10), (f41 11)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h t5_1.edge, ⟨⟨t1_2.edge, t1_2⟩, ⟨t1_5.edge, t1_5⟩, ⟨(t6_14.rotate h).edge, (t6_14.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t6_14.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t5_2.edge, ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_5.edge, t2_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_5.edge))), ⟨⟨t3_5.edge, t3_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t5_4.edge, ⟨⟨t4_6.edge, t4_6⟩, ⟨t4_5.edge, t4_5⟩, ⟨t4_11.edge, t4_11⟩, ⟨t4_10.edge, t4_10⟩, ⟨t4_9.edge, t4_9⟩, ⟨t4_8.edge, t4_8⟩, ⟨t4_7.edge, t4_7⟩, trivial⟩⟩,
    ⟨d5, .self 2, ⟨⟨t5_11.edge, t5_11⟩, ⟨t5_4.edge, t5_4⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_1.edge, t5_1⟩, ⟨t5_2.edge, t5_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t5_6.edge, ⟨⟨t6_1.edge, t6_1⟩, ⟨t6_5.edge, t6_5⟩, ⟨t6_4.edge, t6_4⟩, ⟨t6_7.edge, t6_7⟩, ⟨t6_13.edge, t6_13⟩, ⟨t6_14.edge, t6_14⟩, trivial⟩⟩,
    ⟨d7, two h t5_4.edge t4_7.edge d4 (by decide), ⟨⟨t7_13.edge, t7_13⟩, ⟨t7_6.edge, t7_6⟩, ⟨t7_4.edge, t7_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t5_4.edge t4_8.edge d4 (by decide), ⟨⟨t8_7.edge, t8_7⟩, ⟨t8_4.edge, t8_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t5_4.edge t4_9.edge d4 (by decide), ⟨⟨t9_8.edge, t9_8⟩, ⟨t9_4.edge, t9_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t5_11.edge t11_10.edge d11 (by decide), ⟨⟨t10_9.edge, t10_9⟩, ⟨t10_4.edge, t10_4⟩, ⟨t10_11.edge, t10_11⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, one h t5_11.edge, ⟨⟨t11_12.edge, t11_12⟩, ⟨t11_10.edge, t11_10⟩, ⟨t11_4.edge, t11_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_11.edge))), trivial⟩, trivial⟩⟩,
    ⟨d12, two h t5_11.edge t11_12.edge d11 (by decide), ⟨⟨t12_10.edge, t12_10⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_12.edge))), trivial⟩, trivial⟩⟩,
    ⟨d13, two h t5_6.edge t6_13.edge d6 (by decide), ⟨⟨t13_14.edge, t13_14⟩, ⟨t13_6.edge, t13_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_13.edge))), trivial⟩, trivial⟩⟩,
    ⟨d14, two h t5_6.edge t6_14.edge d6 (by decide), ⟨⟨((t6_14.rotate h).rotate h).edge, ((t6_14.rotate h).rotate h)⟩, ⟨t14_6.edge, t14_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t13_14.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1175 (active : Live h u v pc1175) :
    ∃ F, Glued h pc1175 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f40,h40⟩ := rule rule021_2 (active 40 (by decide +kernel)) rfl
  obtain ⟨f42,h42⟩ := rule rule022_2 (active 42 (by decide +kernel)) rfl
  have e42_8 : f42 8 = (f13 3) := (Frame.forced (side h42 true 1 2 8 rfl (by decide) (by decide) h42.source h42.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e42_7 : f42 7 = (f13 4) := (Frame.forced (side h42 false 8 1 7 rfl (by decide) (by decide) e42_8 h42.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e16_3 : f16 3 = (f14 3) := (Frame.forced (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e40_3 : f40 3 = (f14 3) := (Frame.forced (side h40 false 1 2 3 rfl (by decide) (by decide) h40.source h40.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e42_3 : f42 3 = (f14 3) := (Frame.forced (side h42 false 1 2 3 rfl (by decide) (by decide) h42.source h42.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e16_4 : f16 4 = (f14 4) := (Frame.forced (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source e16_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e40_6 : f40 6 = (f14 4) := (Frame.forced (side h40 false 1 3 6 rfl (by decide) (by decide) h40.source e40_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e42_4 : f42 4 = (f14 4) := (Frame.forced (side h42 false 1 3 4 rfl (by decide) (by decide) h42.source e42_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e42_5 : f42 5 = (f16 5) := (Frame.forced (side h42 false 1 4 5 rfl (by decide) (by decide) h42.source e42_4) (side h16 false 1 4 5 rfl (by decide) (by decide) h16.source e16_4)).trans rfl
  have d1 := interval h40 h40 4 4 rfl rfl 6 6 rfl rfl
  have d2 := interval h40 h40 5 5 rfl rfl 5 5 rfl rfl
  have d3 := interval h40 h40 7 7 rfl rfl 6 0 rfl rfl
  have d4 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d5 := interval h13 h40 2 2 h13.target h40.target 7 7 rfl rfl
  have d6 := interval h40 h14 3 3 e40_3 rfl 6 6 rfl rfl
  have d7 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d8 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d9 := interval h42 h42 6 6 rfl rfl 7 0 rfl rfl
  have d10 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d11 := interval h13 h42 3 8 rfl e42_8 5 5 rfl rfl
  have d12 := interval h42 h42 9 9 rfl rfl 6 0 rfl rfl
  have d13 := interval h42 h42 10 10 rfl rfl 6 6 rfl rfl
  have d14 := interval h42 h42 11 11 rfl rfl 6 0 rfl rfl
  have t4_10 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t4_11 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t5_4 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t11_5 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t11_4 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t10_11 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t4_5 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t4_6 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t5_6 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t6_7 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t6_4 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t7_4 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t4_7 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source e16_4 rfl
  have t7_8 := transport h16 4 5 1 rfl (by decide) (by decide) e16_4 rfl h16.source
  have t8_4 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source e16_4
  have t5_3 := transport h40 2 7 5 rfl (by decide) (by decide) h40.target rfl rfl
  have t5_2 := transport h40 2 5 4 rfl (by decide) (by decide) h40.target rfl rfl
  have t5_1 := transport h40 2 4 3 rfl (by decide) (by decide) h40.target rfl e40_3
  have t6_5 := transport h40 3 2 4 rfl (by decide) (by decide) e40_3 h40.target rfl
  have t1_6 := transport h40 4 3 2 rfl (by decide) (by decide) rfl e40_3 h40.target
  have t1_5 := transport h40 4 2 5 rfl (by decide) (by decide) rfl h40.target rfl
  have t2_1 := transport h40 5 4 2 rfl (by decide) (by decide) rfl rfl h40.target
  have t2_5 := transport h40 5 2 7 rfl (by decide) (by decide) rfl h40.target rfl
  have t3_2 := transport h40 7 5 2 rfl (by decide) (by decide) rfl rfl h40.target
  have t4_8 := transport h42 1 5 6 rfl (by decide) (by decide) h42.source e42_5 rfl
  have t4_9 := transport h42 1 6 7 rfl (by decide) (by decide) h42.source rfl e42_7
  have t6_14 := transport h42 3 11 10 rfl (by decide) (by decide) e42_3 rfl rfl
  have t6_13 := transport h42 3 10 4 rfl (by decide) (by decide) e42_3 rfl e42_4
  have t7_6 := transport h42 4 3 10 rfl (by decide) (by decide) e42_4 e42_3 rfl
  have t8_9 := transport h42 5 6 1 rfl (by decide) (by decide) e42_5 rfl h42.source
  have t9_10 := transport h42 6 7 1 rfl (by decide) (by decide) rfl e42_7 h42.source
  have t9_4 := transport h42 6 1 5 rfl (by decide) (by decide) rfl h42.source e42_5
  have t10_12 := transport h42 7 9 8 rfl (by decide) (by decide) e42_7 rfl e42_8
  have t10_4 := transport h42 7 1 6 rfl (by decide) (by decide) e42_7 h42.source rfl
  have t11_10 := transport h42 8 7 9 rfl (by decide) (by decide) e42_8 e42_7 rfl
  have t12_11 := transport h42 9 8 7 rfl (by decide) (by decide) rfl e42_8 e42_7
  have t13_7 := transport h42 10 4 3 rfl (by decide) (by decide) rfl e42_4 e42_3
  have t13_6 := transport h42 10 3 11 rfl (by decide) (by decide) rfl e42_3 rfl
  have t14_13 := transport h42 11 10 3 rfl (by decide) (by decide) rfl rfl e42_3
  have t6_1 := close6 h (show h.graph.degree (f14 3) = 6 by omega) t6_14 t6_13 t6_7 t6_4 t6_5
  refine ⟨(fun i => ([u, (f40 4), (f40 5), (f40 7), u, v, (f14 3), (f14 4), (f16 5), (f42 6), (f13 4), (f13 3), (f42 9), (f42 10), (f42 11)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h t5_1.edge, ⟨⟨((t6_1.rotate h).rotate h).edge, ((t6_1.rotate h).rotate h)⟩, ⟨t1_6.edge, t1_6⟩, ⟨t1_5.edge, t1_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t5_2.edge, ⟨⟨t2_1.edge, t2_1⟩, ⟨t2_5.edge, t2_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t5_3.edge, ⟨⟨t3_2.edge, t3_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t5_4.edge, ⟨⟨t4_11.edge, t4_11⟩, ⟨t4_5.edge, t4_5⟩, ⟨t4_6.edge, t4_6⟩, ⟨t4_7.edge, t4_7⟩, ⟨t4_8.edge, t4_8⟩, ⟨t4_9.edge, t4_9⟩, ⟨t4_10.edge, t4_10⟩, trivial⟩⟩,
    ⟨d5, .self 2, ⟨⟨t5_3.edge, t5_3⟩, ⟨t5_2.edge, t5_2⟩, ⟨t5_1.edge, t5_1⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_4.edge, t5_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t5_6.edge, ⟨⟨t6_1.edge, t6_1⟩, ⟨t6_14.edge, t6_14⟩, ⟨t6_13.edge, t6_13⟩, ⟨t6_7.edge, t6_7⟩, ⟨t6_4.edge, t6_4⟩, ⟨t6_5.edge, t6_5⟩, trivial⟩⟩,
    ⟨d7, two h t5_6.edge t6_7.edge d6 (by decide), ⟨⟨t7_8.edge, t7_8⟩, ⟨t7_4.edge, t7_4⟩, ⟨t7_6.edge, t7_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t13_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t5_4.edge t4_8.edge d4 (by decide), ⟨⟨t8_9.edge, t8_9⟩, ⟨t8_4.edge, t8_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t5_4.edge t4_9.edge d4 (by decide), ⟨⟨t9_10.edge, t9_10⟩, ⟨t9_4.edge, t9_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t5_4.edge t4_10.edge d4 (by decide), ⟨⟨t10_12.edge, t10_12⟩, ⟨t10_11.edge, t10_11⟩, ⟨t10_4.edge, t10_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_5.edge))), ⟨⟨t11_5.edge, t11_5⟩, ⟨t11_4.edge, t11_4⟩, ⟨t11_10.edge, t11_10⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_11.edge))), trivial⟩, trivial⟩⟩,
    ⟨d12, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_5.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_11.edge))) d11 (by decide), ⟨⟨t12_11.edge, t12_11⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_12.edge))), trivial⟩, trivial⟩⟩,
    ⟨d13, two h t5_6.edge t6_13.edge d6 (by decide), ⟨⟨t13_7.edge, t13_7⟩, ⟨t13_6.edge, t13_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t14_13.edge))), trivial⟩, trivial⟩⟩,
    ⟨d14, two h t5_1.edge ((t6_1.rotate h).rotate h).edge d1 (by decide), ⟨⟨t14_13.edge, t14_13⟩, ⟨(t6_1.rotate h).edge, (t6_1.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t6_1.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1191 (active : Live h u v pc1191) :
    ∃ F, Glued h pc1191 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f43,h43⟩ := rule rule023_1 (active 43 (by decide +kernel)) rfl
  have e15_3 : f15 3 = (f13 3) := (Frame.forced (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e43_3 : f43 3 = (f13 3) := (Frame.forced (side h43 true 1 2 3 rfl (by decide) (by decide) h43.source h43.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e15_4 : f15 4 = (f13 4) := (Frame.forced (side h15 false 3 1 4 rfl (by decide) (by decide) e15_3 h15.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e43_4 : f43 4 = (f13 4) := (Frame.forced (side h43 false 3 1 4 rfl (by decide) (by decide) e43_3 h43.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e16_3 : f16 3 = (f14 3) := (Frame.forced (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e16_4 : f16 4 = (f14 4) := (Frame.forced (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source e16_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e43_5 : f43 5 = (f15 5) := (Frame.forced (side h43 true 1 4 5 rfl (by decide) (by decide) h43.source e43_4) (side h15 true 1 4 5 rfl (by decide) (by decide) h15.source e15_4)).trans rfl
  have d1 := interval h14 h14 3 3 rfl rfl 5 6 rfl rfl
  have d2 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d4 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d5 := interval h13 h13 2 2 h13.target h13.target 7 0 rfl rfl
  have d6 := interval h13 h43 3 3 rfl e43_3 5 5 rfl rfl
  have d7 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d8 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d9 := interval h43 h43 6 6 rfl rfl 7 0 rfl rfl
  have t4_7 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t4_6 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t5_4 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t6_5 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t6_4 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t7_6 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t4_5 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t4_1 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t5_1 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t1_2 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t1_4 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t2_4 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t4_8 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl e15_4
  have t7_4 := transport h15 4 1 5 rfl (by decide) (by decide) e15_4 h15.source rfl
  have t8_7 := transport h15 5 4 1 rfl (by decide) (by decide) rfl e15_4 h15.source
  have t4_2 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source e16_4 rfl
  have t2_3 := transport h16 4 5 1 rfl (by decide) (by decide) e16_4 rfl h16.source
  have t3_4 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source e16_4
  have t6_7 := transport h43 3 4 6 rfl (by decide) (by decide) e43_3 e43_4 rfl
  have t7_9 := transport h43 4 6 3 rfl (by decide) (by decide) e43_4 rfl e43_3
  have t9_6 := transport h43 6 3 4 rfl (by decide) (by decide) rfl e43_3 e43_4
  have t4_3 := close7 h (show h.graph.degree u = 7 by omega) t4_8 t4_7 t4_6 t4_5 t4_1 t4_2
  refine ⟨(fun i => ([u, (f14 3), (f14 4), (f16 5), u, v, (f13 3), (f13 4), (f15 5), (f43 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h t5_1.edge, ⟨⟨t1_2.edge, t1_2⟩, ⟨t1_4.edge, t1_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t5_1.edge t1_2.edge d1 (by decide), ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_4.edge, t2_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t5_4.edge t4_3.edge d4 (by decide), ⟨⟨((t4_3.rotate h).rotate h).edge, ((t4_3.rotate h).rotate h)⟩, ⟨t3_4.edge, t3_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t5_4.edge, ⟨⟨t4_1.edge, t4_1⟩, ⟨t4_2.edge, t4_2⟩, ⟨t4_3.edge, t4_3⟩, ⟨t4_8.edge, t4_8⟩, ⟨t4_7.edge, t4_7⟩, ⟨t4_6.edge, t4_6⟩, ⟨t4_5.edge, t4_5⟩, trivial⟩⟩,
    ⟨d5, .self 2, ⟨⟨t5_1.edge, t5_1⟩, ⟨t5_4.edge, t5_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_5.edge))), ⟨⟨t6_5.edge, t6_5⟩, ⟨t6_4.edge, t6_4⟩, ⟨t6_7.edge, t6_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, two h t5_4.edge t4_7.edge d4 (by decide), ⟨⟨t7_9.edge, t7_9⟩, ⟨t7_6.edge, t7_6⟩, ⟨t7_4.edge, t7_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t5_4.edge t4_8.edge d4 (by decide), ⟨⟨t8_7.edge, t8_7⟩, ⟨(t4_3.rotate h).edge, (t4_3.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t4_3.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_5.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_6.edge))) d6 (by decide), ⟨⟨t9_6.edge, t9_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_9.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1199 (active : Live h u v pc1199) :
    ∃ F, Glued h pc1199 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f43,h43⟩ := rule rule023_1 (active 43 (by decide +kernel)) rfl
  have e15_3 : f15 3 = (f13 3) := (Frame.forced (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e18_3 : f18 3 = (f13 3) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e43_3 : f43 3 = (f13 3) := (Frame.forced (side h43 true 1 2 3 rfl (by decide) (by decide) h43.source h43.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e15_4 : f15 4 = (f13 4) := (Frame.forced (side h15 false 3 1 4 rfl (by decide) (by decide) e15_3 h15.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e43_4 : f43 4 = (f13 4) := (Frame.forced (side h43 false 3 1 4 rfl (by decide) (by decide) e43_3 h43.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e18_4 : f18 4 = (f14 3) := (Frame.forced (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e18_5 : f18 5 = (f14 4) := (Frame.forced (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e43_5 : f43 5 = (f15 5) := (Frame.forced (side h43 true 1 4 5 rfl (by decide) (by decide) h43.source e43_4) (side h15 true 1 4 5 rfl (by decide) (by decide) h15.source e15_4)).trans rfl
  have d1 := interval h14 h14 3 3 rfl rfl 5 6 rfl rfl
  have d2 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d4 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d5 := interval h13 h13 2 2 h13.target h13.target 7 0 rfl rfl
  have d6 := interval h13 h18 3 3 rfl e18_3 5 5 rfl rfl
  have d7 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d8 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d9 := interval h43 h43 6 6 rfl rfl 7 0 rfl rfl
  have t4_7 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t4_6 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t5_4 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t6_5 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t6_4 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t7_6 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t4_5 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t4_1 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t5_1 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t1_2 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t1_4 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t2_4 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t4_8 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl e15_4
  have t7_4 := transport h15 4 1 5 rfl (by decide) (by decide) e15_4 h15.source rfl
  have t8_7 := transport h15 5 4 1 rfl (by decide) (by decide) rfl e15_4 h15.source
  have t1_3 := transport h18 4 6 5 rfl (by decide) (by decide) e18_4 rfl e18_5
  have t2_1 := transport h18 5 4 6 rfl (by decide) (by decide) e18_5 e18_4 rfl
  have t3_2 := transport h18 6 5 4 rfl (by decide) (by decide) rfl e18_5 e18_4
  have t6_7 := transport h43 3 4 6 rfl (by decide) (by decide) e43_3 e43_4 rfl
  have t7_9 := transport h43 4 6 3 rfl (by decide) (by decide) e43_4 rfl e43_3
  have t9_6 := transport h43 6 3 4 rfl (by decide) (by decide) rfl e43_3 e43_4
  refine ⟨(fun i => ([u, (f14 3), (f14 4), (f18 6), u, v, (f13 3), (f13 4), (f15 5), (f43 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h t5_1.edge, ⟨⟨t1_3.edge, t1_3⟩, ⟨t1_2.edge, t1_2⟩, ⟨t1_4.edge, t1_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t5_1.edge t1_2.edge d1 (by decide), ⟨⟨t2_4.edge, t2_4⟩, ⟨t2_1.edge, t2_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t5_1.edge t1_3.edge d1 (by decide), ⟨⟨t3_2.edge, t3_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t5_4.edge, ⟨⟨t4_8.edge, t4_8⟩, ⟨t4_7.edge, t4_7⟩, ⟨t4_6.edge, t4_6⟩, ⟨t4_5.edge, t4_5⟩, ⟨t4_1.edge, t4_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, .self 2, ⟨⟨t5_1.edge, t5_1⟩, ⟨t5_4.edge, t5_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_5.edge))), ⟨⟨t6_5.edge, t6_5⟩, ⟨t6_4.edge, t6_4⟩, ⟨t6_7.edge, t6_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, two h t5_4.edge t4_7.edge d4 (by decide), ⟨⟨t7_9.edge, t7_9⟩, ⟨t7_6.edge, t7_6⟩, ⟨t7_4.edge, t7_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t5_4.edge t4_8.edge d4 (by decide), ⟨⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_5.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_6.edge))) d6 (by decide), ⟨⟨t9_6.edge, t9_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_9.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1203 (active : Live h u v pc1203) :
    ∃ F, Glued h pc1203 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f43,h43⟩ := rule rule023_1 (active 43 (by decide +kernel)) rfl
  have e18_3 : f18 3 = (f13 3) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e43_3 : f43 3 = (f13 3) := (Frame.forced (side h43 true 1 2 3 rfl (by decide) (by decide) h43.source h43.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e43_4 : f43 4 = (f13 4) := (Frame.forced (side h43 false 3 1 4 rfl (by decide) (by decide) e43_3 h43.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e16_3 : f16 3 = (f14 3) := (Frame.forced (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e18_4 : f18 4 = (f14 3) := (Frame.forced (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e16_4 : f16 4 = (f14 4) := (Frame.forced (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source e16_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e18_5 : f18 5 = (f14 4) := (Frame.forced (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have d1 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h14 h14 3 3 rfl rfl 5 6 rfl rfl
  have d3 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d4 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d5 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d6 := interval h13 h13 2 2 h13.target h13.target 7 0 rfl rfl
  have d7 := interval h13 h18 3 3 rfl e18_3 5 5 rfl rfl
  have d8 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d9 := interval h43 h43 5 5 rfl rfl 5 5 rfl rfl
  have d10 := interval h43 h43 6 6 rfl rfl 7 0 rfl rfl
  have t5_8 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t5_7 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t6_5 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t7_6 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t7_5 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t8_7 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t5_6 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t5_2 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t6_2 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t2_3 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t2_5 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t3_5 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t5_3 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source e16_4 rfl
  have t3_1 := transport h16 4 5 1 rfl (by decide) (by decide) e16_4 rfl h16.source
  have t1_5 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source e16_4
  have t2_4 := transport h18 4 6 5 rfl (by decide) (by decide) e18_4 rfl e18_5
  have t3_2 := transport h18 5 4 6 rfl (by decide) (by decide) e18_5 e18_4 rfl
  have t4_3 := transport h18 6 5 4 rfl (by decide) (by decide) rfl e18_5 e18_4
  have t5_9 := transport h43 1 5 4 rfl (by decide) (by decide) h43.source rfl e43_4
  have t7_8 := transport h43 3 4 6 rfl (by decide) (by decide) e43_3 e43_4 rfl
  have t8_10 := transport h43 4 6 3 rfl (by decide) (by decide) e43_4 rfl e43_3
  have t8_5 := transport h43 4 1 5 rfl (by decide) (by decide) e43_4 h43.source rfl
  have t9_8 := transport h43 5 4 1 rfl (by decide) (by decide) rfl e43_4 h43.source
  have t10_7 := transport h43 6 3 4 rfl (by decide) (by decide) rfl e43_3 e43_4
  have t5_1 := close7 h (show h.graph.degree u = 7 by omega) t5_9 t5_8 t5_7 t5_6 t5_2 t5_3
  refine ⟨(fun i => ([u, (f16 5), (f14 3), (f14 4), (f18 6), u, v, (f13 3), (f13 4), (f43 5), (f43 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t6_5.edge t5_1.edge d5 (by decide), ⟨⟨((t5_1.rotate h).rotate h).edge, ((t5_1.rotate h).rotate h)⟩, ⟨t1_5.edge, t1_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t6_2.edge, ⟨⟨t2_4.edge, t2_4⟩, ⟨t2_3.edge, t2_3⟩, ⟨t2_5.edge, t2_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t6_2.edge t2_3.edge d2 (by decide), ⟨⟨t3_1.edge, t3_1⟩, ⟨t3_5.edge, t3_5⟩, ⟨t3_2.edge, t3_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t6_2.edge t2_4.edge d2 (by decide), ⟨⟨t4_3.edge, t4_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t6_5.edge, ⟨⟨t5_1.edge, t5_1⟩, ⟨t5_9.edge, t5_9⟩, ⟨t5_8.edge, t5_8⟩, ⟨t5_7.edge, t5_7⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_2.edge, t5_2⟩, ⟨t5_3.edge, t5_3⟩, trivial⟩⟩,
    ⟨d6, .self 2, ⟨⟨t6_2.edge, t6_2⟩, ⟨t6_5.edge, t6_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))), ⟨⟨t7_6.edge, t7_6⟩, ⟨t7_5.edge, t7_5⟩, ⟨t7_8.edge, t7_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t6_5.edge t5_8.edge d5 (by decide), ⟨⟨t8_10.edge, t8_10⟩, ⟨t8_7.edge, t8_7⟩, ⟨t8_5.edge, t8_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t6_5.edge t5_9.edge d5 (by decide), ⟨⟨t9_8.edge, t9_8⟩, ⟨(t5_1.rotate h).edge, (t5_1.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t5_1.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_7.edge))) d7 (by decide), ⟨⟨t10_7.edge, t10_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1205 (active : Live h u v pc1205) :
    ∃ F, Glued h pc1205 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f43,h43⟩ := rule rule023_1 (active 43 (by decide +kernel)) rfl
  have e15_3 : f15 3 = (f13 3) := (Frame.forced (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e18_3 : f18 3 = (f13 3) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e43_3 : f43 3 = (f13 3) := (Frame.forced (side h43 true 1 2 3 rfl (by decide) (by decide) h43.source h43.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e15_4 : f15 4 = (f13 4) := (Frame.forced (side h15 false 3 1 4 rfl (by decide) (by decide) e15_3 h15.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e43_4 : f43 4 = (f13 4) := (Frame.forced (side h43 false 3 1 4 rfl (by decide) (by decide) e43_3 h43.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e43_5 : f43 5 = (f15 5) := (Frame.forced (side h43 true 1 4 5 rfl (by decide) (by decide) h43.source e43_4) (side h15 true 1 4 5 rfl (by decide) (by decide) h15.source e15_4)).trans rfl
  have e18_4 : f18 4 = (f16 3) := (Frame.forced (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e18_5 : f18 5 = (f16 4) := (Frame.forced (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4) (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have d1 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h16 h16 3 3 rfl rfl 5 6 rfl rfl
  have d3 := interval h16 h16 4 4 rfl rfl 5 6 rfl rfl
  have d4 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d5 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d6 := interval h13 h13 2 2 h13.target h13.target 7 0 rfl rfl
  have d7 := interval h13 h18 3 3 rfl e18_3 5 5 rfl rfl
  have d8 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d9 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d10 := interval h43 h43 6 6 rfl rfl 7 0 rfl rfl
  have t5_8 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t5_7 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t6_5 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t7_6 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t7_5 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t8_7 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t5_9 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl e15_4
  have t8_5 := transport h15 4 1 5 rfl (by decide) (by decide) e15_4 h15.source rfl
  have t9_8 := transport h15 5 4 1 rfl (by decide) (by decide) rfl e15_4 h15.source
  have t5_6 := transport h16 1 2 3 rfl (by decide) (by decide) h16.source h16.target rfl
  have t5_2 := transport h16 1 3 4 rfl (by decide) (by decide) h16.source rfl rfl
  have t5_3 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source rfl rfl
  have t6_2 := transport h16 2 3 1 rfl (by decide) (by decide) h16.target rfl h16.source
  have t2_3 := transport h16 3 4 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t2_5 := transport h16 3 1 2 rfl (by decide) (by decide) rfl h16.source h16.target
  have t3_1 := transport h16 4 5 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t3_5 := transport h16 4 1 3 rfl (by decide) (by decide) rfl h16.source rfl
  have t1_5 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source rfl
  have t2_4 := transport h18 4 6 5 rfl (by decide) (by decide) e18_4 rfl e18_5
  have t3_2 := transport h18 5 4 6 rfl (by decide) (by decide) e18_5 e18_4 rfl
  have t4_3 := transport h18 6 5 4 rfl (by decide) (by decide) rfl e18_5 e18_4
  have t7_8 := transport h43 3 4 6 rfl (by decide) (by decide) e43_3 e43_4 rfl
  have t8_10 := transport h43 4 6 3 rfl (by decide) (by decide) e43_4 rfl e43_3
  have t10_7 := transport h43 6 3 4 rfl (by decide) (by decide) rfl e43_3 e43_4
  have t5_1 := close7 h (show h.graph.degree u = 7 by omega) t5_9 t5_8 t5_7 t5_6 t5_2 t5_3
  refine ⟨(fun i => ([u, (f16 5), (f16 3), (f16 4), (f18 6), u, v, (f13 3), (f13 4), (f15 5), (f43 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t6_5.edge t5_1.edge d5 (by decide), ⟨⟨((t5_1.rotate h).rotate h).edge, ((t5_1.rotate h).rotate h)⟩, ⟨t1_5.edge, t1_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t6_2.edge, ⟨⟨t2_4.edge, t2_4⟩, ⟨t2_3.edge, t2_3⟩, ⟨t2_5.edge, t2_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t6_2.edge t2_3.edge d2 (by decide), ⟨⟨t3_1.edge, t3_1⟩, ⟨t3_5.edge, t3_5⟩, ⟨t3_2.edge, t3_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t6_2.edge t2_4.edge d2 (by decide), ⟨⟨t4_3.edge, t4_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t6_5.edge, ⟨⟨t5_1.edge, t5_1⟩, ⟨t5_9.edge, t5_9⟩, ⟨t5_8.edge, t5_8⟩, ⟨t5_7.edge, t5_7⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_2.edge, t5_2⟩, ⟨t5_3.edge, t5_3⟩, trivial⟩⟩,
    ⟨d6, .self 2, ⟨⟨t6_2.edge, t6_2⟩, ⟨t6_5.edge, t6_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))), ⟨⟨t7_6.edge, t7_6⟩, ⟨t7_5.edge, t7_5⟩, ⟨t7_8.edge, t7_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t6_5.edge t5_8.edge d5 (by decide), ⟨⟨t8_10.edge, t8_10⟩, ⟨t8_7.edge, t8_7⟩, ⟨t8_5.edge, t8_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t6_5.edge t5_9.edge d5 (by decide), ⟨⟨t9_8.edge, t9_8⟩, ⟨(t5_1.rotate h).edge, (t5_1.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t5_1.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_7.edge))) d7 (by decide), ⟨⟨t10_7.edge, t10_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

end DFlat.Rules.Propagation
