import DFlat.Rules.Close

namespace DFlat.Rules.Propagation
open Plane Rotation
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
variable {n e f : Nat} {M : Plane.Rotation n e f}
    {u v : Fin (n+1)} (h : M.Triangulated)

theorem glue1289 (active : Live h u v pc1289) :
    ∃ F, Glued h pc1289 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f40,h40⟩ := rule rule021_2 (active 40 (by decide +kernel)) rfl
  obtain ⟨f43,h43⟩ := rule rule023_1 (active 43 (by decide +kernel)) rfl
  have e15_3 : f15 3 = (f13 3) := (Frame.forced (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e43_3 : f43 3 = (f13 3) := (Frame.forced (side h43 true 1 2 3 rfl (by decide) (by decide) h43.source h43.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e15_4 : f15 4 = (f13 4) := (Frame.forced (side h15 false 3 1 4 rfl (by decide) (by decide) e15_3 h15.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e43_4 : f43 4 = (f13 4) := (Frame.forced (side h43 false 3 1 4 rfl (by decide) (by decide) e43_3 h43.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e43_5 : f43 5 = (f15 5) := (Frame.forced (side h43 true 1 4 5 rfl (by decide) (by decide) h43.source e43_4) (side h15 true 1 4 5 rfl (by decide) (by decide) h15.source e15_4)).trans rfl
  have e40_3 : f40 3 = (f16 3) := (Frame.forced (side h40 false 1 2 3 rfl (by decide) (by decide) h40.source h40.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e40_6 : f40 6 = (f16 4) := (Frame.forced (side h40 false 1 3 6 rfl (by decide) (by decide) h40.source e40_3) (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have d1 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h40 h16 3 3 e40_3 rfl 6 6 rfl rfl
  have d3 := interval h40 h40 4 4 rfl rfl 6 6 rfl rfl
  have d4 := interval h40 h40 5 5 rfl rfl 5 5 rfl rfl
  have d5 := interval h16 h40 4 6 rfl e40_6 5 5 rfl rfl
  have d6 := interval h40 h40 7 7 rfl rfl 6 0 rfl rfl
  have d7 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d8 := interval h13 h40 2 2 h13.target h40.target 7 7 rfl rfl
  have d9 := interval h13 h43 3 3 rfl e43_3 5 5 rfl rfl
  have d10 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d11 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d12 := interval h43 h43 6 6 rfl rfl 7 0 rfl rfl
  have t7_10 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t7_9 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t8_7 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t9_8 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t9_7 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t10_9 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t7_11 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl e15_4
  have t10_7 := transport h15 4 1 5 rfl (by decide) (by decide) e15_4 h15.source rfl
  have t11_10 := transport h15 5 4 1 rfl (by decide) (by decide) rfl e15_4 h15.source
  have t7_8 := transport h16 1 2 3 rfl (by decide) (by decide) h16.source h16.target rfl
  have t7_2 := transport h16 1 3 4 rfl (by decide) (by decide) h16.source rfl rfl
  have t7_5 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source rfl rfl
  have t8_2 := transport h16 2 3 1 rfl (by decide) (by decide) h16.target rfl h16.source
  have t2_5 := transport h16 3 4 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t2_7 := transport h16 3 1 2 rfl (by decide) (by decide) rfl h16.source h16.target
  have t5_1 := transport h16 4 5 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t5_7 := transport h16 4 1 3 rfl (by decide) (by decide) rfl h16.source rfl
  have t1_7 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source rfl
  have t8_6 := transport h40 2 7 5 rfl (by decide) (by decide) h40.target rfl rfl
  have t8_4 := transport h40 2 5 4 rfl (by decide) (by decide) h40.target rfl rfl
  have t8_3 := transport h40 2 4 3 rfl (by decide) (by decide) h40.target rfl e40_3
  have t2_8 := transport h40 3 2 4 rfl (by decide) (by decide) e40_3 h40.target rfl
  have t3_2 := transport h40 4 3 2 rfl (by decide) (by decide) rfl e40_3 h40.target
  have t3_8 := transport h40 4 2 5 rfl (by decide) (by decide) rfl h40.target rfl
  have t4_3 := transport h40 5 4 2 rfl (by decide) (by decide) rfl rfl h40.target
  have t4_8 := transport h40 5 2 7 rfl (by decide) (by decide) rfl h40.target rfl
  have t6_4 := transport h40 7 5 2 rfl (by decide) (by decide) rfl rfl h40.target
  have t9_10 := transport h43 3 4 6 rfl (by decide) (by decide) e43_3 e43_4 rfl
  have t10_12 := transport h43 4 6 3 rfl (by decide) (by decide) e43_4 rfl e43_3
  have t12_9 := transport h43 6 3 4 rfl (by decide) (by decide) rfl e43_3 e43_4
  have t7_1 := close7 h (show h.graph.degree u = 7 by omega) t7_11 t7_10 t7_9 t7_8 t7_2 t7_5
  refine ⟨(fun i => ([u, (f16 5), (f16 3), (f40 4), (f40 5), (f16 4), (f40 7), u, v, (f13 3), (f13 4), (f15 5), (f43 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t8_7.edge t7_1.edge d7 (by decide), ⟨⟨((t7_1.rotate h).rotate h).edge, ((t7_1.rotate h).rotate h)⟩, ⟨t1_7.edge, t1_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t8_2.edge, ⟨⟨t2_5.edge, t2_5⟩, ⟨t2_7.edge, t2_7⟩, ⟨t2_8.edge, t2_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t8_3.edge, ⟨⟨t3_2.edge, t3_2⟩, ⟨t3_8.edge, t3_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t8_4.edge, ⟨⟨t4_3.edge, t4_3⟩, ⟨t4_8.edge, t4_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t8_2.edge t2_5.edge d2 (by decide), ⟨⟨t5_1.edge, t5_1⟩, ⟨t5_7.edge, t5_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t8_6.edge, ⟨⟨t6_4.edge, t6_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t8_7.edge, ⟨⟨t7_1.edge, t7_1⟩, ⟨t7_11.edge, t7_11⟩, ⟨t7_10.edge, t7_10⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_2.edge, t7_2⟩, ⟨t7_5.edge, t7_5⟩, trivial⟩⟩,
    ⟨d8, .self 2, ⟨⟨t8_6.edge, t8_6⟩, ⟨t8_4.edge, t8_4⟩, ⟨t8_3.edge, t8_3⟩, ⟨t8_2.edge, t8_2⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), ⟨⟨t9_8.edge, t9_8⟩, ⟨t9_7.edge, t9_7⟩, ⟨t9_10.edge, t9_10⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t8_7.edge t7_10.edge d7 (by decide), ⟨⟨t10_12.edge, t10_12⟩, ⟨t10_9.edge, t10_9⟩, ⟨t10_7.edge, t10_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, two h t8_7.edge t7_11.edge d7 (by decide), ⟨⟨t11_10.edge, t11_10⟩, ⟨(t7_1.rotate h).edge, (t7_1.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t7_1.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d12, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_9.edge))) d9 (by decide), ⟨⟨t12_9.edge, t12_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_12.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1290 (active : Live h u v pc1290) :
    ∃ F, Glued h pc1290 u v F := by
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f40,h40⟩ := rule rule021_2 (active 40 (by decide +kernel)) rfl
  obtain ⟨f43,h43⟩ := rule rule023_1 (active 43 (by decide +kernel)) rfl
  have e16_3 : f16 3 = (f14 3) := (Frame.forced (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e40_3 : f40 3 = (f14 3) := (Frame.forced (side h40 false 1 2 3 rfl (by decide) (by decide) h40.source h40.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e16_4 : f16 4 = (f14 4) := (Frame.forced (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source e16_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e40_6 : f40 6 = (f14 4) := (Frame.forced (side h40 false 1 3 6 rfl (by decide) (by decide) h40.source e40_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e43_3 : f43 3 = (f15 3) := (Frame.forced (side h43 true 1 2 3 rfl (by decide) (by decide) h43.source h43.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e43_4 : f43 4 = (f15 4) := (Frame.forced (side h43 false 3 1 4 rfl (by decide) (by decide) e43_3 h43.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e43_5 : f43 5 = (f15 5) := (Frame.forced (side h43 false 4 1 5 rfl (by decide) (by decide) e43_4 h43.source) (side h15 false 4 1 5 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have d1 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h40 h14 3 3 e40_3 rfl 6 6 rfl rfl
  have d3 := interval h40 h40 4 4 rfl rfl 6 6 rfl rfl
  have d4 := interval h40 h40 5 5 rfl rfl 5 5 rfl rfl
  have d5 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d6 := interval h40 h40 7 7 rfl rfl 6 0 rfl rfl
  have d7 := interval h14 h14 1 1 h14.source h14.source 7 7 rfl rfl
  have d8 := interval h14 h40 2 2 h14.target h40.target 7 7 rfl rfl
  have d9 := interval h15 h43 3 3 rfl e43_3 5 5 rfl rfl
  have d10 := interval h15 h43 4 4 rfl e43_4 5 5 rfl rfl
  have d11 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d12 := interval h43 h43 6 6 rfl rfl 7 0 rfl rfl
  have t7_8 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t7_2 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t8_2 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t2_5 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t2_7 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t5_7 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t7_11 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl rfl
  have t7_10 := transport h15 1 4 3 rfl (by decide) (by decide) h15.source rfl rfl
  have t7_9 := transport h15 1 3 2 rfl (by decide) (by decide) h15.source rfl h15.target
  have t8_7 := transport h15 2 1 3 rfl (by decide) (by decide) h15.target h15.source rfl
  have t9_8 := transport h15 3 2 1 rfl (by decide) (by decide) rfl h15.target h15.source
  have t9_7 := transport h15 3 1 4 rfl (by decide) (by decide) rfl h15.source rfl
  have t10_9 := transport h15 4 3 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t10_7 := transport h15 4 1 5 rfl (by decide) (by decide) rfl h15.source rfl
  have t11_10 := transport h15 5 4 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t7_5 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source e16_4 rfl
  have t5_1 := transport h16 4 5 1 rfl (by decide) (by decide) e16_4 rfl h16.source
  have t1_7 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source e16_4
  have t8_6 := transport h40 2 7 5 rfl (by decide) (by decide) h40.target rfl rfl
  have t8_4 := transport h40 2 5 4 rfl (by decide) (by decide) h40.target rfl rfl
  have t8_3 := transport h40 2 4 3 rfl (by decide) (by decide) h40.target rfl e40_3
  have t2_8 := transport h40 3 2 4 rfl (by decide) (by decide) e40_3 h40.target rfl
  have t3_2 := transport h40 4 3 2 rfl (by decide) (by decide) rfl e40_3 h40.target
  have t3_8 := transport h40 4 2 5 rfl (by decide) (by decide) rfl h40.target rfl
  have t4_3 := transport h40 5 4 2 rfl (by decide) (by decide) rfl rfl h40.target
  have t4_8 := transport h40 5 2 7 rfl (by decide) (by decide) rfl h40.target rfl
  have t6_4 := transport h40 7 5 2 rfl (by decide) (by decide) rfl rfl h40.target
  have t9_10 := transport h43 3 4 6 rfl (by decide) (by decide) e43_3 e43_4 rfl
  have t10_12 := transport h43 4 6 3 rfl (by decide) (by decide) e43_4 rfl e43_3
  have t12_9 := transport h43 6 3 4 rfl (by decide) (by decide) rfl e43_3 e43_4
  have t7_1 := close7 h (show h.graph.degree u = 7 by omega) t7_11 t7_10 t7_9 t7_8 t7_2 t7_5
  refine ⟨(fun i => ([u, (f16 5), (f14 3), (f40 4), (f40 5), (f14 4), (f40 7), u, v, (f15 3), (f15 4), (f15 5), (f43 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t8_7.edge t7_1.edge d7 (by decide), ⟨⟨((t7_1.rotate h).rotate h).edge, ((t7_1.rotate h).rotate h)⟩, ⟨t1_7.edge, t1_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t8_2.edge, ⟨⟨t2_5.edge, t2_5⟩, ⟨t2_7.edge, t2_7⟩, ⟨t2_8.edge, t2_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t8_3.edge, ⟨⟨t3_2.edge, t3_2⟩, ⟨t3_8.edge, t3_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t8_4.edge, ⟨⟨t4_3.edge, t4_3⟩, ⟨t4_8.edge, t4_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t8_2.edge t2_5.edge d2 (by decide), ⟨⟨t5_1.edge, t5_1⟩, ⟨t5_7.edge, t5_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t8_6.edge, ⟨⟨t6_4.edge, t6_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t8_7.edge, ⟨⟨t7_1.edge, t7_1⟩, ⟨t7_11.edge, t7_11⟩, ⟨t7_10.edge, t7_10⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_2.edge, t7_2⟩, ⟨t7_5.edge, t7_5⟩, trivial⟩⟩,
    ⟨d8, .self 2, ⟨⟨t8_6.edge, t8_6⟩, ⟨t8_4.edge, t8_4⟩, ⟨t8_3.edge, t8_3⟩, ⟨t8_2.edge, t8_2⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), ⟨⟨t9_8.edge, t9_8⟩, ⟨t9_7.edge, t9_7⟩, ⟨t9_10.edge, t9_10⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t8_7.edge t7_10.edge d7 (by decide), ⟨⟨t10_12.edge, t10_12⟩, ⟨t10_9.edge, t10_9⟩, ⟨t10_7.edge, t10_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, two h t8_7.edge t7_11.edge d7 (by decide), ⟨⟨t11_10.edge, t11_10⟩, ⟨(t7_1.rotate h).edge, (t7_1.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t7_1.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d12, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_9.edge))) d9 (by decide), ⟨⟨t12_9.edge, t12_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_12.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1295 (active : Live h u v pc1295) :
    ∃ F, Glued h pc1295 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f40,h40⟩ := rule rule021_2 (active 40 (by decide +kernel)) rfl
  obtain ⟨f43,h43⟩ := rule rule023_1 (active 43 (by decide +kernel)) rfl
  have e18_3 : f18 3 = (f13 3) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e43_3 : f43 3 = (f13 3) := (Frame.forced (side h43 true 1 2 3 rfl (by decide) (by decide) h43.source h43.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e43_4 : f43 4 = (f13 4) := (Frame.forced (side h43 false 3 1 4 rfl (by decide) (by decide) e43_3 h43.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e18_4 : f18 4 = (f14 3) := (Frame.forced (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e40_3 : f40 3 = (f14 3) := (Frame.forced (side h40 false 1 2 3 rfl (by decide) (by decide) h40.source h40.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e18_5 : f18 5 = (f14 4) := (Frame.forced (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e40_6 : f40 6 = (f14 4) := (Frame.forced (side h40 false 1 3 6 rfl (by decide) (by decide) h40.source e40_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have d1 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d2 := interval h40 h14 3 3 e40_3 rfl 6 6 rfl rfl
  have d3 := interval h40 h40 4 4 rfl rfl 6 6 rfl rfl
  have d4 := interval h40 h40 5 5 rfl rfl 5 5 rfl rfl
  have d5 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d6 := interval h40 h40 7 7 rfl rfl 6 0 rfl rfl
  have d7 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d8 := interval h13 h40 2 2 h13.target h40.target 7 7 rfl rfl
  have d9 := interval h13 h18 3 3 rfl e18_3 5 5 rfl rfl
  have d10 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d11 := interval h43 h43 5 5 rfl rfl 5 5 rfl rfl
  have d12 := interval h43 h43 6 6 rfl rfl 7 0 rfl rfl
  have t7_10 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t7_9 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t8_7 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t9_8 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t9_7 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t10_9 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t7_8 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t7_2 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t8_2 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t2_5 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t2_7 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t5_7 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t2_1 := transport h18 4 6 5 rfl (by decide) (by decide) e18_4 rfl e18_5
  have t5_2 := transport h18 5 4 6 rfl (by decide) (by decide) e18_5 e18_4 rfl
  have t1_5 := transport h18 6 5 4 rfl (by decide) (by decide) rfl e18_5 e18_4
  have t8_6 := transport h40 2 7 5 rfl (by decide) (by decide) h40.target rfl rfl
  have t8_4 := transport h40 2 5 4 rfl (by decide) (by decide) h40.target rfl rfl
  have t8_3 := transport h40 2 4 3 rfl (by decide) (by decide) h40.target rfl e40_3
  have t2_8 := transport h40 3 2 4 rfl (by decide) (by decide) e40_3 h40.target rfl
  have t3_2 := transport h40 4 3 2 rfl (by decide) (by decide) rfl e40_3 h40.target
  have t3_8 := transport h40 4 2 5 rfl (by decide) (by decide) rfl h40.target rfl
  have t4_3 := transport h40 5 4 2 rfl (by decide) (by decide) rfl rfl h40.target
  have t4_8 := transport h40 5 2 7 rfl (by decide) (by decide) rfl h40.target rfl
  have t6_4 := transport h40 7 5 2 rfl (by decide) (by decide) rfl rfl h40.target
  have t7_11 := transport h43 1 5 4 rfl (by decide) (by decide) h43.source rfl e43_4
  have t9_10 := transport h43 3 4 6 rfl (by decide) (by decide) e43_3 e43_4 rfl
  have t10_12 := transport h43 4 6 3 rfl (by decide) (by decide) e43_4 rfl e43_3
  have t10_7 := transport h43 4 1 5 rfl (by decide) (by decide) e43_4 h43.source rfl
  have t11_10 := transport h43 5 4 1 rfl (by decide) (by decide) rfl e43_4 h43.source
  have t12_9 := transport h43 6 3 4 rfl (by decide) (by decide) rfl e43_3 e43_4
  refine ⟨(fun i => ([u, (f18 6), (f14 3), (f40 4), (f40 5), (f14 4), (f40 7), u, v, (f13 3), (f13 4), (f43 5), (f43 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t8_2.edge t2_1.edge d2 (by decide), ⟨⟨t1_5.edge, t1_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t8_2.edge, ⟨⟨t2_1.edge, t2_1⟩, ⟨t2_5.edge, t2_5⟩, ⟨t2_7.edge, t2_7⟩, ⟨t2_8.edge, t2_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t8_3.edge, ⟨⟨t3_2.edge, t3_2⟩, ⟨t3_8.edge, t3_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t8_4.edge, ⟨⟨t4_3.edge, t4_3⟩, ⟨t4_8.edge, t4_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t8_2.edge t2_5.edge d2 (by decide), ⟨⟨t5_7.edge, t5_7⟩, ⟨t5_2.edge, t5_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t8_6.edge, ⟨⟨t6_4.edge, t6_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t8_7.edge, ⟨⟨t7_11.edge, t7_11⟩, ⟨t7_10.edge, t7_10⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_2.edge, t7_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, .self 2, ⟨⟨t8_6.edge, t8_6⟩, ⟨t8_4.edge, t8_4⟩, ⟨t8_3.edge, t8_3⟩, ⟨t8_2.edge, t8_2⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), ⟨⟨t9_8.edge, t9_8⟩, ⟨t9_7.edge, t9_7⟩, ⟨t9_10.edge, t9_10⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t8_7.edge t7_10.edge d7 (by decide), ⟨⟨t10_12.edge, t10_12⟩, ⟨t10_9.edge, t10_9⟩, ⟨t10_7.edge, t10_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, two h t8_7.edge t7_11.edge d7 (by decide), ⟨⟨t11_10.edge, t11_10⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_11.edge))), trivial⟩, trivial⟩⟩,
    ⟨d12, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_9.edge))) d9 (by decide), ⟨⟨t12_9.edge, t12_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_12.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1297 (active : Live h u v pc1297) :
    ∃ F, Glued h pc1297 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f40,h40⟩ := rule rule021_2 (active 40 (by decide +kernel)) rfl
  obtain ⟨f43,h43⟩ := rule rule023_1 (active 43 (by decide +kernel)) rfl
  have e15_3 : f15 3 = (f13 3) := (Frame.forced (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e18_3 : f18 3 = (f13 3) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e43_3 : f43 3 = (f13 3) := (Frame.forced (side h43 true 1 2 3 rfl (by decide) (by decide) h43.source h43.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e15_4 : f15 4 = (f13 4) := (Frame.forced (side h15 false 3 1 4 rfl (by decide) (by decide) e15_3 h15.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e43_4 : f43 4 = (f13 4) := (Frame.forced (side h43 false 3 1 4 rfl (by decide) (by decide) e43_3 h43.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e43_5 : f43 5 = (f15 5) := (Frame.forced (side h43 true 1 4 5 rfl (by decide) (by decide) h43.source e43_4) (side h15 true 1 4 5 rfl (by decide) (by decide) h15.source e15_4)).trans rfl
  have e40_3 : f40 3 = (f18 4) := (Frame.forced (side h40 false 1 2 3 rfl (by decide) (by decide) h40.source h40.target) (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target)).trans rfl
  have e40_6 : f40 6 = (f18 5) := (Frame.forced (side h40 false 1 3 6 rfl (by decide) (by decide) h40.source e40_3) (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source rfl)).trans rfl
  have d1 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d2 := interval h40 h18 3 4 e40_3 rfl 6 6 rfl rfl
  have d3 := interval h40 h40 4 4 rfl rfl 6 6 rfl rfl
  have d4 := interval h40 h40 5 5 rfl rfl 5 5 rfl rfl
  have d5 := interval h18 h40 5 6 rfl e40_6 5 5 rfl rfl
  have d6 := interval h40 h40 7 7 rfl rfl 6 0 rfl rfl
  have d7 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d8 := interval h13 h40 2 2 h13.target h40.target 7 7 rfl rfl
  have d9 := interval h13 h18 3 3 rfl e18_3 5 5 rfl rfl
  have d10 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d11 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d12 := interval h43 h43 6 6 rfl rfl 7 0 rfl rfl
  have t7_10 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t7_9 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t8_7 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t9_8 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t9_7 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t10_9 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t7_11 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl e15_4
  have t10_7 := transport h15 4 1 5 rfl (by decide) (by decide) e15_4 h15.source rfl
  have t11_10 := transport h15 5 4 1 rfl (by decide) (by decide) rfl e15_4 h15.source
  have t7_8 := transport h18 1 2 4 rfl (by decide) (by decide) h18.source h18.target rfl
  have t7_2 := transport h18 1 4 5 rfl (by decide) (by decide) h18.source rfl rfl
  have t8_2 := transport h18 2 4 1 rfl (by decide) (by decide) h18.target rfl h18.source
  have t2_1 := transport h18 4 6 5 rfl (by decide) (by decide) rfl rfl rfl
  have t2_5 := transport h18 4 5 1 rfl (by decide) (by decide) rfl rfl h18.source
  have t2_7 := transport h18 4 1 2 rfl (by decide) (by decide) rfl h18.source h18.target
  have t5_7 := transport h18 5 1 4 rfl (by decide) (by decide) rfl h18.source rfl
  have t5_2 := transport h18 5 4 6 rfl (by decide) (by decide) rfl rfl rfl
  have t1_5 := transport h18 6 5 4 rfl (by decide) (by decide) rfl rfl rfl
  have t8_6 := transport h40 2 7 5 rfl (by decide) (by decide) h40.target rfl rfl
  have t8_4 := transport h40 2 5 4 rfl (by decide) (by decide) h40.target rfl rfl
  have t8_3 := transport h40 2 4 3 rfl (by decide) (by decide) h40.target rfl e40_3
  have t2_8 := transport h40 3 2 4 rfl (by decide) (by decide) e40_3 h40.target rfl
  have t3_2 := transport h40 4 3 2 rfl (by decide) (by decide) rfl e40_3 h40.target
  have t3_8 := transport h40 4 2 5 rfl (by decide) (by decide) rfl h40.target rfl
  have t4_3 := transport h40 5 4 2 rfl (by decide) (by decide) rfl rfl h40.target
  have t4_8 := transport h40 5 2 7 rfl (by decide) (by decide) rfl h40.target rfl
  have t6_4 := transport h40 7 5 2 rfl (by decide) (by decide) rfl rfl h40.target
  have t9_10 := transport h43 3 4 6 rfl (by decide) (by decide) e43_3 e43_4 rfl
  have t10_12 := transport h43 4 6 3 rfl (by decide) (by decide) e43_4 rfl e43_3
  have t12_9 := transport h43 6 3 4 rfl (by decide) (by decide) rfl e43_3 e43_4
  refine ⟨(fun i => ([u, (f18 6), (f18 4), (f40 4), (f40 5), (f18 5), (f40 7), u, v, (f13 3), (f13 4), (f15 5), (f43 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t8_2.edge t2_1.edge d2 (by decide), ⟨⟨t1_5.edge, t1_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t8_2.edge, ⟨⟨t2_1.edge, t2_1⟩, ⟨t2_5.edge, t2_5⟩, ⟨t2_7.edge, t2_7⟩, ⟨t2_8.edge, t2_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t8_3.edge, ⟨⟨t3_2.edge, t3_2⟩, ⟨t3_8.edge, t3_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t8_4.edge, ⟨⟨t4_3.edge, t4_3⟩, ⟨t4_8.edge, t4_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t8_2.edge t2_5.edge d2 (by decide), ⟨⟨t5_7.edge, t5_7⟩, ⟨t5_2.edge, t5_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t8_6.edge, ⟨⟨t6_4.edge, t6_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t8_7.edge, ⟨⟨t7_11.edge, t7_11⟩, ⟨t7_10.edge, t7_10⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_2.edge, t7_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, .self 2, ⟨⟨t8_6.edge, t8_6⟩, ⟨t8_4.edge, t8_4⟩, ⟨t8_3.edge, t8_3⟩, ⟨t8_2.edge, t8_2⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), ⟨⟨t9_8.edge, t9_8⟩, ⟨t9_7.edge, t9_7⟩, ⟨t9_10.edge, t9_10⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t8_7.edge t7_10.edge d7 (by decide), ⟨⟨t10_12.edge, t10_12⟩, ⟨t10_9.edge, t10_9⟩, ⟨t10_7.edge, t10_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, two h t8_7.edge t7_11.edge d7 (by decide), ⟨⟨t11_10.edge, t11_10⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_11.edge))), trivial⟩, trivial⟩⟩,
    ⟨d12, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_9.edge))) d9 (by decide), ⟨⟨t12_9.edge, t12_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_12.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1298 (active : Live h u v pc1298) :
    ∃ F, Glued h pc1298 u v F := by
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f40,h40⟩ := rule rule021_2 (active 40 (by decide +kernel)) rfl
  obtain ⟨f43,h43⟩ := rule rule023_1 (active 43 (by decide +kernel)) rfl
  have e18_4 : f18 4 = (f14 3) := (Frame.forced (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e40_3 : f40 3 = (f14 3) := (Frame.forced (side h40 false 1 2 3 rfl (by decide) (by decide) h40.source h40.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e18_5 : f18 5 = (f14 4) := (Frame.forced (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e40_6 : f40 6 = (f14 4) := (Frame.forced (side h40 false 1 3 6 rfl (by decide) (by decide) h40.source e40_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e18_3 : f18 3 = (f15 3) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e43_3 : f43 3 = (f15 3) := (Frame.forced (side h43 true 1 2 3 rfl (by decide) (by decide) h43.source h43.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e43_4 : f43 4 = (f15 4) := (Frame.forced (side h43 false 3 1 4 rfl (by decide) (by decide) e43_3 h43.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e43_5 : f43 5 = (f15 5) := (Frame.forced (side h43 false 4 1 5 rfl (by decide) (by decide) e43_4 h43.source) (side h15 false 4 1 5 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have d1 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d2 := interval h40 h14 3 3 e40_3 rfl 6 6 rfl rfl
  have d3 := interval h40 h40 4 4 rfl rfl 6 6 rfl rfl
  have d4 := interval h40 h40 5 5 rfl rfl 5 5 rfl rfl
  have d5 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d6 := interval h40 h40 7 7 rfl rfl 6 0 rfl rfl
  have d7 := interval h14 h14 1 1 h14.source h14.source 7 7 rfl rfl
  have d8 := interval h14 h40 2 2 h14.target h40.target 7 7 rfl rfl
  have d9 := interval h15 h18 3 3 rfl e18_3 5 5 rfl rfl
  have d10 := interval h15 h43 4 4 rfl e43_4 5 5 rfl rfl
  have d11 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d12 := interval h43 h43 6 6 rfl rfl 7 0 rfl rfl
  have t7_8 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t7_2 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t8_2 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t2_5 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t2_7 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t5_7 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t7_11 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl rfl
  have t7_10 := transport h15 1 4 3 rfl (by decide) (by decide) h15.source rfl rfl
  have t7_9 := transport h15 1 3 2 rfl (by decide) (by decide) h15.source rfl h15.target
  have t8_7 := transport h15 2 1 3 rfl (by decide) (by decide) h15.target h15.source rfl
  have t9_8 := transport h15 3 2 1 rfl (by decide) (by decide) rfl h15.target h15.source
  have t9_7 := transport h15 3 1 4 rfl (by decide) (by decide) rfl h15.source rfl
  have t10_9 := transport h15 4 3 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t10_7 := transport h15 4 1 5 rfl (by decide) (by decide) rfl h15.source rfl
  have t11_10 := transport h15 5 4 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t2_1 := transport h18 4 6 5 rfl (by decide) (by decide) e18_4 rfl e18_5
  have t5_2 := transport h18 5 4 6 rfl (by decide) (by decide) e18_5 e18_4 rfl
  have t1_5 := transport h18 6 5 4 rfl (by decide) (by decide) rfl e18_5 e18_4
  have t8_6 := transport h40 2 7 5 rfl (by decide) (by decide) h40.target rfl rfl
  have t8_4 := transport h40 2 5 4 rfl (by decide) (by decide) h40.target rfl rfl
  have t8_3 := transport h40 2 4 3 rfl (by decide) (by decide) h40.target rfl e40_3
  have t2_8 := transport h40 3 2 4 rfl (by decide) (by decide) e40_3 h40.target rfl
  have t3_2 := transport h40 4 3 2 rfl (by decide) (by decide) rfl e40_3 h40.target
  have t3_8 := transport h40 4 2 5 rfl (by decide) (by decide) rfl h40.target rfl
  have t4_3 := transport h40 5 4 2 rfl (by decide) (by decide) rfl rfl h40.target
  have t4_8 := transport h40 5 2 7 rfl (by decide) (by decide) rfl h40.target rfl
  have t6_4 := transport h40 7 5 2 rfl (by decide) (by decide) rfl rfl h40.target
  have t9_10 := transport h43 3 4 6 rfl (by decide) (by decide) e43_3 e43_4 rfl
  have t10_12 := transport h43 4 6 3 rfl (by decide) (by decide) e43_4 rfl e43_3
  have t12_9 := transport h43 6 3 4 rfl (by decide) (by decide) rfl e43_3 e43_4
  refine ⟨(fun i => ([u, (f18 6), (f14 3), (f40 4), (f40 5), (f14 4), (f40 7), u, v, (f15 3), (f15 4), (f15 5), (f43 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t8_2.edge t2_1.edge d2 (by decide), ⟨⟨t1_5.edge, t1_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t8_2.edge, ⟨⟨t2_1.edge, t2_1⟩, ⟨t2_5.edge, t2_5⟩, ⟨t2_7.edge, t2_7⟩, ⟨t2_8.edge, t2_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t8_3.edge, ⟨⟨t3_2.edge, t3_2⟩, ⟨t3_8.edge, t3_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t8_4.edge, ⟨⟨t4_3.edge, t4_3⟩, ⟨t4_8.edge, t4_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t8_2.edge t2_5.edge d2 (by decide), ⟨⟨t5_7.edge, t5_7⟩, ⟨t5_2.edge, t5_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t8_6.edge, ⟨⟨t6_4.edge, t6_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t8_7.edge, ⟨⟨t7_11.edge, t7_11⟩, ⟨t7_10.edge, t7_10⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_2.edge, t7_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, .self 2, ⟨⟨t8_6.edge, t8_6⟩, ⟨t8_4.edge, t8_4⟩, ⟨t8_3.edge, t8_3⟩, ⟨t8_2.edge, t8_2⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), ⟨⟨t9_8.edge, t9_8⟩, ⟨t9_7.edge, t9_7⟩, ⟨t9_10.edge, t9_10⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t8_7.edge t7_10.edge d7 (by decide), ⟨⟨t10_12.edge, t10_12⟩, ⟨t10_9.edge, t10_9⟩, ⟨t10_7.edge, t10_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, two h t8_7.edge t7_11.edge d7 (by decide), ⟨⟨t11_10.edge, t11_10⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_11.edge))), trivial⟩, trivial⟩⟩,
    ⟨d12, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_9.edge))) d9 (by decide), ⟨⟨t12_9.edge, t12_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_12.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1301 (active : Live h u v pc1301) :
    ∃ F, Glued h pc1301 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f40,h40⟩ := rule rule021_2 (active 40 (by decide +kernel)) rfl
  obtain ⟨f43,h43⟩ := rule rule023_1 (active 43 (by decide +kernel)) rfl
  have e18_3 : f18 3 = (f13 3) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e43_3 : f43 3 = (f13 3) := (Frame.forced (side h43 true 1 2 3 rfl (by decide) (by decide) h43.source h43.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e43_4 : f43 4 = (f13 4) := (Frame.forced (side h43 false 3 1 4 rfl (by decide) (by decide) e43_3 h43.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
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
  have d8 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d9 := interval h13 h40 2 2 h13.target h40.target 7 7 rfl rfl
  have d10 := interval h13 h18 3 3 rfl e18_3 5 5 rfl rfl
  have d11 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d12 := interval h43 h43 5 5 rfl rfl 5 5 rfl rfl
  have d13 := interval h43 h43 6 6 rfl rfl 7 0 rfl rfl
  have t8_11 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t8_10 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t9_8 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t10_9 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t10_8 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t11_10 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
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
  have t8_12 := transport h43 1 5 4 rfl (by decide) (by decide) h43.source rfl e43_4
  have t10_11 := transport h43 3 4 6 rfl (by decide) (by decide) e43_3 e43_4 rfl
  have t11_13 := transport h43 4 6 3 rfl (by decide) (by decide) e43_4 rfl e43_3
  have t11_8 := transport h43 4 1 5 rfl (by decide) (by decide) e43_4 h43.source rfl
  have t12_11 := transport h43 5 4 1 rfl (by decide) (by decide) rfl e43_4 h43.source
  have t13_10 := transport h43 6 3 4 rfl (by decide) (by decide) rfl e43_3 e43_4
  have t8_1 := close7 h (show h.graph.degree u = 7 by omega) t8_12 t8_11 t8_10 t8_9 t8_3 t8_6
  refine ⟨(fun i => ([u, (f16 5), (f18 6), (f16 3), (f40 4), (f40 5), (f16 4), (f40 7), u, v, (f13 3), (f13 4), (f43 5), (f43 6)][i]?).getD u), certified rfl rfl ?_⟩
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

end DFlat.Rules.Propagation
