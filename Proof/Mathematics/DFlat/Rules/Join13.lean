import DFlat.Rules.Close

namespace DFlat.Rules.Propagation
open Plane Rotation
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
variable {n e f : Nat} {M : Plane.Rotation n e f}
    {u v : Fin (n+1)} (h : M.Triangulated)

theorem glue416 (active : Live h u v pc416) :
    ∃ F, Glued h pc416 u v F := by
  obtain ⟨f1,h1⟩ := rule rule002_1 (active 1 (by decide +kernel)) rfl
  obtain ⟨f5,h5⟩ := rule rule004_1 (active 5 (by decide +kernel)) rfl
  obtain ⟨f8,h8⟩ := rule rule005_2 (active 8 (by decide +kernel)) rfl
  obtain ⟨f10,h10⟩ := rule rule006_2 (active 10 (by decide +kernel)) rfl
  obtain ⟨f11,h11⟩ := rule rule007_1 (active 11 (by decide +kernel)) rfl
  have e10_4 : f10 4 = (f1 3) := (Frame.forced (side h10 false 1 2 4 rfl (by decide) (by decide) h10.source h10.target) (side h1 false 1 2 3 rfl (by decide) (by decide) h1.source h1.target)).trans rfl
  have e8_3 : f8 3 = (f5 3) := (Frame.forced (side h8 true 1 2 3 rfl (by decide) (by decide) h8.source h8.target) (side h5 true 1 2 3 rfl (by decide) (by decide) h5.source h5.target)).trans rfl
  have e11_3 : f11 3 = (f5 3) := (Frame.forced (side h11 true 1 2 3 rfl (by decide) (by decide) h11.source h11.target) (side h5 true 1 2 3 rfl (by decide) (by decide) h5.source h5.target)).trans rfl
  have e8_4 : f8 4 = (f5 4) := (Frame.forced (side h8 false 3 1 4 rfl (by decide) (by decide) e8_3 h8.source) (side h5 false 3 1 4 rfl (by decide) (by decide) rfl h5.source)).trans rfl
  have e11_4 : f11 4 = (f5 4) := (Frame.forced (side h11 false 3 1 4 rfl (by decide) (by decide) e11_3 h11.source) (side h5 false 3 1 4 rfl (by decide) (by decide) rfl h5.source)).trans rfl
  have e8_5 : f8 5 = (f5 5) := (Frame.forced (side h8 false 3 4 5 rfl (by decide) (by decide) e8_3 e8_4) (side h5 false 3 4 5 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have e11_5 : f11 5 = (f5 5) := (Frame.forced (side h11 false 3 4 5 rfl (by decide) (by decide) e11_3 e11_4) (side h5 false 3 4 5 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have e11_6 : f11 6 = (f8 6) := (Frame.forced (side h11 false 3 5 6 rfl (by decide) (by decide) e11_3 e11_5) (side h8 false 3 5 6 rfl (by decide) (by decide) e8_3 e8_5)).trans rfl
  have d1 := interval h10 h10 3 3 rfl rfl 6 6 rfl rfl
  have d2 := interval h1 h1 3 3 rfl rfl 5 5 rfl rfl
  have d3 := interval h10 h10 5 5 rfl rfl 5 5 rfl rfl
  have d4 := interval h10 h10 6 6 rfl rfl 5 6 rfl rfl
  have d5 := interval h8 h1 1 1 h8.source h1.source 6 6 rfl rfl
  have d6 := interval h1 h1 2 2 h1.target h1.target 7 0 rfl rfl
  have d7 := interval h8 h5 3 3 e8_3 rfl 6 6 rfl rfl
  have d8 := interval h11 h5 4 4 e11_4 rfl 6 6 rfl rfl
  have d9 := interval h5 h5 5 5 rfl rfl 5 5 rfl rfl
  have d10 := interval h8 h8 6 6 rfl rfl 5 5 rfl rfl
  have d11 := interval h11 h11 7 7 rfl rfl 5 5 rfl rfl
  have t5_6 := transport h1 1 2 3 rfl (by decide) (by decide) h1.source h1.target rfl
  have t6_2 := transport h1 2 3 1 rfl (by decide) (by decide) h1.target rfl h1.source
  have t2_5 := transport h1 3 1 2 rfl (by decide) (by decide) rfl h1.source h1.target
  have t5_8 := transport h5 1 4 3 rfl (by decide) (by decide) h5.source rfl rfl
  have t5_7 := transport h5 1 3 2 rfl (by decide) (by decide) h5.source rfl h5.target
  have t6_5 := transport h5 2 1 3 rfl (by decide) (by decide) h5.target h5.source rfl
  have t7_6 := transport h5 3 2 1 rfl (by decide) (by decide) rfl h5.target h5.source
  have t7_5 := transport h5 3 1 4 rfl (by decide) (by decide) rfl h5.source rfl
  have t7_8 := transport h5 3 4 5 rfl (by decide) (by decide) rfl rfl rfl
  have t8_9 := transport h5 4 5 3 rfl (by decide) (by decide) rfl rfl rfl
  have t8_7 := transport h5 4 3 1 rfl (by decide) (by decide) rfl rfl h5.source
  have t9_7 := transport h5 5 3 4 rfl (by decide) (by decide) rfl rfl rfl
  have t7_9 := transport h8 3 5 6 rfl (by decide) (by decide) e8_3 e8_5 rfl
  have t9_10 := transport h8 5 6 3 rfl (by decide) (by decide) e8_5 rfl e8_3
  have t10_7 := transport h8 6 3 5 rfl (by decide) (by decide) rfl e8_3 e8_5
  have t5_2 := transport h10 1 4 3 rfl (by decide) (by decide) h10.source e10_4 rfl
  have t6_3 := transport h10 2 5 4 rfl (by decide) (by decide) h10.target rfl e10_4
  have t1_5 := transport h10 3 1 4 rfl (by decide) (by decide) rfl h10.source e10_4
  have t1_2 := transport h10 3 4 6 rfl (by decide) (by decide) rfl e10_4 rfl
  have t2_1 := transport h10 4 3 1 rfl (by decide) (by decide) e10_4 rfl h10.source
  have t2_6 := transport h10 4 2 5 rfl (by decide) (by decide) e10_4 h10.target rfl
  have t2_3 := transport h10 4 5 6 rfl (by decide) (by decide) e10_4 rfl rfl
  have t2_4 := transport h10 4 6 3 rfl (by decide) (by decide) e10_4 rfl rfl
  have t3_4 := transport h10 5 6 4 rfl (by decide) (by decide) rfl rfl e10_4
  have t3_2 := transport h10 5 4 2 rfl (by decide) (by decide) rfl e10_4 h10.target
  have t4_1 := transport h10 6 3 4 rfl (by decide) (by decide) rfl rfl e10_4
  have t4_2 := transport h10 6 4 5 rfl (by decide) (by decide) rfl e10_4 rfl
  have t6_7 := transport h11 2 3 7 rfl (by decide) (by decide) h11.target e11_3 rfl
  have t7_11 := transport h11 3 7 2 rfl (by decide) (by decide) e11_3 rfl h11.target
  have t7_10 := transport h11 3 6 7 rfl (by decide) (by decide) e11_3 e11_6 rfl
  have t10_11 := transport h11 6 7 3 rfl (by decide) (by decide) e11_6 rfl e11_3
  have t11_6 := transport h11 7 2 3 rfl (by decide) (by decide) rfl h11.target e11_3
  have t11_7 := transport h11 7 3 6 rfl (by decide) (by decide) rfl e11_3 e11_6
  refine ⟨(fun i => ([u, (f10 3), (f1 3), (f10 5), (f10 6), u, v, (f5 3), (f5 4), (f5 5), (f8 6), (f11 7)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t6_2.edge t2_1.edge d2 (by decide), ⟨⟨t1_5.edge, t1_5⟩, ⟨t1_2.edge, t1_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t6_2.edge, ⟨⟨t2_1.edge, t2_1⟩, ⟨t2_5.edge, t2_5⟩, ⟨t2_6.edge, t2_6⟩, ⟨t2_3.edge, t2_3⟩, ⟨t2_4.edge, t2_4⟩, trivial⟩⟩,
    ⟨d3, one h t6_3.edge, ⟨⟨t3_4.edge, t3_4⟩, ⟨t3_2.edge, t3_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t6_3.edge t3_4.edge d3 (by decide), ⟨⟨t4_1.edge, t4_1⟩, ⟨t4_2.edge, t4_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t6_5.edge, ⟨⟨t5_8.edge, t5_8⟩, ⟨t5_7.edge, t5_7⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_2.edge, t5_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, .self 2, ⟨⟨t6_3.edge, t6_3⟩, ⟨t6_2.edge, t6_2⟩, ⟨t6_5.edge, t6_5⟩, ⟨t6_7.edge, t6_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t6_7.edge, ⟨⟨t7_11.edge, t7_11⟩, ⟨t7_6.edge, t7_6⟩, ⟨t7_5.edge, t7_5⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_10.edge, t7_10⟩, trivial⟩⟩,
    ⟨d8, two h t6_5.edge t5_8.edge d5 (by decide), ⟨⟨t8_9.edge, t8_9⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t6_7.edge t7_9.edge d7 (by decide), ⟨⟨t9_10.edge, t9_10⟩, ⟨t9_7.edge, t9_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t6_7.edge t7_10.edge d7 (by decide), ⟨⟨t10_11.edge, t10_11⟩, ⟨t10_7.edge, t10_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_6.edge))), ⟨⟨t11_6.edge, t11_6⟩, ⟨t11_7.edge, t11_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_11.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue418 (active : Live h u v pc418) :
    ∃ F, Glued h pc418 u v F := by
  obtain ⟨f1,h1⟩ := rule rule002_1 (active 1 (by decide +kernel)) rfl
  obtain ⟨f6,h6⟩ := rule rule004_2 (active 6 (by decide +kernel)) rfl
  obtain ⟨f8,h8⟩ := rule rule005_2 (active 8 (by decide +kernel)) rfl
  obtain ⟨f10,h10⟩ := rule rule006_2 (active 10 (by decide +kernel)) rfl
  obtain ⟨f11,h11⟩ := rule rule007_1 (active 11 (by decide +kernel)) rfl
  have e6_3 : f6 3 = (f1 3) := (Frame.forced (side h6 false 1 2 3 rfl (by decide) (by decide) h6.source h6.target) (side h1 false 1 2 3 rfl (by decide) (by decide) h1.source h1.target)).trans rfl
  have e10_4 : f10 4 = (f1 3) := (Frame.forced (side h10 false 1 2 4 rfl (by decide) (by decide) h10.source h10.target) (side h1 false 1 2 3 rfl (by decide) (by decide) h1.source h1.target)).trans rfl
  have e10_3 : f10 3 = (f6 4) := (Frame.forced (side h10 false 1 4 3 rfl (by decide) (by decide) h10.source e10_4) (side h6 false 1 3 4 rfl (by decide) (by decide) h6.source e6_3)).trans rfl
  have e10_6 : f10 6 = (f6 5) := (Frame.forced (side h10 true 4 3 6 rfl (by decide) (by decide) e10_4 e10_3) (side h6 true 3 4 5 rfl (by decide) (by decide) e6_3 rfl)).trans rfl
  have e11_3 : f11 3 = (f8 3) := (Frame.forced (side h11 true 1 2 3 rfl (by decide) (by decide) h11.source h11.target) (side h8 true 1 2 3 rfl (by decide) (by decide) h8.source h8.target)).trans rfl
  have e11_4 : f11 4 = (f8 4) := (Frame.forced (side h11 false 3 1 4 rfl (by decide) (by decide) e11_3 h11.source) (side h8 false 3 1 4 rfl (by decide) (by decide) rfl h8.source)).trans rfl
  have e11_5 : f11 5 = (f8 5) := (Frame.forced (side h11 false 3 4 5 rfl (by decide) (by decide) e11_3 e11_4) (side h8 false 3 4 5 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have e11_6 : f11 6 = (f8 6) := (Frame.forced (side h11 false 3 5 6 rfl (by decide) (by decide) e11_3 e11_5) (side h8 false 3 5 6 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have d1 := interval h10 h6 3 4 e10_3 rfl 6 6 rfl rfl
  have d2 := interval h1 h1 3 3 rfl rfl 5 5 rfl rfl
  have d3 := interval h10 h10 5 5 rfl rfl 5 5 rfl rfl
  have d4 := interval h6 h6 5 5 rfl rfl 5 5 rfl rfl
  have d5 := interval h8 h1 1 1 h8.source h1.source 6 6 rfl rfl
  have d6 := interval h1 h1 2 2 h1.target h1.target 7 0 rfl rfl
  have d7 := interval h8 h8 3 3 rfl rfl 6 6 rfl rfl
  have d8 := interval h11 h8 4 4 e11_4 rfl 6 6 rfl rfl
  have d9 := interval h8 h8 5 5 rfl rfl 5 6 rfl rfl
  have d10 := interval h8 h8 6 6 rfl rfl 5 5 rfl rfl
  have d11 := interval h11 h11 7 7 rfl rfl 5 5 rfl rfl
  have t5_6 := transport h1 1 2 3 rfl (by decide) (by decide) h1.source h1.target rfl
  have t6_2 := transport h1 2 3 1 rfl (by decide) (by decide) h1.target rfl h1.source
  have t2_5 := transport h1 3 1 2 rfl (by decide) (by decide) rfl h1.source h1.target
  have t5_2 := transport h6 1 3 4 rfl (by decide) (by decide) h6.source e6_3 rfl
  have t2_4 := transport h6 3 5 4 rfl (by decide) (by decide) e6_3 rfl rfl
  have t2_1 := transport h6 3 4 1 rfl (by decide) (by decide) e6_3 rfl h6.source
  have t1_5 := transport h6 4 1 3 rfl (by decide) (by decide) rfl h6.source e6_3
  have t1_2 := transport h6 4 3 5 rfl (by decide) (by decide) rfl e6_3 rfl
  have t4_1 := transport h6 5 4 3 rfl (by decide) (by decide) rfl rfl e6_3
  have t5_8 := transport h8 1 4 3 rfl (by decide) (by decide) h8.source rfl rfl
  have t5_7 := transport h8 1 3 2 rfl (by decide) (by decide) h8.source rfl h8.target
  have t6_5 := transport h8 2 1 3 rfl (by decide) (by decide) h8.target h8.source rfl
  have t7_6 := transport h8 3 2 1 rfl (by decide) (by decide) rfl h8.target h8.source
  have t7_5 := transport h8 3 1 4 rfl (by decide) (by decide) rfl h8.source rfl
  have t7_8 := transport h8 3 4 5 rfl (by decide) (by decide) rfl rfl rfl
  have t7_9 := transport h8 3 5 6 rfl (by decide) (by decide) rfl rfl rfl
  have t8_9 := transport h8 4 5 3 rfl (by decide) (by decide) rfl rfl rfl
  have t8_7 := transport h8 4 3 1 rfl (by decide) (by decide) rfl rfl h8.source
  have t9_10 := transport h8 5 6 3 rfl (by decide) (by decide) rfl rfl rfl
  have t9_7 := transport h8 5 3 4 rfl (by decide) (by decide) rfl rfl rfl
  have t10_7 := transport h8 6 3 5 rfl (by decide) (by decide) rfl rfl rfl
  have t6_3 := transport h10 2 5 4 rfl (by decide) (by decide) h10.target rfl e10_4
  have t2_6 := transport h10 4 2 5 rfl (by decide) (by decide) e10_4 h10.target rfl
  have t2_3 := transport h10 4 5 6 rfl (by decide) (by decide) e10_4 rfl e10_6
  have t3_4 := transport h10 5 6 4 rfl (by decide) (by decide) rfl e10_6 e10_4
  have t3_2 := transport h10 5 4 2 rfl (by decide) (by decide) rfl e10_4 h10.target
  have t4_2 := transport h10 6 4 5 rfl (by decide) (by decide) e10_6 e10_4 rfl
  have t6_7 := transport h11 2 3 7 rfl (by decide) (by decide) h11.target e11_3 rfl
  have t7_11 := transport h11 3 7 2 rfl (by decide) (by decide) e11_3 rfl h11.target
  have t7_10 := transport h11 3 6 7 rfl (by decide) (by decide) e11_3 e11_6 rfl
  have t10_11 := transport h11 6 7 3 rfl (by decide) (by decide) e11_6 rfl e11_3
  have t11_6 := transport h11 7 2 3 rfl (by decide) (by decide) rfl h11.target e11_3
  have t11_7 := transport h11 7 3 6 rfl (by decide) (by decide) rfl e11_3 e11_6
  refine ⟨(fun i => ([u, (f6 4), (f1 3), (f10 5), (f6 5), u, v, (f8 3), (f8 4), (f8 5), (f8 6), (f11 7)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t6_2.edge t2_1.edge d2 (by decide), ⟨⟨t1_5.edge, t1_5⟩, ⟨t1_2.edge, t1_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t6_2.edge, ⟨⟨t2_1.edge, t2_1⟩, ⟨t2_5.edge, t2_5⟩, ⟨t2_6.edge, t2_6⟩, ⟨t2_3.edge, t2_3⟩, ⟨t2_4.edge, t2_4⟩, trivial⟩⟩,
    ⟨d3, one h t6_3.edge, ⟨⟨t3_4.edge, t3_4⟩, ⟨t3_2.edge, t3_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t6_3.edge t3_4.edge d3 (by decide), ⟨⟨t4_1.edge, t4_1⟩, ⟨t4_2.edge, t4_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t6_5.edge, ⟨⟨t5_8.edge, t5_8⟩, ⟨t5_7.edge, t5_7⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_2.edge, t5_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, .self 2, ⟨⟨t6_3.edge, t6_3⟩, ⟨t6_2.edge, t6_2⟩, ⟨t6_5.edge, t6_5⟩, ⟨t6_7.edge, t6_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t6_7.edge, ⟨⟨t7_11.edge, t7_11⟩, ⟨t7_6.edge, t7_6⟩, ⟨t7_5.edge, t7_5⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_10.edge, t7_10⟩, trivial⟩⟩,
    ⟨d8, two h t6_5.edge t5_8.edge d5 (by decide), ⟨⟨t8_9.edge, t8_9⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t6_7.edge t7_9.edge d7 (by decide), ⟨⟨t9_10.edge, t9_10⟩, ⟨t9_7.edge, t9_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t6_7.edge t7_10.edge d7 (by decide), ⟨⟨t10_11.edge, t10_11⟩, ⟨t10_7.edge, t10_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_6.edge))), ⟨⟨t11_6.edge, t11_6⟩, ⟨t11_7.edge, t11_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_11.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue419 (active : Live h u v pc419) :
    ∃ F, Glued h pc419 u v F := by
  obtain ⟨f5,h5⟩ := rule rule004_1 (active 5 (by decide +kernel)) rfl
  obtain ⟨f6,h6⟩ := rule rule004_2 (active 6 (by decide +kernel)) rfl
  obtain ⟨f8,h8⟩ := rule rule005_2 (active 8 (by decide +kernel)) rfl
  obtain ⟨f10,h10⟩ := rule rule006_2 (active 10 (by decide +kernel)) rfl
  obtain ⟨f11,h11⟩ := rule rule007_1 (active 11 (by decide +kernel)) rfl
  have e8_3 : f8 3 = (f5 3) := (Frame.forced (side h8 true 1 2 3 rfl (by decide) (by decide) h8.source h8.target) (side h5 true 1 2 3 rfl (by decide) (by decide) h5.source h5.target)).trans rfl
  have e11_3 : f11 3 = (f5 3) := (Frame.forced (side h11 true 1 2 3 rfl (by decide) (by decide) h11.source h11.target) (side h5 true 1 2 3 rfl (by decide) (by decide) h5.source h5.target)).trans rfl
  have e8_4 : f8 4 = (f5 4) := (Frame.forced (side h8 false 3 1 4 rfl (by decide) (by decide) e8_3 h8.source) (side h5 false 3 1 4 rfl (by decide) (by decide) rfl h5.source)).trans rfl
  have e11_4 : f11 4 = (f5 4) := (Frame.forced (side h11 false 3 1 4 rfl (by decide) (by decide) e11_3 h11.source) (side h5 false 3 1 4 rfl (by decide) (by decide) rfl h5.source)).trans rfl
  have e8_5 : f8 5 = (f5 5) := (Frame.forced (side h8 false 3 4 5 rfl (by decide) (by decide) e8_3 e8_4) (side h5 false 3 4 5 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have e11_5 : f11 5 = (f5 5) := (Frame.forced (side h11 false 3 4 5 rfl (by decide) (by decide) e11_3 e11_4) (side h5 false 3 4 5 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have e10_4 : f10 4 = (f6 3) := (Frame.forced (side h10 false 1 2 4 rfl (by decide) (by decide) h10.source h10.target) (side h6 false 1 2 3 rfl (by decide) (by decide) h6.source h6.target)).trans rfl
  have e10_3 : f10 3 = (f6 4) := (Frame.forced (side h10 false 1 4 3 rfl (by decide) (by decide) h10.source e10_4) (side h6 false 1 3 4 rfl (by decide) (by decide) h6.source rfl)).trans rfl
  have e10_6 : f10 6 = (f6 5) := (Frame.forced (side h10 true 4 3 6 rfl (by decide) (by decide) e10_4 e10_3) (side h6 true 3 4 5 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have e11_6 : f11 6 = (f8 6) := (Frame.forced (side h11 false 3 5 6 rfl (by decide) (by decide) e11_3 e11_5) (side h8 false 3 5 6 rfl (by decide) (by decide) e8_3 e8_5)).trans rfl
  have d1 := interval h10 h6 3 4 e10_3 rfl 6 6 rfl rfl
  have d2 := interval h6 h10 3 4 rfl e10_4 5 5 rfl rfl
  have d3 := interval h10 h10 5 5 rfl rfl 5 5 rfl rfl
  have d4 := interval h6 h6 5 5 rfl rfl 5 5 rfl rfl
  have d5 := interval h8 h5 1 1 h8.source h5.source 6 6 rfl rfl
  have d6 := interval h10 h5 2 2 h10.target h5.target 7 0 rfl rfl
  have d7 := interval h8 h5 3 3 e8_3 rfl 6 6 rfl rfl
  have d8 := interval h11 h5 4 4 e11_4 rfl 6 6 rfl rfl
  have d9 := interval h5 h5 5 5 rfl rfl 5 5 rfl rfl
  have d10 := interval h8 h8 6 6 rfl rfl 5 5 rfl rfl
  have d11 := interval h11 h11 7 7 rfl rfl 5 5 rfl rfl
  have t5_8 := transport h5 1 4 3 rfl (by decide) (by decide) h5.source rfl rfl
  have t5_7 := transport h5 1 3 2 rfl (by decide) (by decide) h5.source rfl h5.target
  have t6_5 := transport h5 2 1 3 rfl (by decide) (by decide) h5.target h5.source rfl
  have t7_6 := transport h5 3 2 1 rfl (by decide) (by decide) rfl h5.target h5.source
  have t7_5 := transport h5 3 1 4 rfl (by decide) (by decide) rfl h5.source rfl
  have t7_8 := transport h5 3 4 5 rfl (by decide) (by decide) rfl rfl rfl
  have t8_9 := transport h5 4 5 3 rfl (by decide) (by decide) rfl rfl rfl
  have t8_7 := transport h5 4 3 1 rfl (by decide) (by decide) rfl rfl h5.source
  have t9_7 := transport h5 5 3 4 rfl (by decide) (by decide) rfl rfl rfl
  have t5_6 := transport h6 1 2 3 rfl (by decide) (by decide) h6.source h6.target rfl
  have t5_2 := transport h6 1 3 4 rfl (by decide) (by decide) h6.source rfl rfl
  have t6_2 := transport h6 2 3 1 rfl (by decide) (by decide) h6.target rfl h6.source
  have t2_4 := transport h6 3 5 4 rfl (by decide) (by decide) rfl rfl rfl
  have t2_1 := transport h6 3 4 1 rfl (by decide) (by decide) rfl rfl h6.source
  have t2_5 := transport h6 3 1 2 rfl (by decide) (by decide) rfl h6.source h6.target
  have t1_5 := transport h6 4 1 3 rfl (by decide) (by decide) rfl h6.source rfl
  have t1_2 := transport h6 4 3 5 rfl (by decide) (by decide) rfl rfl rfl
  have t4_1 := transport h6 5 4 3 rfl (by decide) (by decide) rfl rfl rfl
  have t7_9 := transport h8 3 5 6 rfl (by decide) (by decide) e8_3 e8_5 rfl
  have t9_10 := transport h8 5 6 3 rfl (by decide) (by decide) e8_5 rfl e8_3
  have t10_7 := transport h8 6 3 5 rfl (by decide) (by decide) rfl e8_3 e8_5
  have t6_3 := transport h10 2 5 4 rfl (by decide) (by decide) h10.target rfl e10_4
  have t2_6 := transport h10 4 2 5 rfl (by decide) (by decide) e10_4 h10.target rfl
  have t2_3 := transport h10 4 5 6 rfl (by decide) (by decide) e10_4 rfl e10_6
  have t3_4 := transport h10 5 6 4 rfl (by decide) (by decide) rfl e10_6 e10_4
  have t3_2 := transport h10 5 4 2 rfl (by decide) (by decide) rfl e10_4 h10.target
  have t4_2 := transport h10 6 4 5 rfl (by decide) (by decide) e10_6 e10_4 rfl
  have t6_7 := transport h11 2 3 7 rfl (by decide) (by decide) h11.target e11_3 rfl
  have t7_11 := transport h11 3 7 2 rfl (by decide) (by decide) e11_3 rfl h11.target
  have t7_10 := transport h11 3 6 7 rfl (by decide) (by decide) e11_3 e11_6 rfl
  have t10_11 := transport h11 6 7 3 rfl (by decide) (by decide) e11_6 rfl e11_3
  have t11_6 := transport h11 7 2 3 rfl (by decide) (by decide) rfl h11.target e11_3
  have t11_7 := transport h11 7 3 6 rfl (by decide) (by decide) rfl e11_3 e11_6
  refine ⟨(fun i => ([u, (f6 4), (f6 3), (f10 5), (f6 5), u, v, (f5 3), (f5 4), (f5 5), (f8 6), (f11 7)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t6_2.edge t2_1.edge d2 (by decide), ⟨⟨t1_5.edge, t1_5⟩, ⟨t1_2.edge, t1_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t6_2.edge, ⟨⟨t2_1.edge, t2_1⟩, ⟨t2_5.edge, t2_5⟩, ⟨t2_6.edge, t2_6⟩, ⟨t2_3.edge, t2_3⟩, ⟨t2_4.edge, t2_4⟩, trivial⟩⟩,
    ⟨d3, one h t6_3.edge, ⟨⟨t3_4.edge, t3_4⟩, ⟨t3_2.edge, t3_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t6_3.edge t3_4.edge d3 (by decide), ⟨⟨t4_1.edge, t4_1⟩, ⟨t4_2.edge, t4_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t6_5.edge, ⟨⟨t5_8.edge, t5_8⟩, ⟨t5_7.edge, t5_7⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_2.edge, t5_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, .self 2, ⟨⟨t6_3.edge, t6_3⟩, ⟨t6_2.edge, t6_2⟩, ⟨t6_5.edge, t6_5⟩, ⟨t6_7.edge, t6_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t6_7.edge, ⟨⟨t7_11.edge, t7_11⟩, ⟨t7_6.edge, t7_6⟩, ⟨t7_5.edge, t7_5⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_10.edge, t7_10⟩, trivial⟩⟩,
    ⟨d8, two h t6_5.edge t5_8.edge d5 (by decide), ⟨⟨t8_9.edge, t8_9⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t6_7.edge t7_9.edge d7 (by decide), ⟨⟨t9_10.edge, t9_10⟩, ⟨t9_7.edge, t9_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t6_7.edge t7_10.edge d7 (by decide), ⟨⟨t10_11.edge, t10_11⟩, ⟨t10_7.edge, t10_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_6.edge))), ⟨⟨t11_6.edge, t11_6⟩, ⟨t11_7.edge, t11_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_11.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue436 (active : Live h u v pc436) :
    ∃ F, Glued h pc436 u v F := by
  obtain ⟨f2,h2⟩ := rule rule002_2 (active 2 (by decide +kernel)) rfl
  obtain ⟨f3,h3⟩ := rule rule003_1 (active 3 (by decide +kernel)) rfl
  obtain ⟨f5,h5⟩ := rule rule004_1 (active 5 (by decide +kernel)) rfl
  obtain ⟨f6,h6⟩ := rule rule004_2 (active 6 (by decide +kernel)) rfl
  obtain ⟨f12,h12⟩ := rule rule007_2 (active 12 (by decide +kernel)) rfl
  have e3_3 : f3 3 = (f2 3) := (Frame.forced (side h3 true 1 2 3 rfl (by decide) (by decide) h3.source h3.target) (side h2 true 1 2 3 rfl (by decide) (by decide) h2.source h2.target)).trans rfl
  have e5_3 : f5 3 = (f2 3) := (Frame.forced (side h5 true 1 2 3 rfl (by decide) (by decide) h5.source h5.target) (side h2 true 1 2 3 rfl (by decide) (by decide) h2.source h2.target)).trans rfl
  have e5_4 : f5 4 = (f3 4) := (Frame.forced (side h5 true 1 3 4 rfl (by decide) (by decide) h5.source e5_3) (side h3 true 1 3 4 rfl (by decide) (by decide) h3.source e3_3)).trans rfl
  have e12_3 : f12 3 = (f6 3) := (Frame.forced (side h12 false 1 2 3 rfl (by decide) (by decide) h12.source h12.target) (side h6 false 1 2 3 rfl (by decide) (by decide) h6.source h6.target)).trans rfl
  have e12_4 : f12 4 = (f6 4) := (Frame.forced (side h12 false 1 3 4 rfl (by decide) (by decide) h12.source e12_3) (side h6 false 1 3 4 rfl (by decide) (by decide) h6.source rfl)).trans rfl
  have e12_5 : f12 5 = (f6 5) := (Frame.forced (side h12 true 3 4 5 rfl (by decide) (by decide) e12_3 e12_4) (side h6 true 3 4 5 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have d1 := interval h2 h2 3 3 rfl rfl 5 5 rfl rfl
  have d2 := interval h3 h3 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h5 h5 5 5 rfl rfl 5 5 rfl rfl
  have d4 := interval h12 h2 1 1 h12.source h2.source 6 6 rfl rfl
  have d5 := interval h2 h2 2 2 h2.target h2.target 7 0 rfl rfl
  have d6 := interval h12 h6 3 3 e12_3 rfl 6 6 rfl rfl
  have d7 := interval h12 h6 4 4 e12_4 rfl 6 6 rfl rfl
  have d8 := interval h6 h6 5 5 rfl rfl 5 5 rfl rfl
  have d9 := interval h12 h12 6 6 rfl rfl 5 6 rfl rfl
  have d10 := interval h12 h12 7 7 rfl rfl 5 5 rfl rfl
  have t4_1 := transport h2 1 3 2 rfl (by decide) (by decide) h2.source rfl h2.target
  have t5_4 := transport h2 2 1 3 rfl (by decide) (by decide) h2.target h2.source rfl
  have t1_5 := transport h2 3 2 1 rfl (by decide) (by decide) rfl h2.target h2.source
  have t4_2 := transport h3 1 4 3 rfl (by decide) (by decide) h3.source rfl e3_3
  have t1_4 := transport h3 3 1 4 rfl (by decide) (by decide) e3_3 h3.source rfl
  have t2_1 := transport h3 4 3 1 rfl (by decide) (by decide) rfl e3_3 h3.source
  have t1_2 := transport h5 3 4 5 rfl (by decide) (by decide) e5_3 e5_4 rfl
  have t2_3 := transport h5 4 5 3 rfl (by decide) (by decide) e5_4 rfl e5_3
  have t3_1 := transport h5 5 3 4 rfl (by decide) (by decide) rfl e5_3 e5_4
  have t4_5 := transport h6 1 2 3 rfl (by decide) (by decide) h6.source h6.target rfl
  have t4_6 := transport h6 1 3 4 rfl (by decide) (by decide) h6.source rfl rfl
  have t5_6 := transport h6 2 3 1 rfl (by decide) (by decide) h6.target rfl h6.source
  have t6_8 := transport h6 3 5 4 rfl (by decide) (by decide) rfl rfl rfl
  have t6_7 := transport h6 3 4 1 rfl (by decide) (by decide) rfl rfl h6.source
  have t6_4 := transport h6 3 1 2 rfl (by decide) (by decide) rfl h6.source h6.target
  have t7_4 := transport h6 4 1 3 rfl (by decide) (by decide) rfl h6.source rfl
  have t7_6 := transport h6 4 3 5 rfl (by decide) (by decide) rfl rfl rfl
  have t8_7 := transport h6 5 4 3 rfl (by decide) (by decide) rfl rfl rfl
  have t5_10 := transport h12 2 7 3 rfl (by decide) (by decide) h12.target rfl e12_3
  have t6_10 := transport h12 3 7 6 rfl (by decide) (by decide) e12_3 rfl rfl
  have t6_9 := transport h12 3 6 5 rfl (by decide) (by decide) e12_3 rfl e12_5
  have t6_5 := transport h12 3 2 7 rfl (by decide) (by decide) e12_3 h12.target rfl
  have t8_6 := transport h12 5 3 6 rfl (by decide) (by decide) e12_5 e12_3 rfl
  have t9_8 := transport h12 6 5 3 rfl (by decide) (by decide) rfl e12_5 e12_3
  have t9_6 := transport h12 6 3 7 rfl (by decide) (by decide) rfl e12_3 rfl
  have t10_9 := transport h12 7 6 3 rfl (by decide) (by decide) rfl rfl e12_3
  have t10_6 := transport h12 7 3 2 rfl (by decide) (by decide) rfl e12_3 h12.target
  refine ⟨(fun i => ([u, (f2 3), (f3 4), (f5 5), u, v, (f6 3), (f6 4), (f6 5), (f12 6), (f12 7)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), ⟨⟨t1_5.edge, t1_5⟩, ⟨t1_4.edge, t1_4⟩, ⟨t1_2.edge, t1_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t5_4.edge t4_2.edge d4 (by decide), ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_1.edge, t2_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))) d1 (by decide), ⟨⟨t3_1.edge, t3_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t5_4.edge, ⟨⟨t4_2.edge, t4_2⟩, ⟨t4_1.edge, t4_1⟩, ⟨t4_5.edge, t4_5⟩, ⟨t4_6.edge, t4_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, .self 2, ⟨⟨t5_10.edge, t5_10⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_4.edge, t5_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t5_6.edge, ⟨⟨t6_10.edge, t6_10⟩, ⟨t6_9.edge, t6_9⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_7.edge, t6_7⟩, ⟨t6_4.edge, t6_4⟩, ⟨t6_5.edge, t6_5⟩, trivial⟩⟩,
    ⟨d7, two h t5_6.edge t6_7.edge d6 (by decide), ⟨⟨t7_4.edge, t7_4⟩, ⟨t7_6.edge, t7_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t5_6.edge t6_8.edge d6 (by decide), ⟨⟨t8_7.edge, t8_7⟩, ⟨t8_6.edge, t8_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t5_10.edge t10_9.edge d10 (by decide), ⟨⟨t9_8.edge, t9_8⟩, ⟨t9_6.edge, t9_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, one h t5_10.edge, ⟨⟨t10_9.edge, t10_9⟩, ⟨t10_6.edge, t10_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue444 (active : Live h u v pc444) :
    ∃ F, Glued h pc444 u v F := by
  obtain ⟨f2,h2⟩ := rule rule002_2 (active 2 (by decide +kernel)) rfl
  obtain ⟨f3,h3⟩ := rule rule003_1 (active 3 (by decide +kernel)) rfl
  obtain ⟨f5,h5⟩ := rule rule004_1 (active 5 (by decide +kernel)) rfl
  obtain ⟨f7,h7⟩ := rule rule005_1 (active 7 (by decide +kernel)) rfl
  obtain ⟨f12,h12⟩ := rule rule007_2 (active 12 (by decide +kernel)) rfl
  have e3_3 : f3 3 = (f2 3) := (Frame.forced (side h3 true 1 2 3 rfl (by decide) (by decide) h3.source h3.target) (side h2 true 1 2 3 rfl (by decide) (by decide) h2.source h2.target)).trans rfl
  have e5_3 : f5 3 = (f2 3) := (Frame.forced (side h5 true 1 2 3 rfl (by decide) (by decide) h5.source h5.target) (side h2 true 1 2 3 rfl (by decide) (by decide) h2.source h2.target)).trans rfl
  have e5_4 : f5 4 = (f3 4) := (Frame.forced (side h5 true 1 3 4 rfl (by decide) (by decide) h5.source e5_3) (side h3 true 1 3 4 rfl (by decide) (by decide) h3.source e3_3)).trans rfl
  have e12_3 : f12 3 = (f7 3) := (Frame.forced (side h12 false 1 2 3 rfl (by decide) (by decide) h12.source h12.target) (side h7 false 1 2 3 rfl (by decide) (by decide) h7.source h7.target)).trans rfl
  have e12_4 : f12 4 = (f7 4) := (Frame.forced (side h12 false 1 3 4 rfl (by decide) (by decide) h12.source e12_3) (side h7 false 1 3 4 rfl (by decide) (by decide) h7.source rfl)).trans rfl
  have e12_5 : f12 5 = (f7 5) := (Frame.forced (side h12 true 3 4 5 rfl (by decide) (by decide) e12_3 e12_4) (side h7 true 3 4 5 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have e12_6 : f12 6 = (f7 6) := (Frame.forced (side h12 false 5 3 6 rfl (by decide) (by decide) e12_5 e12_3) (side h7 false 5 3 6 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have d1 := interval h2 h2 3 3 rfl rfl 5 5 rfl rfl
  have d2 := interval h3 h3 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h5 h5 5 5 rfl rfl 5 5 rfl rfl
  have d4 := interval h7 h2 1 1 h7.source h2.source 6 6 rfl rfl
  have d5 := interval h2 h2 2 2 h2.target h2.target 7 0 rfl rfl
  have d6 := interval h7 h7 3 3 rfl rfl 6 6 rfl rfl
  have d7 := interval h12 h7 4 4 e12_4 rfl 6 6 rfl rfl
  have d8 := interval h7 h7 5 5 rfl rfl 5 6 rfl rfl
  have d9 := interval h7 h7 6 6 rfl rfl 5 5 rfl rfl
  have d10 := interval h12 h12 7 7 rfl rfl 5 5 rfl rfl
  have t4_1 := transport h2 1 3 2 rfl (by decide) (by decide) h2.source rfl h2.target
  have t5_4 := transport h2 2 1 3 rfl (by decide) (by decide) h2.target h2.source rfl
  have t1_5 := transport h2 3 2 1 rfl (by decide) (by decide) rfl h2.target h2.source
  have t4_2 := transport h3 1 4 3 rfl (by decide) (by decide) h3.source rfl e3_3
  have t1_4 := transport h3 3 1 4 rfl (by decide) (by decide) e3_3 h3.source rfl
  have t2_1 := transport h3 4 3 1 rfl (by decide) (by decide) rfl e3_3 h3.source
  have t1_2 := transport h5 3 4 5 rfl (by decide) (by decide) e5_3 e5_4 rfl
  have t2_3 := transport h5 4 5 3 rfl (by decide) (by decide) e5_4 rfl e5_3
  have t3_1 := transport h5 5 3 4 rfl (by decide) (by decide) rfl e5_3 e5_4
  have t4_5 := transport h7 1 2 3 rfl (by decide) (by decide) h7.source h7.target rfl
  have t4_6 := transport h7 1 3 4 rfl (by decide) (by decide) h7.source rfl rfl
  have t5_6 := transport h7 2 3 1 rfl (by decide) (by decide) h7.target rfl h7.source
  have t6_9 := transport h7 3 6 5 rfl (by decide) (by decide) rfl rfl rfl
  have t6_8 := transport h7 3 5 4 rfl (by decide) (by decide) rfl rfl rfl
  have t6_7 := transport h7 3 4 1 rfl (by decide) (by decide) rfl rfl h7.source
  have t6_4 := transport h7 3 1 2 rfl (by decide) (by decide) rfl h7.source h7.target
  have t7_4 := transport h7 4 1 3 rfl (by decide) (by decide) rfl h7.source rfl
  have t7_6 := transport h7 4 3 5 rfl (by decide) (by decide) rfl rfl rfl
  have t8_7 := transport h7 5 4 3 rfl (by decide) (by decide) rfl rfl rfl
  have t8_6 := transport h7 5 3 6 rfl (by decide) (by decide) rfl rfl rfl
  have t9_8 := transport h7 6 5 3 rfl (by decide) (by decide) rfl rfl rfl
  have t5_10 := transport h12 2 7 3 rfl (by decide) (by decide) h12.target rfl e12_3
  have t6_10 := transport h12 3 7 6 rfl (by decide) (by decide) e12_3 rfl e12_6
  have t6_5 := transport h12 3 2 7 rfl (by decide) (by decide) e12_3 h12.target rfl
  have t9_6 := transport h12 6 3 7 rfl (by decide) (by decide) e12_6 e12_3 rfl
  have t10_9 := transport h12 7 6 3 rfl (by decide) (by decide) rfl e12_6 e12_3
  have t10_6 := transport h12 7 3 2 rfl (by decide) (by decide) rfl e12_3 h12.target
  refine ⟨(fun i => ([u, (f2 3), (f3 4), (f5 5), u, v, (f7 3), (f7 4), (f7 5), (f7 6), (f12 7)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), ⟨⟨t1_5.edge, t1_5⟩, ⟨t1_4.edge, t1_4⟩, ⟨t1_2.edge, t1_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t5_4.edge t4_2.edge d4 (by decide), ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_1.edge, t2_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))) d1 (by decide), ⟨⟨t3_1.edge, t3_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t5_4.edge, ⟨⟨t4_2.edge, t4_2⟩, ⟨t4_1.edge, t4_1⟩, ⟨t4_5.edge, t4_5⟩, ⟨t4_6.edge, t4_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, .self 2, ⟨⟨t5_10.edge, t5_10⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_4.edge, t5_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t5_6.edge, ⟨⟨t6_10.edge, t6_10⟩, ⟨t6_9.edge, t6_9⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_7.edge, t6_7⟩, ⟨t6_4.edge, t6_4⟩, ⟨t6_5.edge, t6_5⟩, trivial⟩⟩,
    ⟨d7, two h t5_6.edge t6_7.edge d6 (by decide), ⟨⟨t7_4.edge, t7_4⟩, ⟨t7_6.edge, t7_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t5_6.edge t6_8.edge d6 (by decide), ⟨⟨t8_7.edge, t8_7⟩, ⟨t8_6.edge, t8_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t5_10.edge t10_9.edge d10 (by decide), ⟨⟨t9_8.edge, t9_8⟩, ⟨t9_6.edge, t9_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, one h t5_10.edge, ⟨⟨t10_9.edge, t10_9⟩, ⟨t10_6.edge, t10_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue448 (active : Live h u v pc448) :
    ∃ F, Glued h pc448 u v F := by
  obtain ⟨f2,h2⟩ := rule rule002_2 (active 2 (by decide +kernel)) rfl
  obtain ⟨f3,h3⟩ := rule rule003_1 (active 3 (by decide +kernel)) rfl
  obtain ⟨f6,h6⟩ := rule rule004_2 (active 6 (by decide +kernel)) rfl
  obtain ⟨f7,h7⟩ := rule rule005_1 (active 7 (by decide +kernel)) rfl
  obtain ⟨f12,h12⟩ := rule rule007_2 (active 12 (by decide +kernel)) rfl
  have e3_3 : f3 3 = (f2 3) := (Frame.forced (side h3 true 1 2 3 rfl (by decide) (by decide) h3.source h3.target) (side h2 true 1 2 3 rfl (by decide) (by decide) h2.source h2.target)).trans rfl
  have e7_3 : f7 3 = (f6 3) := (Frame.forced (side h7 false 1 2 3 rfl (by decide) (by decide) h7.source h7.target) (side h6 false 1 2 3 rfl (by decide) (by decide) h6.source h6.target)).trans rfl
  have e12_3 : f12 3 = (f6 3) := (Frame.forced (side h12 false 1 2 3 rfl (by decide) (by decide) h12.source h12.target) (side h6 false 1 2 3 rfl (by decide) (by decide) h6.source h6.target)).trans rfl
  have e7_4 : f7 4 = (f6 4) := (Frame.forced (side h7 false 1 3 4 rfl (by decide) (by decide) h7.source e7_3) (side h6 false 1 3 4 rfl (by decide) (by decide) h6.source rfl)).trans rfl
  have e12_4 : f12 4 = (f6 4) := (Frame.forced (side h12 false 1 3 4 rfl (by decide) (by decide) h12.source e12_3) (side h6 false 1 3 4 rfl (by decide) (by decide) h6.source rfl)).trans rfl
  have e7_5 : f7 5 = (f6 5) := (Frame.forced (side h7 true 3 4 5 rfl (by decide) (by decide) e7_3 e7_4) (side h6 true 3 4 5 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have e12_5 : f12 5 = (f6 5) := (Frame.forced (side h12 true 3 4 5 rfl (by decide) (by decide) e12_3 e12_4) (side h6 true 3 4 5 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have e12_6 : f12 6 = (f7 6) := (Frame.forced (side h12 true 3 5 6 rfl (by decide) (by decide) e12_3 e12_5) (side h7 true 3 5 6 rfl (by decide) (by decide) e7_3 e7_5)).trans rfl
  have d1 := interval h2 h2 3 3 rfl rfl 5 5 rfl rfl
  have d2 := interval h3 h3 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h7 h2 1 1 h7.source h2.source 6 6 rfl rfl
  have d4 := interval h2 h2 2 2 h2.target h2.target 7 0 rfl rfl
  have d5 := interval h7 h6 3 3 e7_3 rfl 6 6 rfl rfl
  have d6 := interval h12 h6 4 4 e12_4 rfl 6 6 rfl rfl
  have d7 := interval h6 h6 5 5 rfl rfl 5 5 rfl rfl
  have d8 := interval h7 h7 6 6 rfl rfl 5 5 rfl rfl
  have d9 := interval h12 h12 7 7 rfl rfl 5 5 rfl rfl
  have t3_1 := transport h2 1 3 2 rfl (by decide) (by decide) h2.source rfl h2.target
  have t4_3 := transport h2 2 1 3 rfl (by decide) (by decide) h2.target h2.source rfl
  have t1_4 := transport h2 3 2 1 rfl (by decide) (by decide) rfl h2.target h2.source
  have t3_2 := transport h3 1 4 3 rfl (by decide) (by decide) h3.source rfl e3_3
  have t1_3 := transport h3 3 1 4 rfl (by decide) (by decide) e3_3 h3.source rfl
  have t2_1 := transport h3 4 3 1 rfl (by decide) (by decide) rfl e3_3 h3.source
  have t3_4 := transport h6 1 2 3 rfl (by decide) (by decide) h6.source h6.target rfl
  have t3_5 := transport h6 1 3 4 rfl (by decide) (by decide) h6.source rfl rfl
  have t4_5 := transport h6 2 3 1 rfl (by decide) (by decide) h6.target rfl h6.source
  have t5_7 := transport h6 3 5 4 rfl (by decide) (by decide) rfl rfl rfl
  have t5_6 := transport h6 3 4 1 rfl (by decide) (by decide) rfl rfl h6.source
  have t5_3 := transport h6 3 1 2 rfl (by decide) (by decide) rfl h6.source h6.target
  have t6_3 := transport h6 4 1 3 rfl (by decide) (by decide) rfl h6.source rfl
  have t6_5 := transport h6 4 3 5 rfl (by decide) (by decide) rfl rfl rfl
  have t7_6 := transport h6 5 4 3 rfl (by decide) (by decide) rfl rfl rfl
  have t5_8 := transport h7 3 6 5 rfl (by decide) (by decide) e7_3 rfl e7_5
  have t7_5 := transport h7 5 3 6 rfl (by decide) (by decide) e7_5 e7_3 rfl
  have t8_7 := transport h7 6 5 3 rfl (by decide) (by decide) rfl e7_5 e7_3
  have t4_9 := transport h12 2 7 3 rfl (by decide) (by decide) h12.target rfl e12_3
  have t5_9 := transport h12 3 7 6 rfl (by decide) (by decide) e12_3 rfl e12_6
  have t5_4 := transport h12 3 2 7 rfl (by decide) (by decide) e12_3 h12.target rfl
  have t8_5 := transport h12 6 3 7 rfl (by decide) (by decide) e12_6 e12_3 rfl
  have t9_8 := transport h12 7 6 3 rfl (by decide) (by decide) rfl e12_6 e12_3
  have t9_5 := transport h12 7 3 2 rfl (by decide) (by decide) rfl e12_3 h12.target
  refine ⟨(fun i => ([u, (f2 3), (f3 4), u, v, (f6 3), (f6 4), (f6 5), (f7 6), (f12 7)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_4.edge))), ⟨⟨t1_4.edge, t1_4⟩, ⟨t1_3.edge, t1_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t4_3.edge t3_2.edge d3 (by decide), ⟨⟨t2_1.edge, t2_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t4_3.edge, ⟨⟨t3_2.edge, t3_2⟩, ⟨t3_1.edge, t3_1⟩, ⟨t3_4.edge, t3_4⟩, ⟨t3_5.edge, t3_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, .self 2, ⟨⟨t4_9.edge, t4_9⟩, ⟨t4_5.edge, t4_5⟩, ⟨t4_3.edge, t4_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t4_5.edge, ⟨⟨t5_9.edge, t5_9⟩, ⟨t5_8.edge, t5_8⟩, ⟨t5_7.edge, t5_7⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_3.edge, t5_3⟩, ⟨t5_4.edge, t5_4⟩, trivial⟩⟩,
    ⟨d6, two h t4_5.edge t5_6.edge d5 (by decide), ⟨⟨t6_3.edge, t6_3⟩, ⟨t6_5.edge, t6_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, two h t4_5.edge t5_7.edge d5 (by decide), ⟨⟨t7_6.edge, t7_6⟩, ⟨t7_5.edge, t7_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t4_9.edge t9_8.edge d9 (by decide), ⟨⟨t8_7.edge, t8_7⟩, ⟨t8_5.edge, t8_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, one h t4_9.edge, ⟨⟨t9_8.edge, t9_8⟩, ⟨t9_5.edge, t9_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_9.edge))), trivial⟩, trivial⟩⟩, trivial⟩

end DFlat.Rules.Propagation
