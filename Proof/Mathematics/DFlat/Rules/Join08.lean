import DFlat.Rules.Close

namespace DFlat.Rules.Propagation
open Plane Rotation
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
variable {n e f : Nat} {M : Plane.Rotation n e f}
    {u v : Fin (n+1)} (h : M.Triangulated)

theorem glue272 (active : Live h u v pc272) :
    ∃ F, Glued h pc272 u v F := by
  obtain ⟨f1,h1⟩ := rule rule002_1 (active 1 (by decide +kernel)) rfl
  obtain ⟨f2,h2⟩ := rule rule002_2 (active 2 (by decide +kernel)) rfl
  obtain ⟨f5,h5⟩ := rule rule004_1 (active 5 (by decide +kernel)) rfl
  obtain ⟨f6,h6⟩ := rule rule004_2 (active 6 (by decide +kernel)) rfl
  obtain ⟨f9,h9⟩ := rule rule006_1 (active 9 (by decide +kernel)) rfl
  have e6_3 : f6 3 = (f1 3) := (Frame.forced (side h6 false 1 2 3 rfl (by decide) (by decide) h6.source h6.target) (side h1 false 1 2 3 rfl (by decide) (by decide) h1.source h1.target)).trans rfl
  have e5_3 : f5 3 = (f2 3) := (Frame.forced (side h5 true 1 2 3 rfl (by decide) (by decide) h5.source h5.target) (side h2 true 1 2 3 rfl (by decide) (by decide) h2.source h2.target)).trans rfl
  have e9_4 : f9 4 = (f2 3) := (Frame.forced (side h9 true 1 2 4 rfl (by decide) (by decide) h9.source h9.target) (side h2 true 1 2 3 rfl (by decide) (by decide) h2.source h2.target)).trans rfl
  have e9_3 : f9 3 = (f5 4) := (Frame.forced (side h9 true 1 4 3 rfl (by decide) (by decide) h9.source e9_4) (side h5 true 1 3 4 rfl (by decide) (by decide) h5.source e5_3)).trans rfl
  have e9_6 : f9 6 = (f5 5) := (Frame.forced (side h9 false 4 3 6 rfl (by decide) (by decide) e9_4 e9_3) (side h5 false 3 4 5 rfl (by decide) (by decide) e5_3 rfl)).trans rfl
  have d1 := interval h1 h1 3 3 rfl rfl 5 5 rfl rfl
  have d2 := interval h6 h6 4 4 rfl rfl 5 6 rfl rfl
  have d3 := interval h6 h6 5 5 rfl rfl 5 5 rfl rfl
  have d4 := interval h9 h1 1 1 h9.source h1.source 6 6 rfl rfl
  have d5 := interval h1 h1 2 2 h1.target h1.target 7 0 rfl rfl
  have d6 := interval h9 h5 3 4 e9_3 rfl 6 6 rfl rfl
  have d7 := interval h2 h2 3 3 rfl rfl 5 5 rfl rfl
  have d8 := interval h9 h9 5 5 rfl rfl 5 5 rfl rfl
  have d9 := interval h5 h5 5 5 rfl rfl 5 5 rfl rfl
  have t4_5 := transport h1 1 2 3 rfl (by decide) (by decide) h1.source h1.target rfl
  have t5_1 := transport h1 2 3 1 rfl (by decide) (by decide) h1.target rfl h1.source
  have t1_4 := transport h1 3 1 2 rfl (by decide) (by decide) rfl h1.source h1.target
  have t4_7 := transport h2 1 3 2 rfl (by decide) (by decide) h2.source rfl h2.target
  have t5_4 := transport h2 2 1 3 rfl (by decide) (by decide) h2.target h2.source rfl
  have t7_5 := transport h2 3 2 1 rfl (by decide) (by decide) rfl h2.target h2.source
  have t4_6 := transport h5 1 4 3 rfl (by decide) (by decide) h5.source rfl e5_3
  have t7_4 := transport h5 3 1 4 rfl (by decide) (by decide) e5_3 h5.source rfl
  have t7_6 := transport h5 3 4 5 rfl (by decide) (by decide) e5_3 rfl rfl
  have t6_9 := transport h5 4 5 3 rfl (by decide) (by decide) rfl rfl e5_3
  have t6_7 := transport h5 4 3 1 rfl (by decide) (by decide) rfl e5_3 h5.source
  have t9_7 := transport h5 5 3 4 rfl (by decide) (by decide) rfl e5_3 rfl
  have t4_1 := transport h6 1 3 4 rfl (by decide) (by decide) h6.source e6_3 rfl
  have t1_3 := transport h6 3 5 4 rfl (by decide) (by decide) e6_3 rfl rfl
  have t1_2 := transport h6 3 4 1 rfl (by decide) (by decide) e6_3 rfl h6.source
  have t2_4 := transport h6 4 1 3 rfl (by decide) (by decide) rfl h6.source e6_3
  have t2_1 := transport h6 4 3 5 rfl (by decide) (by decide) rfl e6_3 rfl
  have t3_2 := transport h6 5 4 3 rfl (by decide) (by decide) rfl rfl e6_3
  have t5_7 := transport h9 2 4 5 rfl (by decide) (by decide) h9.target e9_4 rfl
  have t7_9 := transport h9 4 6 5 rfl (by decide) (by decide) e9_4 e9_6 rfl
  have t7_8 := transport h9 4 5 2 rfl (by decide) (by decide) e9_4 rfl h9.target
  have t8_5 := transport h9 5 2 4 rfl (by decide) (by decide) rfl h9.target e9_4
  have t8_7 := transport h9 5 4 6 rfl (by decide) (by decide) rfl e9_4 e9_6
  have t9_8 := transport h9 6 5 4 rfl (by decide) (by decide) e9_6 rfl e9_4
  refine ⟨(fun i => ([u, (f1 3), (f6 4), (f6 5), u, v, (f5 4), (f2 3), (f9 5), (f5 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h t5_1.edge, ⟨⟨t1_3.edge, t1_3⟩, ⟨t1_2.edge, t1_2⟩, ⟨t1_4.edge, t1_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t5_1.edge t1_2.edge d1 (by decide), ⟨⟨t2_4.edge, t2_4⟩, ⟨t2_1.edge, t2_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t5_1.edge t1_3.edge d1 (by decide), ⟨⟨t3_2.edge, t3_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t5_4.edge, ⟨⟨t4_6.edge, t4_6⟩, ⟨t4_7.edge, t4_7⟩, ⟨t4_5.edge, t4_5⟩, ⟨t4_1.edge, t4_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, .self 2, ⟨⟨t5_1.edge, t5_1⟩, ⟨t5_4.edge, t5_4⟩, ⟨t5_7.edge, t5_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, two h t5_4.edge t4_6.edge d4 (by decide), ⟨⟨t6_9.edge, t6_9⟩, ⟨t6_7.edge, t6_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t5_7.edge, ⟨⟨t7_5.edge, t7_5⟩, ⟨t7_4.edge, t7_4⟩, ⟨t7_6.edge, t7_6⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_8.edge, t7_8⟩, trivial⟩⟩,
    ⟨d8, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_5.edge))), ⟨⟨t8_5.edge, t8_5⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t5_7.edge t7_9.edge d7 (by decide), ⟨⟨t9_8.edge, t9_8⟩, ⟨t9_7.edge, t9_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_9.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue274 (active : Live h u v pc274) :
    ∃ F, Glued h pc274 u v F := by
  obtain ⟨f1,h1⟩ := rule rule002_1 (active 1 (by decide +kernel)) rfl
  obtain ⟨f4,h4⟩ := rule rule003_2 (active 4 (by decide +kernel)) rfl
  obtain ⟨f5,h5⟩ := rule rule004_1 (active 5 (by decide +kernel)) rfl
  obtain ⟨f6,h6⟩ := rule rule004_2 (active 6 (by decide +kernel)) rfl
  obtain ⟨f9,h9⟩ := rule rule006_1 (active 9 (by decide +kernel)) rfl
  have e4_3 : f4 3 = (f1 3) := (Frame.forced (side h4 false 1 2 3 rfl (by decide) (by decide) h4.source h4.target) (side h1 false 1 2 3 rfl (by decide) (by decide) h1.source h1.target)).trans rfl
  have e6_3 : f6 3 = (f1 3) := (Frame.forced (side h6 false 1 2 3 rfl (by decide) (by decide) h6.source h6.target) (side h1 false 1 2 3 rfl (by decide) (by decide) h1.source h1.target)).trans rfl
  have e6_4 : f6 4 = (f4 4) := (Frame.forced (side h6 false 1 3 4 rfl (by decide) (by decide) h6.source e6_3) (side h4 false 1 3 4 rfl (by decide) (by decide) h4.source e4_3)).trans rfl
  have e9_4 : f9 4 = (f5 3) := (Frame.forced (side h9 true 1 2 4 rfl (by decide) (by decide) h9.source h9.target) (side h5 true 1 2 3 rfl (by decide) (by decide) h5.source h5.target)).trans rfl
  have e9_3 : f9 3 = (f5 4) := (Frame.forced (side h9 false 4 1 3 rfl (by decide) (by decide) e9_4 h9.source) (side h5 false 3 1 4 rfl (by decide) (by decide) rfl h5.source)).trans rfl
  have e9_6 : f9 6 = (f5 5) := (Frame.forced (side h9 false 4 3 6 rfl (by decide) (by decide) e9_4 e9_3) (side h5 false 3 4 5 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have d1 := interval h1 h1 3 3 rfl rfl 5 5 rfl rfl
  have d2 := interval h4 h4 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h6 h6 5 5 rfl rfl 5 5 rfl rfl
  have d4 := interval h9 h1 1 1 h9.source h1.source 6 6 rfl rfl
  have d5 := interval h1 h1 2 2 h1.target h1.target 7 0 rfl rfl
  have d6 := interval h9 h5 3 4 e9_3 rfl 6 6 rfl rfl
  have d7 := interval h5 h9 3 4 rfl e9_4 5 5 rfl rfl
  have d8 := interval h9 h9 5 5 rfl rfl 5 5 rfl rfl
  have d9 := interval h5 h5 5 5 rfl rfl 5 5 rfl rfl
  have t4_5 := transport h1 1 2 3 rfl (by decide) (by decide) h1.source h1.target rfl
  have t5_1 := transport h1 2 3 1 rfl (by decide) (by decide) h1.target rfl h1.source
  have t1_4 := transport h1 3 1 2 rfl (by decide) (by decide) rfl h1.source h1.target
  have t4_1 := transport h4 1 3 4 rfl (by decide) (by decide) h4.source e4_3 rfl
  have t1_2 := transport h4 3 4 1 rfl (by decide) (by decide) e4_3 rfl h4.source
  have t2_4 := transport h4 4 1 3 rfl (by decide) (by decide) rfl h4.source e4_3
  have t4_6 := transport h5 1 4 3 rfl (by decide) (by decide) h5.source rfl rfl
  have t4_7 := transport h5 1 3 2 rfl (by decide) (by decide) h5.source rfl h5.target
  have t5_4 := transport h5 2 1 3 rfl (by decide) (by decide) h5.target h5.source rfl
  have t7_5 := transport h5 3 2 1 rfl (by decide) (by decide) rfl h5.target h5.source
  have t7_4 := transport h5 3 1 4 rfl (by decide) (by decide) rfl h5.source rfl
  have t7_6 := transport h5 3 4 5 rfl (by decide) (by decide) rfl rfl rfl
  have t6_9 := transport h5 4 5 3 rfl (by decide) (by decide) rfl rfl rfl
  have t6_7 := transport h5 4 3 1 rfl (by decide) (by decide) rfl rfl h5.source
  have t9_7 := transport h5 5 3 4 rfl (by decide) (by decide) rfl rfl rfl
  have t1_3 := transport h6 3 5 4 rfl (by decide) (by decide) e6_3 rfl e6_4
  have t2_1 := transport h6 4 3 5 rfl (by decide) (by decide) e6_4 e6_3 rfl
  have t3_2 := transport h6 5 4 3 rfl (by decide) (by decide) rfl e6_4 e6_3
  have t5_7 := transport h9 2 4 5 rfl (by decide) (by decide) h9.target e9_4 rfl
  have t7_9 := transport h9 4 6 5 rfl (by decide) (by decide) e9_4 e9_6 rfl
  have t7_8 := transport h9 4 5 2 rfl (by decide) (by decide) e9_4 rfl h9.target
  have t8_5 := transport h9 5 2 4 rfl (by decide) (by decide) rfl h9.target e9_4
  have t8_7 := transport h9 5 4 6 rfl (by decide) (by decide) rfl e9_4 e9_6
  have t9_8 := transport h9 6 5 4 rfl (by decide) (by decide) e9_6 rfl e9_4
  refine ⟨(fun i => ([u, (f1 3), (f4 4), (f6 5), u, v, (f5 4), (f5 3), (f9 5), (f5 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h t5_1.edge, ⟨⟨t1_3.edge, t1_3⟩, ⟨t1_2.edge, t1_2⟩, ⟨t1_4.edge, t1_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t5_1.edge t1_2.edge d1 (by decide), ⟨⟨t2_4.edge, t2_4⟩, ⟨t2_1.edge, t2_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t5_1.edge t1_3.edge d1 (by decide), ⟨⟨t3_2.edge, t3_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t5_4.edge, ⟨⟨t4_6.edge, t4_6⟩, ⟨t4_7.edge, t4_7⟩, ⟨t4_5.edge, t4_5⟩, ⟨t4_1.edge, t4_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, .self 2, ⟨⟨t5_1.edge, t5_1⟩, ⟨t5_4.edge, t5_4⟩, ⟨t5_7.edge, t5_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, two h t5_4.edge t4_6.edge d4 (by decide), ⟨⟨t6_9.edge, t6_9⟩, ⟨t6_7.edge, t6_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t5_7.edge, ⟨⟨t7_5.edge, t7_5⟩, ⟨t7_4.edge, t7_4⟩, ⟨t7_6.edge, t7_6⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_8.edge, t7_8⟩, trivial⟩⟩,
    ⟨d8, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_5.edge))), ⟨⟨t8_5.edge, t8_5⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t5_7.edge t7_9.edge d7 (by decide), ⟨⟨t9_8.edge, t9_8⟩, ⟨t9_7.edge, t9_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_9.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue275 (active : Live h u v pc275) :
    ∃ F, Glued h pc275 u v F := by
  obtain ⟨f2,h2⟩ := rule rule002_2 (active 2 (by decide +kernel)) rfl
  obtain ⟨f4,h4⟩ := rule rule003_2 (active 4 (by decide +kernel)) rfl
  obtain ⟨f5,h5⟩ := rule rule004_1 (active 5 (by decide +kernel)) rfl
  obtain ⟨f6,h6⟩ := rule rule004_2 (active 6 (by decide +kernel)) rfl
  obtain ⟨f9,h9⟩ := rule rule006_1 (active 9 (by decide +kernel)) rfl
  have e5_3 : f5 3 = (f2 3) := (Frame.forced (side h5 true 1 2 3 rfl (by decide) (by decide) h5.source h5.target) (side h2 true 1 2 3 rfl (by decide) (by decide) h2.source h2.target)).trans rfl
  have e9_4 : f9 4 = (f2 3) := (Frame.forced (side h9 true 1 2 4 rfl (by decide) (by decide) h9.source h9.target) (side h2 true 1 2 3 rfl (by decide) (by decide) h2.source h2.target)).trans rfl
  have e6_3 : f6 3 = (f4 3) := (Frame.forced (side h6 false 1 2 3 rfl (by decide) (by decide) h6.source h6.target) (side h4 false 1 2 3 rfl (by decide) (by decide) h4.source h4.target)).trans rfl
  have e6_4 : f6 4 = (f4 4) := (Frame.forced (side h6 false 1 3 4 rfl (by decide) (by decide) h6.source e6_3) (side h4 false 1 3 4 rfl (by decide) (by decide) h4.source rfl)).trans rfl
  have e9_3 : f9 3 = (f5 4) := (Frame.forced (side h9 true 1 4 3 rfl (by decide) (by decide) h9.source e9_4) (side h5 true 1 3 4 rfl (by decide) (by decide) h5.source e5_3)).trans rfl
  have e9_6 : f9 6 = (f5 5) := (Frame.forced (side h9 false 4 3 6 rfl (by decide) (by decide) e9_4 e9_3) (side h5 false 3 4 5 rfl (by decide) (by decide) e5_3 rfl)).trans rfl
  have d1 := interval h4 h4 3 3 rfl rfl 5 6 rfl rfl
  have d2 := interval h4 h4 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h6 h6 5 5 rfl rfl 5 5 rfl rfl
  have d4 := interval h9 h2 1 1 h9.source h2.source 6 6 rfl rfl
  have d5 := interval h2 h2 2 2 h2.target h2.target 7 0 rfl rfl
  have d6 := interval h9 h5 3 4 e9_3 rfl 6 6 rfl rfl
  have d7 := interval h2 h2 3 3 rfl rfl 5 5 rfl rfl
  have d8 := interval h9 h9 5 5 rfl rfl 5 5 rfl rfl
  have d9 := interval h5 h5 5 5 rfl rfl 5 5 rfl rfl
  have t4_7 := transport h2 1 3 2 rfl (by decide) (by decide) h2.source rfl h2.target
  have t5_4 := transport h2 2 1 3 rfl (by decide) (by decide) h2.target h2.source rfl
  have t7_5 := transport h2 3 2 1 rfl (by decide) (by decide) rfl h2.target h2.source
  have t4_5 := transport h4 1 2 3 rfl (by decide) (by decide) h4.source h4.target rfl
  have t4_1 := transport h4 1 3 4 rfl (by decide) (by decide) h4.source rfl rfl
  have t5_1 := transport h4 2 3 1 rfl (by decide) (by decide) h4.target rfl h4.source
  have t1_2 := transport h4 3 4 1 rfl (by decide) (by decide) rfl rfl h4.source
  have t1_4 := transport h4 3 1 2 rfl (by decide) (by decide) rfl h4.source h4.target
  have t2_4 := transport h4 4 1 3 rfl (by decide) (by decide) rfl h4.source rfl
  have t4_6 := transport h5 1 4 3 rfl (by decide) (by decide) h5.source rfl e5_3
  have t7_4 := transport h5 3 1 4 rfl (by decide) (by decide) e5_3 h5.source rfl
  have t7_6 := transport h5 3 4 5 rfl (by decide) (by decide) e5_3 rfl rfl
  have t6_9 := transport h5 4 5 3 rfl (by decide) (by decide) rfl rfl e5_3
  have t6_7 := transport h5 4 3 1 rfl (by decide) (by decide) rfl e5_3 h5.source
  have t9_7 := transport h5 5 3 4 rfl (by decide) (by decide) rfl e5_3 rfl
  have t1_3 := transport h6 3 5 4 rfl (by decide) (by decide) e6_3 rfl e6_4
  have t2_1 := transport h6 4 3 5 rfl (by decide) (by decide) e6_4 e6_3 rfl
  have t3_2 := transport h6 5 4 3 rfl (by decide) (by decide) rfl e6_4 e6_3
  have t5_7 := transport h9 2 4 5 rfl (by decide) (by decide) h9.target e9_4 rfl
  have t7_9 := transport h9 4 6 5 rfl (by decide) (by decide) e9_4 e9_6 rfl
  have t7_8 := transport h9 4 5 2 rfl (by decide) (by decide) e9_4 rfl h9.target
  have t8_5 := transport h9 5 2 4 rfl (by decide) (by decide) rfl h9.target e9_4
  have t8_7 := transport h9 5 4 6 rfl (by decide) (by decide) rfl e9_4 e9_6
  have t9_8 := transport h9 6 5 4 rfl (by decide) (by decide) e9_6 rfl e9_4
  refine ⟨(fun i => ([u, (f4 3), (f4 4), (f6 5), u, v, (f5 4), (f2 3), (f9 5), (f5 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h t5_1.edge, ⟨⟨t1_3.edge, t1_3⟩, ⟨t1_2.edge, t1_2⟩, ⟨t1_4.edge, t1_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t5_1.edge t1_2.edge d1 (by decide), ⟨⟨t2_4.edge, t2_4⟩, ⟨t2_1.edge, t2_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t5_1.edge t1_3.edge d1 (by decide), ⟨⟨t3_2.edge, t3_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t5_4.edge, ⟨⟨t4_6.edge, t4_6⟩, ⟨t4_7.edge, t4_7⟩, ⟨t4_5.edge, t4_5⟩, ⟨t4_1.edge, t4_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, .self 2, ⟨⟨t5_1.edge, t5_1⟩, ⟨t5_4.edge, t5_4⟩, ⟨t5_7.edge, t5_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, two h t5_4.edge t4_6.edge d4 (by decide), ⟨⟨t6_9.edge, t6_9⟩, ⟨t6_7.edge, t6_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t5_7.edge, ⟨⟨t7_5.edge, t7_5⟩, ⟨t7_4.edge, t7_4⟩, ⟨t7_6.edge, t7_6⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_8.edge, t7_8⟩, trivial⟩⟩,
    ⟨d8, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_5.edge))), ⟨⟨t8_5.edge, t8_5⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t5_7.edge t7_9.edge d7 (by decide), ⟨⟨t9_8.edge, t9_8⟩, ⟨t9_7.edge, t9_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_9.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue284 (active : Live h u v pc284) :
    ∃ F, Glued h pc284 u v F := by
  obtain ⟨f2,h2⟩ := rule rule002_2 (active 2 (by decide +kernel)) rfl
  obtain ⟨f4,h4⟩ := rule rule003_2 (active 4 (by decide +kernel)) rfl
  obtain ⟨f5,h5⟩ := rule rule004_1 (active 5 (by decide +kernel)) rfl
  obtain ⟨f7,h7⟩ := rule rule005_1 (active 7 (by decide +kernel)) rfl
  obtain ⟨f9,h9⟩ := rule rule006_1 (active 9 (by decide +kernel)) rfl
  have e5_3 : f5 3 = (f2 3) := (Frame.forced (side h5 true 1 2 3 rfl (by decide) (by decide) h5.source h5.target) (side h2 true 1 2 3 rfl (by decide) (by decide) h2.source h2.target)).trans rfl
  have e9_4 : f9 4 = (f2 3) := (Frame.forced (side h9 true 1 2 4 rfl (by decide) (by decide) h9.source h9.target) (side h2 true 1 2 3 rfl (by decide) (by decide) h2.source h2.target)).trans rfl
  have e7_3 : f7 3 = (f4 3) := (Frame.forced (side h7 false 1 2 3 rfl (by decide) (by decide) h7.source h7.target) (side h4 false 1 2 3 rfl (by decide) (by decide) h4.source h4.target)).trans rfl
  have e7_4 : f7 4 = (f4 4) := (Frame.forced (side h7 false 1 3 4 rfl (by decide) (by decide) h7.source e7_3) (side h4 false 1 3 4 rfl (by decide) (by decide) h4.source rfl)).trans rfl
  have e9_3 : f9 3 = (f5 4) := (Frame.forced (side h9 true 1 4 3 rfl (by decide) (by decide) h9.source e9_4) (side h5 true 1 3 4 rfl (by decide) (by decide) h5.source e5_3)).trans rfl
  have e9_6 : f9 6 = (f5 5) := (Frame.forced (side h9 false 4 3 6 rfl (by decide) (by decide) e9_4 e9_3) (side h5 false 3 4 5 rfl (by decide) (by decide) e5_3 rfl)).trans rfl
  have d1 := interval h7 h4 3 3 e7_3 rfl 6 6 rfl rfl
  have d2 := interval h4 h4 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h7 h7 5 5 rfl rfl 5 6 rfl rfl
  have d4 := interval h7 h7 6 6 rfl rfl 5 5 rfl rfl
  have d5 := interval h7 h2 1 1 h7.source h2.source 6 6 rfl rfl
  have d6 := interval h2 h2 2 2 h2.target h2.target 7 0 rfl rfl
  have d7 := interval h9 h5 3 4 e9_3 rfl 6 6 rfl rfl
  have d8 := interval h2 h2 3 3 rfl rfl 5 5 rfl rfl
  have d9 := interval h9 h9 5 5 rfl rfl 5 5 rfl rfl
  have d10 := interval h5 h5 5 5 rfl rfl 5 5 rfl rfl
  have t5_8 := transport h2 1 3 2 rfl (by decide) (by decide) h2.source rfl h2.target
  have t6_5 := transport h2 2 1 3 rfl (by decide) (by decide) h2.target h2.source rfl
  have t8_6 := transport h2 3 2 1 rfl (by decide) (by decide) rfl h2.target h2.source
  have t5_6 := transport h4 1 2 3 rfl (by decide) (by decide) h4.source h4.target rfl
  have t5_1 := transport h4 1 3 4 rfl (by decide) (by decide) h4.source rfl rfl
  have t6_1 := transport h4 2 3 1 rfl (by decide) (by decide) h4.target rfl h4.source
  have t1_2 := transport h4 3 4 1 rfl (by decide) (by decide) rfl rfl h4.source
  have t1_5 := transport h4 3 1 2 rfl (by decide) (by decide) rfl h4.source h4.target
  have t2_5 := transport h4 4 1 3 rfl (by decide) (by decide) rfl h4.source rfl
  have t5_7 := transport h5 1 4 3 rfl (by decide) (by decide) h5.source rfl e5_3
  have t8_5 := transport h5 3 1 4 rfl (by decide) (by decide) e5_3 h5.source rfl
  have t8_7 := transport h5 3 4 5 rfl (by decide) (by decide) e5_3 rfl rfl
  have t7_10 := transport h5 4 5 3 rfl (by decide) (by decide) rfl rfl e5_3
  have t7_8 := transport h5 4 3 1 rfl (by decide) (by decide) rfl e5_3 h5.source
  have t10_8 := transport h5 5 3 4 rfl (by decide) (by decide) rfl e5_3 rfl
  have t1_4 := transport h7 3 6 5 rfl (by decide) (by decide) e7_3 rfl rfl
  have t1_3 := transport h7 3 5 4 rfl (by decide) (by decide) e7_3 rfl e7_4
  have t2_1 := transport h7 4 3 5 rfl (by decide) (by decide) e7_4 e7_3 rfl
  have t3_2 := transport h7 5 4 3 rfl (by decide) (by decide) rfl e7_4 e7_3
  have t3_1 := transport h7 5 3 6 rfl (by decide) (by decide) rfl e7_3 rfl
  have t4_3 := transport h7 6 5 3 rfl (by decide) (by decide) rfl rfl e7_3
  have t6_8 := transport h9 2 4 5 rfl (by decide) (by decide) h9.target e9_4 rfl
  have t8_10 := transport h9 4 6 5 rfl (by decide) (by decide) e9_4 e9_6 rfl
  have t8_9 := transport h9 4 5 2 rfl (by decide) (by decide) e9_4 rfl h9.target
  have t9_6 := transport h9 5 2 4 rfl (by decide) (by decide) rfl h9.target e9_4
  have t9_8 := transport h9 5 4 6 rfl (by decide) (by decide) rfl e9_4 e9_6
  have t10_9 := transport h9 6 5 4 rfl (by decide) (by decide) e9_6 rfl e9_4
  refine ⟨(fun i => ([u, (f4 3), (f4 4), (f7 5), (f7 6), u, v, (f5 4), (f2 3), (f9 5), (f5 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h t6_1.edge, ⟨⟨t1_4.edge, t1_4⟩, ⟨t1_3.edge, t1_3⟩, ⟨t1_2.edge, t1_2⟩, ⟨t1_5.edge, t1_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t6_1.edge t1_2.edge d1 (by decide), ⟨⟨t2_5.edge, t2_5⟩, ⟨t2_1.edge, t2_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t6_1.edge t1_3.edge d1 (by decide), ⟨⟨t3_2.edge, t3_2⟩, ⟨t3_1.edge, t3_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t6_1.edge t1_4.edge d1 (by decide), ⟨⟨t4_3.edge, t4_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t6_5.edge, ⟨⟨t5_7.edge, t5_7⟩, ⟨t5_8.edge, t5_8⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_1.edge, t5_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, .self 2, ⟨⟨t6_1.edge, t6_1⟩, ⟨t6_5.edge, t6_5⟩, ⟨t6_8.edge, t6_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, two h t6_5.edge t5_7.edge d5 (by decide), ⟨⟨t7_10.edge, t7_10⟩, ⟨t7_8.edge, t7_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, one h t6_8.edge, ⟨⟨t8_6.edge, t8_6⟩, ⟨t8_5.edge, t8_5⟩, ⟨t8_7.edge, t8_7⟩, ⟨t8_10.edge, t8_10⟩, ⟨t8_9.edge, t8_9⟩, trivial⟩⟩,
    ⟨d9, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_6.edge))), ⟨⟨t9_6.edge, t9_6⟩, ⟨t9_8.edge, t9_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t6_8.edge t8_10.edge d8 (by decide), ⟨⟨t10_9.edge, t10_9⟩, ⟨t10_8.edge, t10_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue288 (active : Live h u v pc288) :
    ∃ F, Glued h pc288 u v F := by
  obtain ⟨f2,h2⟩ := rule rule002_2 (active 2 (by decide +kernel)) rfl
  obtain ⟨f4,h4⟩ := rule rule003_2 (active 4 (by decide +kernel)) rfl
  obtain ⟨f6,h6⟩ := rule rule004_2 (active 6 (by decide +kernel)) rfl
  obtain ⟨f7,h7⟩ := rule rule005_1 (active 7 (by decide +kernel)) rfl
  obtain ⟨f9,h9⟩ := rule rule006_1 (active 9 (by decide +kernel)) rfl
  have e9_4 : f9 4 = (f2 3) := (Frame.forced (side h9 true 1 2 4 rfl (by decide) (by decide) h9.source h9.target) (side h2 true 1 2 3 rfl (by decide) (by decide) h2.source h2.target)).trans rfl
  have e6_3 : f6 3 = (f4 3) := (Frame.forced (side h6 false 1 2 3 rfl (by decide) (by decide) h6.source h6.target) (side h4 false 1 2 3 rfl (by decide) (by decide) h4.source h4.target)).trans rfl
  have e7_3 : f7 3 = (f4 3) := (Frame.forced (side h7 false 1 2 3 rfl (by decide) (by decide) h7.source h7.target) (side h4 false 1 2 3 rfl (by decide) (by decide) h4.source h4.target)).trans rfl
  have e6_4 : f6 4 = (f4 4) := (Frame.forced (side h6 false 1 3 4 rfl (by decide) (by decide) h6.source e6_3) (side h4 false 1 3 4 rfl (by decide) (by decide) h4.source rfl)).trans rfl
  have e7_4 : f7 4 = (f4 4) := (Frame.forced (side h7 false 1 3 4 rfl (by decide) (by decide) h7.source e7_3) (side h4 false 1 3 4 rfl (by decide) (by decide) h4.source rfl)).trans rfl
  have e7_5 : f7 5 = (f6 5) := (Frame.forced (side h7 true 3 4 5 rfl (by decide) (by decide) e7_3 e7_4) (side h6 true 3 4 5 rfl (by decide) (by decide) e6_3 e6_4)).trans rfl
  have d1 := interval h7 h4 3 3 e7_3 rfl 6 6 rfl rfl
  have d2 := interval h4 h4 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h6 h6 5 5 rfl rfl 5 5 rfl rfl
  have d4 := interval h7 h7 6 6 rfl rfl 5 5 rfl rfl
  have d5 := interval h7 h2 1 1 h7.source h2.source 6 6 rfl rfl
  have d6 := interval h2 h2 2 2 h2.target h2.target 7 0 rfl rfl
  have d7 := interval h9 h9 3 3 rfl rfl 6 6 rfl rfl
  have d8 := interval h2 h2 3 3 rfl rfl 5 5 rfl rfl
  have d9 := interval h9 h9 5 5 rfl rfl 5 5 rfl rfl
  have d10 := interval h9 h9 6 6 rfl rfl 5 6 rfl rfl
  have t5_8 := transport h2 1 3 2 rfl (by decide) (by decide) h2.source rfl h2.target
  have t6_5 := transport h2 2 1 3 rfl (by decide) (by decide) h2.target h2.source rfl
  have t8_6 := transport h2 3 2 1 rfl (by decide) (by decide) rfl h2.target h2.source
  have t5_6 := transport h4 1 2 3 rfl (by decide) (by decide) h4.source h4.target rfl
  have t5_1 := transport h4 1 3 4 rfl (by decide) (by decide) h4.source rfl rfl
  have t6_1 := transport h4 2 3 1 rfl (by decide) (by decide) h4.target rfl h4.source
  have t1_2 := transport h4 3 4 1 rfl (by decide) (by decide) rfl rfl h4.source
  have t1_5 := transport h4 3 1 2 rfl (by decide) (by decide) rfl h4.source h4.target
  have t2_5 := transport h4 4 1 3 rfl (by decide) (by decide) rfl h4.source rfl
  have t1_3 := transport h6 3 5 4 rfl (by decide) (by decide) e6_3 rfl e6_4
  have t2_1 := transport h6 4 3 5 rfl (by decide) (by decide) e6_4 e6_3 rfl
  have t3_2 := transport h6 5 4 3 rfl (by decide) (by decide) rfl e6_4 e6_3
  have t1_4 := transport h7 3 6 5 rfl (by decide) (by decide) e7_3 rfl e7_5
  have t3_1 := transport h7 5 3 6 rfl (by decide) (by decide) e7_5 e7_3 rfl
  have t4_3 := transport h7 6 5 3 rfl (by decide) (by decide) rfl e7_5 e7_3
  have t5_7 := transport h9 1 3 4 rfl (by decide) (by decide) h9.source rfl e9_4
  have t6_8 := transport h9 2 4 5 rfl (by decide) (by decide) h9.target e9_4 rfl
  have t7_10 := transport h9 3 6 4 rfl (by decide) (by decide) rfl rfl e9_4
  have t7_8 := transport h9 3 4 1 rfl (by decide) (by decide) rfl e9_4 h9.source
  have t8_5 := transport h9 4 1 3 rfl (by decide) (by decide) e9_4 h9.source rfl
  have t8_7 := transport h9 4 3 6 rfl (by decide) (by decide) e9_4 rfl rfl
  have t8_10 := transport h9 4 6 5 rfl (by decide) (by decide) e9_4 rfl rfl
  have t8_9 := transport h9 4 5 2 rfl (by decide) (by decide) e9_4 rfl h9.target
  have t9_6 := transport h9 5 2 4 rfl (by decide) (by decide) rfl h9.target e9_4
  have t9_8 := transport h9 5 4 6 rfl (by decide) (by decide) rfl e9_4 rfl
  have t10_9 := transport h9 6 5 4 rfl (by decide) (by decide) rfl rfl e9_4
  have t10_8 := transport h9 6 4 3 rfl (by decide) (by decide) rfl e9_4 rfl
  refine ⟨(fun i => ([u, (f4 3), (f4 4), (f6 5), (f7 6), u, v, (f9 3), (f2 3), (f9 5), (f9 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h t6_1.edge, ⟨⟨t1_4.edge, t1_4⟩, ⟨t1_3.edge, t1_3⟩, ⟨t1_2.edge, t1_2⟩, ⟨t1_5.edge, t1_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t6_1.edge t1_2.edge d1 (by decide), ⟨⟨t2_5.edge, t2_5⟩, ⟨t2_1.edge, t2_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t6_1.edge t1_3.edge d1 (by decide), ⟨⟨t3_2.edge, t3_2⟩, ⟨t3_1.edge, t3_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t6_1.edge t1_4.edge d1 (by decide), ⟨⟨t4_3.edge, t4_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t6_5.edge, ⟨⟨t5_7.edge, t5_7⟩, ⟨t5_8.edge, t5_8⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_1.edge, t5_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, .self 2, ⟨⟨t6_1.edge, t6_1⟩, ⟨t6_5.edge, t6_5⟩, ⟨t6_8.edge, t6_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, two h t6_5.edge t5_7.edge d5 (by decide), ⟨⟨t7_10.edge, t7_10⟩, ⟨t7_8.edge, t7_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, one h t6_8.edge, ⟨⟨t8_6.edge, t8_6⟩, ⟨t8_5.edge, t8_5⟩, ⟨t8_7.edge, t8_7⟩, ⟨t8_10.edge, t8_10⟩, ⟨t8_9.edge, t8_9⟩, trivial⟩⟩,
    ⟨d9, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_6.edge))), ⟨⟨t9_6.edge, t9_6⟩, ⟨t9_8.edge, t9_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t6_8.edge t8_10.edge d8 (by decide), ⟨⟨t10_9.edge, t10_9⟩, ⟨t10_8.edge, t10_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue290 (active : Live h u v pc290) :
    ∃ F, Glued h pc290 u v F := by
  obtain ⟨f2,h2⟩ := rule rule002_2 (active 2 (by decide +kernel)) rfl
  obtain ⟨f5,h5⟩ := rule rule004_1 (active 5 (by decide +kernel)) rfl
  obtain ⟨f6,h6⟩ := rule rule004_2 (active 6 (by decide +kernel)) rfl
  obtain ⟨f7,h7⟩ := rule rule005_1 (active 7 (by decide +kernel)) rfl
  obtain ⟨f9,h9⟩ := rule rule006_1 (active 9 (by decide +kernel)) rfl
  have e5_3 : f5 3 = (f2 3) := (Frame.forced (side h5 true 1 2 3 rfl (by decide) (by decide) h5.source h5.target) (side h2 true 1 2 3 rfl (by decide) (by decide) h2.source h2.target)).trans rfl
  have e9_4 : f9 4 = (f2 3) := (Frame.forced (side h9 true 1 2 4 rfl (by decide) (by decide) h9.source h9.target) (side h2 true 1 2 3 rfl (by decide) (by decide) h2.source h2.target)).trans rfl
  have e9_3 : f9 3 = (f5 4) := (Frame.forced (side h9 true 1 4 3 rfl (by decide) (by decide) h9.source e9_4) (side h5 true 1 3 4 rfl (by decide) (by decide) h5.source e5_3)).trans rfl
  have e9_6 : f9 6 = (f5 5) := (Frame.forced (side h9 false 4 3 6 rfl (by decide) (by decide) e9_4 e9_3) (side h5 false 3 4 5 rfl (by decide) (by decide) e5_3 rfl)).trans rfl
  have e7_3 : f7 3 = (f6 3) := (Frame.forced (side h7 false 1 2 3 rfl (by decide) (by decide) h7.source h7.target) (side h6 false 1 2 3 rfl (by decide) (by decide) h6.source h6.target)).trans rfl
  have e7_4 : f7 4 = (f6 4) := (Frame.forced (side h7 false 1 3 4 rfl (by decide) (by decide) h7.source e7_3) (side h6 false 1 3 4 rfl (by decide) (by decide) h6.source rfl)).trans rfl
  have e7_5 : f7 5 = (f6 5) := (Frame.forced (side h7 true 3 4 5 rfl (by decide) (by decide) e7_3 e7_4) (side h6 true 3 4 5 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have d1 := interval h7 h6 3 3 e7_3 rfl 6 6 rfl rfl
  have d2 := interval h6 h6 4 4 rfl rfl 5 6 rfl rfl
  have d3 := interval h6 h6 5 5 rfl rfl 5 5 rfl rfl
  have d4 := interval h7 h7 6 6 rfl rfl 5 5 rfl rfl
  have d5 := interval h7 h2 1 1 h7.source h2.source 6 6 rfl rfl
  have d6 := interval h2 h2 2 2 h2.target h2.target 7 0 rfl rfl
  have d7 := interval h9 h5 3 4 e9_3 rfl 6 6 rfl rfl
  have d8 := interval h2 h2 3 3 rfl rfl 5 5 rfl rfl
  have d9 := interval h9 h9 5 5 rfl rfl 5 5 rfl rfl
  have d10 := interval h5 h5 5 5 rfl rfl 5 5 rfl rfl
  have t5_8 := transport h2 1 3 2 rfl (by decide) (by decide) h2.source rfl h2.target
  have t6_5 := transport h2 2 1 3 rfl (by decide) (by decide) h2.target h2.source rfl
  have t8_6 := transport h2 3 2 1 rfl (by decide) (by decide) rfl h2.target h2.source
  have t5_7 := transport h5 1 4 3 rfl (by decide) (by decide) h5.source rfl e5_3
  have t8_5 := transport h5 3 1 4 rfl (by decide) (by decide) e5_3 h5.source rfl
  have t8_7 := transport h5 3 4 5 rfl (by decide) (by decide) e5_3 rfl rfl
  have t7_10 := transport h5 4 5 3 rfl (by decide) (by decide) rfl rfl e5_3
  have t7_8 := transport h5 4 3 1 rfl (by decide) (by decide) rfl e5_3 h5.source
  have t10_8 := transport h5 5 3 4 rfl (by decide) (by decide) rfl e5_3 rfl
  have t5_6 := transport h6 1 2 3 rfl (by decide) (by decide) h6.source h6.target rfl
  have t5_1 := transport h6 1 3 4 rfl (by decide) (by decide) h6.source rfl rfl
  have t6_1 := transport h6 2 3 1 rfl (by decide) (by decide) h6.target rfl h6.source
  have t1_3 := transport h6 3 5 4 rfl (by decide) (by decide) rfl rfl rfl
  have t1_2 := transport h6 3 4 1 rfl (by decide) (by decide) rfl rfl h6.source
  have t1_5 := transport h6 3 1 2 rfl (by decide) (by decide) rfl h6.source h6.target
  have t2_5 := transport h6 4 1 3 rfl (by decide) (by decide) rfl h6.source rfl
  have t2_1 := transport h6 4 3 5 rfl (by decide) (by decide) rfl rfl rfl
  have t3_2 := transport h6 5 4 3 rfl (by decide) (by decide) rfl rfl rfl
  have t1_4 := transport h7 3 6 5 rfl (by decide) (by decide) e7_3 rfl e7_5
  have t3_1 := transport h7 5 3 6 rfl (by decide) (by decide) e7_5 e7_3 rfl
  have t4_3 := transport h7 6 5 3 rfl (by decide) (by decide) rfl e7_5 e7_3
  have t6_8 := transport h9 2 4 5 rfl (by decide) (by decide) h9.target e9_4 rfl
  have t8_10 := transport h9 4 6 5 rfl (by decide) (by decide) e9_4 e9_6 rfl
  have t8_9 := transport h9 4 5 2 rfl (by decide) (by decide) e9_4 rfl h9.target
  have t9_6 := transport h9 5 2 4 rfl (by decide) (by decide) rfl h9.target e9_4
  have t9_8 := transport h9 5 4 6 rfl (by decide) (by decide) rfl e9_4 e9_6
  have t10_9 := transport h9 6 5 4 rfl (by decide) (by decide) e9_6 rfl e9_4
  refine ⟨(fun i => ([u, (f6 3), (f6 4), (f6 5), (f7 6), u, v, (f5 4), (f2 3), (f9 5), (f5 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h t6_1.edge, ⟨⟨t1_4.edge, t1_4⟩, ⟨t1_3.edge, t1_3⟩, ⟨t1_2.edge, t1_2⟩, ⟨t1_5.edge, t1_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t6_1.edge t1_2.edge d1 (by decide), ⟨⟨t2_5.edge, t2_5⟩, ⟨t2_1.edge, t2_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t6_1.edge t1_3.edge d1 (by decide), ⟨⟨t3_2.edge, t3_2⟩, ⟨t3_1.edge, t3_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t6_1.edge t1_4.edge d1 (by decide), ⟨⟨t4_3.edge, t4_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t6_5.edge, ⟨⟨t5_7.edge, t5_7⟩, ⟨t5_8.edge, t5_8⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_1.edge, t5_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, .self 2, ⟨⟨t6_1.edge, t6_1⟩, ⟨t6_5.edge, t6_5⟩, ⟨t6_8.edge, t6_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, two h t6_5.edge t5_7.edge d5 (by decide), ⟨⟨t7_10.edge, t7_10⟩, ⟨t7_8.edge, t7_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, one h t6_8.edge, ⟨⟨t8_6.edge, t8_6⟩, ⟨t8_5.edge, t8_5⟩, ⟨t8_7.edge, t8_7⟩, ⟨t8_10.edge, t8_10⟩, ⟨t8_9.edge, t8_9⟩, trivial⟩⟩,
    ⟨d9, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_6.edge))), ⟨⟨t9_6.edge, t9_6⟩, ⟨t9_8.edge, t9_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t6_8.edge t8_10.edge d8 (by decide), ⟨⟨t10_9.edge, t10_9⟩, ⟨t10_8.edge, t10_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

end DFlat.Rules.Propagation
