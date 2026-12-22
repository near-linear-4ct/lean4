import DFlat.Rules.Close

namespace DFlat.Rules.Propagation
open Plane Rotation
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
variable {n e f : Nat} {M : Plane.Rotation n e f}
    {u v : Fin (n+1)} (h : M.Triangulated)

theorem glue139 (active : Live h u v pc139) (du : h.graph.degree u = 5) :
    ∃ F, Glued h pc139 u v F := by
  obtain ⟨f1,h1⟩ := rule rule002_1 (active 1 (by decide +kernel)) rfl
  obtain ⟨f2,h2⟩ := rule rule002_2 (active 2 (by decide +kernel)) rfl
  obtain ⟨f3,h3⟩ := rule rule003_1 (active 3 (by decide +kernel)) rfl
  obtain ⟨f5,h5⟩ := rule rule004_1 (active 5 (by decide +kernel)) rfl
  obtain ⟨f6,h6⟩ := rule rule004_2 (active 6 (by decide +kernel)) rfl
  have e6_3 : f6 3 = (f1 3) := (Frame.forced (side h6 false 1 2 3 rfl (by decide) (by decide) h6.source h6.target) (side h1 false 1 2 3 rfl (by decide) (by decide) h1.source h1.target)).trans rfl
  have e3_3 : f3 3 = (f2 3) := (Frame.forced (side h3 true 1 2 3 rfl (by decide) (by decide) h3.source h3.target) (side h2 true 1 2 3 rfl (by decide) (by decide) h2.source h2.target)).trans rfl
  have e5_3 : f5 3 = (f2 3) := (Frame.forced (side h5 true 1 2 3 rfl (by decide) (by decide) h5.source h5.target) (side h2 true 1 2 3 rfl (by decide) (by decide) h2.source h2.target)).trans rfl
  have e5_4 : f5 4 = (f3 4) := (Frame.forced (side h5 true 1 3 4 rfl (by decide) (by decide) h5.source e5_3) (side h3 true 1 3 4 rfl (by decide) (by decide) h3.source e3_3)).trans rfl
  have d1 := interval h2 h2 3 3 rfl rfl 5 5 rfl rfl
  have d2 := interval h3 h3 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h5 h5 5 5 rfl rfl 5 5 rfl rfl
  have d4 : 5 ≤ h.graph.degree u ∧ (5 = 0 ∨ h.graph.degree u ≤ 5) := by omega
  have d5 := interval h1 h1 2 2 h1.target h1.target 7 0 rfl rfl
  have d6 := interval h1 h1 3 3 rfl rfl 5 5 rfl rfl
  have d7 := interval h6 h6 4 4 rfl rfl 5 6 rfl rfl
  have d8 := interval h6 h6 5 5 rfl rfl 5 5 rfl rfl
  have t4_5 := transport h1 1 2 3 rfl (by decide) (by decide) h1.source h1.target rfl
  have t5_6 := transport h1 2 3 1 rfl (by decide) (by decide) h1.target rfl h1.source
  have t6_4 := transport h1 3 1 2 rfl (by decide) (by decide) rfl h1.source h1.target
  have t4_1 := transport h2 1 3 2 rfl (by decide) (by decide) h2.source rfl h2.target
  have t5_4 := transport h2 2 1 3 rfl (by decide) (by decide) h2.target h2.source rfl
  have t1_5 := transport h2 3 2 1 rfl (by decide) (by decide) rfl h2.target h2.source
  have t4_2 := transport h3 1 4 3 rfl (by decide) (by decide) h3.source rfl e3_3
  have t1_4 := transport h3 3 1 4 rfl (by decide) (by decide) e3_3 h3.source rfl
  have t2_1 := transport h3 4 3 1 rfl (by decide) (by decide) rfl e3_3 h3.source
  have t1_2 := transport h5 3 4 5 rfl (by decide) (by decide) e5_3 e5_4 rfl
  have t2_3 := transport h5 4 5 3 rfl (by decide) (by decide) e5_4 rfl e5_3
  have t3_1 := transport h5 5 3 4 rfl (by decide) (by decide) rfl e5_3 e5_4
  have t4_6 := transport h6 1 3 4 rfl (by decide) (by decide) h6.source e6_3 rfl
  have t6_8 := transport h6 3 5 4 rfl (by decide) (by decide) e6_3 rfl rfl
  have t6_7 := transport h6 3 4 1 rfl (by decide) (by decide) e6_3 rfl h6.source
  have t7_4 := transport h6 4 1 3 rfl (by decide) (by decide) rfl h6.source e6_3
  have t7_6 := transport h6 4 3 5 rfl (by decide) (by decide) rfl e6_3 rfl
  have t8_7 := transport h6 5 4 3 rfl (by decide) (by decide) rfl rfl e6_3
  have t4_7 := close5 h (show h.graph.degree u = 5 by omega) t4_2 t4_1 t4_5 t4_6
  refine ⟨(fun i => ([u, (f2 3), (f3 4), (f5 5), u, v, (f1 3), (f6 4), (f6 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), ⟨⟨t1_5.edge, t1_5⟩, ⟨t1_4.edge, t1_4⟩, ⟨t1_2.edge, t1_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t5_4.edge t4_2.edge d4 (by decide), ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_1.edge, t2_1⟩, ⟨(t4_7.rotate h).edge, (t4_7.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t4_7.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))) d1 (by decide), ⟨⟨t3_1.edge, t3_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t5_4.edge, ⟨⟨t4_2.edge, t4_2⟩, ⟨t4_1.edge, t4_1⟩, ⟨t4_5.edge, t4_5⟩, ⟨t4_6.edge, t4_6⟩, ⟨t4_7.edge, t4_7⟩, trivial⟩⟩,
    ⟨d5, .self 2, ⟨⟨t5_6.edge, t5_6⟩, ⟨t5_4.edge, t5_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t5_6.edge, ⟨⟨t6_8.edge, t6_8⟩, ⟨t6_7.edge, t6_7⟩, ⟨t6_4.edge, t6_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, two h t5_6.edge t6_7.edge d6 (by decide), ⟨⟨((t4_7.rotate h).rotate h).edge, ((t4_7.rotate h).rotate h)⟩, ⟨t7_4.edge, t7_4⟩, ⟨t7_6.edge, t7_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t5_6.edge t6_8.edge d6 (by decide), ⟨⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_8.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue143 (active : Live h u v pc143) :
    ∃ F, Glued h pc143 u v F := by
  obtain ⟨f0,h0⟩ := rule rule001 (active 0 (by decide +kernel)) rfl
  obtain ⟨f4,h4⟩ := rule rule003_2 (active 4 (by decide +kernel)) rfl
  obtain ⟨f5,h5⟩ := rule rule004_1 (active 5 (by decide +kernel)) rfl
  obtain ⟨f6,h6⟩ := rule rule004_2 (active 6 (by decide +kernel)) rfl
  have e6_3 : f6 3 = (f4 3) := (Frame.forced (side h6 false 1 2 3 rfl (by decide) (by decide) h6.source h6.target) (side h4 false 1 2 3 rfl (by decide) (by decide) h4.source h4.target)).trans rfl
  have e6_4 : f6 4 = (f4 4) := (Frame.forced (side h6 false 1 3 4 rfl (by decide) (by decide) h6.source e6_3) (side h4 false 1 3 4 rfl (by decide) (by decide) h4.source rfl)).trans rfl
  have d1 := interval h5 h5 3 3 rfl rfl 5 6 rfl rfl
  have d2 := interval h5 h5 4 4 rfl rfl 5 6 rfl rfl
  have d3 := interval h5 h5 5 5 rfl rfl 5 5 rfl rfl
  have d4 := interval h0 h0 1 1 h0.source h0.source 5 5 rfl rfl
  have d5 := interval h5 h0 2 2 h5.target h0.target 6 0 rfl rfl
  have d6 := interval h4 h4 3 3 rfl rfl 5 6 rfl rfl
  have d7 := interval h4 h4 4 4 rfl rfl 5 5 rfl rfl
  have d8 := interval h6 h6 5 5 rfl rfl 5 5 rfl rfl
  have t4_5 := transport h4 1 2 3 rfl (by decide) (by decide) h4.source h4.target rfl
  have t4_6 := transport h4 1 3 4 rfl (by decide) (by decide) h4.source rfl rfl
  have t5_6 := transport h4 2 3 1 rfl (by decide) (by decide) h4.target rfl h4.source
  have t6_7 := transport h4 3 4 1 rfl (by decide) (by decide) rfl rfl h4.source
  have t6_4 := transport h4 3 1 2 rfl (by decide) (by decide) rfl h4.source h4.target
  have t7_4 := transport h4 4 1 3 rfl (by decide) (by decide) rfl h4.source rfl
  have t4_2 := transport h5 1 4 3 rfl (by decide) (by decide) h5.source rfl rfl
  have t4_1 := transport h5 1 3 2 rfl (by decide) (by decide) h5.source rfl h5.target
  have t5_4 := transport h5 2 1 3 rfl (by decide) (by decide) h5.target h5.source rfl
  have t1_5 := transport h5 3 2 1 rfl (by decide) (by decide) rfl h5.target h5.source
  have t1_4 := transport h5 3 1 4 rfl (by decide) (by decide) rfl h5.source rfl
  have t1_2 := transport h5 3 4 5 rfl (by decide) (by decide) rfl rfl rfl
  have t2_3 := transport h5 4 5 3 rfl (by decide) (by decide) rfl rfl rfl
  have t2_1 := transport h5 4 3 1 rfl (by decide) (by decide) rfl rfl h5.source
  have t3_1 := transport h5 5 3 4 rfl (by decide) (by decide) rfl rfl rfl
  have t6_8 := transport h6 3 5 4 rfl (by decide) (by decide) e6_3 rfl e6_4
  have t7_6 := transport h6 4 3 5 rfl (by decide) (by decide) e6_4 e6_3 rfl
  have t8_7 := transport h6 5 4 3 rfl (by decide) (by decide) rfl e6_4 e6_3
  have t4_7 := close5 h (show h.graph.degree u = 5 by omega) t4_2 t4_1 t4_5 t4_6
  refine ⟨(fun i => ([u, (f5 3), (f5 4), (f5 5), u, v, (f4 3), (f4 4), (f6 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), ⟨⟨t1_5.edge, t1_5⟩, ⟨t1_4.edge, t1_4⟩, ⟨t1_2.edge, t1_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t5_4.edge t4_2.edge d4 (by decide), ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_1.edge, t2_1⟩, ⟨(t4_7.rotate h).edge, (t4_7.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t4_7.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))) d1 (by decide), ⟨⟨t3_1.edge, t3_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t5_4.edge, ⟨⟨t4_2.edge, t4_2⟩, ⟨t4_1.edge, t4_1⟩, ⟨t4_5.edge, t4_5⟩, ⟨t4_6.edge, t4_6⟩, ⟨t4_7.edge, t4_7⟩, trivial⟩⟩,
    ⟨d5, .self 2, ⟨⟨t5_6.edge, t5_6⟩, ⟨t5_4.edge, t5_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t5_6.edge, ⟨⟨t6_8.edge, t6_8⟩, ⟨t6_7.edge, t6_7⟩, ⟨t6_4.edge, t6_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, two h t5_6.edge t6_7.edge d6 (by decide), ⟨⟨((t4_7.rotate h).rotate h).edge, ((t4_7.rotate h).rotate h)⟩, ⟨t7_4.edge, t7_4⟩, ⟨t7_6.edge, t7_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t5_6.edge t6_8.edge d6 (by decide), ⟨⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_8.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue150 (active : Live h u v pc150) (du : h.graph.degree u = 6) :
    ∃ F, Glued h pc150 u v F := by
  obtain ⟨f1,h1⟩ := rule rule002_1 (active 1 (by decide +kernel)) rfl
  obtain ⟨f2,h2⟩ := rule rule002_2 (active 2 (by decide +kernel)) rfl
  obtain ⟨f4,h4⟩ := rule rule003_2 (active 4 (by decide +kernel)) rfl
  obtain ⟨f5,h5⟩ := rule rule004_1 (active 5 (by decide +kernel)) rfl
  obtain ⟨f6,h6⟩ := rule rule004_2 (active 6 (by decide +kernel)) rfl
  have e4_3 : f4 3 = (f1 3) := (Frame.forced (side h4 false 1 2 3 rfl (by decide) (by decide) h4.source h4.target) (side h1 false 1 2 3 rfl (by decide) (by decide) h1.source h1.target)).trans rfl
  have e6_3 : f6 3 = (f1 3) := (Frame.forced (side h6 false 1 2 3 rfl (by decide) (by decide) h6.source h6.target) (side h1 false 1 2 3 rfl (by decide) (by decide) h1.source h1.target)).trans rfl
  have e5_3 : f5 3 = (f2 3) := (Frame.forced (side h5 true 1 2 3 rfl (by decide) (by decide) h5.source h5.target) (side h2 true 1 2 3 rfl (by decide) (by decide) h2.source h2.target)).trans rfl
  have e6_4 : f6 4 = (f4 4) := (Frame.forced (side h6 false 1 3 4 rfl (by decide) (by decide) h6.source e6_3) (side h4 false 1 3 4 rfl (by decide) (by decide) h4.source e4_3)).trans rfl
  have d1 := interval h2 h2 3 3 rfl rfl 5 5 rfl rfl
  have d2 := interval h5 h5 4 4 rfl rfl 5 6 rfl rfl
  have d3 := interval h5 h5 5 5 rfl rfl 5 5 rfl rfl
  have d4 : 6 ≤ h.graph.degree u ∧ (6 = 0 ∨ h.graph.degree u ≤ 6) := by omega
  have d5 := interval h1 h1 2 2 h1.target h1.target 7 0 rfl rfl
  have d6 := interval h1 h1 3 3 rfl rfl 5 5 rfl rfl
  have d7 := interval h4 h4 4 4 rfl rfl 5 5 rfl rfl
  have d8 := interval h6 h6 5 5 rfl rfl 5 5 rfl rfl
  have t4_5 := transport h1 1 2 3 rfl (by decide) (by decide) h1.source h1.target rfl
  have t5_6 := transport h1 2 3 1 rfl (by decide) (by decide) h1.target rfl h1.source
  have t6_4 := transport h1 3 1 2 rfl (by decide) (by decide) rfl h1.source h1.target
  have t4_1 := transport h2 1 3 2 rfl (by decide) (by decide) h2.source rfl h2.target
  have t5_4 := transport h2 2 1 3 rfl (by decide) (by decide) h2.target h2.source rfl
  have t1_5 := transport h2 3 2 1 rfl (by decide) (by decide) rfl h2.target h2.source
  have t4_6 := transport h4 1 3 4 rfl (by decide) (by decide) h4.source e4_3 rfl
  have t6_7 := transport h4 3 4 1 rfl (by decide) (by decide) e4_3 rfl h4.source
  have t7_4 := transport h4 4 1 3 rfl (by decide) (by decide) rfl h4.source e4_3
  have t4_2 := transport h5 1 4 3 rfl (by decide) (by decide) h5.source rfl e5_3
  have t1_4 := transport h5 3 1 4 rfl (by decide) (by decide) e5_3 h5.source rfl
  have t1_2 := transport h5 3 4 5 rfl (by decide) (by decide) e5_3 rfl rfl
  have t2_3 := transport h5 4 5 3 rfl (by decide) (by decide) rfl rfl e5_3
  have t2_1 := transport h5 4 3 1 rfl (by decide) (by decide) rfl e5_3 h5.source
  have t3_1 := transport h5 5 3 4 rfl (by decide) (by decide) rfl e5_3 rfl
  have t6_8 := transport h6 3 5 4 rfl (by decide) (by decide) e6_3 rfl e6_4
  have t7_6 := transport h6 4 3 5 rfl (by decide) (by decide) e6_4 e6_3 rfl
  have t8_7 := transport h6 5 4 3 rfl (by decide) (by decide) rfl e6_4 e6_3
  refine ⟨(fun i => ([u, (f2 3), (f5 4), (f5 5), u, v, (f1 3), (f4 4), (f6 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), ⟨⟨t1_5.edge, t1_5⟩, ⟨t1_4.edge, t1_4⟩, ⟨t1_2.edge, t1_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t5_4.edge t4_2.edge d4 (by decide), ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_1.edge, t2_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))) d1 (by decide), ⟨⟨t3_1.edge, t3_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t5_4.edge, ⟨⟨t4_2.edge, t4_2⟩, ⟨t4_1.edge, t4_1⟩, ⟨t4_5.edge, t4_5⟩, ⟨t4_6.edge, t4_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, .self 2, ⟨⟨t5_6.edge, t5_6⟩, ⟨t5_4.edge, t5_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t5_6.edge, ⟨⟨t6_8.edge, t6_8⟩, ⟨t6_7.edge, t6_7⟩, ⟨t6_4.edge, t6_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, two h t5_6.edge t6_7.edge d6 (by decide), ⟨⟨t7_4.edge, t7_4⟩, ⟨t7_6.edge, t7_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t5_6.edge t6_8.edge d6 (by decide), ⟨⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_8.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue151 (active : Live h u v pc151) (du : h.graph.degree u = 5) :
    ∃ F, Glued h pc151 u v F := by
  obtain ⟨f1,h1⟩ := rule rule002_1 (active 1 (by decide +kernel)) rfl
  obtain ⟨f2,h2⟩ := rule rule002_2 (active 2 (by decide +kernel)) rfl
  obtain ⟨f4,h4⟩ := rule rule003_2 (active 4 (by decide +kernel)) rfl
  obtain ⟨f5,h5⟩ := rule rule004_1 (active 5 (by decide +kernel)) rfl
  obtain ⟨f6,h6⟩ := rule rule004_2 (active 6 (by decide +kernel)) rfl
  have e4_3 : f4 3 = (f1 3) := (Frame.forced (side h4 false 1 2 3 rfl (by decide) (by decide) h4.source h4.target) (side h1 false 1 2 3 rfl (by decide) (by decide) h1.source h1.target)).trans rfl
  have e6_3 : f6 3 = (f1 3) := (Frame.forced (side h6 false 1 2 3 rfl (by decide) (by decide) h6.source h6.target) (side h1 false 1 2 3 rfl (by decide) (by decide) h1.source h1.target)).trans rfl
  have e5_3 : f5 3 = (f2 3) := (Frame.forced (side h5 true 1 2 3 rfl (by decide) (by decide) h5.source h5.target) (side h2 true 1 2 3 rfl (by decide) (by decide) h2.source h2.target)).trans rfl
  have e6_4 : f6 4 = (f4 4) := (Frame.forced (side h6 false 1 3 4 rfl (by decide) (by decide) h6.source e6_3) (side h4 false 1 3 4 rfl (by decide) (by decide) h4.source e4_3)).trans rfl
  have d1 := interval h2 h2 3 3 rfl rfl 5 5 rfl rfl
  have d2 := interval h5 h5 4 4 rfl rfl 5 6 rfl rfl
  have d3 := interval h5 h5 5 5 rfl rfl 5 5 rfl rfl
  have d4 : 5 ≤ h.graph.degree u ∧ (5 = 0 ∨ h.graph.degree u ≤ 5) := by omega
  have d5 := interval h1 h1 2 2 h1.target h1.target 7 0 rfl rfl
  have d6 := interval h1 h1 3 3 rfl rfl 5 5 rfl rfl
  have d7 := interval h4 h4 4 4 rfl rfl 5 5 rfl rfl
  have d8 := interval h6 h6 5 5 rfl rfl 5 5 rfl rfl
  have t4_5 := transport h1 1 2 3 rfl (by decide) (by decide) h1.source h1.target rfl
  have t5_6 := transport h1 2 3 1 rfl (by decide) (by decide) h1.target rfl h1.source
  have t6_4 := transport h1 3 1 2 rfl (by decide) (by decide) rfl h1.source h1.target
  have t4_1 := transport h2 1 3 2 rfl (by decide) (by decide) h2.source rfl h2.target
  have t5_4 := transport h2 2 1 3 rfl (by decide) (by decide) h2.target h2.source rfl
  have t1_5 := transport h2 3 2 1 rfl (by decide) (by decide) rfl h2.target h2.source
  have t4_6 := transport h4 1 3 4 rfl (by decide) (by decide) h4.source e4_3 rfl
  have t6_7 := transport h4 3 4 1 rfl (by decide) (by decide) e4_3 rfl h4.source
  have t7_4 := transport h4 4 1 3 rfl (by decide) (by decide) rfl h4.source e4_3
  have t4_2 := transport h5 1 4 3 rfl (by decide) (by decide) h5.source rfl e5_3
  have t1_4 := transport h5 3 1 4 rfl (by decide) (by decide) e5_3 h5.source rfl
  have t1_2 := transport h5 3 4 5 rfl (by decide) (by decide) e5_3 rfl rfl
  have t2_3 := transport h5 4 5 3 rfl (by decide) (by decide) rfl rfl e5_3
  have t2_1 := transport h5 4 3 1 rfl (by decide) (by decide) rfl e5_3 h5.source
  have t3_1 := transport h5 5 3 4 rfl (by decide) (by decide) rfl e5_3 rfl
  have t6_8 := transport h6 3 5 4 rfl (by decide) (by decide) e6_3 rfl e6_4
  have t7_6 := transport h6 4 3 5 rfl (by decide) (by decide) e6_4 e6_3 rfl
  have t8_7 := transport h6 5 4 3 rfl (by decide) (by decide) rfl e6_4 e6_3
  have t4_7 := close5 h (show h.graph.degree u = 5 by omega) t4_2 t4_1 t4_5 t4_6
  refine ⟨(fun i => ([u, (f2 3), (f5 4), (f5 5), u, v, (f1 3), (f4 4), (f6 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), ⟨⟨t1_5.edge, t1_5⟩, ⟨t1_4.edge, t1_4⟩, ⟨t1_2.edge, t1_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t5_4.edge t4_2.edge d4 (by decide), ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_1.edge, t2_1⟩, ⟨(t4_7.rotate h).edge, (t4_7.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t4_7.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))) d1 (by decide), ⟨⟨t3_1.edge, t3_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t5_4.edge, ⟨⟨t4_2.edge, t4_2⟩, ⟨t4_1.edge, t4_1⟩, ⟨t4_5.edge, t4_5⟩, ⟨t4_6.edge, t4_6⟩, ⟨t4_7.edge, t4_7⟩, trivial⟩⟩,
    ⟨d5, .self 2, ⟨⟨t5_6.edge, t5_6⟩, ⟨t5_4.edge, t5_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t5_6.edge, ⟨⟨t6_8.edge, t6_8⟩, ⟨t6_7.edge, t6_7⟩, ⟨t6_4.edge, t6_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, two h t5_6.edge t6_7.edge d6 (by decide), ⟨⟨((t4_7.rotate h).rotate h).edge, ((t4_7.rotate h).rotate h)⟩, ⟨t7_4.edge, t7_4⟩, ⟨t7_6.edge, t7_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t5_6.edge t6_8.edge d6 (by decide), ⟨⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_8.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue156 (active : Live h u v pc156) (du : h.graph.degree u = 6) :
    ∃ F, Glued h pc156 u v F := by
  obtain ⟨f1,h1⟩ := rule rule002_1 (active 1 (by decide +kernel)) rfl
  obtain ⟨f3,h3⟩ := rule rule003_1 (active 3 (by decide +kernel)) rfl
  obtain ⟨f4,h4⟩ := rule rule003_2 (active 4 (by decide +kernel)) rfl
  obtain ⟨f5,h5⟩ := rule rule004_1 (active 5 (by decide +kernel)) rfl
  obtain ⟨f6,h6⟩ := rule rule004_2 (active 6 (by decide +kernel)) rfl
  have e4_3 : f4 3 = (f1 3) := (Frame.forced (side h4 false 1 2 3 rfl (by decide) (by decide) h4.source h4.target) (side h1 false 1 2 3 rfl (by decide) (by decide) h1.source h1.target)).trans rfl
  have e6_3 : f6 3 = (f1 3) := (Frame.forced (side h6 false 1 2 3 rfl (by decide) (by decide) h6.source h6.target) (side h1 false 1 2 3 rfl (by decide) (by decide) h1.source h1.target)).trans rfl
  have e5_3 : f5 3 = (f3 3) := (Frame.forced (side h5 true 1 2 3 rfl (by decide) (by decide) h5.source h5.target) (side h3 true 1 2 3 rfl (by decide) (by decide) h3.source h3.target)).trans rfl
  have e5_4 : f5 4 = (f3 4) := (Frame.forced (side h5 false 3 1 4 rfl (by decide) (by decide) e5_3 h5.source) (side h3 false 3 1 4 rfl (by decide) (by decide) rfl h3.source)).trans rfl
  have e6_4 : f6 4 = (f4 4) := (Frame.forced (side h6 false 1 3 4 rfl (by decide) (by decide) h6.source e6_3) (side h4 false 1 3 4 rfl (by decide) (by decide) h4.source e4_3)).trans rfl
  have d1 := interval h3 h3 3 3 rfl rfl 5 6 rfl rfl
  have d2 := interval h3 h3 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h5 h5 5 5 rfl rfl 5 5 rfl rfl
  have d4 : 6 ≤ h.graph.degree u ∧ (6 = 0 ∨ h.graph.degree u ≤ 6) := by omega
  have d5 := interval h1 h1 2 2 h1.target h1.target 7 0 rfl rfl
  have d6 := interval h1 h1 3 3 rfl rfl 5 5 rfl rfl
  have d7 := interval h4 h4 4 4 rfl rfl 5 5 rfl rfl
  have d8 := interval h6 h6 5 5 rfl rfl 5 5 rfl rfl
  have t4_5 := transport h1 1 2 3 rfl (by decide) (by decide) h1.source h1.target rfl
  have t5_6 := transport h1 2 3 1 rfl (by decide) (by decide) h1.target rfl h1.source
  have t6_4 := transport h1 3 1 2 rfl (by decide) (by decide) rfl h1.source h1.target
  have t4_2 := transport h3 1 4 3 rfl (by decide) (by decide) h3.source rfl rfl
  have t4_1 := transport h3 1 3 2 rfl (by decide) (by decide) h3.source rfl h3.target
  have t5_4 := transport h3 2 1 3 rfl (by decide) (by decide) h3.target h3.source rfl
  have t1_5 := transport h3 3 2 1 rfl (by decide) (by decide) rfl h3.target h3.source
  have t1_4 := transport h3 3 1 4 rfl (by decide) (by decide) rfl h3.source rfl
  have t2_1 := transport h3 4 3 1 rfl (by decide) (by decide) rfl rfl h3.source
  have t4_6 := transport h4 1 3 4 rfl (by decide) (by decide) h4.source e4_3 rfl
  have t6_7 := transport h4 3 4 1 rfl (by decide) (by decide) e4_3 rfl h4.source
  have t7_4 := transport h4 4 1 3 rfl (by decide) (by decide) rfl h4.source e4_3
  have t1_2 := transport h5 3 4 5 rfl (by decide) (by decide) e5_3 e5_4 rfl
  have t2_3 := transport h5 4 5 3 rfl (by decide) (by decide) e5_4 rfl e5_3
  have t3_1 := transport h5 5 3 4 rfl (by decide) (by decide) rfl e5_3 e5_4
  have t6_8 := transport h6 3 5 4 rfl (by decide) (by decide) e6_3 rfl e6_4
  have t7_6 := transport h6 4 3 5 rfl (by decide) (by decide) e6_4 e6_3 rfl
  have t8_7 := transport h6 5 4 3 rfl (by decide) (by decide) rfl e6_4 e6_3
  refine ⟨(fun i => ([u, (f3 3), (f3 4), (f5 5), u, v, (f1 3), (f4 4), (f6 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), ⟨⟨t1_5.edge, t1_5⟩, ⟨t1_4.edge, t1_4⟩, ⟨t1_2.edge, t1_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t5_4.edge t4_2.edge d4 (by decide), ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_1.edge, t2_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))) d1 (by decide), ⟨⟨t3_1.edge, t3_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t5_4.edge, ⟨⟨t4_2.edge, t4_2⟩, ⟨t4_1.edge, t4_1⟩, ⟨t4_5.edge, t4_5⟩, ⟨t4_6.edge, t4_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, .self 2, ⟨⟨t5_6.edge, t5_6⟩, ⟨t5_4.edge, t5_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t5_6.edge, ⟨⟨t6_8.edge, t6_8⟩, ⟨t6_7.edge, t6_7⟩, ⟨t6_4.edge, t6_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, two h t5_6.edge t6_7.edge d6 (by decide), ⟨⟨t7_4.edge, t7_4⟩, ⟨t7_6.edge, t7_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t5_6.edge t6_8.edge d6 (by decide), ⟨⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_8.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue157 (active : Live h u v pc157) (du : h.graph.degree u = 5) :
    ∃ F, Glued h pc157 u v F := by
  obtain ⟨f1,h1⟩ := rule rule002_1 (active 1 (by decide +kernel)) rfl
  obtain ⟨f3,h3⟩ := rule rule003_1 (active 3 (by decide +kernel)) rfl
  obtain ⟨f4,h4⟩ := rule rule003_2 (active 4 (by decide +kernel)) rfl
  obtain ⟨f5,h5⟩ := rule rule004_1 (active 5 (by decide +kernel)) rfl
  obtain ⟨f6,h6⟩ := rule rule004_2 (active 6 (by decide +kernel)) rfl
  have e4_3 : f4 3 = (f1 3) := (Frame.forced (side h4 false 1 2 3 rfl (by decide) (by decide) h4.source h4.target) (side h1 false 1 2 3 rfl (by decide) (by decide) h1.source h1.target)).trans rfl
  have e6_3 : f6 3 = (f1 3) := (Frame.forced (side h6 false 1 2 3 rfl (by decide) (by decide) h6.source h6.target) (side h1 false 1 2 3 rfl (by decide) (by decide) h1.source h1.target)).trans rfl
  have e5_3 : f5 3 = (f3 3) := (Frame.forced (side h5 true 1 2 3 rfl (by decide) (by decide) h5.source h5.target) (side h3 true 1 2 3 rfl (by decide) (by decide) h3.source h3.target)).trans rfl
  have e5_4 : f5 4 = (f3 4) := (Frame.forced (side h5 false 3 1 4 rfl (by decide) (by decide) e5_3 h5.source) (side h3 false 3 1 4 rfl (by decide) (by decide) rfl h3.source)).trans rfl
  have e6_4 : f6 4 = (f4 4) := (Frame.forced (side h6 false 1 3 4 rfl (by decide) (by decide) h6.source e6_3) (side h4 false 1 3 4 rfl (by decide) (by decide) h4.source e4_3)).trans rfl
  have d1 := interval h3 h3 3 3 rfl rfl 5 6 rfl rfl
  have d2 := interval h3 h3 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h5 h5 5 5 rfl rfl 5 5 rfl rfl
  have d4 : 5 ≤ h.graph.degree u ∧ (5 = 0 ∨ h.graph.degree u ≤ 5) := by omega
  have d5 := interval h1 h1 2 2 h1.target h1.target 7 0 rfl rfl
  have d6 := interval h1 h1 3 3 rfl rfl 5 5 rfl rfl
  have d7 := interval h4 h4 4 4 rfl rfl 5 5 rfl rfl
  have d8 := interval h6 h6 5 5 rfl rfl 5 5 rfl rfl
  have t4_5 := transport h1 1 2 3 rfl (by decide) (by decide) h1.source h1.target rfl
  have t5_6 := transport h1 2 3 1 rfl (by decide) (by decide) h1.target rfl h1.source
  have t6_4 := transport h1 3 1 2 rfl (by decide) (by decide) rfl h1.source h1.target
  have t4_2 := transport h3 1 4 3 rfl (by decide) (by decide) h3.source rfl rfl
  have t4_1 := transport h3 1 3 2 rfl (by decide) (by decide) h3.source rfl h3.target
  have t5_4 := transport h3 2 1 3 rfl (by decide) (by decide) h3.target h3.source rfl
  have t1_5 := transport h3 3 2 1 rfl (by decide) (by decide) rfl h3.target h3.source
  have t1_4 := transport h3 3 1 4 rfl (by decide) (by decide) rfl h3.source rfl
  have t2_1 := transport h3 4 3 1 rfl (by decide) (by decide) rfl rfl h3.source
  have t4_6 := transport h4 1 3 4 rfl (by decide) (by decide) h4.source e4_3 rfl
  have t6_7 := transport h4 3 4 1 rfl (by decide) (by decide) e4_3 rfl h4.source
  have t7_4 := transport h4 4 1 3 rfl (by decide) (by decide) rfl h4.source e4_3
  have t1_2 := transport h5 3 4 5 rfl (by decide) (by decide) e5_3 e5_4 rfl
  have t2_3 := transport h5 4 5 3 rfl (by decide) (by decide) e5_4 rfl e5_3
  have t3_1 := transport h5 5 3 4 rfl (by decide) (by decide) rfl e5_3 e5_4
  have t6_8 := transport h6 3 5 4 rfl (by decide) (by decide) e6_3 rfl e6_4
  have t7_6 := transport h6 4 3 5 rfl (by decide) (by decide) e6_4 e6_3 rfl
  have t8_7 := transport h6 5 4 3 rfl (by decide) (by decide) rfl e6_4 e6_3
  have t4_7 := close5 h (show h.graph.degree u = 5 by omega) t4_2 t4_1 t4_5 t4_6
  refine ⟨(fun i => ([u, (f3 3), (f3 4), (f5 5), u, v, (f1 3), (f4 4), (f6 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), ⟨⟨t1_5.edge, t1_5⟩, ⟨t1_4.edge, t1_4⟩, ⟨t1_2.edge, t1_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t5_4.edge t4_2.edge d4 (by decide), ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_1.edge, t2_1⟩, ⟨(t4_7.rotate h).edge, (t4_7.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t4_7.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))) d1 (by decide), ⟨⟨t3_1.edge, t3_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t5_4.edge, ⟨⟨t4_2.edge, t4_2⟩, ⟨t4_1.edge, t4_1⟩, ⟨t4_5.edge, t4_5⟩, ⟨t4_6.edge, t4_6⟩, ⟨t4_7.edge, t4_7⟩, trivial⟩⟩,
    ⟨d5, .self 2, ⟨⟨t5_6.edge, t5_6⟩, ⟨t5_4.edge, t5_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t5_6.edge, ⟨⟨t6_8.edge, t6_8⟩, ⟨t6_7.edge, t6_7⟩, ⟨t6_4.edge, t6_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, two h t5_6.edge t6_7.edge d6 (by decide), ⟨⟨((t4_7.rotate h).rotate h).edge, ((t4_7.rotate h).rotate h)⟩, ⟨t7_4.edge, t7_4⟩, ⟨t7_6.edge, t7_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t5_6.edge t6_8.edge d6 (by decide), ⟨⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_8.edge))), trivial⟩, trivial⟩⟩, trivial⟩

end DFlat.Rules.Propagation
