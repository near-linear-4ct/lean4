import DFlat.Rules.Close

namespace DFlat.Rules.Propagation
open Plane Rotation
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
variable {n e f : Nat} {M : Plane.Rotation n e f}
    {u v : Fin (n+1)} (h : M.Triangulated)

theorem glue50 (active : Live h u v pc50) :
    ∃ F, Glued h pc50 u v F := by
  obtain ⟨f0,h0⟩ := rule rule001 (active 0 (by decide +kernel)) rfl
  obtain ⟨f2,h2⟩ := rule rule002_2 (active 2 (by decide +kernel)) rfl
  obtain ⟨f3,h3⟩ := rule rule003_1 (active 3 (by decide +kernel)) rfl
  obtain ⟨f5,h5⟩ := rule rule004_1 (active 5 (by decide +kernel)) rfl
  have e3_3 : f3 3 = (f2 3) := (Frame.forced (side h3 true 1 2 3 rfl (by decide) (by decide) h3.source h3.target) (side h2 true 1 2 3 rfl (by decide) (by decide) h2.source h2.target)).trans rfl
  have e5_3 : f5 3 = (f2 3) := (Frame.forced (side h5 true 1 2 3 rfl (by decide) (by decide) h5.source h5.target) (side h2 true 1 2 3 rfl (by decide) (by decide) h2.source h2.target)).trans rfl
  have e5_4 : f5 4 = (f3 4) := (Frame.forced (side h5 true 1 3 4 rfl (by decide) (by decide) h5.source e5_3) (side h3 true 1 3 4 rfl (by decide) (by decide) h3.source e3_3)).trans rfl
  have d1 := interval h0 h0 1 1 h0.source h0.source 5 5 rfl rfl
  have d2 := interval h2 h0 2 2 h2.target h0.target 7 0 rfl rfl
  have d3 := interval h2 h2 3 3 rfl rfl 5 5 rfl rfl
  have d4 := interval h3 h3 4 4 rfl rfl 5 5 rfl rfl
  have d5 := interval h5 h5 5 5 rfl rfl 5 5 rfl rfl
  have t1_3 := transport h2 1 3 2 rfl (by decide) (by decide) h2.source rfl h2.target
  have t2_1 := transport h2 2 1 3 rfl (by decide) (by decide) h2.target h2.source rfl
  have t3_2 := transport h2 3 2 1 rfl (by decide) (by decide) rfl h2.target h2.source
  have t1_4 := transport h3 1 4 3 rfl (by decide) (by decide) h3.source rfl e3_3
  have t3_1 := transport h3 3 1 4 rfl (by decide) (by decide) e3_3 h3.source rfl
  have t4_3 := transport h3 4 3 1 rfl (by decide) (by decide) rfl e3_3 h3.source
  have t3_4 := transport h5 3 4 5 rfl (by decide) (by decide) e5_3 e5_4 rfl
  have t4_5 := transport h5 4 5 3 rfl (by decide) (by decide) e5_4 rfl e5_3
  have t5_3 := transport h5 5 3 4 rfl (by decide) (by decide) rfl e5_3 e5_4
  refine ⟨(fun i => ([u, u, v, (f2 3), (f3 4), (f5 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h t2_1.edge, ⟨⟨t1_4.edge, t1_4⟩, ⟨t1_3.edge, t1_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, .self 2, ⟨⟨t2_1.edge, t2_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), ⟨⟨t3_2.edge, t3_2⟩, ⟨t3_1.edge, t3_1⟩, ⟨t3_4.edge, t3_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t2_1.edge t1_4.edge d1 (by decide), ⟨⟨t4_5.edge, t4_5⟩, ⟨t4_3.edge, t4_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_3.edge))) d3 (by decide), ⟨⟨t5_3.edge, t5_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_5.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue58 (active : Live h u v pc58) :
    ∃ F, Glued h pc58 u v F := by
  obtain ⟨f0,h0⟩ := rule rule001 (active 0 (by decide +kernel)) rfl
  obtain ⟨f1,h1⟩ := rule rule002_1 (active 1 (by decide +kernel)) rfl
  obtain ⟨f4,h4⟩ := rule rule003_2 (active 4 (by decide +kernel)) rfl
  obtain ⟨f5,h5⟩ := rule rule004_1 (active 5 (by decide +kernel)) rfl
  have e4_3 : f4 3 = (f1 3) := (Frame.forced (side h4 false 1 2 3 rfl (by decide) (by decide) h4.source h4.target) (side h1 false 1 2 3 rfl (by decide) (by decide) h1.source h1.target)).trans rfl
  have d1 := interval h1 h1 3 3 rfl rfl 5 5 rfl rfl
  have d2 := interval h4 h4 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h0 h0 1 1 h0.source h0.source 5 5 rfl rfl
  have d4 := interval h1 h0 2 2 h1.target h0.target 7 0 rfl rfl
  have d5 := interval h5 h5 3 3 rfl rfl 5 6 rfl rfl
  have d6 := interval h5 h5 4 4 rfl rfl 5 6 rfl rfl
  have d7 := interval h5 h5 5 5 rfl rfl 5 5 rfl rfl
  have t3_4 := transport h1 1 2 3 rfl (by decide) (by decide) h1.source h1.target rfl
  have t4_1 := transport h1 2 3 1 rfl (by decide) (by decide) h1.target rfl h1.source
  have t1_3 := transport h1 3 1 2 rfl (by decide) (by decide) rfl h1.source h1.target
  have t3_1 := transport h4 1 3 4 rfl (by decide) (by decide) h4.source e4_3 rfl
  have t1_2 := transport h4 3 4 1 rfl (by decide) (by decide) e4_3 rfl h4.source
  have t2_3 := transport h4 4 1 3 rfl (by decide) (by decide) rfl h4.source e4_3
  have t3_6 := transport h5 1 4 3 rfl (by decide) (by decide) h5.source rfl rfl
  have t3_5 := transport h5 1 3 2 rfl (by decide) (by decide) h5.source rfl h5.target
  have t4_3 := transport h5 2 1 3 rfl (by decide) (by decide) h5.target h5.source rfl
  have t5_4 := transport h5 3 2 1 rfl (by decide) (by decide) rfl h5.target h5.source
  have t5_3 := transport h5 3 1 4 rfl (by decide) (by decide) rfl h5.source rfl
  have t5_6 := transport h5 3 4 5 rfl (by decide) (by decide) rfl rfl rfl
  have t6_7 := transport h5 4 5 3 rfl (by decide) (by decide) rfl rfl rfl
  have t6_5 := transport h5 4 3 1 rfl (by decide) (by decide) rfl rfl h5.source
  have t7_5 := transport h5 5 3 4 rfl (by decide) (by decide) rfl rfl rfl
  have t3_2 := close5 h (show h.graph.degree u = 5 by omega) t3_6 t3_5 t3_4 t3_1
  refine ⟨(fun i => ([u, (f1 3), (f4 4), u, v, (f5 3), (f5 4), (f5 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h t4_1.edge, ⟨⟨t1_2.edge, t1_2⟩, ⟨t1_3.edge, t1_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t4_1.edge t1_2.edge d1 (by decide), ⟨⟨((t3_2.rotate h).rotate h).edge, ((t3_2.rotate h).rotate h)⟩, ⟨t2_3.edge, t2_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t4_3.edge, ⟨⟨t3_1.edge, t3_1⟩, ⟨t3_2.edge, t3_2⟩, ⟨t3_6.edge, t3_6⟩, ⟨t3_5.edge, t3_5⟩, ⟨t3_4.edge, t3_4⟩, trivial⟩⟩,
    ⟨d4, .self 2, ⟨⟨t4_1.edge, t4_1⟩, ⟨t4_3.edge, t4_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_4.edge))), ⟨⟨t5_4.edge, t5_4⟩, ⟨t5_3.edge, t5_3⟩, ⟨t5_6.edge, t5_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, two h t4_3.edge t3_6.edge d3 (by decide), ⟨⟨t6_7.edge, t6_7⟩, ⟨t6_5.edge, t6_5⟩, ⟨(t3_2.rotate h).edge, (t3_2.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t3_2.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_4.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_5.edge))) d5 (by decide), ⟨⟨t7_5.edge, t7_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_7.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue61 (active : Live h u v pc61) :
    ∃ F, Glued h pc61 u v F := by
  obtain ⟨f0,h0⟩ := rule rule001 (active 0 (by decide +kernel)) rfl
  obtain ⟨f2,h2⟩ := rule rule002_2 (active 2 (by decide +kernel)) rfl
  obtain ⟨f4,h4⟩ := rule rule003_2 (active 4 (by decide +kernel)) rfl
  obtain ⟨f5,h5⟩ := rule rule004_1 (active 5 (by decide +kernel)) rfl
  have e5_3 : f5 3 = (f2 3) := (Frame.forced (side h5 true 1 2 3 rfl (by decide) (by decide) h5.source h5.target) (side h2 true 1 2 3 rfl (by decide) (by decide) h2.source h2.target)).trans rfl
  have d1 := interval h4 h4 3 3 rfl rfl 5 6 rfl rfl
  have d2 := interval h4 h4 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h0 h0 1 1 h0.source h0.source 5 5 rfl rfl
  have d4 := interval h2 h0 2 2 h2.target h0.target 7 0 rfl rfl
  have d5 := interval h2 h2 3 3 rfl rfl 5 5 rfl rfl
  have d6 := interval h5 h5 4 4 rfl rfl 5 6 rfl rfl
  have d7 := interval h5 h5 5 5 rfl rfl 5 5 rfl rfl
  have t3_5 := transport h2 1 3 2 rfl (by decide) (by decide) h2.source rfl h2.target
  have t4_3 := transport h2 2 1 3 rfl (by decide) (by decide) h2.target h2.source rfl
  have t5_4 := transport h2 3 2 1 rfl (by decide) (by decide) rfl h2.target h2.source
  have t3_4 := transport h4 1 2 3 rfl (by decide) (by decide) h4.source h4.target rfl
  have t3_1 := transport h4 1 3 4 rfl (by decide) (by decide) h4.source rfl rfl
  have t4_1 := transport h4 2 3 1 rfl (by decide) (by decide) h4.target rfl h4.source
  have t1_2 := transport h4 3 4 1 rfl (by decide) (by decide) rfl rfl h4.source
  have t1_3 := transport h4 3 1 2 rfl (by decide) (by decide) rfl h4.source h4.target
  have t2_3 := transport h4 4 1 3 rfl (by decide) (by decide) rfl h4.source rfl
  have t3_6 := transport h5 1 4 3 rfl (by decide) (by decide) h5.source rfl e5_3
  have t5_3 := transport h5 3 1 4 rfl (by decide) (by decide) e5_3 h5.source rfl
  have t5_6 := transport h5 3 4 5 rfl (by decide) (by decide) e5_3 rfl rfl
  have t6_7 := transport h5 4 5 3 rfl (by decide) (by decide) rfl rfl e5_3
  have t6_5 := transport h5 4 3 1 rfl (by decide) (by decide) rfl e5_3 h5.source
  have t7_5 := transport h5 5 3 4 rfl (by decide) (by decide) rfl e5_3 rfl
  have t3_2 := close5 h (show h.graph.degree u = 5 by omega) t3_6 t3_5 t3_4 t3_1
  refine ⟨(fun i => ([u, (f4 3), (f4 4), u, v, (f2 3), (f5 4), (f5 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h t4_1.edge, ⟨⟨t1_2.edge, t1_2⟩, ⟨t1_3.edge, t1_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t4_1.edge t1_2.edge d1 (by decide), ⟨⟨((t3_2.rotate h).rotate h).edge, ((t3_2.rotate h).rotate h)⟩, ⟨t2_3.edge, t2_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t4_3.edge, ⟨⟨t3_1.edge, t3_1⟩, ⟨t3_2.edge, t3_2⟩, ⟨t3_6.edge, t3_6⟩, ⟨t3_5.edge, t3_5⟩, ⟨t3_4.edge, t3_4⟩, trivial⟩⟩,
    ⟨d4, .self 2, ⟨⟨t4_1.edge, t4_1⟩, ⟨t4_3.edge, t4_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_4.edge))), ⟨⟨t5_4.edge, t5_4⟩, ⟨t5_3.edge, t5_3⟩, ⟨t5_6.edge, t5_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, two h t4_3.edge t3_6.edge d3 (by decide), ⟨⟨t6_7.edge, t6_7⟩, ⟨t6_5.edge, t6_5⟩, ⟨(t3_2.rotate h).edge, (t3_2.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t3_2.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_4.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_5.edge))) d5 (by decide), ⟨⟨t7_5.edge, t7_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_7.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue67 (active : Live h u v pc67) :
    ∃ F, Glued h pc67 u v F := by
  obtain ⟨f0,h0⟩ := rule rule001 (active 0 (by decide +kernel)) rfl
  obtain ⟨f3,h3⟩ := rule rule003_1 (active 3 (by decide +kernel)) rfl
  obtain ⟨f4,h4⟩ := rule rule003_2 (active 4 (by decide +kernel)) rfl
  obtain ⟨f5,h5⟩ := rule rule004_1 (active 5 (by decide +kernel)) rfl
  have e5_3 : f5 3 = (f3 3) := (Frame.forced (side h5 true 1 2 3 rfl (by decide) (by decide) h5.source h5.target) (side h3 true 1 2 3 rfl (by decide) (by decide) h3.source h3.target)).trans rfl
  have e5_4 : f5 4 = (f3 4) := (Frame.forced (side h5 false 3 1 4 rfl (by decide) (by decide) e5_3 h5.source) (side h3 false 3 1 4 rfl (by decide) (by decide) rfl h3.source)).trans rfl
  have d1 := interval h4 h4 3 3 rfl rfl 5 6 rfl rfl
  have d2 := interval h4 h4 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h0 h0 1 1 h0.source h0.source 5 5 rfl rfl
  have d4 := interval h5 h0 2 2 h5.target h0.target 6 0 rfl rfl
  have d5 := interval h3 h3 3 3 rfl rfl 5 6 rfl rfl
  have d6 := interval h3 h3 4 4 rfl rfl 5 5 rfl rfl
  have d7 := interval h5 h5 5 5 rfl rfl 5 5 rfl rfl
  have t3_6 := transport h3 1 4 3 rfl (by decide) (by decide) h3.source rfl rfl
  have t3_5 := transport h3 1 3 2 rfl (by decide) (by decide) h3.source rfl h3.target
  have t4_3 := transport h3 2 1 3 rfl (by decide) (by decide) h3.target h3.source rfl
  have t5_4 := transport h3 3 2 1 rfl (by decide) (by decide) rfl h3.target h3.source
  have t5_3 := transport h3 3 1 4 rfl (by decide) (by decide) rfl h3.source rfl
  have t6_5 := transport h3 4 3 1 rfl (by decide) (by decide) rfl rfl h3.source
  have t3_4 := transport h4 1 2 3 rfl (by decide) (by decide) h4.source h4.target rfl
  have t3_1 := transport h4 1 3 4 rfl (by decide) (by decide) h4.source rfl rfl
  have t4_1 := transport h4 2 3 1 rfl (by decide) (by decide) h4.target rfl h4.source
  have t1_2 := transport h4 3 4 1 rfl (by decide) (by decide) rfl rfl h4.source
  have t1_3 := transport h4 3 1 2 rfl (by decide) (by decide) rfl h4.source h4.target
  have t2_3 := transport h4 4 1 3 rfl (by decide) (by decide) rfl h4.source rfl
  have t5_6 := transport h5 3 4 5 rfl (by decide) (by decide) e5_3 e5_4 rfl
  have t6_7 := transport h5 4 5 3 rfl (by decide) (by decide) e5_4 rfl e5_3
  have t7_5 := transport h5 5 3 4 rfl (by decide) (by decide) rfl e5_3 e5_4
  have t3_2 := close5 h (show h.graph.degree u = 5 by omega) t3_6 t3_5 t3_4 t3_1
  refine ⟨(fun i => ([u, (f4 3), (f4 4), u, v, (f3 3), (f3 4), (f5 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h t4_1.edge, ⟨⟨t1_2.edge, t1_2⟩, ⟨t1_3.edge, t1_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t4_1.edge t1_2.edge d1 (by decide), ⟨⟨((t3_2.rotate h).rotate h).edge, ((t3_2.rotate h).rotate h)⟩, ⟨t2_3.edge, t2_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t4_3.edge, ⟨⟨t3_1.edge, t3_1⟩, ⟨t3_2.edge, t3_2⟩, ⟨t3_6.edge, t3_6⟩, ⟨t3_5.edge, t3_5⟩, ⟨t3_4.edge, t3_4⟩, trivial⟩⟩,
    ⟨d4, .self 2, ⟨⟨t4_1.edge, t4_1⟩, ⟨t4_3.edge, t4_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_4.edge))), ⟨⟨t5_4.edge, t5_4⟩, ⟨t5_3.edge, t5_3⟩, ⟨t5_6.edge, t5_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, two h t4_3.edge t3_6.edge d3 (by decide), ⟨⟨t6_7.edge, t6_7⟩, ⟨t6_5.edge, t6_5⟩, ⟨(t3_2.rotate h).edge, (t3_2.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t3_2.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_4.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_5.edge))) d5 (by decide), ⟨⟨t7_5.edge, t7_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_7.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue74 (active : Live h u v pc74) (du : h.graph.degree u = 6) :
    ∃ F, Glued h pc74 u v F := by
  obtain ⟨f1,h1⟩ := rule rule002_1 (active 1 (by decide +kernel)) rfl
  obtain ⟨f2,h2⟩ := rule rule002_2 (active 2 (by decide +kernel)) rfl
  obtain ⟨f3,h3⟩ := rule rule003_1 (active 3 (by decide +kernel)) rfl
  obtain ⟨f4,h4⟩ := rule rule003_2 (active 4 (by decide +kernel)) rfl
  obtain ⟨f5,h5⟩ := rule rule004_1 (active 5 (by decide +kernel)) rfl
  have e4_3 : f4 3 = (f1 3) := (Frame.forced (side h4 false 1 2 3 rfl (by decide) (by decide) h4.source h4.target) (side h1 false 1 2 3 rfl (by decide) (by decide) h1.source h1.target)).trans rfl
  have e3_3 : f3 3 = (f2 3) := (Frame.forced (side h3 true 1 2 3 rfl (by decide) (by decide) h3.source h3.target) (side h2 true 1 2 3 rfl (by decide) (by decide) h2.source h2.target)).trans rfl
  have e5_3 : f5 3 = (f2 3) := (Frame.forced (side h5 true 1 2 3 rfl (by decide) (by decide) h5.source h5.target) (side h2 true 1 2 3 rfl (by decide) (by decide) h2.source h2.target)).trans rfl
  have e5_4 : f5 4 = (f3 4) := (Frame.forced (side h5 true 1 3 4 rfl (by decide) (by decide) h5.source e5_3) (side h3 true 1 3 4 rfl (by decide) (by decide) h3.source e3_3)).trans rfl
  have d1 := interval h1 h1 3 3 rfl rfl 5 5 rfl rfl
  have d2 := interval h4 h4 4 4 rfl rfl 5 5 rfl rfl
  have d3 : 6 ≤ h.graph.degree u ∧ (6 = 0 ∨ h.graph.degree u ≤ 6) := by omega
  have d4 := interval h1 h1 2 2 h1.target h1.target 7 0 rfl rfl
  have d5 := interval h2 h2 3 3 rfl rfl 5 5 rfl rfl
  have d6 := interval h3 h3 4 4 rfl rfl 5 5 rfl rfl
  have d7 := interval h5 h5 5 5 rfl rfl 5 5 rfl rfl
  have t3_4 := transport h1 1 2 3 rfl (by decide) (by decide) h1.source h1.target rfl
  have t4_1 := transport h1 2 3 1 rfl (by decide) (by decide) h1.target rfl h1.source
  have t1_3 := transport h1 3 1 2 rfl (by decide) (by decide) rfl h1.source h1.target
  have t3_5 := transport h2 1 3 2 rfl (by decide) (by decide) h2.source rfl h2.target
  have t4_3 := transport h2 2 1 3 rfl (by decide) (by decide) h2.target h2.source rfl
  have t5_4 := transport h2 3 2 1 rfl (by decide) (by decide) rfl h2.target h2.source
  have t3_6 := transport h3 1 4 3 rfl (by decide) (by decide) h3.source rfl e3_3
  have t5_3 := transport h3 3 1 4 rfl (by decide) (by decide) e3_3 h3.source rfl
  have t6_5 := transport h3 4 3 1 rfl (by decide) (by decide) rfl e3_3 h3.source
  have t3_1 := transport h4 1 3 4 rfl (by decide) (by decide) h4.source e4_3 rfl
  have t1_2 := transport h4 3 4 1 rfl (by decide) (by decide) e4_3 rfl h4.source
  have t2_3 := transport h4 4 1 3 rfl (by decide) (by decide) rfl h4.source e4_3
  have t5_6 := transport h5 3 4 5 rfl (by decide) (by decide) e5_3 e5_4 rfl
  have t6_7 := transport h5 4 5 3 rfl (by decide) (by decide) e5_4 rfl e5_3
  have t7_5 := transport h5 5 3 4 rfl (by decide) (by decide) rfl e5_3 e5_4
  refine ⟨(fun i => ([u, (f1 3), (f4 4), u, v, (f2 3), (f3 4), (f5 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h t4_1.edge, ⟨⟨t1_2.edge, t1_2⟩, ⟨t1_3.edge, t1_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t4_1.edge t1_2.edge d1 (by decide), ⟨⟨t2_3.edge, t2_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t4_3.edge, ⟨⟨t3_6.edge, t3_6⟩, ⟨t3_5.edge, t3_5⟩, ⟨t3_4.edge, t3_4⟩, ⟨t3_1.edge, t3_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, .self 2, ⟨⟨t4_1.edge, t4_1⟩, ⟨t4_3.edge, t4_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_4.edge))), ⟨⟨t5_4.edge, t5_4⟩, ⟨t5_3.edge, t5_3⟩, ⟨t5_6.edge, t5_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, two h t4_3.edge t3_6.edge d3 (by decide), ⟨⟨t6_7.edge, t6_7⟩, ⟨t6_5.edge, t6_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_4.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_5.edge))) d5 (by decide), ⟨⟨t7_5.edge, t7_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_7.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue75 (active : Live h u v pc75) (du : h.graph.degree u = 5) :
    ∃ F, Glued h pc75 u v F := by
  obtain ⟨f1,h1⟩ := rule rule002_1 (active 1 (by decide +kernel)) rfl
  obtain ⟨f2,h2⟩ := rule rule002_2 (active 2 (by decide +kernel)) rfl
  obtain ⟨f3,h3⟩ := rule rule003_1 (active 3 (by decide +kernel)) rfl
  obtain ⟨f4,h4⟩ := rule rule003_2 (active 4 (by decide +kernel)) rfl
  obtain ⟨f5,h5⟩ := rule rule004_1 (active 5 (by decide +kernel)) rfl
  have e4_3 : f4 3 = (f1 3) := (Frame.forced (side h4 false 1 2 3 rfl (by decide) (by decide) h4.source h4.target) (side h1 false 1 2 3 rfl (by decide) (by decide) h1.source h1.target)).trans rfl
  have e3_3 : f3 3 = (f2 3) := (Frame.forced (side h3 true 1 2 3 rfl (by decide) (by decide) h3.source h3.target) (side h2 true 1 2 3 rfl (by decide) (by decide) h2.source h2.target)).trans rfl
  have e5_3 : f5 3 = (f2 3) := (Frame.forced (side h5 true 1 2 3 rfl (by decide) (by decide) h5.source h5.target) (side h2 true 1 2 3 rfl (by decide) (by decide) h2.source h2.target)).trans rfl
  have e5_4 : f5 4 = (f3 4) := (Frame.forced (side h5 true 1 3 4 rfl (by decide) (by decide) h5.source e5_3) (side h3 true 1 3 4 rfl (by decide) (by decide) h3.source e3_3)).trans rfl
  have d1 := interval h1 h1 3 3 rfl rfl 5 5 rfl rfl
  have d2 := interval h4 h4 4 4 rfl rfl 5 5 rfl rfl
  have d3 : 5 ≤ h.graph.degree u ∧ (5 = 0 ∨ h.graph.degree u ≤ 5) := by omega
  have d4 := interval h1 h1 2 2 h1.target h1.target 7 0 rfl rfl
  have d5 := interval h2 h2 3 3 rfl rfl 5 5 rfl rfl
  have d6 := interval h3 h3 4 4 rfl rfl 5 5 rfl rfl
  have d7 := interval h5 h5 5 5 rfl rfl 5 5 rfl rfl
  have t3_4 := transport h1 1 2 3 rfl (by decide) (by decide) h1.source h1.target rfl
  have t4_1 := transport h1 2 3 1 rfl (by decide) (by decide) h1.target rfl h1.source
  have t1_3 := transport h1 3 1 2 rfl (by decide) (by decide) rfl h1.source h1.target
  have t3_5 := transport h2 1 3 2 rfl (by decide) (by decide) h2.source rfl h2.target
  have t4_3 := transport h2 2 1 3 rfl (by decide) (by decide) h2.target h2.source rfl
  have t5_4 := transport h2 3 2 1 rfl (by decide) (by decide) rfl h2.target h2.source
  have t3_6 := transport h3 1 4 3 rfl (by decide) (by decide) h3.source rfl e3_3
  have t5_3 := transport h3 3 1 4 rfl (by decide) (by decide) e3_3 h3.source rfl
  have t6_5 := transport h3 4 3 1 rfl (by decide) (by decide) rfl e3_3 h3.source
  have t3_1 := transport h4 1 3 4 rfl (by decide) (by decide) h4.source e4_3 rfl
  have t1_2 := transport h4 3 4 1 rfl (by decide) (by decide) e4_3 rfl h4.source
  have t2_3 := transport h4 4 1 3 rfl (by decide) (by decide) rfl h4.source e4_3
  have t5_6 := transport h5 3 4 5 rfl (by decide) (by decide) e5_3 e5_4 rfl
  have t6_7 := transport h5 4 5 3 rfl (by decide) (by decide) e5_4 rfl e5_3
  have t7_5 := transport h5 5 3 4 rfl (by decide) (by decide) rfl e5_3 e5_4
  have t3_2 := close5 h (show h.graph.degree u = 5 by omega) t3_6 t3_5 t3_4 t3_1
  refine ⟨(fun i => ([u, (f1 3), (f4 4), u, v, (f2 3), (f3 4), (f5 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h t4_1.edge, ⟨⟨t1_2.edge, t1_2⟩, ⟨t1_3.edge, t1_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t4_1.edge t1_2.edge d1 (by decide), ⟨⟨((t3_2.rotate h).rotate h).edge, ((t3_2.rotate h).rotate h)⟩, ⟨t2_3.edge, t2_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t4_3.edge, ⟨⟨t3_1.edge, t3_1⟩, ⟨t3_2.edge, t3_2⟩, ⟨t3_6.edge, t3_6⟩, ⟨t3_5.edge, t3_5⟩, ⟨t3_4.edge, t3_4⟩, trivial⟩⟩,
    ⟨d4, .self 2, ⟨⟨t4_1.edge, t4_1⟩, ⟨t4_3.edge, t4_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_4.edge))), ⟨⟨t5_4.edge, t5_4⟩, ⟨t5_3.edge, t5_3⟩, ⟨t5_6.edge, t5_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, two h t4_3.edge t3_6.edge d3 (by decide), ⟨⟨t6_7.edge, t6_7⟩, ⟨t6_5.edge, t6_5⟩, ⟨(t3_2.rotate h).edge, (t3_2.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t3_2.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_4.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_5.edge))) d5 (by decide), ⟨⟨t7_5.edge, t7_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_7.edge))), trivial⟩, trivial⟩⟩, trivial⟩

end DFlat.Rules.Propagation
