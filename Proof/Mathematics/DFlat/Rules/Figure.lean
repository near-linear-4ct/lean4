import DFlat.Rules.Cycle

namespace DFlat.Rules
open Plane
variable {V : Type} {G : Frame V} {u v a b c d x y : V}

/-- The facial incidences read directly from the two copies of R4.
At this stage coincidences in the images have not been excluded. -/
structure Diagram (G : Frame V) (u v a b c d x y : V) : Prop where
  du : G.degree u = 5
  dv : 7 ≤ G.degree v
  da : G.degree a = 5
  db : G.degree b = 5
  dc : G.degree c = 5
  dd : G.degree d = 5
  dx : G.degree x = 5
  dy : G.degree y = 5
  va : G.turn u v a
  ab : G.turn u a b
  cd : G.turn u c d
  dv' : G.turn u d v
  xb : G.turn a x b
  cy : G.turn d c y

theorem FirstSeven.diagram (h : FirstSeven (Applies G u v)) :
    ∃ a b c d x y, Diagram G u v a b c d x y := by
  obtain ⟨⟨f,h1⟩,⟨p,h2⟩,⟨q,h3⟩,⟨m,h4⟩,⟨n,h5⟩,⟨s,h6⟩,⟨t,h7⟩⟩ := h
  have du := h1.exact 1 5 rfl rfl (by decide)
  have dv : 7 ≤ G.degree (p 2) := h2.low 2
  rw [h1.source] at du
  rw [h2.target] at dv
  have va := h7.forward 1 2 3 (by decide) (by decide) rfl
  have ab := h7.forward 1 3 4 (by decide) (by decide) rfl
  have cd := h6.forward 1 4 3 (by decide) (by decide) rfl
  have dv' := h6.forward 1 3 2 (by decide) (by decide) rfl
  rw [h7.source,h7.target] at va
  rw [h7.source] at ab
  rw [h6.source,h6.target] at dv'
  rw [h6.source] at cd
  have ta := h2.forward 1 2 3 (by decide) (by decide) rfl
  have td := h3.forward 1 3 2 (by decide) (by decide) rfl
  have tm := h4.forward 1 3 2 (by decide) (by decide) rfl
  have tn := h5.forward 1 2 3 (by decide) (by decide) rfl
  rw [h2.source,h2.target] at ta
  rw [h3.source,h3.target] at td
  rw [h4.source,h4.target] at tm
  rw [h5.source,h5.target] at tn
  have tc := h4.forward 1 4 3 (by decide) (by decide) rfl
  have tb := h5.forward 1 3 4 (by decide) (by decide) rfl
  rw [h4.source,G.prev tm dv'] at tc
  rw [h5.source,G.next tn va] at tb
  refine ⟨t 3,t 4,s 4,s 3,t 5,s 5,du,dv,?_,?_,?_,?_,
    h7.exact 5 5 rfl rfl (by decide),h6.exact 5 5 rfl rfl (by decide),
    va,ab,cd,dv',h7.forward 3 5 4 (by decide) (by decide) rfl,
    h6.forward 3 4 5 (by decide) (by decide) rfl⟩
  · rw [G.next va ta]
    exact h2.exact 3 5 rfl rfl (by decide)
  · rw [G.next ab tb]
    exact h5.exact 4 5 rfl rfl (by decide)
  · rw [G.prev cd tc]
    exact h4.exact 4 5 rfl rfl (by decide)
  · rw [G.prev dv' td]
    exact h3.exact 3 5 rfl rfl (by decide)

namespace Rotation
variable {n e f : Nat} {M : Plane.Rotation n e f}
variable {u v a b c d x y : Fin (n+1)}

/-- Complete the missing two turns in a degree-five neighborhood. -/
theorem gap (h : M.Triangulated) (deg : h.graph.degree u = 5)
    (ab : Turn M u a b) (bc : Turn M u b c) (cd : Turn M u c d) :
    ∃ z, [a,b,c,d,z].Nodup ∧ Turn M u d z ∧ Turn M u z a := by
  obtain ⟨i,j,k,z,nd,ta,ti,tj,tk,tz⟩ := cycle5 h deg ab.edge
  have := ta.next h ab
  subst i
  have := ti.next h bc
  subst j
  have := tj.next h cd
  subst k
  exact ⟨z,nd,tk,tz⟩

theorem middle (h : M.Triangulated) (D : Diagram (frame h) u v a b c d x y) :
    [c,d,v,a,b].Nodup ∧ Turn M u b c := by
  obtain ⟨z,nd,az,zc⟩ := gap h D.du D.cd D.dv' D.va
  have := az.next h D.ab
  subst z
  exact ⟨nd,zc⟩

private theorem small (h : M.Triangulated) (deg : h.graph.degree u = 5)
    (nd : [a,b,c,d,x].Nodup)
    (ha : M.H u a) (hb : M.H u b) (hc : M.H u c) (hd : M.H u d) (hx : M.H u x)
    (hy : M.H u y) : y = a ∨ y = b ∨ y = c ∨ y = d ∨ y = x := by
  apply Classical.byContradiction
  intro no
  have nd' : [y,a,b,c,d,x].Nodup := List.nodup_cons.mpr ⟨by simpa using no,nd⟩
  have l := nd'.length_le_of_subset (l₂ := h.graph.nb u) (by
    simp [List.cons_subset,h.adjacency,ha,hb,hc,hd,hx,hy])
  change 6 ≤ h.graph.degree u at l
  omega

private theorem outside_distinct {z w : Fin (n+1)} (h : M.Triangulated)
    (high : 7 ≤ h.graph.degree v) (dx : h.graph.degree x = 5)
    (va : Turn M u v a) (dv : Turn M u d v)
    (xb : Turn M a x b) (cy : Turn M d c y)
    (bxz : Turn M b x z) (czy : Turn M c z y)
    (dyw : Turn M d y w) (dwv : Turn M d w v) :
    x ≠ y := by
  intro eq
  subst y
  have txdc := cy.rotate h
  have txcz := czy.rotate h
  have txzb := (bxz.rotate h).rotate h
  have txba := (xb.rotate h).rotate h
  obtain ⟨t,_,bt,td⟩ := gap h dx txdc txcz txzb
  have := bt.next h txba
  subst t
  have := dyw.next h (td.rotate h)
  subst w
  have tvau := (va.rotate h).rotate h
  have tvud := dv.rotate h
  have tvda := dwv.rotate h
  have s := closed h tvau.edge (l := [a,u,d]) (by simp) (by
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl
    · exact ⟨_,by simp,tvau⟩
    · exact ⟨_,by simp,tvud⟩
    · exact ⟨_,by simp,tvda⟩)
  simp at s
  omega

theorem distinct (h : M.Triangulated) (D : Diagram (frame h) u v a b c d x y) :
    [u,v,a,b,c,d,x,y].Nodup := by
  obtain ⟨center,bc⟩ := middle h D
  have va : Turn M u v a := D.va
  have ab : Turn M u a b := D.ab
  have cd : Turn M u c d := D.cd
  have dv : Turn M u d v := D.dv'
  have xb : Turn M a x b := D.xb
  have cy : Turn M d c y := D.cy
  have abu := (ab.rotate h).rotate h
  have av := va.rotate h
  have dc := cd.rotate h
  have dvu := (dv.rotate h).rotate h
  obtain ⟨r,na,avr,arx⟩ := gap h D.da xb abu av
  obtain ⟨z,nb,bxz,bzc⟩ := gap h D.db ((bc.rotate h).rotate h) (ab.rotate h) (xb.rotate h)
  obtain ⟨p,nc,cbp,cpy⟩ := gap h D.dc ((cy.rotate h).rotate h) ((cd.rotate h).rotate h) (bc.rotate h)
  have := cbp.next h (bzc.rotate h)
  subst p
  obtain ⟨w,nd,dyw,dwv⟩ := gap h D.dd dvu dc cy
  have xy := outside_distinct h D.dv D.dx va dv xb cy bxz cpy dyw dwv
  have ndx : x ≠ d := by
    intro eq
    have da := (xb.rotate h).rotate h
    rw [eq] at da
    have p := small h D.dd nd dvu.edge dc.edge cy.edge dyw.edge dwv.edge da.edge
    have next := fun e : b = w => (show a = v from Turn.next h (e ▸ da) dwv)
    simp [not_or] at center nc
    grind
  have nay : y ≠ a := by
    intro eq
    have ac := cy.rotate h
    rw [eq] at ac
    have p := small h D.da na xb.edge abu.edge av.edge avr.edge arx.edge (ac.again.choose_spec.edge)
    have prev := fun e : c = r => (show d = v from Turn.prev h (e ▸ ac) avr)
    simp [not_or] at center nb
    grind
  have ne : ∀ i j, M.H i j → i ≠ j := by
    rintro _ _ ⟨t,rfl,rfl⟩
    exact h.noLoop t
  have uv := ne _ _ va.edge
  have ua := ne _ _ ab.edge
  have ub := ne _ _ bc.edge
  have uc := ne _ _ cd.edge
  have ud := ne _ _ dv.edge
  have xa := ne _ _ xb.edge
  have yd := ne _ _ (cy.rotate h).edge
  simp [not_or] at center na nb nc nd ⊢
  grind

/-- All vertices and edges of Figure 8. Edges are undirected. The copy
is not asserted to be induced. In particular x and y are different. -/
def Figure8 (h : M.Triangulated) (u v : Fin (n+1)) : Prop :=
  ∃ a b c d x y, [u,v,a,b,c,d,x,y].Nodup ∧
    (∀ z ∈ [u,v,a,b,c,d,x,y], h.graph.Ext u 2 z ∧ h.graph.Ext v 2 z) ∧
    (∀ z ∈ [u,a,b,c,d,x,y], h.graph.degree z = 5) ∧ 7 ≤ h.graph.degree v ∧
    M.H u v ∧ M.H u a ∧ M.H u b ∧ M.H u c ∧ M.H u d ∧
    M.H v a ∧ M.H a b ∧ M.H b c ∧ M.H c d ∧ M.H d v ∧
    M.H a x ∧ M.H x b ∧ M.H c y ∧ M.H y d

theorem figure8 (h : M.Triangulated) (eq : phi h u v = 8) : Figure8 h u v := by
  obtain ⟨a,b,c,d,x,y,D⟩ := (eight h eq).diagram
  have va : Turn M u v a := D.va
  have ab : Turn M u a b := D.ab
  have bc := (middle h D).2
  have cd : Turn M u c d := D.cd
  have dv : Turn M u d v := D.dv'
  have xb : Turn M a x b := D.xb
  have cy : Turn M d c y := D.cy
  have und : ∀ {i j}, M.H i j → M.H j i :=
    fun {i j} e => (h.adjacency j i).mp (h.graph.sym ((h.adjacency i j).mpr e))
  have other : ∀ {i j k}, Turn M i j k → M.H j k :=
    fun {i j k} t => ((t.rotate h).rotate h).edge
  have uv := va.edge
  have ua := ab.edge
  have ub := bc.edge
  have uc := cd.edge
  have ud := dv.edge
  have va' := other va
  have dv' := other dv
  have ax := xb.edge
  have dy := und (cy.rotate h).edge
  have du : h.graph.degree u = 5 := D.du
  have da : h.graph.degree a = 5 := D.da
  have db : h.graph.degree b = 5 := D.db
  have dc : h.graph.degree c = 5 := D.dc
  have dd : h.graph.degree d = 5 := D.dd
  have dx : h.graph.degree x = 5 := D.dx
  have dy' : h.graph.degree y = 5 := D.dy
  refine ⟨a,b,c,d,x,y,distinct h D,?_,?_,D.dv,uv,ua,ub,uc,ud,va',other ab,other bc,
    other cd,dv',ax,other xb,other cy,(cy.rotate h).edge⟩
  · have one {i j} (e : M.H i j) : h.graph.Ext i 2 j :=
      .step (.self 1) (.inl rfl) ((h.adjacency _ _).mpr e)
    have two {i j k} (e : M.H i j) (f : M.H j k) (lo : h.graph.degree j = 5) :
        h.graph.Ext i 2 k :=
      .step (.step (.self 0) (.inl rfl) ((h.adjacency _ _).mpr e))
        (.inr (by omega)) ((h.adjacency _ _).mpr f)
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨.self 2,one (und uv)⟩
    · exact ⟨one uv,.self 2⟩
    · exact ⟨one ua,one va'⟩
    · exact ⟨one ub,two (und uv) ub du⟩
    · exact ⟨one uc,two (und uv) uc du⟩
    · exact ⟨one ud,one (und dv')⟩
    · exact ⟨two ua ax da,two va' ax da⟩
    · exact ⟨two ud dy dd,two (und dv') dy dd⟩
  · simp [du,da,db,dc,dd,dx,dy']

#print axioms figure8
end Rotation
end DFlat.Rules
