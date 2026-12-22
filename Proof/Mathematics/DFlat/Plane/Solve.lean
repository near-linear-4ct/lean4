import DFlat.Plane.Restrict
import DFlat.Plane.Contract
import DFlat.Plane.CutSideFan
import DFlat.Plane.Augment
import DFlat.Cycles.Replacement

/-! Recursive coloring over a single chordless obstruction. The
inductive hypothesis is only for strictly smaller sphere triangulations. -/
namespace DFlat.Plane.Rotation.Solve
open Outside Cycles
variable {n e f N : Nat} {G : Rotation n e f} {ds : List (Dart e)}
  {s : G.Sides ds} {q : Bool} {x y z w : Fin (n+1)}

def Colored (G : Rotation n e f) := ∃ c, Coloring G.H c
def Smaller (N : Nat) :=
  ∀ {n e f}, ∀ G : Rotation n e f, n+1 < N → G.Triangulated → Colored G

theorem basic (h : Smaller N) (le : n+1 < N) (simpG : G.Simple) (sph : G.Spherical) :
    Colored G := by
  by_cases big : 4 ≤ n+1
  · obtain ⟨m,g,A,t,_,aug⟩ := triangulate simpG sph big
    obtain ⟨c,hc⟩ := h A le t
    exact ⟨c,aug.coloring hc⟩
  · refine ⟨fun i => ⟨i.val,by omega⟩,?_⟩
    rintro _ _ ⟨d,rfl,rfl⟩ eq
    exact simpG.noLoop d (Fin.ext (congrArg (Fin.val (n:=4)) eq))

def Fans (s : G.Sides ds) :=
  ∀ q x, x ∈ ds.map G.tail →
    ∃ m k l, ∃ M : Rotation m k l, M.Triangulated ∧ m+1 < n+1 ∧
    ∃ p : Fin (n+1) → Fin (m+1),
      (∀ u v, s.region q u → s.region q v → p u = p v → u = v) ∧
      (∀ u v, s.restrict q u v → M.H (p u) (p v)) ∧
      (∀ y ∈ ds.map G.tail, y ≠ x → M.H (p x) (p y))

theorem single (h : Smaller (n+1)) (fan : Fans s) (q : Bool) (hx : x ∈ ds.map G.tail) :
    ∃ c, Coloring (s.restrict q) c ∧ ∀ v ∈ ds.map G.tail, v ≠ x → c v ≠ c x := by
  obtain ⟨_,_,_,M,t,lt,p,_,keep,add⟩ := fan q x hx
  obtain ⟨c,hc⟩ := h M lt t
  exact ⟨c ∘ p,fun i j e => hc _ _ (keep _ _ e),fun v hv ne => (hc _ _ (add _ hv ne)).symm⟩

theorem identify (h : Smaller (n+1)) (fan : Fans s)
    (q : Bool) (hx : x ∈ ds.map G.tail) (hy : y ∈ ds.map G.tail)
    (ne : y ≠ x) (nonedge : ¬G.H x y) :
    ∃ c, Coloring (s.restrict q) c ∧ c x = c y := by
  obtain ⟨m,_,_,M,t,lt,p,inj,keep,add⟩ := fan q x hx
  obtain ⟨d,src,dst⟩ := add y hy ne
  obtain ⟨_,A,r,sph,_,same,collision,edge⟩ := Contract.shrink t d
  change M.head d = p y at dst
  rw [src,dst] at same collision
  have size := t.order
  obtain ⟨_,_,H,ok,sp,adj⟩ := simplify A sph (by omega)
  obtain ⟨c,hc⟩ := basic h (by omega) ok sp
  refine ⟨c ∘ r ∘ p,?_,congrArg c same⟩
  intro i j e
  have sep : r (p i) ≠ r (p j) := by
    intro eq
    rcases collision _ _ eq with eq'|⟨u,v⟩|⟨u,v⟩
    · obtain ⟨a,b,d'⟩ := keep _ _ e
      exact t.noLoop a (b.trans (eq'.trans d'.symm))
    · have a := inj i x e.2.1 (.inl hx) u
      have b := inj j y e.2.2 (.inl hy) v
      exact nonedge (a ▸ b ▸ e.1)
    · have a := inj i y e.2.1 (.inl hy) u
      have b := inj j x e.2.2 (.inl hx) v
      exact nonedge (reverse_adj (show G.H y x from a ▸ b ▸ e.1))
  exact hc _ _ ((adj _ _).mpr ⟨edge _ _ (keep _ _ e) sep,sep⟩)

theorem noChord (free : G.Chordless ds) (hx : x ∈ ds.map G.tail) (hy : y ∈ ds.map G.tail)
    (ab : (x,y) ∉ ds.map G.arc) (ba : (y,x) ∉ ds.map G.arc) : ¬G.H x y := by
  rintro ⟨d,rfl,rfl⟩
  rcases free d hx hy with m|m
  · exact ab (List.mem_map.mpr ⟨d,m,rfl⟩)
  · exact ba (List.mem_map.mpr ⟨rev d,m,by simp [Rotation.arc,head]⟩)

theorem triangle (h : Smaller (n+1)) (sp : ObstructionSplit G ds s) (cy : G.Cycle ds)
    (len : ds.length = 3) : Colored G := by
  have solve (q : Bool) (a : s.Disk q) : Colored a.graph := by
    have hi := sp.size q
    have ord := a.tri.order
    exact h _ (by omega) a.tri
  obtain ⟨l⟩ := sp.triangle len true
  obtain ⟨r⟩ := sp.triangle len false
  obtain ⟨_,u⟩ := solve _ l
  obtain ⟨_,v⟩ := solve _ r
  obtain ⟨c,hc,_⟩ := l.glue r cy len u v
  exact ⟨c,hc⟩

theorem square (h : Smaller (n+1)) (fan : Fans s) (sp : ObstructionSplit G ds s)
    (cy : G.Cycle ds) (sph : G.Spherical) (free : G.Chordless ds)
    (boundary : ds.map G.tail = [x,y,z,w]) : Colored G := by
  have points := cy.simple
  rw [boundary] at points
  simp at points
  have mem (u) : u ∈ ds.map G.tail ↔ u = x ∨ u = y ∨ u = z ∨ u = w := by simp [boundary]
  have mx := (mem x).mpr (by simp)
  have my := (mem y).mpr (by simp)
  have mz := (mem z).mpr (by simp)
  have mw := (mem w).mpr (by simp)
  have arcs := boundary_arcs cy boundary
  have nxz : ¬G.H x z := noChord free mx mz
    (by rw [arcs];simp [chain];grind) (by rw [arcs];simp [chain];grind)
  have nyw : ¬G.H y w := noChord free my mw
    (by rw [arcs];simp [chain];grind) (by rw [arcs];simp [chain];grind)
  obtain ⟨left,hc,_⟩ := single h fan true mx
  obtain ⟨_,j,m,_,_,glue⟩ := square_glue cy sp.exactCut sph free boundary hc
  have right : ∃ c, Coloring (s.restrict false) c ∧ Four.accepts j m (c x) (c y) (c z) (c w) := by
    cases j <;> cases m
    all_goals first
      | exact identify h fan false mx mz (by grind) nxz
      | exact identify h fan false my mw (by grind) nyw
      | (obtain ⟨r,col,diff⟩ := single h fan false mx
         exact ⟨r,col,Ne.symm (diff z mz (by grind))⟩)
      | (obtain ⟨r,col,diff⟩ := single h fan false my
         exact ⟨r,col,Ne.symm (diff w mw (by grind))⟩)
  obtain ⟨r,col,ok⟩ := right
  obtain ⟨_,_,c,hc,_⟩ := glue r col ok
  exact ⟨c,hc⟩

theorem extra (h : Smaller (n+1)) (sp : ObstructionSplit G ds s) (len : ds.length = 5)
    (q : Bool) :
    ∃ c, Coloring (s.restrict q) c ∧ ∃ k, ∀ v ∈ ds.map G.tail, c v ≠ k := by
  obtain ⟨p⟩ := sp.cap q
  have size := sp.shrink len q
  rw [s.cap_length] at size
  obtain ⟨c,col⟩ := h p.graph size p.tri
  obtain ⟨good,miss⟩ := p.coloring col
  exact ⟨_,good,c p.apex,miss⟩

theorem rotated {r p : Five.Ring (Fin (n+1))} (sh : Five.Shift r p)
    (cy : G.Cycle ds) (free : G.Chordless ds) (bd : ds.map G.tail = r.vertices) :
    p.c ≠ p.a ∧ ¬G.H p.a p.c := by
  have nod := cy.simple
  rw [bd] at nod
  have mem (x) (m : x ∈ p.vertices) : x ∈ ds.map G.tail := bd ▸ (sh.invariant x).mp m
  have arcs := boundary_arcs (x:=r.a) (xs:=[r.b,r.c,r.d,r.e]) cy bd
  have sub (v) (h : v ∈ ds.map G.arc) : v ∈ p.arcs := by
    rw [arcs] at h
    rcases sh with rfl|rfl|rfl|rfl|rfl <;> simp [Five.Ring.arcs,Five.Ring.rot,chain] at * <;> grind
  have nd : p.vertices.Nodup := by
    rcases sh with rfl|rfl|rfl|rfl|rfl <;> simp [Five.Ring.vertices,Five.Ring.rot] at nod ⊢ <;> grind
  simp [Five.Ring.vertices] at nd
  refine ⟨by grind,noChord free (mem _ (by simp [Five.Ring.vertices])) (mem _ (by simp [Five.Ring.vertices])) ?_ ?_⟩
  all_goals intro bad;have := sub _ bad;simp [Five.Ring.arcs,chain] at this;grind

theorem pentagon (h : Smaller (n+1)) (fan : Fans s)
    (sp : ObstructionSplit G ds s) (cy : G.Cycle ds) (sph : G.Spherical) (free : G.Chordless ds)
    (len : ds.length = 5) {r : Five.Ring (Fin (n+1))} (bd : ds.map G.tail = r.vertices) :
    Colored G := by
  obtain ⟨left,col,k,miss⟩ := extra h sp len true
  rw [bd] at miss
  have three := (Five.apex_iff r left).mp ⟨k,miss⟩
  obtain ⟨_,_,_,p,sh,m,glue⟩ := pentagon_glue cy sp.exactCut sph free bd col three
  have mem (x) (m : x ∈ p.vertices) : x ∈ ds.map G.tail := bd ▸ (sh.invariant x).mp m
  have ma := mem p.a (by simp [Five.Ring.vertices])
  have mc := mem p.c (by simp [Five.Ring.vertices])
  have right : ∃ c, Coloring (s.restrict false) c ∧ Five.Matches m (c ∘ p.atPos) := by
    cases m with
    | single =>
      obtain ⟨c,hc,only⟩ := single h fan false ma
      have disk : r.Disk (s.restrict false) := by
        obtain ⟨edges,ord⟩ := sp.boundary false
        rw [boundary_arcs (x:=r.a) (xs:=[r.b,r.c,r.d,r.e]) cy bd] at edges ord
        exact ⟨edges,ord⟩
      obtain ⟨ne,_⟩ := rotated sh cy free bd
      have nd : p.a ≠ p.d := by
        have nod := cy.simple
        rw [bd] at nod
        rcases sh with rfl|rfl|rfl|rfl|rfl <;> simp [Five.Ring.vertices,Five.Ring.rot] at nod ⊢ <;> grind
      refine ⟨c,hc,(Five.replace_iff p .single c ((sh.disk disk).proper hc)).mp ?_⟩
      intro i hi
      change i ∈ [p.c,p.d] at hi
      simp at hi
      rcases hi with rfl | rfl
      · exact only _ mc ne
      · exact only _ (mem _ (by simp [Five.Ring.vertices])) nd.symm
    | equal =>
      obtain ⟨ne,freeEdge⟩ := rotated sh cy free bd
      exact identify h fan false ma mc ne freeEdge
    | three =>
      obtain ⟨c,hc,v,forbid⟩ := extra h sp len false
      exact ⟨c,hc,(Five.apex_iff p c).mp ⟨v,fun i hi => forbid i (mem i hi)⟩⟩
  obtain ⟨c,hc,accept⟩ := right
  obtain ⟨_,_,d,hd,_⟩ := glue c hc accept
  exact ⟨d,hd⟩

theorem separated (h : Smaller (n+1)) (sp : ObstructionSplit G ds s)
    (fans : ds.length = 4 ∨ ds.length = 5 → Fans s) (cy : G.Cycle ds)
    (bound : ds.length ≤ 5) (sph : G.Spherical) (free : G.Chordless ds) : Colored G := by
  have lo := cy.length
  by_cases three : ds.length = 3
  · exact triangle h sp cy three
  have fan := fans (by omega)
  have len : (ds.map G.tail).length = ds.length := List.length_map _
  match bd : ds.map G.tail with
  | [x,y,z,w] => exact square h fan sp cy sph free bd
  | [x,y,z,w,v] =>
    rw [bd] at len
    exact pentagon h fan sp cy sph free len.symm (r:=⟨x,y,z,w,v⟩) bd
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_::_ =>
    rw [bd] at len
    simp only [List.length_cons,List.length_nil] at len
    omega


theorem cycle (h : Smaller (n+1)) (t : G.Triangulated)
    (obs : G.Obstructing ds) (free : G.Chordless ds) : Colored G := by
  obtain ⟨cy,hi,s,ex,occ⟩ := obs
  have sp : ObstructionSplit G ds s := by
    refine ⟨ex,fun _ _ => Sides.two_components t cy free ex,
      fun q => s.inside_size (occ q),fun q => (s.shorter cy occ q).2.1,
      s.vertex_count cy,s.edge_count cy ex,fun q => ⟨Sides.edges cy s q,Sides.disk cy ex t.sphere free q⟩,
      s.disks t cy free ex occ,s.pieces t cy free ex,?_,fun len q => (s.cap_size q cy occ).2.2 len⟩
    rw [s.sum_sizes cy]
    omega
  exact separated h sp (fun len => s.fan t cy free ex occ len) cy hi t.sphere free

#print axioms cycle
end DFlat.Plane.Rotation.Solve
