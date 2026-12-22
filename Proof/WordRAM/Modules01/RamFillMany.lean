import RamFill
import RamFillLayout
import RamUnpackFormat
import RamKempeEdges

/-! Restore a sublist of non-touching patches. A loop invariant keeps the
coloring and activity mask for the patches not yet restored. -/
namespace DFlat.Ram.FillMany
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Local Outside Plane Plane.Rotation
open Structure Simultaneous DFlat.Ram.Physical.KempeGraph
variable {n e f : ℕ} {G : Rotation n e f} {B : Book} {X ps : List (MatchAt n)}

private theorem adj_reverse {x y : Fin (n+1)} (h : G.H x y) : G.H y x := by
  obtain ⟨d,hx,hy⟩ := h
  exact ⟨rev d,hy,by simpa only [head,rev_rev] using hx⟩

private theorem separated_symm {p q : MatchAt n} (h : Separated G B p q) : Separated G B q p :=
  fun y hy x hx => ⟨(h x hx y hy).1.symm,fun e => (h x hx y hy).2 (adj_reverse e)⟩

private theorem separated_members (sep : X.Pairwise (Separated G B))
    {p q : MatchAt n} (hp : p ∈ X) (hq : q ∈ X) (ne : p ≠ q) : Separated G B p q := by
  induction X with
  | nil => simp at hp
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sep
    rcases List.mem_cons.mp hp with rfl|hpt
    · exact head _ ((List.mem_cons.mp hq).resolve_left (Ne.symm ne))
    · rcases List.mem_cons.mp hq with rfl|hqt
      · exact separated_symm (head _ hpt)
      · exact ih tail hpt hqt

private theorem nodup_of_separated (sep : X.Pairwise (Separated G B)) : X.Nodup := by
  apply sep.imp
  intro p q apart eq
  subst q
  have join := (B p.1).belt.linked (B p.1).a (by simp)
  have mem : p.2 (B p.1).a.1 ∈ supportOf B p := mem_support.mpr ⟨_,join.1.1,join.1.2,rfl⟩
  exact (apart _ mem _ mem).1 rfl

private theorem belt_spoke {p : MatchAt n} (j : ℕ) (hi : j < (B p.1).g.ring) :
    ∃ s : Spoke, joins (B p.1).g s ∧ s.2 = j := by
  let d := B p.1
  have heads (a x : ℕ) (vs : List ℕ) :
      (chain a vs x).map Prod.snd = vs ++ [a] := by
    induction vs generalizing x with
    | nil => rfl
    | cons y ys ih => simp [chain,ih]
  have sub (x : Spoke) (ys : List Spoke) :
      (sides x ys).map Prod.snd ⊆ ys.map Prod.snd := by
    induction ys generalizing x with
    | nil => simp [sides]
    | cons y ys ih =>
      rw [sides,List.map_cons]
      split
      · exact fun _ m => List.mem_cons_of_mem _ (ih _ m)
      · exact List.cons_subset_cons _ (ih _)
  have mem : j ∈ (sides d.a (d.l ++ [d.a])).map Prod.snd := by
    rw [d.belt.boundary,heads]
    simp only [List.mem_append,List.mem_range',List.mem_singleton]
    by_cases h : j = 0
    · exact .inr h
    · have bound : j < d.g.ring := hi
      exact .inl ⟨j-1,by omega,by omega⟩
  obtain ⟨s,hs,eq⟩ := List.mem_map.mp (sub _ _ mem)
  exact ⟨s,d.belt.linked _ hs,eq⟩

private theorem ring_avoids {p q : MatchAt n} (placed : G.Placement (B p.1).g p.2)
    (sep : X.Pairwise (Separated G B)) (hp : p ∈ X) (hq : q ∈ X)
    {j : ℕ} (hj : j < (B p.1).g.ring) : ¬ interiorOf B q (p.2 j) := by
  obtain ⟨s,join,eq⟩ := belt_spoke j hj
  by_cases same : p = q
  · subst q
    rw [← eq]
    exact placed.outside join
  · intro bad
    have source : p.2 s.1 ∈ supportOf B p :=
      mem_support.mpr ⟨_,join.1.1,join.1.2,rfl⟩
    have edge : G.H (p.2 s.1) (p.2 j) := by rw [← eq]; exact placed.spoke join
    exact (separated_members sep hp hq same _ source _ (mem_support.mpr bad)).2 edge

private def attached (p : MatchAt n) (placed : G.Placement (B p.1).g p.2) :
    Attachment G.H (interiorOf B p) (B p.1).g ((Unpack.format B).ring p) := by
  let d := B p.1
  have outside (j) (hj : j < d.g.ring) : ¬ interiorOf B p (p.2 j) := by
    obtain ⟨s,join,eq⟩ := belt_spoke j hj
    rw [← eq]
    exact placed.outside join
  refine ⟨p.2,by simp [Unpack.format],?_,?_,fun _ => Iff.rfl,?_,?_⟩
  · intro j x hx
    change ((List.range d.g.ring).map p.2)[j]? = some x at hx
    have lt := (List.getElem?_eq_some_iff.mp hx).choose
    rw [List.length_map,List.length_range] at lt
    simpa [List.getElem?_map,List.getElem?_range lt] using hx
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    exact outside j (List.mem_range.mp hj)
  · exact fun i j ilo ihi jlo jhi h => placed.inj i j ⟨ilo,ihi⟩ ⟨jlo,jhi⟩ h
  · exact (placed.attachment d.belt.positive outside).incident

private theorem get_not_mem_take (i : Fin ps.length) (nd : ps.Nodup) :
    ps.get i ∉ ps.take i.val := by
  have h : (ps.take (i.val+1)).Nodup := nd.sublist (List.take_sublist _ _)
  rw [List.take_succ_eq_append_getElem i.isLt] at h
  intro mem
  exact (List.nodup_append.mp h).2.2 _ mem _ List.mem_cons_self rfl

private theorem mem_after (i : Fin ps.length) (q : MatchAt n) :
    q ∈ remaining X (ps.take (i.val+1)) ↔ q ∈ remaining X (ps.take i.val) ∧ q ≠ ps.get i := by
  simp only [mem_remaining,List.take_succ_eq_append_getElem i.isLt,List.mem_append,
    List.mem_singleton,not_or,and_assoc,List.get_eq_getElem]

private theorem deleted_before (i : Fin ps.length) (nd : ps.Nodup) (sub : ps.Sublist X)
    (x : Fin (n+1)) :
    deleted B (remaining X (ps.take i.val)) x ↔
      interiorOf B (ps.get i) x ∨ deleted B (remaining X (ps.take (i.val+1))) x := by
  constructor
  · rintro ⟨q,hq,hx⟩
    by_cases eq : q = ps.get i
    · exact .inl (eq ▸ hx)
    · exact .inr ⟨q,(mem_after i q).mpr ⟨hq,eq⟩,hx⟩
  · rintro (hx|⟨q,hq,hx⟩)
    · exact ⟨_,mem_remaining.mpr ⟨sub.subset (ps.get_mem i),get_not_mem_take i nd⟩,hx⟩
    · exact ⟨q,((mem_after i q).mp hq).1,hx⟩

private theorem not_deleted_after (i : Fin ps.length) (sub : ps.Sublist X)
    (sep : X.Pairwise (Separated G B)) {x : Fin (n+1)} (inside : interiorOf B (ps.get i) x) :
    ¬ deleted B (remaining X (ps.take (i.val+1))) x := by
  rintro ⟨q,hq,hx⟩
  obtain ⟨mem,ne⟩ := (mem_after i q).mp hq
  have sep' := separated_members sep (sub.subset (ps.get_mem i)) (mem_remaining.mp mem).1 ne.symm
  exact (sep' x (mem_support.mpr inside) x (mem_support.mpr hx)).1 rfl

private def colorWord (c : Fin (n+1) → Color) (x : ℕ) : Color :=
  if h : x < n+1 then c ⟨x,h⟩ else 0

@[simp] private theorem colorWord_at (c : Fin (n+1) → Color) (x : Fin (n+1)) :
    colorWord c x.val = c x := by simp [colorWord,x.isLt]

private def viewAt {w : ℕ} {s : State} {c : Fin (n+1) → Color} {as : Fin (n+1) → Bool}
    (small : ∀ i, (B i).g.ring+(B i).g.inner ≤ 37)
    (i : Fin ps.length) (rows : Batch.Stored (Unpack.format B) ps s) (paint : PaintAt s as c)
    (fit : n+1+8202+40*ps.length+40 < 2^w) (cursor : s.regs 481 = i.val) :
    Fill.View (fun i => (B i).g) := by
  let p := ps.get i
  refine ⟨s,w,n+1,i.val,p.1,fun j => (p.2 j).val,colorWord c,?_,cursor,
    ?_,?_,?_,fun j _ => (p.2 j).isLt,?_,?_⟩
  · have := i.isLt
    omega
  · exact (rows.data i 0).trans (congrArg some (Unpack.row_kind B p))
  · exact (rows.data i 1).trans (congrArg some (Unpack.row_ring B p))
  · intro j hj
    have := small p.1
    let y : Fin 40 := ⟨2+j,by omega⟩
    rw [Nat.add_assoc]
    exact (rows.data i y).trans (congrArg some (Unpack.row_vertex B p j hj y rfl))
  · by_contra! bad
    have lookup := paint.mask ⟨(s.arrs 400).length,bad⟩
    rw [List.getElem?_eq_none le_rfl] at lookup
    contradiction
  · intro x hx
    rw [colorWord,dite_eq_left hx]
    exact paint.colors ⟨x,hx⟩

private theorem view_border {w : ℕ} {s : State} {c : Fin (n+1) → Color} {as : Fin (n+1) → Bool}
    (small : ∀ i, (B i).g.ring+(B i).g.inner ≤ 37)
    (i : Fin ps.length) (rows : Batch.Stored (Unpack.format B) ps s) (paint : PaintAt s as c)
    (fit : n+1+8202+40*ps.length+40 < 2^w) (cursor : s.regs 481 = i.val) :
    Fill.borderColors (viewAt small i rows paint fit cursor) = ((Unpack.format B).ring (ps.get i)).map c := by
  simp only [Fill.borderColors,viewAt,Unpack.format,List.map_map,Function.comp_def,colorWord_at]

/-- Restore the records in array 403 in order. The active mask at the end
is exactly the complement of the interiors of the remaining records. -/
theorem ram_fill_many (B : Book) (small : ∀ i, (B i).g.ring+(B i).g.inner ≤ 37) :
    ∃ cmd : Cmd, ∃ C : ℕ,
      ∀ {n e f w : ℕ} (G : Rotation n e f) (ps X : List (MatchAt n))
        (c : Fin (n+1) → Color) (s : State),
        Batch.Stored (Unpack.format B) ps s → ps.Sublist X → X.Pairwise (Separated G B) →
        (∀ p ∈ ps, G.Placement (B p.1).g p.2) → Coloring (suspended G B X) c →
        PaintAt s (active B X) c →
        (∀ p ∈ ps, Extendible (B p.1).g 0 (((Unpack.format B).ring p).map c)) →
        n+1+8202+40*ps.length+40 < 2^w →
        ∃ u time d, Exec w cmd s u time ∧ time ≤ C*(ps.length+1) ∧
          Coloring (suspended G B (remaining X ps)) d ∧ PaintAt u (active B (remaining X ps)) d ∧
          (∀ x, ¬ deleted B X x → d x = c x) ∧
          (∀ j : Arr, j ≠ 400 → j ≠ 401 → u.arrs j = s.arrs j) ∧
          ∀ r : Reg, r ≠ 481 → r ≠ 482 → u.regs r = s.regs r := by
  classical
  obtain ⟨body,C,run⟩ := Fill.ram_fill (fun i => (B i).g) small
  refine ⟨.seq (.assign 481 (.const 0)) (forUp 481 (.reg 455) body),C+8,?_⟩
  intro n e f w G ps X c s rows sub sep placed proper paint ready fit
  have nd := (nodup_of_separated sep).sublist sub
  let left (i : ℕ) := remaining X (ps.take i)
  let Inv (i : ℕ) (u : State) :=
    u.regs 481 = i ∧
    (∀ r : Reg, r ≠ 481 → r ≠ 482 → u.regs r = s.regs r) ∧
    (∀ j : Arr, j ≠ 400 → j ≠ 401 → u.arrs j = s.arrs j) ∧
    ∃ d : Fin (n+1) → Color, PaintAt u (active B (left i)) d ∧
      Coloring (suspended G B (left i)) d ∧ ∀ x, ¬ deleted B X x → d x = c x
  have test (i) (_ : i ≤ ps.length) (u : State) (h : Inv i u) :
      u.regs 481 = i ∧ (Expr.reg 455).eval w u = some ps.length := by
    have count := (h.2.1 _ (by decide) (by decide)).trans rows.count
    exact ⟨h.1,by simp [count,show ps.length < 2^w by omega]⟩
  have step : ∀ i < ps.length, ⦃Inv i⦄[w] body
      ⦃fun t => Inv (i+1) (t.setReg 481 (i+1)) ∧ t.regs 481 = i⦄ ≤ fun _ => C := by
    rintro j hj u ⟨cursor,regs,arr,curr,stored,col,outside⟩
    let i : Fin ps.length := ⟨j,hj⟩
    let p := ps.get i
    have hp : p ∈ ps := ps.get_mem i
    have pPlace := placed p hp
    have record := rows.keep ((regs _ (by decide) (by decide)).trans rows.count) (arr _ (by decide) (by decide))
    let v := viewAt small i record stored fit cursor
    have words : Fill.borderColors v = ((Unpack.format B).ring p).map curr :=
      view_border small i record stored fit cursor
    have level : Extendible (B p.1).g 0 (((Unpack.format B).ring p).map curr) := by
      rw [List.map_congr_left (g := c) (fun x hx => outside x ?_)]
      · exact ready p hp
      · rintro ⟨q,hq,h⟩
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
        exact ring_avoids pPlace sep (sub.subset hp) hq (List.mem_range.mp hy) h
    have fillLevel : Extendible ((fun i => (B i).g) v.id) 0 (Fill.borderColors v) := by
      rw [words]
      exact level
    obtain ⟨t,time,ex,tm,success,_,aFrame,rFrame⟩ := run v
    have result : t = (Fill.edited v).setReg 482 1 := success fillLevel
    let J := suspended G B (left (j+1))
    have del (x) : deleted B (left j) x ↔ interiorOf B p x ∨ deleted B (left (j+1)) x :=
      deleted_before i nd sub x
    have erase : Coloring (Plane.delete J (interiorOf B p)) curr := by
      intro x y e
      have edge : J x y := e.1
      exact col x y ⟨edge.1,fun h => (del x).mp h |>.elim e.2.1 edge.2.1,
        fun h => (del y).mp h |>.elim e.2.2 edge.2.2⟩
    obtain ⟨d,good,internal,external⟩ :=
      fill_attached (attached p pPlace) (fun _ _ e => e.1) erase level
    have inj (a b : ℕ) (ha : (B p.1).g.ring ≤ a) (hb : a < (B p.1).g.ring+(B p.1).g.inner)
        (hc : (B p.1).g.ring ≤ b) (hd : b < (B p.1).g.ring+(B p.1).g.inner)
        (same : (p.2 a).val = (p.2 b).val) : a = b :=
      pPlace.inj a b ⟨ha,hb⟩ ⟨hc,hd⟩ (Fin.ext same)
    have inside (a) (lo : (B p.1).g.ring ≤ a) (hi : a < (B p.1).g.ring+(B p.1).g.inner) :
        (t.arrs 400)[(p.2 a).val]? = some 1 ∧ (t.arrs 401)[(p.2 a).val]? = some (d (p.2 a)).val := by
      rw [result,State.setReg_arrs]
      have data := Fill.edited_at v inj a lo hi
      have value : d (p.2 a) = fill (B p.1).g (((Unpack.format B).ring p).map curr) a :=
        internal a lo hi
      rw [value,← words]
      exact data
    have other (x : Fin (n+1)) (miss : ¬ interiorOf B p x) :
        (t.arrs 400)[x.val]? = (u.arrs 400)[x.val]? ∧ (t.arrs 401)[x.val]? = (u.arrs 401)[x.val]? := by
      rw [result,State.setReg_arrs]
      apply Fill.edited_elsewhere
      intro a lo hi eq
      exact miss ⟨a,lo,hi,Fin.ext eq⟩
    have post : PaintAt t (active B (left (j+1))) d := by
      constructor
      · intro x
        by_cases hit : interiorOf B p x
        · have yes := active_iff.mpr (not_deleted_after i sub sep hit)
          rw [yes]
          obtain ⟨a,lo,hi,rfl⟩ := hit
          exact (inside a lo hi).1
        · have eq : active B (left (j+1)) x = active B (left j) x := by
            have same : deleted B (left j) x = deleted B (left (j+1)) x :=
              propext ((del x).trans (by simp [hit]))
            simp only [active,same]
          rw [eq,(other x hit).1]
          exact stored.mask x
      · intro x
        by_cases hit : interiorOf B p x
        · obtain ⟨a,lo,hi,rfl⟩ := hit
          exact (inside a lo hi).2
        · rw [(other x hit).2,external x hit]
          exact stored.colors x
    refine ⟨t,time,ex,tm,⟨rfl,?_,?_,d,⟨post.mask,post.colors⟩,good,?_⟩,
      (rFrame 481 (by decide)).trans cursor⟩
    · intro r notCursor notFlag
      rw [State.setReg_regs_ne _ _ notCursor]
      exact (rFrame r notFlag).trans (regs r notCursor notFlag)
    · intro a na nb
      exact (aFrame a na nb).trans (arr a na nb)
    · intro x h
      exact (external x (fun hx => h ⟨p,sub.subset hp,hx⟩)).trans (outside x h)
  let init := s.setReg 481 0
  have begin : Inv 0 init := by
    have same : left 0 = X := by simp [left,remaining]
    refine ⟨rfl,fun r ne _ => State.setReg_regs_ne _ _ ne,fun _ _ _ => rfl,c,?_,?_,fun _ _ => rfl⟩
    · rw [same]
      exact ⟨paint.mask,paint.colors⟩
    · rwa [same]
  obtain ⟨u,time,loop,bound,_,regs,arr,d,stored,coloring,outside⟩ :=
    Triple.forUp_const Inv ps.length C (by omega) (by omega) test step init begin
  have start : Exec w (.assign 481 (.const 0)) s init 2 :=
    Exec.assign (eval_const (show 0 < 2^w by omega))
  have same : left ps.length = remaining X ps := by simp [left]
  rw [same] at stored coloring
  refine ⟨u,_,d,start.seq loop,?_,coloring,stored,outside,arr,regs⟩
  rw [Expr.cost_reg] at bound
  rw [Nat.mul_comm ps.length] at bound
  have cost : 1+6+C = C+7 := by omega
  rw [cost,Nat.add_mul] at bound
  change time ≤ 3+(C*ps.length+7*ps.length) at bound
  rw [Nat.mul_add,Nat.mul_one,Nat.add_mul]
  omega

end DFlat.Ram.FillMany
