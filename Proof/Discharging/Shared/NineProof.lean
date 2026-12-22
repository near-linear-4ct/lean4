import NineSafe

/-! A proof for one localized copy can be reused in every word refining
its degree requirements. Wildcard 9 keeps the two rim triangles, without
requiring the rest of the rotation at that spoke. -/
namespace DFlat.Cartwheel.Cover
open Plane Rules Rules.Rotation Rules.Wheel Structure

structure Key where
  base : List Nat
  clause : List Nat

def get (a : List Nat) (i : Nat) := (a[i-1]?).getD 9

def refines (a l : List Nat) :=
  (a.length == l.length) && (rim a.length).all fun i => get a i == 9 || get a i == get l i

def Excludes (k : Key) := ∀ w, refines k.base w = true → Safe w [k.clause]

private theorem weak {i d z : Nat} : Fan.triples d i 9 ⊆ Fan.triples d i z := by
  intro p h
  obtain ⟨a,ha,mem⟩ := List.mem_flatMap.mp h
  change a ∈ [(1,2)] at ha
  obtain rfl := List.mem_singleton.mp ha
  exact List.mem_flatMap.mpr ⟨(1,2),by unfold Fan.front; split <;> exact List.mem_cons_self,mem⟩

private theorem mono {a w : List Nat} (h : refines a w = true) : Fan.triangles a ⊆ Fan.triangles w := by
  simp only [refines,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,Bool.or_eq_true] at h
  intro p hp
  unfold Fan.triangles at *
  rw [← h.1]
  rcases List.mem_append.mp hp with m|m
  · exact List.mem_append_left _ m
  obtain ⟨i,hi,t⟩ := List.mem_flatMap.mp m
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,hi,?_⟩)
  change p ∈ Fan.triples _ _ (get a i) at t
  change p ∈ Fan.triples _ _ (get w i)
  rcases h.2 i hi with e|e
  · rw [e] at t; exact weak t
  · rwa [← e]

private def tied (a : List Nat) (i : Nat) :=
  (Fan.triangles a).any fun p =>
    (rim a.length).contains p.1 && get a p.1 ≤ 8 &&
      (p.2.1 == i || p.2.2 == i)

def meets (k : Key) (p : Nat × Nat) : Bool :=
  if p.1 = 0 then p.2 == k.base.length
  else if p.1 ≤ k.base.length then (p.2 ≤ 8) && get k.base p.1 == p.2
  else ((5 ≤ p.2 && p.2 ≤ 8) && k.clause.contains (10*p.1+p.2)) && tied k.base p.1

noncomputable def fits (k : Key) (m : Probe.Evidence) :=
  Probe.check (catalogue m.id) (Structure.start m.id) (rest m.id) m (Fan.triangles k.base) &&
    (Probe.needs (catalogue m.id) m).all (meets k)

variable {n e f : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}
    {x : Fin (n+1)} {F : Nat → Fin (n+1)} {a w : List Nat} {i : Nat}

private theorem neighbor (spins : ∀ p ∈ Fan.triangles a, Turn G (F p.1) (F p.2.1) (F p.2.2))
    (hi : i ∈ rim a.length) : G.H (F 0) (F i) := by
  have h : i ∈ (turns (rim a.length)).map Prod.fst := by
    unfold turns
    rw [List.map_fst_zip]
    · exact hi
    · simp only [List.length_append,List.length_drop,List.length_take]; omega
  obtain ⟨⟨j,k⟩,m,rfl⟩ := List.mem_map.mp h
  have turn : Turn G (F 0) (F j) (F k) := spins (0,j,k)
    (List.mem_append_left _ (List.mem_flatMap.mpr ⟨(j,k),m,List.mem_cons_self⟩))
  exact turn.edge

private theorem rim_degree (word : (rim w.length).map (stamp t ∘ F) = w)
    (refineWord : refines a w = true) (hi : i ∈ rim a.length) (small : get a i ≤ 8) :
    t.graph.degree (F i) = get a i := by
  simp only [refines,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,Bool.or_eq_true] at refineWord
  have e := (refineWord.2 i hi).resolve_left (by omega)
  obtain ⟨j,hj,eq⟩ := List.mem_range'.mp hi
  have lt : j < (rim w.length).length := by simp [rim]; omega
  have same := congrArg (fun l : List Nat => (l[j]?).getD 9) word
  simp only [List.getElem?_map,List.getElem?_eq_getElem lt,Option.map_some,Option.getD_some,
    Function.comp_apply] at same
  rw [e,get,show i-1 = j by omega,← same]
  rw [show (rim w.length)[j] = i by simp [rim]; omega,stamp]
  have stone : min (t.graph.degree (F i)) 9 ≤ 8 := by
    rw [e,get,show i-1 = j by omega,← same] at small
    rwa [show (rim w.length)[j] = i by simp [rim]; omega] at small
  omega

private theorem low (no : ¬ found G (t.graph.Ball x 2)) {y}
    (mem : t.graph.Ext x 2 y) : 5 ≤ t.graph.degree y := by
  apply Classical.byContradiction
  intro small
  obtain ⟨idx,V,_,app,_,sing⟩ := low_appearance (x:=y) t (by omega)
  apply no
  refine ⟨.inr (idx,V),.inr app,⟨y,(sing y).mpr rfl⟩,?_⟩
  intro v hv
  rw [(sing v).mp hv]
  exact ⟨mem,.inr (by omega)⟩

theorem sound {k : Key} {m : Probe.Evidence} (check : fits k m = true) : Excludes k := by
  intro w refines _ _ _ G t x F center root word spins no clause mem yes
  obtain rfl := List.mem_singleton.mp mem
  have spin : ∀ p ∈ Fan.triangles k.base, Turn G (F p.1) (F p.2.1) (F p.2.2) :=
    fun _ h => spins _ (mono refines h)
  have len := beq_iff_eq.mp (Bool.and_eq_true_iff.mp refines).1
  apply no
  obtain ⟨valid,ok⟩ := Bool.and_eq_true_iff.mp check
  apply Probe.found_of_check (F:=F) (m:=m) t spin _ valid
  rintro ⟨i,d⟩ h
  have cond := List.all_eq_true.mp ok _ h
  simp only [meets] at cond
  change t.graph.degree (F i) = d ∧ t.graph.Ball x 2 (F i)
  split at cond
  · have := beq_iff_eq.mp cond
    subst i
    rw [root]
    exact ⟨by omega,.self _,.inl rfl⟩
  split at cond
  · simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at cond
    have hi : i ∈ rim k.base.length := List.mem_range'.mpr ⟨i-1,by omega,by omega⟩
    have eq := rim_degree word refines hi (by omega)
    have near := neighbor spin hi
    rw [root] at near
    exact ⟨eq.trans cond.2,.step (.self 1) (.inl rfl) ((t.adjacency _ _).mpr near),.inr (by omega)⟩
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at cond
  obtain ⟨⟨⟨lo,hi⟩,present⟩,link⟩ := cond
  simp only [tied,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    List.contains_iff_mem,Bool.or_eq_true] at link
  obtain ⟨p,hp,⟨onRim,cap⟩,edge⟩ := link
  have angle := spin _ hp
  have extension : G.H (F p.1) (F i) := by
    rcases edge with rfl|rfl
    · exact angle.edge
    · exact angle.again.choose_spec.edge
  have start := neighbor spin onRim
  rw [root] at start
  have step : t.graph.Ext x 2 (F i) :=
    .step (.one ((t.adjacency _ _).mpr start))
      (.inr (Nat.le_trans (Nat.le_of_eq (rim_degree word refines onRim cap)) cap))
      ((t.adjacency _ _).mpr extension)
  have cond := yes _ present
  rw [show (10*i+d)/10 = i by omega,show (10*i+d)%10 = d by omega,stamp] at cond
  have min := low no step
  exact ⟨by omega,step,.inr (by omega)⟩

/-- Data for compact, shared local certificates. -/
def digits (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, z => (z%base) :: digits base n (z/base)

def raw (n a m z : Nat) : Key := ⟨digits 10 n a,digits 512 m z⟩

def unpackRows : Nat → Nat → List (List Nat)
  | 0, _ => []
  | n+1, z =>
    let rest := unpackRows n (z/64)
    if z%64 = 0 then []::rest
    else match rest with
      | [] => [[z%64-1]]
      | a::as => ((z%64-1)::a)::as

def evidence (i : Fin 8202) (n a m z : Nat) : Probe.Evidence :=
  ⟨i,⟨digits 64 n a,unpackRows m z⟩⟩

noncomputable def checkTable : List Key → List Probe.Evidence → Bool
  | [], [] => true
  | k::ks, m::ms => fits k m && checkTable ks ms
  | _, _ => false

def Packed (ks : List Key) := ∀ k ∈ ks, Excludes k

theorem table_sound {ks : List Key} (ms : List Probe.Evidence)
    (h : checkTable ks ms = true) : Packed ks := by
  induction ks generalizing ms with
  | nil => simp [Packed]
  | cons k ks ih =>
    cases ms with
    | nil => contradiction
    | cons m ms =>
      obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
      intro a ha
      rcases List.mem_cons.mp ha with rfl|mem
      · exact sound h₁
      exact ih ms h₂ _ mem

end DFlat.Cartwheel.Cover
