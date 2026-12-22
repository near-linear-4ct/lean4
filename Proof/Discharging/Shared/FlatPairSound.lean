import TenStamp
import DFlat.Flat.PairData
import DFlat.Flat.PairProof

namespace DFlat.Cartwheel.Probe
open Plane Structure Trace Rules Rules.Wheel
variable {n e f : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}
    {g : Patch} {m : Evidence} {tri : Triples} {s : Spoke} {l : List Spoke}
    {F : Nat → Fin (n+1)} {x : Fin (n+1)}

theorem alignOn {P : Fin (n+1) → Prop} (t : G.Triangulated)
    (spins : ∀ p ∈ tri, Rules.Rotation.Turn G (F p.1) (F p.2.1) (F p.2.2))
    (meets : ∀ p ∈ needs g m, t.graph.degree (F p.1) = p.2 ∧ P (F p.1))
    (ok : check g s l m tri = true) :
    ∃ u, Star.Aligned t g m.copy.orders u ∧ ∀ i, Internal g i → P (u i) := by
  classical
  have exactAt (i) (hi : Internal g i) :=
    meets _ (List.mem_map_of_mem (f:=fun i => (addr m i,(Star.row g m.copy.orders i).length))
      (mem_vertices.mpr hi))
  obtain ⟨shape,rows⟩ := Bool.and_eq_true_iff.mp ok
  simp only [List.all_eq_true,mem_vertices,test,Bool.and_eq_true,distinct_iff,
    List.contains_iff_mem,mem_neighbors,List.any_eq_true,decide_eq_true_eq] at rows
  let base := F ∘ addr m
  have fill (i : Nat) (hi : Internal g i) :
      ∃ w, (∀ j, present m j = true → w j = base j) ∧
        ((Star.row g m.copy.orders i).map w).Perm (t.graph.nb (base i)) ∧
        ∀ p ∈ turns (Star.row g m.copy.orders i), Rules.Rotation.Turn G (base i) (w p.1) (w p.2) := by
    obtain ⟨⟨⟨⟨⟨⟨⟨_,nd⟩,_⟩,_⟩,ne⟩,gap⟩,edges⟩,spin⟩ := rows i hi
    apply Rules.Rotation.expand t nd (exactAt i hi).1.symm ne gap
    · intro j hj known
      have edge := edges j hj
      simp only [known,Bool.not_true,Bool.false_or,List.any_eq_true,Bool.and_eq_true,
        beq_iff_eq] at edge
      obtain ⟨p,hp,e₁,e₂⟩ := edge
      rcases Bool.or_eq_true_iff.mp e₂ with h|h
      · have e := (spins p hp).edge
        rw [e₁,beq_iff_eq.mp h] at e
        exact e
      · have e := (spins p hp).again.choose_spec.edge
        rw [e₁,beq_iff_eq.mp h] at e
        exact e
    · intro p hp hp₁ hp₂
      have a := spin p hp
      simp only [hp₁,hp₂,Bool.and_self,Bool.not_true,Bool.false_or] at a
      exact spins _ (List.contains_iff_mem.mp a)
  let f := fun i => if hi : Internal g i then (fill i hi).choose else F
  have eq (i) (hi : Internal g i) : f i = (fill i hi).choose := by simp [f,hi]
  have loc : Star.Local t g m.copy.orders base f := by
    constructor
    · intro i hi j
      obtain ⟨⟨⟨⟨⟨⟨_,a⟩,b⟩,_⟩,_⟩,_⟩,_⟩ := rows i hi
      exact ⟨a j,b j⟩
    · intro i hi j hj
      rw [eq i hi]
      exact (fill i hi).choose_spec.1 _ (rows j hj).1.1.1.1.1.1.1
    · intro i hi
      rw [eq i hi]
      exact (fill i hi).choose_spec.2.1
    · intro i hi j k z
      rw [eq i hi]
      exact (fill i hi).choose_spec.2.2 (j,k) (List.contains_iff_mem.mp z)
  obtain ⟨u,hu,al⟩ := Star.align loc shape
  refine ⟨u,al,?_⟩
  intro i hi
  rw [hu i hi]
  exact (exactAt i hi).2

theorem found_on {P : Fin (n+1) → Prop} (t : G.Triangulated)
    (spins : ∀ p ∈ tri, Rules.Rotation.Turn G (F p.1) (F p.2.1) (F p.2.2))
    (meets : ∀ p ∈ needs (catalogue m.id) m, t.graph.degree (F p.1) = p.2 ∧ P (F p.1))
    (ok : check (catalogue m.id) (Structure.start m.id) (rest m.id) m tri = true) :
    found G (P) := by
  obtain ⟨w,al,within⟩ := alignOn t spins meets ok
  have shape := (Bool.and_eq_true_iff.mp ok).1
  have sub (y) (h : Plane.Rotation.interior (catalogue m.id) w y) : P y := by
    obtain ⟨i,lo,hi,rfl⟩ := h
    exact within i ⟨lo,hi⟩
  by_cases h : ShortIn (catalogue m.id) G w
  · obtain ⟨ds,obs,short,incl⟩ := h
    refine ⟨.inl ds,.inl ⟨obs,short⟩,?_,fun u hm => sub u (incl u hm)⟩
    have sz := obs.1.length
    cases ds with
    | nil => simp at sz
    | cons d ds => exact ⟨G.tail d,by simp [support]⟩
  have imm := al.immersion shape
  have app : Appears G m.id w := ⟨imm.embed t h (catalogue_properties m.id).diameter,
    imm.toStars,fun _ => al.neighbor shape,al.direction shape (catalogue_belt m.id)⟩
  have first := (catalogue_belt m.id).linked _
    (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  exact ⟨.inr (m.id,w),.inr app,⟨_,(Structure.start m.id).1,first.1.1,first.1.2,rfl⟩,sub⟩


end DFlat.Cartwheel.Probe

namespace DFlat.Flat
open Plane Structure Cartwheel

def PairBlocked (p : State × Nat × State × Nat) : Prop :=
  ∀ {n e f} {G : Plane.Rotation n e f} (t : G.Triangulated) {x y : Fin (n+1)}
    {F H : Nat → Fin (n+1)}, p.1.Realizes t x F → p.2.2.1.Realizes t y H →
    F p.2.1 = y → H p.2.2.2 = x →
    found G (fun z => t.graph.Ball x 2 z ∨ t.graph.Ball y 2 z)

namespace Pair

theorem sound {p : Input} {c : Certificate}
    (ok : check catalogue Structure.start rest p c = true) : PairBlocked p := by
  obtain ⟨a,i,b,j⟩ := p
  intro n e f G t x y F H u v ij ji
  change F i = y at ij
  change H j = x at ji
  have first : Agree F H [(0,j),(i,0)] := by
    intro p m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact u.root.trans ji.symm
    · exact ij.trans v.root.symm
  simp only [check] at ok
  split at ok
  · contradiction
  next pairs r =>
    have same := forced u v first r
    simp only [Bool.and_eq_true,List.all_eq_true] at ok
    exact Probe.found_on t (spins u v same ok.1) (fun q m => slot u v same (ok.2.1 q m)) ok.2.2

noncomputable def test : List Input → List Certificate → Bool
  | [],[] => true
  | p::ps,c::cs => check catalogue Structure.start rest p c && test ps cs
  | _,_ => false

theorem many {ps : List Input} (cs : List Certificate)
    (ok : test ps cs = true) : ∀ p ∈ ps, PairBlocked p := by
  induction ps generalizing cs with
  | nil => simp
  | cons p ps ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp ok
      intro q h
      rcases List.mem_cons.mp h with rfl|m
      · exact sound s
      · exact ih cs t q m

theorem paste {xs ys : List Input} (a : ∀ p ∈ xs, PairBlocked p)
    (b : ∀ p ∈ ys, PairBlocked p) : ∀ p ∈ xs ++ ys, PairBlocked p := by
  intro p h
  rcases List.mem_append.mp h with m|m
  · exact a p m
  · exact b p m


def unpair (n : Nat) : Link := (n%64,n/64%64)

def moves : Nat → Nat → List Move
  | 0,_ => []
  | n+1,x => (unpair x,unpair (x/4096),unpair (x/16777216))::moves n (x/68719476736)

def slots : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,x => (x%128)::slots n (x/128)

def unpack : Nat → Nat → List (List Nat)
  | 0,_ => []
  | n+1,x =>
    let tail := unpack n (x/64)
    if x%64 = 0 then []::tail else
      match tail with
      | [] => [[x%64-1]]
      | a::as => ((x%64-1)::a)::as

def decode (m n : Nat) (id : Fin 8202) (l h r u : Nat) : Certificate :=
  ⟨moves m n,⟨id,⟨slots l h,unpack r u⟩⟩⟩

end Pair
end DFlat.Flat
