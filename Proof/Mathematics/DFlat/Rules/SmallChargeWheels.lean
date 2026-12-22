import DFlat.Rules.WheelModels
import DFlat.Rules.SmallCharge

namespace DFlat.Rules.SmallCharge
open Plane Rotation Charge Wheel

def region (ds : List Nat) : List (Nat × Nat) :=
  let l := rim (ds.length-1)
  if ds.head? = some l.length then turns l else l.zip l.tail

def faces (b : Bool) (ds : List Nat) : Triples :=
  (region ds).flatMap fun p =>
    let a := if b then p.2 else p.1
    let d := if b then p.1 else p.2
    [(0,a,d),(a,d,0),(d,0,a)]

variable {n e f : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}
    {u v c j q r s : Fin (n+1)} {b : Bool}

def Pictured (t : G.Triangulated) (v : Fin (n+1)) (b : Bool) (ds : List Nat) :=
  ∃ F, Model t v F ds (faces b ds) ∧ ∀ i, i < ds.length → t.graph.Ball v 2 (F i)

/-- A strip of successive triangles around a neighbor c of the center v.
All the vertices we will use are minor. -/
private theorem picture {l : List (Fin (n+1))} {ds : List Nat}
    (edge : G.H v c) (dc : Minor t c)
    (small : ∀ y ∈ l, Minor t y ∧ G.H c y)
    (degrees : (c::l).map (D t) = ds)
    (along : ∀ p ∈ region ds,
      Dir G b c ((c::l).getD p.1 c) ((c::l).getD p.2 c)) : Pictured t v b ds := by
  let F := fun i => (c::l).getD i c
  have near : ∀ i, i < ds.length → t.graph.Ball v 2 (F i) := by
    intro i hi
    rw [← degrees,List.length_map] at hi
    have mem : F i ∈ c::l := by
      simp only [F,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
      exact List.getElem_mem hi
    have nb := (t.adjacency _ _).mpr edge
    have cap : D t c ≤ 8 := by unfold Minor at dc; omega
    rcases List.mem_cons.mp mem with eq|m
    · rw [eq]
      exact ⟨.step (.self 1) (.inl rfl) nb,.inr cap⟩
    obtain ⟨degree,cy⟩ := small _ m
    have dy : D t (F i) ≤ 8 := by unfold Minor at degree; omega
    exact ⟨.step (.one nb) (.inr cap) ((t.adjacency _ _).mpr cy),.inr dy⟩
  refine ⟨F,⟨?_,fun i hi => (near i hi).1.near,?_⟩,near⟩
  · intro i d h
    rw [← degrees,List.getElem?_map] at h
    obtain ⟨y,mem,eq⟩ := Option.map_eq_some_iff.mp h
    simp only [F,List.getD_eq_getElem?_getD,mem,Option.getD_some]
    exact eq
  · intro p hp
    obtain ⟨a,ha,mem⟩ := List.mem_flatMap.mp hp
    have dir := along _ ha
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at mem
    · have turn : Turn G (F 0) (F a.1) (F a.2) := dir
      rcases mem with rfl|rfl|rfl
      · exact turn
      · exact (turn.rotate t).rotate t
      · exact turn.rotate t
    · have turn : Turn G (F 0) (F a.2) (F a.1) := dir
      rcases mem with rfl|rfl|rfl
      · exact turn
      · exact (turn.rotate t).rotate t
      · exact turn.rotate t

inductive Pattern : List Nat → Prop
  | end3 {q : Nat} : (q=5 ∨ q=6) → Pattern [5,5,q,5]
  | end4 {c v u : Nat} : (c=5 ∨ c=6) → (v=5 ∨ v=6) → (u=5 ∨ u=6) →
      Pattern [c,5,v,u,5]
  | end5 {c j u q : Nat} : (c=5 ∨ c=6) → (j=5 ∨ (c=5 ∧ j=6)) →
      (u=5 ∨ u=6) → (q=5 ∨ q=6) → Pattern [c,j,6,u,q,5]
  | end6 {j q r : Nat} : (j=5 ∨ j=6) → (q=5 ∨ q=6) → (r=5 ∨ r=6) →
      Pattern [6,j,6,6,q,r,5]

theorem no_positive (dv : Minor t v)
    (low : ∀ y, G.H v y → 5 ≤ D t y)
    (absent : ∀ ds, Pattern ds → ∀ b, ¬ Pictured t v b ds) :
    t.graph.finalCharge (phi t) v ≤ 0 := by
  refine nonpositive ⟨low,?_,?_,?_⟩ dv
  · intro b c j u q dc du dq jv vu uq dj
    have h := Pattern.end4 (c:=D t c) (v:=D t v) (u:=D t u) dc dv du
    apply absent _ h b
    apply picture (l:=[j,v,u,q]) (jv.rotate t).edge dc
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      intro y hy
      rcases hy with rfl|rfl|rfl|rfl
      · exact ⟨.inl dj,jv.edge⟩
      · exact ⟨dv,vu.edge⟩
      · exact ⟨du,uq.edge⟩
      · exact ⟨.inl dq,uq.last⟩
    · simp [dj,dq]
    · intro p hp
      have mem : p=(1,2) ∨ p=(2,3) ∨ p=(3,4) := by
        unfold Minor at dc
        rcases dc with h|h <;> rw [h] at hp <;> exact (by change p ∈ [(1,2),(2,3),(3,4)] at hp; simpa using hp)
      rcases mem with rfl|rfl|rfl
      · exact jv
      · exact vu
      · exact uq
  · intro b c j u q r v6 dc du dq dr jv vu uq qr
    have dj := low j (jv.rotate t).last
    have no : ¬ (D t j = 5 ∨ (D t c = 5 ∧ D t j = 6)) := by
      intro hit
      apply absent _ (.end5 dc hit du dq) b
      apply picture (l:=[j,v,u,q,r]) (jv.rotate t).edge dc
      · simp only [List.mem_cons,List.not_mem_nil,or_false]
        intro y hy
        rcases hy with rfl|rfl|rfl|rfl|rfl
        · exact ⟨by unfold Minor; omega,jv.edge⟩
        · exact ⟨dv,vu.edge⟩
        · exact ⟨du,uq.edge⟩
        · exact ⟨dq,qr.edge⟩
        · exact ⟨.inl dr,qr.last⟩
      · simp [v6,dr]
      · intro p hp
        rcases dc with he|he
        · rw [he] at hp
          have mem : p=(1,2) ∨ p=(2,3) ∨ p=(3,4) ∨ p=(4,5) ∨ p=(5,1) := by
            change p ∈ [(1,2),(2,3),(3,4),(4,5),(5,1)] at hp; simpa using hp
          rcases mem with rfl|rfl|rfl|rfl|rfl
          · exact jv
          · exact vu
          · exact uq
          · exact qr
          · exact close5 t he jv vu uq qr
        · rw [he] at hp
          have mem : p=(1,2) ∨ p=(2,3) ∨ p=(3,4) ∨ p=(4,5) := by
            change p ∈ [(1,2),(2,3),(3,4),(4,5)] at hp; simpa using hp
          rcases mem with rfl|rfl|rfl|rfl
          · exact jv
          · exact vu
          · exact uq
          · exact qr
    refine ⟨by omega,fun dc5 => ⟨by omega,?_⟩⟩
    rcases du with h|h
    · exfalso
      apply absent _ (.end3 dq) b
      apply picture (l:=[u,q,r]) (jv.rotate t).edge dc
      · simp only [List.mem_cons,List.not_mem_nil,or_false]
        intro y hy
        rcases hy with rfl|rfl|rfl
        · exact ⟨.inl h,uq.edge⟩
        · exact ⟨dq,qr.edge⟩
        · exact ⟨.inl dr,qr.last⟩
      · simp [dc5,h,dr]
      · intro p hp
        have mem : p=(1,2) ∨ p=(2,3) := by change p ∈ [(1,2),(2,3)] at hp; simpa using hp
        rcases mem with rfl|rfl
        · exact uq
        · exact qr
    · exact h
  · intro b c j u q r s v6 c6 u6 dq dr ds jv vu uq qr rs
    have dj := low j (jv.rotate t).last
    apply Classical.byContradiction
    intro notHigh
    have minor : Minor t j := by unfold Minor; omega
    apply absent _ (.end6 minor dq dr) b
    apply picture (l:=[j,v,u,q,r,s]) (jv.rotate t).edge (.inr c6)
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      intro y hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨minor,jv.edge⟩
      · exact ⟨dv,vu.edge⟩
      · exact ⟨.inr u6,uq.edge⟩
      · exact ⟨dq,qr.edge⟩
      · exact ⟨dr,rs.edge⟩
      · exact ⟨.inl ds,rs.last⟩
    · simp [c6,v6,u6,ds]
    · intro p hp
      have mem : p=(1,2) ∨ p=(2,3) ∨ p=(3,4) ∨ p=(4,5) ∨ p=(5,6) ∨ p=(6,1) := by
        change p ∈ [(1,2),(2,3),(3,4),(4,5),(5,6),(6,1)] at hp; simpa using hp
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
      · exact jv
      · exact vu
      · exact uq
      · exact qr
      · exact rs
      · exact close6 t c6 jv vu uq qr rs

end DFlat.Rules.SmallCharge
