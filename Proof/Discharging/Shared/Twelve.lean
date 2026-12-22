import Reduction

/-! Lemma 7.3, Figure 10. A 12-wheel with degree-five neighbors contains
D8199. Only the center and nine consecutive neighbors are internal. No
global injectivity hypothesis is made on the outer layer. -/

namespace DFlat.Structure
open Plane Plane.Rotation Rules.Rotation
namespace Twelve
variable {n e f : Nat} {G : Rotation n e f} {x y z : Fin (n+1)}
  {l : List (Fin (n+1))}

private def arc (G : Rotation n e f) (x : Fin (n+1)) :
    Fin (n+1) → List (Fin (n+1)) → Prop
  | _, [] => True
  | v, w::ws => Turn G x w v ∧ arc G x w ws

private theorem arc_inside (p : arc G x y l) :
    ∀ z ∈ l, ∃ w ∈ y::l, Turn G x z w := by
  induction l generalizing y with
  | nil => simp
  | cons a l ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hm
    · exact ⟨y,List.mem_cons_self,p.1⟩
    obtain ⟨w,mem,step⟩ := ih p.2 _ hm
    exact ⟨w,List.mem_cons_of_mem _ mem,step⟩

private theorem grow (t : G.Triangulated) (m : Nat) (le : m+1 ≤ t.graph.degree x) :
    ∃ y l, l.length = m ∧ (y::l).Nodup ∧ G.H x y ∧ arc G x y l := by
  induction m with
  | zero =>
    change 1 ≤ (t.graph.nb x).length at le
    cases h : t.graph.nb x with
    | nil => simp [h] at le
    | cons y ys => exact ⟨y,[],rfl,by simp,(t.adjacency _ _).mp (by simp [h]),trivial⟩
  | succ m ih =>
    obtain ⟨y,l,len,nd,⟨d,dx,dy⟩,p⟩ := ih (by omega)
    have yz : Turn G x y (G.head (G.step (rev d))) := ⟨d,dx,dy,rfl⟩
    generalize G.head (G.step (rev d)) = z at yz
    have no : z ∉ y::l := by
      intro h
      have bound := closed t yz.edge (l:=y::l) List.mem_cons_self (by
        intro i hi
        rcases List.mem_cons.mp hi with rfl|mem
        · exact ⟨z,h,yz⟩
        exact arc_inside p i mem)
      simp [len] at bound
      omega
    exact ⟨z,y::l,by simp [len],List.nodup_cons.mpr ⟨no,nd⟩,yz.again.choose_spec.edge,yz,p⟩

private theorem complete (t : G.Triangulated) (nd : l.Nodup)
    (sub : ∀ v ∈ l, G.H x v) (sz : t.graph.degree x = l.length) :
    ∀ v, G.H x v ↔ v ∈ l := by
  intro v
  refine ⟨?_,sub v⟩
  intro h
  apply Classical.byContradiction
  intro no
  have le := (List.nodup_cons.mpr ⟨no,nd⟩).length_le_of_subset (l₂ := t.graph.nb x) (by
    intro w hw
    apply (t.adjacency _ _).mpr
    rcases List.mem_cons.mp hw with rfl|hm
    · exact h
    · exact sub w hm)
  change l.length + 1 ≤ t.graph.degree x at le
  omega

private theorem twelve (t : G.Triangulated) (deg : t.graph.degree x = 12) :
    ∃ a b c d i j k p q r s u, [a,b,c,d,i,j,k,p,q,r,s,u].Nodup ∧
      Turn G x a b ∧ Turn G x b c ∧ Turn G x c d ∧ Turn G x d i ∧
      Turn G x i j ∧ Turn G x j k ∧ Turn G x k p ∧ Turn G x p q ∧
      Turn G x q r ∧ Turn G x r s ∧ Turn G x s u ∧ Turn G x u a := by
  obtain ⟨u,l,len,nd,hu,h⟩ := grow (x:=x) t 11 (by omega)
  obtain _|⟨s,_|⟨r,_|⟨q,_|⟨p,_|⟨k,_|⟨j,_|⟨i,_|⟨d,_|⟨c,_|⟨b,_|⟨a,_|⟨_,_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ := l <;>
    simp only [List.length_cons,List.length_nil] at len <;> try omega
  have sub : ∀ v ∈ [u,s,r,q,p,k,j,i,d,c,b,a], G.H x v := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hm
    · exact hu
    obtain ⟨w,_,hw⟩ := arc_inside h _ hm
    exact hw.edge
  have all := complete t nd sub deg
  obtain ⟨su,rs,qr,pq,kp,jk,ij,di,cd,bc,ab,_⟩ := h
  obtain ⟨v,uv⟩ := su.again
  have mem := (all v).mp uv.again.choose_spec.edge
  have prev : ∀ i j k, Turn G x j i → Turn G x k i → j = k := fun _ _ _ => Turn.prev t
  have eq : v = a := by simp at mem; simp [not_or] at nd; grind
  have nd' := (List.reverse_perm _).symm.nodup nd
  exact ⟨a,b,c,d,i,j,k,p,q,r,s,u,nd',ab,bc,cd,di,ij,jk,kp,pq,qr,rs,su,eq ▸ uv⟩

/-- Consecutive pairs in each interior star, in Turn order. -/
private def pairs : Nat → List (Nat × Nat)
  | 13 => [(3,22),(22,21),(21,20),(20,16),(16,14),(14,15),(15,17),(17,18),(18,19),(19,5),(5,4),(4,3)]
  | 14 => [(13,16),(16,11),(11,10),(10,15),(15,13)]
  | 15 => [(13,14),(14,10),(10,9),(9,17),(17,13)]
  | 16 => [(13,20),(20,12),(12,11),(11,14),(14,13)]
  | 17 => [(13,15),(15,9),(9,8),(8,18),(18,13)]
  | 18 => [(13,17),(17,8),(8,7),(7,19),(19,13)]
  | 19 => [(13,18),(18,7),(7,6),(6,5),(5,13)]
  | 20 => [(13,21),(21,0),(0,12),(12,16),(16,13)]
  | 21 => [(13,22),(22,1),(1,0),(0,20),(20,13)]
  | 22 => [(13,3),(3,2),(2,1),(1,21),(21,13)]
  | _ => []

private def row (i : Nat) := (pairs i).map Prod.fst

private def staticStar (g : Trace.Patch) (i : Nat) :=
  (row i).all (fun j => j < g.ring + g.inner && (neighbors g i).contains j) &&
  (neighbors g i).all fun j => (row i).contains j &&
    (pairs i).any fun p => p.2 == j && p.1 < g.ring + g.inner &&
      (neighbors g i).contains p.1 && (neighbors g j).contains p.1

private def staticBelt (a : Spoke) : List Spoke → Bool
  | [] => true
  | b::bs =>
    let y := if a.2 = b.2 then b.1 else b.2
    (13 ≤ a.1 && a.1 < 23) && (pairs a.1).contains (y,a.2) && staticBelt b bs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked :
    let g := catalogue 8199
    ((g.ring == 13 && g.inner == 10) && (vertices g).all (staticStar g) &&
      staticBelt (start 8199) (rest 8199 ++ [start 8199])) = true := by
  decide +kernel

variable {v : Nat → Fin (n+1)}

private def realizes (G : Rotation n e f) (v : Nat → Fin (n+1)) (i : Nat) :
    List (Nat × Nat) → Prop
  | [] => True
  | p::ps => Turn G (v i) (v p.1) (v p.2) ∧ realizes G v i ps

private theorem realizes_at {i j k : Nat} {ps : List (Nat × Nat)}
    (h : realizes G v i ps) (m : (j,k) ∈ ps) : Turn G (v i) (v j) (v k) := by
  induction ps with
  | nil => simp at m
  | cons p ps ih =>
    rcases List.mem_cons.mp m with rfl|s
    · exact h.1
    · exact ih h.2 s

private theorem triangle (t : G.Triangulated) (h : Turn G x y z) :
    G.Triangle x z y := by
  obtain ⟨p,hx,ha,hb⟩ := h
  exact ⟨G.step (rev p),by rw [G.follows,rev_rev,hx],hb,
    (G.follows _).symm.trans ((congrArg G.tail (t.tri (rev p))).trans ha)⟩

private def wheel (t : G.Triangulated) (v : Nat → Fin (n+1)) (i : Nat) :=
  ((row i).map v).Nodup ∧ t.graph.degree (v i) = (row i).length ∧ realizes G v i (pairs i)

private theorem inj_list {a b : Nat} {l : List Nat} (nd : (l.map v).Nodup)
    (ha : a ∈ l) (hb : b ∈ l) (eq : v a = v b) : a = b := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hb
  have h : (l.map v)[i]'(by simpa using hi) = (l.map v)[j]'(by simpa using hj) := by
    simpa only [List.getElem_map] using eq
  have := nd.getElem_inj.mp h
  subst j
  rfl

private theorem appearance (t : G.Triangulated) (w : ∀ i, 13 ≤ i → i < 23 → wheel t v i)
    (idx : Fin 8202)
    (ok : let g := catalogue idx
          ((g.ring == 13 && g.inner == 10) && (vertices g).all (staticStar g) &&
           staticBelt (start idx) (rest idx ++ [start idx])) = true) :
    Appears G idx v ∧ ∀ y, interior (catalogue idx) v y → y = v 13 ∨ G.H (v 13) y := by
  let g := catalogue idx
  change ((g.ring == 13 && g.inner == 10) && (vertices g).all (staticStar g) &&
    staticBelt (start idx) (rest idx ++ [start idx])) = true at ok
  simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,mem_vertices] at ok
  obtain ⟨⟨⟨gr,gi⟩,stars⟩,belt⟩ := ok
  have turn (i a b : Nat) (hi : Internal g i) (p : (a,b) ∈ pairs i) :
      Turn G (v i) (v a) (v b) :=
    realizes_at (w i (by rw [← gr]; exact hi.1) (by unfold Internal at hi; omega)).2.2 p
  have ww (i) (hi : Internal g i) := w i (by unfold Internal at hi; omega)
    (by unfold Internal at hi; omega)
  have rowedge (i j) (hi : Internal g i) (hj : j ∈ row i) : G.H (v i) (v j) := by
    obtain ⟨⟨a,b⟩,m,rfl⟩ := List.mem_map.mp hj
    exact (turn _ _ _ hi m).edge
  have completeRow (i) (hi : Internal g i) (y) : G.H (v i) y ↔ y ∈ (row i).map v := by
    apply complete t (ww i hi).1
    · intro z hz
      obtain ⟨j,m,rfl⟩ := List.mem_map.mp hz
      exact rowedge _ _ hi m
    · rw [List.length_map]; exact (ww i hi).2.1
  simp only [staticStar,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,mem_neighbors,
    beq_iff_eq,List.contains_iff_mem,decide_eq_true_eq] at stars
  have center : Internal g 13 := by unfold Internal; omega
  have list13 (i : Nat) (hi : Internal g i) (ne : i ≠ 13) : i ∈ row 13 := by
    unfold Internal at hi
    simp [row,pairs]
    omega
  have center_edge (i : Nat) (hi : Internal g i) (ne : i ≠ 13) : G.H (v 13) (v i) :=
    rowedge _ _ center (list13 i hi ne)
  have inject (i j) (hi : Internal g i) (hj : Internal g j) (eq : v i = v j) : i = j := by
    by_cases l : i = 13
    · subst i
      apply Classical.byContradiction
      intro ne
      have edge := center_edge j hj (Ne.symm ne)
      exact t.graph.loopless _ ((t.adjacency _ _).mpr (eq ▸ edge))
    by_cases r : j = 13
    · subst j
      have edge := center_edge i hi l
      exact (t.graph.loopless _ ((t.adjacency _ _).mpr (eq ▸ edge))).elim
    exact inj_list (ww 13 center).1 (list13 i hi l) (list13 j hj r) eq
  refine ⟨⟨⟨inject,?_⟩,⟨?_,?_⟩,?_,?_⟩,?_⟩
  · intro i j hi _ e
    exact rowedge i j hi (((stars i hi).2 j e).1)
  · intro i j k hi a b
    exact inj_list (ww i hi).1 ((stars i hi).2 j a).1 ((stars i hi).2 k b).1
  · intro i j hi _ e d a b
    obtain ⟨⟨k,j'⟩,m,⟨⟨eq,lt⟩,ik⟩,jk⟩ := ((stars i hi).2 j e).2
    change j' = j at eq
    subst j'
    obtain ⟨p,pa,pb,face⟩ := triangle t (turn _ _ _ hi m)
    have eq := t.unique p d (pa.trans a.symm) (pb.trans b.symm)
    subst p
    exact ⟨k,lt,ik,jk,face.symm⟩
  · intro i hi y
    rw [completeRow i hi]
    constructor
    · intro h
      obtain ⟨j,m,rfl⟩ := List.mem_map.mp h
      exact ⟨j,((stars i hi).1 j m).1,((stars i hi).1 j m).2,rfl⟩
    · rintro ⟨j,_,e,rfl⟩
      exact List.mem_map_of_mem (((stars i hi).2 j e).1)
  · left
    suffices ∀ a bs, staticBelt a bs = true → G.Oriented v a bs from this _ _ belt
    intro a bs
    induction bs generalizing a with
    | nil => intro; trivial
    | cons b bs ih =>
      intro h
      simp only [staticBelt,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h
      exact ⟨triangle t (turn a.1 _ _ (by unfold Internal; omega) h.1.2),ih b h.2⟩
  · rintro y ⟨i,l,r,rfl⟩
    by_cases h : i = 13
    · exact .inl (congrArg v h)
    exact .inr (center_edge _ ⟨l,r⟩ h)

private structure Fan (G : Rotation n e f) (x a b c d u : Fin (n+1)) : Prop where
  simple : [x,a,d,u,c].Nodup
  xa : Turn G b x a
  ad : Turn G b a d
  du : Turn G b d u
  uc : Turn G b u c
  cx : Turn G b c x

variable {a b c d i j k p q r s u w : Fin (n+1)}

private theorem fan (t : G.Triangulated)
    (all : ∀ v ∈ t.graph.nb x, t.graph.degree v = 5)
    (ab : Turn G x a b) (bc : Turn G x b c) :
    ∃ d u, Fan G x a b c d u := by
  have bx := ab.rotate t
  have cb := (bc.rotate t).rotate t
  obtain ⟨v,d,u,w,nd,t₁,t₂,t₃,t₄,t₅⟩ := cycle5 t
    (all b ((t.adjacency _ _).mpr bc.edge)) bx.edge
  have := t₁.next t bx
  subst v
  have := t₅.prev t cb
  subst w
  exact ⟨d,u,nd,t₁,t₂,t₃,t₄,t₅⟩

private theorem shared (t : G.Triangulated) (first : Fan G x a b c d i)
    (second : Fan G x b c j k p) : i = k :=
  (first.uc.rotate t).next t second.ad

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem model (t : G.Triangulated) (deg : t.graph.degree x = 12)
    (all : ∀ v ∈ t.graph.nb x, t.graph.degree v = 5) :
    ∃ v, v 13 = x ∧ ∀ i, 13 ≤ i → i < 23 → wheel t v i := by
  obtain ⟨a,b,c,d,i,j,k,p,q,r,s,u,nd,ab,bc,cd,di,ij,jk,kp,pq,qr,rs,su,ua⟩ := twelve t deg
  obtain ⟨z0,z1,f1⟩ := fan t all ab bc
  obtain ⟨w2,z2,f2⟩ := fan t all bc cd
  have := shared t f1 f2
  subst w2
  obtain ⟨w3,z3,f3⟩ := fan t all cd di
  have := shared t f2 f3
  subst w3
  obtain ⟨w4,z4,f4⟩ := fan t all di ij
  have := shared t f3 f4
  subst w4
  obtain ⟨w5,z5,f5⟩ := fan t all ij jk
  have := shared t f4 f5
  subst w5
  obtain ⟨w6,z6,f6⟩ := fan t all jk kp
  have := shared t f5 f6
  subst w6
  obtain ⟨w7,z7,f7⟩ := fan t all kp pq
  have := shared t f6 f7
  subst w7
  obtain ⟨w8,z8,f8⟩ := fan t all pq qr
  have := shared t f7 f8
  subst w8
  obtain ⟨w9,z9,f9⟩ := fan t all qr rs
  have := shared t f8 f9
  subst w9
  let v := fun y => [z2,z1,z0,a,u,s,z9,z8,z7,z6,z5,z4,z3,x,j,k,i,p,q,r,d,c,b].getD y x
  refine ⟨v,rfl,?_⟩
  intro h lo hi
  have : h = 13 ∨ h = 14 ∨ h = 15 ∨ h = 16 ∨ h = 17 ∨ h = 18 ∨ h = 19 ∨ h = 20 ∨ h = 21 ∨ h = 22 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨nd,deg,ab,bc,cd,di,ij,jk,kp,pq,qr,rs,su,ua,trivial⟩
  · exact ⟨f5.simple,all _ ((t.adjacency _ _).mpr jk.edge),
      f5.xa,f5.ad,f5.du,f5.uc,f5.cx,trivial⟩
  · exact ⟨f6.simple,all _ ((t.adjacency _ _).mpr kp.edge),
      f6.xa,f6.ad,f6.du,f6.uc,f6.cx,trivial⟩
  · exact ⟨f4.simple,all _ ((t.adjacency _ _).mpr ij.edge),
      f4.xa,f4.ad,f4.du,f4.uc,f4.cx,trivial⟩
  · exact ⟨f7.simple,all _ ((t.adjacency _ _).mpr pq.edge),
      f7.xa,f7.ad,f7.du,f7.uc,f7.cx,trivial⟩
  · exact ⟨f8.simple,all _ ((t.adjacency _ _).mpr qr.edge),
      f8.xa,f8.ad,f8.du,f8.uc,f8.cx,trivial⟩
  · exact ⟨f9.simple,all _ ((t.adjacency _ _).mpr rs.edge),
      f9.xa,f9.ad,f9.du,f9.uc,f9.cx,trivial⟩
  · exact ⟨f3.simple,all _ ((t.adjacency _ _).mpr di.edge),
      f3.xa,f3.ad,f3.du,f3.uc,f3.cx,trivial⟩
  · exact ⟨f2.simple,all _ ((t.adjacency _ _).mpr cd.edge),
      f2.xa,f2.ad,f2.du,f2.uc,f2.cx,trivial⟩
  · exact ⟨f1.simple,all _ ((t.adjacency _ _).mpr bc.edge),
      f1.xa,f1.ad,f1.du,f1.uc,f1.cx,trivial⟩

theorem occurs (t : G.Triangulated) (deg : t.graph.degree x = 12)
    (all : ∀ v ∈ t.graph.nb x, t.graph.degree v = 5) :
    ∃ v, Appears G 8199 v ∧ interior (catalogue 8199) v x ∧
      ∀ y, interior (catalogue 8199) v y → y = x ∨ G.H x y := by
  obtain ⟨v,eq,w⟩ := model t deg all
  obtain ⟨p,sub⟩ := appearance t w 8199 checked
  have sizes : (catalogue 8199).ring = 13 ∧ (catalogue 8199).inner = 10 := by
    have h := checked
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    exact h.1.1
  exact ⟨v,p,⟨13,by rw [sizes.1]; exact Nat.le_refl _,by rw [sizes.1,sizes.2]; decide,eq⟩,
    by rw [eq] at sub; exact sub⟩

end Twelve

/-- Figure 10 realizes D8199 in the restricted ball already at distance
one. This gives the allFive field of LocalCenters without a no-cycle
premise. -/
theorem all_five {n e f : Nat} {G : Rotation n e f} (t : G.Triangulated) :
    ∀ x, t.graph.degree x = 12 → (∀ y ∈ t.graph.nb x, t.graph.degree y = 5) →
      found G (t.graph.Ball x 2) := by
  intro x deg small
  obtain ⟨v,app,hx,sub⟩ := Twelve.occurs t deg small
  refine ⟨.inr (8199,v),.inr app,⟨x,hx⟩,?_⟩
  intro y hy
  rcases sub y hy with rfl|ed
  · exact ⟨.self _,.inl rfl⟩
  have mem := (t.adjacency _ _).mpr ed
  exact ⟨.step (.self 1) (.inl rfl) mem,.inr (by rw [small _ mem]; decide)⟩

#print axioms Twelve.occurs
#print axioms all_five
end DFlat.Structure
