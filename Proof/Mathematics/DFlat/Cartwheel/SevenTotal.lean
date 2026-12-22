import DFlat.Cartwheel.Seven
namespace DFlat.Cartwheel.Seven
open Plane Rules Rules.Rotation
set_option maxRecDepth 2000
set_option maxHeartbeats 0

def penalty (w : List Nat) (j k : Nat) := cap w k - (if k = j then 1 else 0 : Int)

def checkSide (w : List Nat) (j : Nat) :=
  decide (((Wheel.rim 11).map (penalty w j)).sum ≤ 50) &&
  (decide (((Wheel.rim 11).map (penalty w j)).sum < 50) ||
   (Wheel.rim 11).any fun i => valAt w i == 7 && penalty w j i == 5 &&
     penalty w j (prev i) == 4 && penalty w j (Index i) == 4)

def full (w : List Nat) (i : Nat) :=
  let l := prev i
  let r := Index i
  let ts := turns (Wheel.rim 11)
  valAt w i != 7 ||
  (ts.contains (prev l,l) && ts.contains (l,i) && ts.contains (i,r) && ts.contains (r, Index r) &&
   valAt w l == 5 && valAt w r == 5 && valAt w (prev l) == 5 && valAt w (Index r) == 5 &&
   cap w l == 4 && cap w r == 4 && checkSide w l && checkSide w r)

theorem full_checked : deep11.all (fun w => (Wheel.rim 11).all (full w)) = true := by
  decide +kernel

variable {n e f : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}
    {x : Fin (n+1)} {v : Nat → Fin (n+1)} {w : List Nat}

/-- A rule sending five at a degree-seven position determines a side on
which the bound four cannot be attained. -/
theorem drop (h : Arranged t x v) (d : t.graph.degree x = 11)
    (matchFive : ∀ i ∈ Wheel.rim 11, phi t (v i) x = 5 →
      ∃ p ∈ survivors, ∃ F, Glued t p (v i) x F)
    (eq : WordAt t v = w) (inDeep : w ∈ deep11) (no : NoDiamond t x) :
    ∀ i ∈ Wheel.rim 11, valAt w i = 7 → phi t (v i) x = 5 →
      ∃ j ∈ Wheel.rim 11, (j = prev i ∨ j = Index i) ∧
        cap w j = 4 ∧ checkSide w j = true ∧ phi t (v j) x ≤ 3 := by
  intro i mi seven hit
  obtain ⟨p,mp,F,b⟩ := matchFive i mi hit
  have c := List.all_eq_true.mp (List.all_eq_true.mp full_checked _ inDeep) i mi
  simp only [full,seven,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,
    List.contains_iff_mem,beq_iff_eq] at c
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ll,l⟩,r⟩,rr⟩,dl⟩,dr⟩,dll⟩,drr⟩,cl⟩,cr⟩,sl⟩,sr⟩ := c
  have fst {a b : Nat} (h : (a,b) ∈ turns (Wheel.rim 11)) : a ∈ Wheel.rim 11 :=
    (List.of_mem_zip h).1
  have snd {a b : Nat} (h : (a,b) ∈ turns (Wheel.rim 11)) : b ∈ Wheel.rim 11 :=
    (List.mem_append.mp (List.of_mem_zip h).2).elim List.mem_of_mem_drop List.mem_of_mem_take
  have actual {j} (m : j ∈ Wheel.rim 11) {k} (low : k < 9) (e : valAt w j = k) :
      t.graph.degree (v j) = k := by
    rw [valAt_ok eq m,stamp] at e
    omega
  have loss := loses mp b d (actual mi (by decide : 7 < 9) seven)
    (h.2.2 _ l) (h.2.2 _ r) (h.2.2 _ ll) (h.2.2 _ rr)
    (actual (fst l) (by decide : 5 < 9) dl) (actual (fst rr) (by decide : 5 < 9) dr)
    (actual (fst ll) (by decide : 5 < 9) dll) (actual (snd rr) (by decide : 5 < 9) drr) no
  exact loss.elim (fun q => ⟨_,fst l,.inl rfl,cl,sl,q⟩)
    (fun q => ⟨_,fst rr,.inr rfl,cr,sr,q⟩)

theorem impossible (h : Arranged t x v) (d : t.graph.degree x = 11)
    (b : BoundedAt t x) (pos : 0 ≤ t.graph.finalCharge (phi t) x)
    (inDeep : WordAt t v ∈ deep11)
    (matchFive : ∀ i ∈ Wheel.rim 11, phi t (v i) x = 5 →
      ∃ p ∈ survivors, ∃ F, Glued t p (v i) x F)
    (no : NoDiamond t x) {i : Nat} (im : i ∈ Wheel.rim 11)
    (deg : t.graph.degree (v i) = 7) (five : phi t (v i) x = 5) : False := by
  have loss := drop h d matchFive rfl inDeep no
  obtain ⟨j,_,_,cj,sj,hj⟩ := loss i im (by rw [valAt_ok rfl im,stamp,deg]; rfl) five
  have bound : ∀ k ∈ Wheel.rim 11, phi t (v k) x ≤ penalty (WordAt t v) j k := by
    intro k mk
    unfold penalty
    split
    · next e => subst k; omega
    · simpa using cap_at b h (w:=WordAt t v) rfl k mk
  have parts := Cartwheel.compare (f:=fun k => phi t (v k) x)
    (g:=penalty (WordAt t v) j) bound
  have lower := incoming h d pos
  simp only [checkSide,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,
    List.any_eq_true,beq_iff_eq] at sj
  have eq := parts.2 (Int.le_trans sj.1 lower)
  obtain ⟨k,m,⟨⟨⟨d7,p5⟩,p4⟩,q4⟩⟩ := sj.2.resolve_left (Int.not_lt.mpr (Int.le_trans lower parts.1))
  obtain ⟨l,ml,e,_,_,low⟩ := loss k m d7 ((eq k m).trans p5)
  have hit : penalty (WordAt t v) j l = 4 := e.elim (fun e => e.symm ▸ p4) (fun e => e.symm ▸ q4)
  have := eq l ml
  omega

end DFlat.Cartwheel.Seven
