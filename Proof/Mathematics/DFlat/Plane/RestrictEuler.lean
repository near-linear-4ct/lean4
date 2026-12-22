import DFlat.Plane.RestrictMap

/-! A connected rotation has Euler characteristic two if every even
edge mask is a cut in the dual. This converse to Rotation.even_is_cut
lets us prove sphericity without counting the faces merged by deletion. -/
namespace DFlat.Plane.Rotation
variable {n e f : Nat} (G : Rotation n e f)

private theorem singleton (x : Fin (n+1)) :
    parity (List.finRange (n+1)) (fun a => decide (x=a)) = true := by
  have h := parity_single (List.nodup_finRange (n+1)) x (fun _ => true)
  have eq : (fun a => decide (x=a)) = (fun a => decide (a=x)) :=
    funext fun _ => decide_eq_decide.mpr eq_comm
  rw [eq]
  simpa using h

theorem handshake (z : Bits e) :
    parity (List.finRange (n+1)) (G.boundary z) = false := by
  unfold boundary
  generalize List.finRange e = l
  induction l with
  | nil => exact parity_zero _
  | cons a l ih =>
    simp only [parity_cons]
    rw [parity_xor,ih,Bool.xor_false]
    cases h : z a
    · simp [parity_zero]
    · simp only [Bool.true_and,incident]
      rw [parity_xor,singleton,singleton]; rfl

theorem root_even (z : Bits e) (h : ∀ i : Fin n, G.boundary z i.succ = false) :
    ∀ v, G.boundary z v = false := by
  have eq : G.boundary z = fun i => decide (i = 0) && G.boundary z i := by
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ i => simp [h]
  have root := G.handshake z
  rw [eq,parity_single (List.nodup_finRange _)] at root
  intro v
  cases v using Fin.cases with
  | zero => simpa using root
  | succ i => exact h i

private theorem one_less (pack : Bits n → Bits f → Bits e)
    (onto : ∀ z, ∃ x y, pack x y = z) : e ≤ n+f := by
  apply Classical.byContradiction
  intro bad
  have lt : n+f < e := Nat.lt_of_not_ge bad
  have get (z : Bits e) : ∃ t : Bits n × Bits f, pack t.1 t.2 = z := by
    obtain ⟨x,y,h⟩ := onto z
    exact ⟨(x,y),h⟩
  let enc := fun z => Classical.choose (get z)
  let code := fun (z : Bits e) (_ : Bits 0) (j : Fin e) =>
    if h : j.val < n then (enc z).1 ⟨j.val,h⟩
    else if k : j.val-n < f then (enc z).2 ⟨j.val-n,k⟩ else false
  have inj : ∀ a b a' b', code a b = code a' b' → a = a' ∧ b = b' := by
    intro a b a' b' same
    have h : enc a = enc a' := by
      apply Prod.ext
      · funext i
        have t := congrFun same ⟨i.val,by omega⟩
        simpa only [code,dite_eq_left i.isLt] using t
      · funext i
        have t := congrFun same ⟨n+i.val,by omega⟩
        simpa [code,i.isLt,show ¬n+i.val<n by omega] using t
    have ha : pack (enc a).1 (enc a).2 = a := Classical.choose_spec (get a)
    rw [h] at ha
    exact ⟨ha.symm.trans (Classical.choose_spec (get a')),funext fun i => Fin.elim0 i⟩
  obtain ⟨x,y,h⟩ := packed_onto rfl code inj (fun _ => true)
  have hole := congrFun h ⟨n+f,lt⟩
  simp [code,show ¬n+f<n by omega] at hole

private theorem normalize (y : Bits (f+1)) :
    ∃ w : Bits f, G.cut (front false w) = G.cut y := by
  let w : Bits f := fun i => y 0 ^^ y i.succ
  have val (j : Fin (f+1)) : front false w j = (y 0 ^^ y j) := by
    cases j using Fin.cases with
    | zero => simp
    | succ i => exact front_succ _ _ i
  refine ⟨w,?_⟩
  funext i
  unfold cut across
  simp only [val]
  exact (show ∀ a b c : Bool, (a ^^ b ^^ (a ^^ c)) = (b ^^ c) by decide) _ _ _

theorem spherical_of_even
    (cuts : ∀ z, (∀ v, G.boundary z v = false) → ∃ y, G.cut y = z) : G.Spherical := by
  let path := fun x => Classical.choose (G.realize x)
  let pack := fun (x : Bits n) (y : Bits f) j => path x j ^^ G.cut (front false y) j
  have onto (z : Bits e) : ∃ x y, pack x y = z := by
    let x : Bits n := fun i => G.boundary z i.succ
    let r := fun j => path x j ^^ z j
    have even : ∀ v, G.boundary r v = false := by
      apply G.root_even
      intro i
      have h : G.boundary (path x) i.succ = x i := Classical.choose_spec (G.realize x) i
      rw [boundary_add,h]
      exact Bool.xor_self _
    obtain ⟨t,ht⟩ := cuts r even
    obtain ⟨y,hy⟩ := G.normalize t
    refine ⟨x,y,?_⟩
    funext i
    simp [pack,hy,ht,r]
  have := one_less pack onto
  have := G.euler_le
  unfold Spherical
  omega

end DFlat.Plane.Rotation
