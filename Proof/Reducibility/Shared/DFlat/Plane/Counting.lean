/-! The small amount of finite counting needed for the cycle space
argument. The input and output dimensions are ordinary natural numbers. -/
namespace DFlat.Plane

abbrev Bits (n : Nat) := Fin n → Bool

theorem mapped {α β : Type} (f : α → β)
    (hf : ∀ x y, f x = f y → x = y) {xs : List α} (h : xs.Nodup) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih h.2⟩
    intro he
    obtain ⟨y,hy,e⟩ := List.mem_map.mp he
    exact h.1 (hf y x e ▸ hy)

def front {n : Nat} (a : Bool) (v : Bits n) : Bits (n+1) :=
  Fin.cases a v

@[simp] theorem front_zero {n : Nat} (a : Bool) (v : Bits n) : front a v 0 = a := rfl
@[simp] theorem front_succ {n : Nat} (a : Bool) (v : Bits n) (i : Fin n) :
    front a v i.succ = v i := by simp [front]

private theorem front_inj {n : Nat} (a : Bool) (x y : Bits n) (e : front a x = front a y) :
    x = y := by
  funext i
  simpa using congrFun e i.succ

private def vectors : (n : Nat) → List (Bits n)
  | 0 => [fun _ => false]
  | n+1 => (vectors n).map (front false) ++ (vectors n).map (front true)

private theorem vectors_len (n : Nat) : (vectors n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [vectors,ih,Nat.pow_succ,Nat.mul_two]

private theorem vectors_mem {n : Nat} (x : Bits n) : x ∈ vectors n := by
  induction n with
  | zero =>
    rw [vectors,List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    let t : Bits n := fun i => x i.succ
    have h : front (x 0) t = x := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact front_succ _ _ i
    rw [vectors,List.mem_append]
    cases e : x 0
    · rw [e] at h; exact Or.inl (List.mem_map.mpr ⟨t,ih t,h⟩)
    · rw [e] at h; exact Or.inr (List.mem_map.mpr ⟨t,ih t,h⟩)

private theorem vectors_nodup (n : Nat) : (vectors n).Nodup := by
  induction n with
  | zero => simp [vectors]
  | succ n ih =>
    rw [vectors,List.nodup_append]
    refine ⟨mapped _ (front_inj _) ih,mapped _ (front_inj _) ih,?_⟩
    intro a ha b hb eq
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    have := congrFun eq 0
    simp at this

private def cart {α β : Type} (xs : List α) (ys : List β) :=
  xs.flatMap fun x => ys.map (Prod.mk x)

private theorem cart_len {α β : Type} (xs : List α) (ys : List β) :
    (cart xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [cart]
  | cons x xs ih =>
    unfold cart at *
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,
      Nat.succ_mul,Nat.add_comm]

private theorem cart_nodup {α β : Type} {xs : List α} {ys : List β}
    (hx : xs.Nodup) (hy : ys.Nodup) : (cart xs ys).Nodup := by
  unfold cart
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hx
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨mapped _ (fun _ _ h => (Prod.mk.inj h).2) hy, ih hx.2, ?_⟩
    intro a ha b hb e
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,hy',h⟩ := List.mem_flatMap.mp hb
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    exact hx.1 ((Prod.mk.inj e).1.symm ▸ hy')

/-- The crucial use of Euler's equality. Two independent sets of bits
with n and f coordinates occupy all e coordinates if the map is injective. -/
theorem packed_onto {n f e : Nat} (euler : n + f = e)
    (pack : Bits n → Bits f → Bits e)
    (inj : ∀ x y x' y', pack x y = pack x' y' → x = x' ∧ y = y')
    (z : Bits e) : ∃ x y, pack x y = z := by
  let src := cart (vectors n) (vectors f)
  let dst := src.map fun a => pack a.1 a.2
  have nodup : dst.Nodup := by
    apply mapped _ _ (cart_nodup (vectors_nodup n) (vectors_nodup f))
    intro a b h
    exact Prod.ext (inj _ _ _ _ h).1 (inj _ _ _ _ h).2
  have mem : z ∈ dst := by
    apply Classical.byContradiction
    intro h
    have hn := List.nodup_cons.mpr (And.intro h nodup)
    have len := hn.length_le_of_subset (l₂ := vectors e) (fun a _ => vectors_mem a)
    simp only [dst,src,List.length_cons,List.length_map,cart_len,vectors_len,
      ← Nat.pow_add,euler] at len
    omega
  obtain ⟨a,_,h⟩ := List.mem_map.mp mem
  exact ⟨a.1,a.2,h⟩

end DFlat.Plane
