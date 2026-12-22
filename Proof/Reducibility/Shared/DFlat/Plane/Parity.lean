import DFlat.Plane.Rotation

namespace DFlat.Plane

def parity {α : Type} (xs : List α) (g : α → Bool) : Bool :=
  xs.foldr (fun a b => g a ^^ b) false

variable {α : Type} {xs ys : List α}

@[simp] theorem parity_nil (g : α → Bool) : parity [] g = false := rfl

@[simp] theorem parity_cons (a : α) (xs : List α) (g : α → Bool) :
    parity (a::xs) g = (g a ^^ parity xs g) := rfl

theorem parity_perm (h : xs.Perm ys) (g : α → Bool) : parity xs g = parity ys g :=
  h.foldr_eq' (f := fun a b => g a ^^ b) (fun _ _ _ _ _ => Bool.xor_left_comm _ _ _) false

theorem parity_map {β : Type} (g : β → Bool) (f : α → β) (l : List α) :
    parity (l.map f) g = parity l (fun a => g (f a)) := by
  induction l <;> simp_all

theorem xor_pair (a b c d : Bool) : (a ^^ b ^^ (c ^^ d)) = (a ^^ c ^^ (b ^^ d)) := by
  decide +revert

theorem xor_cancel (a b c : Bool) : ((a ^^ b) ^^ (b ^^ c)) = (a ^^ c) := by decide +revert

theorem parity_xor (xs : List α) (g h : α → Bool) :
    parity xs (fun x => g x ^^ h x) = (parity xs g ^^ parity xs h) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [parity_cons,ih]; exact xor_pair _ _ _ _

theorem parity_zero (xs : List α) : parity xs (fun _ => false) = false := by
  induction xs <;> simp_all

theorem parity_single [DecidableEq α] (hn : xs.Nodup) (i : α) (g : α → Bool) :
    parity xs (fun a => decide (a=i) && g a) = (decide (i ∈ xs) && g i) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hn
    rw [parity_cons, ih hn.2]
    by_cases h : x=i
    · subst x; simp [hn.1]
    · simp [h, Ne.symm h]

def dirs {e : Nat} (l : List (Fin e)) : List (Dart e) :=
  l.flatMap fun x => [(x,false),(x,true)]

theorem dirs_mem {e} (d : Dart e) : d ∈ dirs (List.finRange e) := by
  refine List.mem_flatMap.mpr ⟨d.1,List.mem_finRange _,?_⟩
  obtain ⟨v,b⟩ := d
  cases b <;> simp

theorem dirs_nodup {e} {l : List (Fin e)} (hl : l.Nodup) : (dirs l).Nodup := by
  induction l with
  | nil => simp [dirs]
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    unfold dirs
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨by simp,ih hl.2,?_⟩
    rintro x hx y hy e
    obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hm
    grind

namespace Rotation
variable {n e f : Nat} (G : Rotation n e f)

theorem step_perm :
    ((dirs (List.finRange e)).map G.step).Perm (dirs (List.finRange e)) := by
  apply (List.perm_ext_iff_of_nodup
    (mapped G.step G.injective (dirs_nodup (List.nodup_finRange e)))
    (dirs_nodup (List.nodup_finRange e))).mpr
  intro a
  obtain ⟨b,hb⟩ := G.surjective a
  exact iff_of_true (List.mem_map.mpr ⟨b,dirs_mem b,hb⟩) (dirs_mem a)

def incident (a : Dart e) (v : Fin (n+1)) : Bool :=
  decide (G.tail a = v) ^^ decide (G.head a = v)

/-- An edge subset has odd boundary at v if an odd number of its
edges is incident to v. A loop is counted twice. -/
def boundary (z : Bits e) (v : Fin (n+1)) : Bool :=
  parity (List.finRange e) fun i => z i && G.incident (i,false) v

theorem boundary_add (x y : Bits e) (v : Fin (n+1)) :
    G.boundary (fun i => x i ^^ y i) v = (G.boundary x v ^^ G.boundary y v) := by
  unfold boundary
  rw [← parity_xor]
  simp only [Bool.and_xor_distrib_right]

theorem boundary_single (a : Dart e) (v : Fin (n+1)) :
    G.boundary (fun i => decide (i=a.1)) v = G.incident a v := by
  unfold boundary
  rw [parity_single (List.nodup_finRange _) a.1 (fun i => G.incident (i,false) v)]
  simp only [List.mem_finRange,decide_true,Bool.true_and]
  obtain ⟨a,b⟩ := a
  cases b
  · rfl
  · exact Bool.xor_comm _ _

def across (x : Dart e → Bool) (i : Fin e) := x (i,false) ^^ x (i,true)

theorem across_rev (x : Dart e → Bool) (a : Dart e) :
    across x a.1 = (x a ^^ x (rev a)) := by
  obtain ⟨i,b⟩ := a
  cases b
  · rfl
  · exact Bool.xor_comm _ _

theorem boundary_across (x : Dart e → Bool) (v : Fin (n+1)) :
    G.boundary (across x) v =
    parity (dirs (List.finRange e)) (fun a => x a && G.incident a v) := by
  unfold boundary dirs
  generalize List.finRange e = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    have h : G.incident (i,true) v = G.incident (i,false) v := Bool.xor_comm _ _
    rw [List.flatMap_cons, parity_cons, ih]
    simp only [List.cons_append,List.nil_append,parity_cons,h,across,
      Bool.and_xor_distrib_right,Bool.xor_assoc]

/-- Boundary of the chosen faces. -/
def cut (label : Bits (f+1)) : Bits e := across (fun d => label (G.face d))

theorem cut_even (label : Bits (f+1)) (v : Fin (n+1)) :
    G.boundary (G.cut label) v = false := by
  let g := fun d => label (G.face d) && decide (G.tail d = v)
  have he := parity_perm G.step_perm g
  rw [parity_map] at he
  unfold cut
  rw [G.boundary_across]
  have eq : (fun a => label (G.face a) && G.incident a v) =
      (fun a => g a ^^ g (G.step a)) := by
    funext a
    simp only [g,incident,G.stays,G.follows,head,Bool.and_xor_distrib_left]
  rw [eq,parity_xor,he,Bool.xor_self]

end Rotation
end DFlat.Plane
