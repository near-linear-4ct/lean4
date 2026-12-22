import NineProof

namespace DFlat.Cartwheel.Cover

abbrev Book := List (List Key)

def All (book : Book) := ∀ ks ∈ book, Packed ks
theorem All.cons {ks} {book : Book} (x : Packed ks) (xs : All book) : All (ks::book) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl|m
  · exact x
  exact xs p m
theorem All.nil : All [] := by simp [All]

def ref (book : Book) (j : Nat) : Option Key :=
  (book[j/16]?).bind (fun ks => ks[j%16]?)

theorem All.get {book : Book} (all : All book) {j : Nat} {k : Key}
    (h : ref book j = some k) : Excludes k := by
  obtain ⟨ks,hks,hk⟩ := Option.bind_eq_some_iff.mp h
  exact all ks (List.mem_of_getElem? hks) k (List.mem_of_getElem? hk)

def linked (book : Book) (word : List Nat) : List (List Nat) → Nat → Bool
  | [], _ => true
  | c::cs, z =>
    match ref book (z%4096) with
    | none => false
    | some k => (refines k.base word && c == k.clause) && linked book word cs (z/4096)

theorem linked_sound {book : Book} (all : All book) {word : List Nat} {cs : List (List Nat)}
    {z : Nat} (ok : linked book word cs z = true) : Safe word cs := by
  induction cs generalizing z with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ c h; contradiction
  | cons c cs ih =>
    rw [linked] at ok
    split at ok
    · contradiction
    next k e =>
      simp only [Bool.and_eq_true,beq_iff_eq] at ok
      intro n d f G t x F deg root eq spins no k' mem
      rcases List.mem_cons.mp mem with rfl|m
      · exact all.get e word ok.1.1 t deg root eq spins no k' (List.mem_singleton.mpr ok.1.2)
      exact ih ok.2 t deg root eq spins no k' m

def batch (book : Book) : List (List Nat) → List (List (List Nat)) → List Nat → Bool
  | [], [], [] => true
  | w::ws, c::cs, z::zs => linked book w c z && batch book ws cs zs
  | _,_,_ => false

theorem batch_sound {book : Book} (all : All book) {ws : List (List Nat)}
    {cs : List (List (List Nat))} (zs : List Nat) (ok : batch book ws cs zs = true) :
    cs.length = ws.length ∧ ∀ p ∈ ws.zip cs, Safe p.1 p.2 := by
  induction ws generalizing cs zs with
  | nil =>
    cases cs with
    | nil => exact ⟨rfl,by simp⟩
    | cons => contradiction
  | cons w ws ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
    cases zs with
    | nil => contradiction
    | cons z zs =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨len,rest⟩ := ih zs b
    refine ⟨by simp [len],?_⟩
    intro p hp
    rcases List.mem_cons.mp (show p ∈ (w,c)::ws.zip cs from hp) with rfl|m
    · exact linked_sound all a
    exact rest p m

end DFlat.Cartwheel.Cover
