import NineBatch

namespace DFlat.Cartwheel.Cover.Indexed

inductive Book where
  | chunk (keys : List Key) (checked : Packed keys)
  | branch (size : Nat) (left right : Book)

def lookup (offset : Nat) : Book → Option Key
  | .chunk keys _ => keys[offset]?
  | .branch size left right =>
    if offset < size then lookup offset left else lookup (offset-size) right

theorem lookup_sound {k : Key} {i : Nat} {book : Book}
    (ok : lookup i book = some k) : Excludes k := by
  induction book generalizing i with
  | chunk keys checked => exact checked _ (List.mem_of_getElem? ok)
  | branch size left right ih jh =>
    unfold lookup at ok
    split at ok
    · exact ih ok
    · exact jh ok

def linked (base : Nat) (book : Book) (word : List Nat) : List (List Nat) → Nat → Bool
  | [], _ => true
  | c::cs, n =>
    match lookup (n%base) book with
    | none => false
    | some k => (refines k.base word && c == k.clause) && linked base book word cs (n/base)

theorem linked_sound {base : Nat} {book : Book} {word : List Nat} {cs : List (List Nat)}
    {n : Nat} (ok : linked base book word cs n = true) : Safe word cs := by
  induction cs generalizing n with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ c h; contradiction
  | cons c cs ih =>
    rw [linked] at ok
    split at ok
    · contradiction
    next k e =>
      simp only [Bool.and_eq_true,beq_iff_eq] at ok
      intro n d f G t x F deg root eq spins no k' mem
      rcases List.mem_cons.mp mem with rfl|m
      · exact lookup_sound e word ok.1.1 t deg root eq spins no k' (List.mem_singleton.mpr ok.1.2)
      exact ih ok.2 t deg root eq spins no k' m

def batch (base : Nat) (book : Book) : List (List Nat) → List (List (List Nat)) → List Nat → Bool
  | [], [], [] => true
  | w::ws, c::cs, z::zs => linked base book w c z && batch base book ws cs zs
  | _,_,_ => false

theorem batch_sound (base : Nat) (book : Book) {ws : List (List Nat)}
    {cs : List (List (List Nat))} (zs : List Nat) (ok : batch base book ws cs zs = true) :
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
      · exact linked_sound a
      exact rest p m

end DFlat.Cartwheel.Cover.Indexed
