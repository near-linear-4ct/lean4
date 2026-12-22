import DFlat.Cycles.FiveSwitch

/-! The five diagonal equalities determine the color partition of a proper
pentagon. The following classification only involves the boundary. -/
namespace DFlat.Cycles.Five
open Outside

variable {V : Type} {H : V → V → Prop} {r s : Ring V} {c : V → Color}

def Ring.atPos (r : Ring V) (i : Fin 5) : V :=
  match i.val with
  | 0 => r.a | 1 => r.b | 2 => r.c | 3 => r.d | _ => r.e

def Shift (r s : Ring V) :=
  s = r ∨ s = r.rot ∨ s = r.rot.rot ∨ s = r.rot.rot.rot ∨ s = r.rot.rot.rot.rot

theorem Shift.back (h : Shift r.rot s) : Shift r s := by
  rcases h with h|h|h|h|h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))
  · exact .inl h

abbrev Paint := Fin 5 → Color

def Proper (p : Paint) := p 0 ≠ p 1 ∧ p 1 ≠ p 2 ∧ p 2 ≠ p 3 ∧ p 3 ≠ p 4 ∧ p 4 ≠ p 0

def Three (p : Paint) := ∃ x : Color, ∀ i, p i ≠ x

theorem Ring.Disk.proper (d : r.Disk H) (hc : Coloring H c) : Proper (c ∘ r.atPos) :=
  ⟨hc r.a r.b (d.1 (r.a,r.b) (by simp [arcs,chain])),
   hc r.b r.c (d.1 (r.b,r.c) (by simp [arcs,chain])),
   hc r.c r.d (d.1 (r.c,r.d) (by simp [arcs,chain])),
   hc r.d r.e (d.1 (r.d,r.e) (by simp [arcs,chain])),
   hc r.e r.a (d.1 (r.e,r.a) (by simp [arcs,chain]))⟩

theorem Shift.disk (h : Shift r s) (d : r.Disk H) : s.Disk H := by
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact d
  · exact d.rot
  · exact d.rot.rot
  · exact d.rot.rot.rot
  · exact d.rot.rot.rot.rot

inductive Mode where
  | single | equal | three

def Matches : Mode → Paint → Prop
  | .single, p => ∀ i, i ≠ 0 → p i ≠ p 0
  | .equal, p => p 0 = p 2
  | .three, p => Three p

abbrev Code := Bool × Bool × Bool × Bool × Bool

def diag (a b c d e : Color) : Code := (a == c,b == d,c == e,d == a,e == b)
def code (p : Paint) := diag (p 0) (p 1) (p 2) (p 3) (p 4)

def left (k : Code) : Code := (k.2.1,k.2.2.1,k.2.2.2.1,k.2.2.2.2,k.1)

/-- Singleton at the first position with three colors. -/
def start : Code := (false,true,true,false,false)
def only0 : Code := (true,false,false,false,false)
def only1 : Code := (false,true,false,false,false)
def only2 : Code := (false,false,true,false,false)
def only4 : Code := (false,false,false,false,true)

theorem same_partition {p q : Paint} (hp : Proper p) (hq : Proper q)
    (same : code p = code q) : ∀ i j, p i = p j ↔ q i = q j := by
  have test (x y z w : Color) : ((x == y) = (z == w)) ↔ (x = y ↔ z = w) := by decide +revert
  simp only [code,diag,Prod.mk.injEq,test] at same
  unfold Proper at hp hq
  intro i j
  have five (x : Fin 5) : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 := by omega
  rcases five i with rfl|rfl|rfl|rfl|rfl
    <;> rcases five j with rfl|rfl|rfl|rfl|rfl <;> grind

set_option maxRecDepth 4096 in
set_option synthInstance.maxSize 4096 in
private theorem classify : ∀ a b c d e : Color,
    a ≠ b → b ≠ c → c ≠ d → d ≠ e → e ≠ a →
    (a ≠ c → a ≠ d →
      (diag a b c d e) = start ∨ (diag a b c d e) = only1 ∨ (diag a b c d e) = only2 ∨ (diag a b c d e) = only4) ∧
    (a = c → (diag a b c d e) = only0 ∨ (diag a b c d e) = left start ∨ (diag a b c d e) = left (left start)) ∧
    ((∃ x : Color, a ≠ x ∧ b ≠ x ∧ c ≠ x ∧ d ≠ x ∧ e ≠ x) →
      (diag a b c d e) = start ∨ (diag a b c d e) = left start ∨ (diag a b c d e) = left (left start) ∨
      (diag a b c d e) = left (left (left start)) ∨ (diag a b c d e) = left (left (left (left start)))) := by
  decide +kernel

theorem missing {p : Paint} (hp : Proper p) (h : Three p) :
    code p = start ∨ code p = left start ∨ code p = left (left start) ∨
      code p = left (left (left start)) ∨ code p = left (left (left (left start))) := by
  obtain ⟨x,hx⟩ := h
  exact (classify _ _ _ _ _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2).2.2
    ⟨x,hx 0,hx 1,hx 2,hx 3,hx 4⟩

theorem code_rot (c : V → Color) (r : Ring V) :
    code (c ∘ r.rot.atPos) = left (code (c ∘ r.atPos)) := rfl

theorem align (hp : Proper (c ∘ r.atPos)) (three : Three (c ∘ r.atPos)) :
    ∃ s, Shift r s ∧ code (c ∘ s.atPos) = start := by
  rcases missing hp three with h|h|h|h|h
  · exact ⟨r,.inl rfl,h⟩
  · exact ⟨r.rot.rot.rot.rot,.inr (.inr (.inr (.inr rfl))),by simp only [code_rot,h]; rfl⟩
  · exact ⟨r.rot.rot.rot,.inr (.inr (.inr (.inl rfl))),by simp only [code_rot,h]; rfl⟩
  · exact ⟨r.rot.rot,.inr (.inr (.inl rfl)),by simp only [code_rot,h]; rfl⟩
  · exact ⟨r.rot,.inr (.inl rfl),by rw [code_rot,h]; rfl⟩

variable {xs : List (V → Color)} {k : Code}

def Have (r : Ring V) (xs : List (V → Color)) (k : Code) :=
  ∃ d ∈ xs, code (d ∘ r.atPos) = k

theorem Have.rot (h : Have r xs k) : Have r.rot xs (left k) := by
  obtain ⟨d,hd,h⟩ := h
  exact ⟨d,hd,by rw [code_rot,h]⟩

theorem Have.push {z : V → Color} (h : Have r xs k) : Have r (z::xs) k := by
  obtain ⟨d,hd,h⟩ := h
  exact ⟨d,List.mem_cons_of_mem _ hd,h⟩

def Covers (r : Ring V) (xs : List (V → Color)) (m : Mode) :=
  ∀ p, Proper p → Matches m p → Have r xs (code p)

def Result (r : Ring V) (xs : List (V → Color)) :=
  ∃ s, Shift r s ∧ ∃ m, Covers s xs m

theorem Result.back (h : Result r.rot xs) : Result r xs := by
  obtain ⟨s,sh,spec⟩ := h
  exact ⟨s,sh.back,spec⟩

theorem Result.singleton (base : Have r xs start) (one : Have r xs only1)
    (two : Have r xs only2) (four : Have r xs only4) : Result r xs := by
  refine ⟨r,.inl rfl,.single,?_⟩
  intro p hp hm
  change ∀ i, i ≠ 0 → p i ≠ p 0 at hm
  have h := (classify _ _ _ _ _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2).1
    (Ne.symm (hm 2 (by decide))) (Ne.symm (hm 3 (by decide)))
  unfold code
  rcases h with h|h|h|h <;> rw [h] <;> assumption

theorem Result.equality (one : Have r xs only0) (two : Have r xs (left start))
    (three : Have r xs (left (left start))) : Result r xs := by
  refine ⟨r,.inl rfl,.equal,?_⟩
  intro p hp hm
  have h := (classify _ _ _ _ _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2).2.1 hm
  unfold code
  rcases h with h|h|h <;> rw [h] <;> assumption

theorem Result.three (zero : Have r xs start) (one : Have r xs (left start))
    (two : Have r xs (left (left start))) (three : Have r xs (left (left (left start))))
    (four : Have r xs (left (left (left (left start))))) : Result r xs := by
  refine ⟨r,.inl rfl,.three,?_⟩
  intro p hp hm
  rcases missing hp hm with h|h|h|h|h <;> rw [h] <;> assumption

theorem Result.outputs (h : Result r xs) (hist : Saved H c xs) (disk : r.Disk H) :
    ∃ s, Shift r s ∧ ∃ m, ∀ p, Proper p → Matches m p →
      ∃ d ∈ xs, ∀ i j, p i = p j ↔ d (s.atPos i) = d (s.atPos j) := by
  obtain ⟨s,sh,m,cov⟩ := h
  refine ⟨s,sh,m,?_⟩
  intro p hp hm
  obtain ⟨d,hd,eq⟩ := cov p hp hm
  exact ⟨d,hd,same_partition hp ((sh.disk disk).proper (hist.proper _ hd)) eq.symm⟩

end DFlat.Cycles.Five
