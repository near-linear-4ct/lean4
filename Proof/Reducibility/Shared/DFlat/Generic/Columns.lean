import DFlat.Generic.Network
namespace DFlat.Slice
open Probe Trace Trit

def columns (n : Nat) : Planes :=
  (List.range n).map fun i =>
    let both := tritMask n i 2
    (tritMask n i 1 ||| both,tritMask n i 0 ||| both)

def combine (u v : Pair) : Pair := (u.1 ^^^ v.1,u.2 ^^^ v.2)

def total (cs : Planes) : Pair := cs.foldl combine (0,0)

def finish (n : Nat) : Planes := columns n ++ [total (columns n)]

def domain (n : Nat) :=
  let last := total (columns n)
  low (3^n) &&& (last.1 ||| last.2)

theorem total_at (cs : Planes) (p : Nat) :
    digit p (total cs) = (read cs p).foldl (· ^^^ ·) 0 := by
  suffices ∀ start : Pair, digit p (cs.foldl combine start) =
      (read cs p).foldl (· ^^^ ·) (digit p start) by
    have h := this (0,0)
    rw [show digit p (0,0) = 0 by simp [digit]] at h
    exact h
  induction cs with
  | nil => intros; rfl
  | cons col cs ih =>
    rintro ⟨a,b⟩
    obtain ⟨c,d⟩ := col
    rw [List.foldl_cons,ih]
    simp only [read,List.map_cons,List.foldl_cons]
    congr 1
    simp only [digit,combine,Nat.testBit_xor]
    cases a.testBit p <;> cases b.testBit p <;> cases c.testBit p <;> cases d.testBit p <;> rfl

theorem domain_at (n p : Nat) : (domain n).testBit p = true ↔
    p < 3^n ∧ digit p (total (columns n)) ≠ 0 := by
  simp only [domain,Nat.testBit_and,bit_low,Bool.and_eq_true,decide_eq_true_eq,
    Nat.testBit_or,digit]
  cases (total (columns n)).1.testBit p <;> cases (total (columns n)).2.testBit p <;> simp

theorem columns_at {v : Vec} (hv : valid v) :
    read (columns v.length) (enc v) = v.map (· + 1) := by
  apply List.ext_getElem (by simp [read,columns])
  intro i ha hb
  have hi : i<v.length := by simpa using hb
  simp only [read,columns,List.getElem_map,List.getElem_range,digit,Nat.testBit_or,
    tri_read hv hi 2 (by decide),tri_read hv hi 1 (by decide),tri_read hv hi 0 (by decide)]
  have hx := hv _ (List.getElem_mem hi)
  rcases (show v[i]=0 ∨ v[i]=1 ∨ v[i]=2 by omega) with h|h|h <;> simp [h]

theorem finish_at (n p : Nat) :
    read (finish n) p = read (columns n) p ++ [digit p (total (columns n))] := by
  simp [read,finish]

def Alphabet (w : Word) := ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3

private theorem small_total (w : Word) (hw : Alphabet w) : w.foldl (· ^^^ ·) 0 < 4 := by
  suffices ∀ a, a<4 → w.foldl (· ^^^ ·) a < 4 from this _ (by decide)
  induction w with
  | nil => exact fun a h => h
  | cons x w ih =>
    intro a h
    have hx := hw _ List.mem_cons_self
    exact ih (fun i hi => hw _ (List.mem_cons_of_mem _ hi)) _
      (Nat.xor_lt_two_pow (n:=2) h (by omega))

theorem decode_at {n p : Nat} (hp : (domain n).testBit p = true) :
    let w := read (finish n) p
    w.length = n+1 ∧ Alphabet w ∧ closed w = true ∧ basisCode w = p := by
  obtain ⟨hlt,hne⟩ := (domain_at _ _).mp hp
  obtain ⟨v,rfl,hv,rfl⟩ := enc_exists hlt
  dsimp only
  rw [finish_at,columns_at hv]
  have ha : Alphabet (v.map (· + 1)) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have := hv y hy
    omega
  have he := total_at (columns v.length) (enc v)
  rw [columns_at hv] at he
  have hl := small_total _ ha
  refine ⟨by simp,?_,?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact ha _ h
    · simp only [List.mem_singleton] at h
      omega
  · simp [closed,List.foldl_append,he]
  · simp [basisCode,trits,List.map_map,Function.comp_def]

theorem encode_at {w : Word} {n : Nat} (hlen : w.length=n+1)
    (ha : Alphabet w) (hc : closed w = true) :
    (domain n).testBit (basisCode w) = true ∧ read (finish n) (basisCode w) = w := by
  have hn : w ≠ [] := by intro h; simp [h] at hlen
  have hh := List.dropLast_concat_getLast hn
  have hv := trits_valid (w:=w.dropLast) (fun x hx => ha x ((List.dropLast_sublist w).subset hx))
  have len : (trits w.dropLast).length = n := by simp [trits,hlen]
  have hpre : read (columns n) (basisCode w) = w.dropLast := by
    rw [←len,basisCode,columns_at hv,trits,List.map_map]
    exact (List.map_congr_left (g:=id) (fun x hx => by
      have := ha _ ((List.dropLast_sublist w).subset hx)
      simp;omega)).trans (List.map_id _)
  have he : digit (basisCode w) (total (columns n)) = w.getLast hn := by
    rw [total_at,hpre]
    have eq := congrArg (fun u : Word => u.foldl (· ^^^ ·) 0) hh
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,show w.foldl (· ^^^ ·) 0 = 0 from
      beq_iff_eq.mp hc] at eq
    simpa [Nat.xor_assoc] using congrArg (fun x => x ^^^ w.getLast hn) eq
  constructor
  · rw [domain_at,he]
    have := ha _ (List.getLast_mem hn)
    exact ⟨by rw [←len]; exact enc_lt hv,by omega⟩
  · rw [finish_at,hpre,he,hh]

end DFlat.Slice
