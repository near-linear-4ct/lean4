import DFlat.Generic.Cache
namespace DFlat.Interleave
open Probe

/-! Spread a block of b bits into the low half of each 2b-bit row.
The bound is on the input width, not a word-size assumption. -/
def spread (b : Nat) : Nat → Nat → Nat
  | 0,x => x &&& low b
  | n+1,x =>
    let z := spread (2*b) n x
    (z ||| (z <<< b)) &&& tile b 1 (low b) (n+1)

private theorem index_lt {b l q k : Nat} (hl : l < 2*b) (hq : q<k) :
    2*b*q+l < 2*b*k := by
  have a := Nat.mul_le_mul_left (2*b) (show q+1 ≤ k from hq)
  rw [Nat.mul_succ] at a
  omega

theorem tiled {b l : Nat} (hl : l<2*b) (q n : Nat) :
    (tile b 1 (low b) n).testBit (2*b*q+l) = decide (q<2^n ∧ l<b) := by
  induction n generalizing q with
  | zero =>
    cases q with
    | zero => simp [tile]
    | succ q => simp only [tile,bit_low,Nat.mul_succ,Nat.pow_zero]; simp;omega
  | succ n ih =>
    rw [tile,Nat.testBit_or,Nat.testBit_shiftLeft,ih]
    have he : b <<< (1+n) = 2*b*2^n := by
      rw [Nat.shiftLeft_eq,Nat.pow_add,Nat.pow_one,Nat.mul_comm 2 b,Nat.mul_assoc]
    rw [he,Nat.pow_succ]
    by_cases hq : q < 2^n
    · have lt := index_lt hl hq
      simp [Nat.not_le.mpr lt,hq,show q<2^n*2 by omega]
    · have h : 2^n ≤ q := by omega
      have hle := Nat.mul_le_mul_left (2*b) h
      rw [show 2*b*q+l-2*b*2^n=2*b*(q-2^n)+l by rw [Nat.mul_sub];omega,ih]
      simp [hq,show 2*b*q+l ≥ 2*b*2^n by omega,show q-2^n < 2^n ↔ q<2^n*2 by omega]

theorem spread_at {b l : Nat} (hl : l < 2*b) (q n x : Nat) :
    (spread b n x).testBit (2*b*q+l) =
      (decide (q<2^n ∧ l<b) && x.testBit (b*q+l)) := by
  induction n generalizing b q l with
  | zero =>
    cases q with
    | zero => simp [spread,Bool.and_comm]
    | succ q =>
      have hn : ¬ 2*b*q+2*b+l < b := by omega
      simp [spread,Nat.mul_succ,hn]
  | succ n ih =>
    rw [spread,Nat.testBit_and,tiled hl]
    by_cases hg : q<2^(n+1) ∧ l<b
    · have hq := hg.1
      rw [Nat.pow_succ] at hq
      have hb := hg.2
      simp only [decide_eq_true hg,Bool.and_true,Bool.true_and,Nat.testBit_or,Nat.testBit_shiftLeft]
      have split : ∃ k, q=2*k ∨ q=2*k+1 := ⟨q/2,by omega⟩
      obtain ⟨k,h|h⟩ := split <;> subst q
      · rw [show 2*b*(2*k)+l = 2*(2*b)*k+l by simp only [Nat.mul_assoc,Nat.mul_left_comm b 2],
            ih (b:=2*b) (l:=l) (by omega)]
        have hz : (decide (2*(2*b)*k+l ≥ b) &&
            (spread (2*b) n x).testBit (2*(2*b)*k+l-b)) = false := by
          cases k with
          | zero => simp [Nat.not_le.mpr hb]
          | succ k =>
            rw [Nat.mul_succ,show 2*(2*b)*k+2*(2*b)+l-b=2*(2*b)*k+(3*b+l) by omega,
              ih (b:=2*b) (l:=3*b+l) (by omega)]
            simp [show ¬ 3*b+l < 2*b by omega]
        rw [hz,Bool.or_false,show b*(2*k)=2*b*k by rw [Nat.mul_left_comm, Nat.mul_assoc]]
        simp [show k<2^n by omega,hl]
      · rw [show 2*b*(2*k+1)+l = 2*(2*b)*k+(2*b+l) by
            rw [Nat.mul_succ,Nat.mul_left_comm,←Nat.mul_assoc];omega,
          ih (b:=2*b) (l:=2*b+l) (by omega),
          show 2*(2*b)*k+(2*b+l)-b = 2*(2*b)*k+(b+l) by omega,
          ih (b:=2*b) (l:=b+l) (by omega)]
        rw [show b*(2*k+1)+l=2*b*k+(b+l) by
          rw [Nat.mul_succ,Nat.mul_left_comm,←Nat.mul_assoc];omega]
        simp [show ¬2*b+l < 2*b by omega,show b+l<2*b by omega,
          show k<2^n by omega,show 2*(2*b)*k+(2*b+l) ≥ b by omega]
    · simp [hg]

def weave (n x y : Nat) := spread 1 n x ||| (spread 1 n y <<< 1)

theorem read_even (n x y p : Nat) : (weave n x y).testBit (2*p) =
    (decide (p<2^n) && x.testBit p) := by
  have ev := spread_at (b:=1) (l:=0) (by decide) p n x
  have odd : (spread 1 n y <<< 1).testBit (2*p) = false := by
    cases p with
    | zero => simp
    | succ p =>
      have hl := spread_at (b:=1) (l:=1) (by decide) p n y
      rw [Nat.testBit_shiftLeft,show 2*(p+1)-1 = 2*1*p+1 by omega,hl]
      simp
  rw [weave,Nat.testBit_or,odd]
  simpa using ev

theorem read_odd (n x y p : Nat) : (weave n x y).testBit (2*p+1) =
    (decide (p<2^n) && y.testBit p) := by
  have a := spread_at (b:=1) (l:=0) (by decide) p n y
  have b := spread_at (b:=1) (l:=1) (by decide) p n x
  simp only [Nat.mul_one,Nat.add_zero,Nat.one_mul] at a b
  simp [weave,Nat.testBit_shiftLeft,a,b]

def scale : List Feasible.Shape → List Feasible.Shape :=
  List.map fun (m,b,w,l) => (m,2*b,2*w,2*l)

theorem addr_scaled (b l i d : Nat) (s : Row) :
    addr (2*b) (2*l+i) d s = 2*addr b l d s+i := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [addr,addr,ih,Nat.mul_add]
    split
    · rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.mul_assoc]
      omega
    · omega

variable {gs : List Feasible.Shape} {m : Nat} {pos : Row → Nat}

theorem scaled_slot (h : Slot gs m pos) (i) (hi : i<2) :
    Slot (scale gs) m (fun s => 2*pos s+i) := by
  induction h with
  | @here tail m b w l k hl =>
    have he : (fun s => 2*addr b k (m-1) s+i) = addr (2*b) (2*k+i) (m-1) := by
      funext s; rw [addr_scaled]
    rw [he]
    exact Slot.here (by omega : 2*k+i<2*l)
  | @later tail a b w l m pos h ih =>
    have he : (fun s => 2*(w+pos s)+i) = fun s => 2*w+(2*pos s+i) := by
      funext s; omega
    rw [he]
    exact Slot.later ih

theorem unscale_slot (h : Slot (scale gs) m pos) :
    ∃ f i, Slot gs m f ∧ i<2 ∧ ∀ s, pos s=2*f s+i := by
  induction gs generalizing pos with
  | nil => cases h
  | cons a tail ih =>
    obtain ⟨a,b,w,l⟩ := a
    simp only [scale,List.map_cons] at h
    cases h with
    | @here _ _ _ _ _ k hl =>
      refine ⟨_,k%2,Slot.here (by omega : k/2<l),by omega,fun s => ?_⟩
      rw [←addr_scaled,show 2*(k/2)+k%2=k by omega]
    | later h =>
      obtain ⟨f,i,hf,hi,he⟩ := ih h
      refine ⟨_,i,Slot.later hf,hi,fun s => ?_⟩
      simp only [he];omega

def LayerOK (a b : Layer) : Prop :=
  b.1 = 2*a.1 ∧ ∀ p i, i<2 → b.2.testBit (2*p+i) = a.2.testBit p

theorem layer_ok {n gap mask out : Nat} (size : mask<2^(2^n))
    (eq : weave n mask mask = out) : LayerOK (gap,mask) (2*gap,out) := by
  subst out
  refine ⟨rfl,fun p i hi => ?_⟩
  have read : (decide (p<2^n) && mask.testBit p) = mask.testBit p := by
    by_cases h : p<2^n
    · simp [h]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le size
          (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)))]
      simp
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · exact (read_even _ _ _ _).trans read
  · exact (read_odd _ _ _ _).trans read

theorem from_scaled {a b : Layer} (h : LayerOK a b) (p i) (hi : i<2) :
    fromLayer (2*p+i) b = 2*fromLayer p a+i := by
  obtain ⟨g,u⟩ := a
  obtain ⟨d,v⟩ := b
  obtain ⟨hd,eq⟩ := h
  change d=2*g at hd
  subst d
  change ∀ p i, i<2 → v.testBit (2*p+i)=u.testBit p at eq
  simp only [fromLayer,eq p i hi,Nat.testBit_shiftLeft]
  by_cases hn : g ≤ p
  · rw [show 2*p+i-2*g=2*(p-g)+i by omega,eq (p-g) i hi]
    simp only [show 2*p+i ≥ 2*g by omega,hn,decide_true,Bool.true_and]
    split <;> first | omega | (split <;> omega)
  · simp only [show ¬2*p+i ≥ 2*g by omega,Nat.not_le.mpr (Nat.lt_of_not_ge hn),decide_false,
      Bool.false_and,Bool.false_eq_true,ite_false]
    split <;> omega

inductive Network : List Layer → List Layer → Prop
  | nil : Network [] []
  | cons {a b as bs} : LayerOK a b → Network as bs → Network (a::as) (b::bs)

theorem Network.append {a b c d} (h : Network a b) (j : Network c d) :
    Network (a++c) (b++d) := by
  induction h with
  | nil => exact j
  | cons k _ ih => exact .cons k ih

theorem Network.rev {a b} (h : Network a b) : Network a.reverse b.reverse := by
  induction h with
  | nil => exact .nil
  | cons k _ ih =>
    rw [List.reverse_cons,List.reverse_cons]
    exact ih.append (.cons k .nil)

theorem source_scaled {a b} (h : Network a b) (p i) (hi : i<2) :
    source b (2*p+i) = 2*source a p+i := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    simp only [source,List.foldr_cons] at *
    rw [ih,from_scaled h _ _ hi]

variable {a b : List Layer} {wide x y n t i : Nat}

theorem project (hn : Network a b) (hi : i<2)
    (sub : ∀ p, wide.testBit (2*p+i) = true → x.testBit p = true)
    {p} (h : Reach (scale gs) b wide t (2*p+i)) :
    Reach gs a x t p := by
  induction t generalizing p with
  | zero => exact sub _ h
  | succ t ih =>
    rw [Reach,source_scaled hn _ _ hi,source_scaled hn.rev _ _ hi] at h
    obtain ⟨m,pos,s,hp,link,steps⟩ := h
    obtain ⟨f,j,hf,hj,e⟩ := unscale_slot hp
    rw [e] at link
    have eq : j=i := by rcases link with h|h|h <;> omega
    subst j
    rw [Reach]
    refine ⟨m,f,s,hf,?_,fun cs hc => ?_⟩
    · rcases link with h|h|h
      · exact .inl (by omega)
      · exact .inr (.inl (by omega))
      · exact .inr (.inr (by omega))
    · obtain ⟨z,hz,hr⟩ := steps cs hc
      rw [e] at hr
      exact ⟨z,hz,ih hr⟩

abbrev Full (gs : List Feasible.Shape) (net : List Layer) (seed t : Nat) :=
  Verified gs net seed t (validMask gs)

theorem split_batch (hg : Good gs) (hw : Good (scale gs))
    (hn : Network a b) (eq : weave n x y = wide)
    (h : Full (scale gs) b wide t) : Full gs a x t ∧ Full gs a y t := by
  have each (p i) (hp : (validMask gs).testBit p = true) (hi : i<2) :
      Reach (scale gs) b wide t (2*p+i) := by
    obtain ⟨m,f,s,hf,rfl⟩ := mask_slot hg hp
    exact h _ (Trace.slot_valid hw (scaled_slot hf i hi) s)
  constructor
  · intro p hp
    apply project hn (i:=0) (by decide) _ (each p 0 hp (by decide))
    intro q hq
    rw [←eq,Nat.add_zero,read_even,Bool.and_eq_true] at hq
    exact hq.2
  · intro p hp
    apply project hn (i:=1) (by decide) _ (each p 1 hp (by decide))
    intro q hq
    rw [←eq,read_odd,Bool.and_eq_true] at hq
    exact hq.2

end DFlat.Interleave
