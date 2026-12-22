import DFlat.Generic.Planes
namespace DFlat.Slice
open Probe Trace

/-- Each bit of hi says whether this position consumes an active rank.
The selected patterns must be constant across all rows of each lane. -/
def checkStream (dom : Nat) : Planes → Planes → Bool
  | [],rs => agrees dom (signal rs 0).1 0
  | (hi,lo)::cs,rs =>
    let tok := signal rs 0
    agrees dom (hi &&& tok.1) hi &&
    agrees dom lo (blend hi tok.2 dom) &&
    checkStream dom cs (shiftIf hi rs)

def pattern (cs : Planes) (p : Nat) := cs.map (fun c => c.1.testBit p)

theorem stream_read {dom p m k : Nat} {bits : Row} {rs cs : Planes}
    (h : checkStream dom cs rs = true) (hd : dom.testBit p = true)
    (hs : Stream rs p m k bits) (hk : k≤m) :
    k + arity (pattern cs p) = m ∧ read cs p = emit bits k (pattern cs p) := by
  induction cs generalizing k rs with
  | nil =>
    have he := agrees_at h hd
    have hh := (hs 0).1
    simp only [Nat.zero_testBit] at he
    simp [he] at hh
    exact ⟨by simp [arity,pattern];omega,rfl⟩
  | cons col cs ih =>
    obtain ⟨a,b⟩ := col
    rw [checkStream,Bool.and_eq_true,Bool.and_eq_true] at h
    obtain ⟨⟨avail,val⟩,ht⟩ := h
    have he := agrees_at avail hd
    have hv := agrees_at val hd
    rw [Nat.testBit_and] at he
    rw [blend_at] at hv
    have next := hs.consume a
    cases e : a.testBit p with
    | false =>
      simp only [e,Bool.false_eq_true,ite_false,hd] at hv next
      obtain ⟨h1,h2⟩ := ih ht next hk
      constructor
      · simpa [arity,pattern,e] using h1
      · simp only [pattern,List.map_cons,e,read,digit,hv,emit] at *
        simp [h2]
    | true =>
      simp only [e,ite_true,Bool.true_and] at he hv next
      have hlt := (hs 0).1.mp he
      rw [Nat.add_zero] at hlt
      obtain ⟨h1,h2⟩ := ih ht next hlt
      have eq := (hs 0).2 hlt
      rw [Nat.add_zero] at eq
      constructor
      · simp [pattern,arity,e] at h1 ⊢
        omega
      · simp only [pattern,List.map_cons,e,read,digit,hv,emit,eq] at *
        cases bits k <;> simp_all

def uniform (b d dom : Nat) (col : Pair) :=
  agrees dom col.1 (tile b 0 (col.1 &&& low b) d)

theorem uniform_at {b d l dom : Nat} {c : Pair}
    (h : uniform b d dom c = true) (hl : l < b)
    (s : Row) (hd : dom.testBit (addr b l d s) = true) :
    c.1.testBit (addr b l d s) = c.1.testBit l := by
  have hx : (c.1 &&& low b) < 2^(b <<< 0) := by
    simpa using Nat.and_lt_two_pow c.1 (low_bound b)
  rw [agrees_at h hd]
  simpa [addr,hl] using tile_read hl hx d s

def checkGrade (r m b lanes : Nat) (cs : Planes) :=
  let dom := Feasible.replicateBits b lanes (m-1)
  cs.all (uniform b (m-1) dom) &&
    checkStream dom cs (registers b m (r%2 == 1))

theorem grade_spec {r m b lanes l : Nat} {cs : Planes} (hlen : cs.length=r)
    (hc : checkGrade r m b lanes cs = true) (hl : l<lanes) (hb : lanes≤b) :
    ∃ pat, pat.length=r ∧ arity pat=m ∧
      ∀ s, read cs (addr b l (m-1) s) = word pat s := by
  rw [checkGrade,Bool.and_eq_true,List.all_eq_true] at hc
  let pat := pattern cs l
  have hlen' : pat.length=r := by simp [pat,pattern,hlen]
  have eq (s : Row) :
      arity pat=m ∧ read cs (addr b l (m-1) s) =
        emit (restore m (r%2 == 1) s) 0 pat := by
    have hd := active_read hl hb (m-1) s
    have hp : pattern cs (addr b l (m-1) s) = pat := by
      exact List.map_congr_left (fun c h => uniform_at (hc.1 c h) (Nat.lt_of_lt_of_le hl hb) s hd)
    simpa only [hp,Nat.zero_add] using
      stream_read hc.2 hd (start_stream (Nat.lt_of_lt_of_le hl hb) s (r%2 == 1) m) (Nat.zero_le _)
  have hm := (eq (fun _ => false)).1
  refine ⟨pat,hlen',hm,fun s => ?_⟩
  rw [word,hm,hlen']
  exact (eq s).2

def restrict (off w : Nat) (cs : Planes) : Planes :=
  cs.map fun col => ((col.1 >>> off) &&& low w, (col.2 >>> off) &&& low w)

theorem read_slice {p off w : Nat} (hp : p<w) (cs : Planes) :
    read (restrict off w cs) p = read cs (off+p) := by
  simp [read,restrict,List.map_map,Function.comp_def,digit,hp]

def checkShapes (r : Nat) (cs : Planes) : Nat → List Feasible.Shape → Bool
  | _,[] => true
  | off,(m,b,w,lanes)::gs =>
    checkGrade r m b lanes (restrict off w cs) &&
    checkShapes r cs (off+w) gs

theorem shape_spec {r m : Nat} {cs : Planes} {gs pos}
    (hg : Good gs) (hlen : cs.length=r) (hp : Slot gs m pos) (off : Nat)
    (h : checkShapes r cs off gs = true) :
    ∃ pat, pat.length=r ∧ arity pat=m ∧ ∀ s, read cs (off+pos s) = word pat s := by
  induction hp generalizing off with
  | @here gs m b w lanes l hl =>
    rw [Good] at hg
    rw [checkShapes,Bool.and_eq_true] at h
    obtain ⟨pat,h1,h2,h3⟩ := grade_spec (by simp [restrict,hlen]) h.1 hl hg.2.1
    refine ⟨pat,h1,h2,fun s => ?_⟩
    exact (read_slice (Nat.lt_of_lt_of_le
      (addr_lt (Nat.lt_of_lt_of_le hl hg.2.1) (m-1) s) hg.2.2.1) cs).symm.trans (h3 s)
  | later _ ih =>
    rw [Good] at hg
    rw [checkShapes,Bool.and_eq_true] at h
    simpa only [Nat.add_assoc] using ih hg.2.2.2 _ h.2

end DFlat.Slice
