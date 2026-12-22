import RamOffer

/-! Recover the exact deletion mask from the accepted stream. Each
marks packet stores a sequence of closed neighborhoods: the first word
is the vertex to delete, followed by one word per incident dart. Read its
degree and skip that many words. Payload packets are left untouched. -/
namespace DFlat.Ram.Mask
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Local

variable {w a : ℕ} {s : State}

def tag (a : Arr) := Expr.read a (.reg 157)
def target (a : Arr) := Expr.read a (.op .add (.reg 157) (.const 1))
def jump (a : Arr) := Expr.op .add (.reg 157)
  (.op .mul (.const 2) (.op .add (.read 223 (target a)) (.const 1)))
def erase (a : Arr) : Cmd :=
  .seq (.write 227 (target a) (.const 0)) (.assign 157 (jump a))
def move (k : ℕ) := Cmd.assign 157 (.op .add (.reg 157) (.const k))
def scan (a : Arr) (mark : Bool) : Cmd :=
  .seq (.while (tag a) (if mark then erase a else move 2)) (move 1)

def Same (s t : State) := (∀ j : ℕ, j ≠ 157 → t.regs j = s.regs j) ∧
  (∀ j : ℕ, j ≠ 227 → t.arrs j = s.arrs j) ∧ (t.arrs 227).length = (s.arrs 227).length

theorem Same.trans {u t : State} (p : Same s u) (q : Same u t) : Same s t :=
  ⟨fun j h => (q.1 j h).trans (p.1 j h),fun j h => (q.2.1 j h).trans (p.2.1 j h),
    q.2.2.trans p.2.2⟩

theorem set (s : State) (k) : Same s (s.setReg 157 k) :=
  ⟨fun _ ne => by simp [ne],fun _ _ => rfl,rfl⟩

theorem advance (k : ℕ) (fit : s.regs 157 + k < 2^w) :
    Exec w (move k) s (s.setReg 157 (s.regs 157+k)) 4 :=
  Exec.assign ((eval_op (eval_reg (by omega)) (eval_const (by omega))).trans (binop_add fit))

abbrev Chunk := ℕ × List ℕ
def words (l : List Chunk) := l.flatMap (fun x => x.1 :: x.2)
def Used (b : Bool) (l : List Chunk) (x : ℕ) := b = true ∧ x ∈ l.map Prod.fst
instance (b l x) : Decidable (Used b l x) := inferInstanceAs (Decidable (_ ∧ _))

def Valid (s : State) (b : Bool) (l : List Chunk) :=
  ∀ x ∈ l, if b then x.1 < (s.arrs 227).length ∧
    (s.arrs 223)[x.1]? = some x.2.length else x.2 = []

theorem packet_size (l : List ℕ) : (packet l).length = 2*l.length+1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (1 :: a :: packet l).length = _
    rw [List.length_cons,List.length_cons,List.length_cons,ih];omega

theorem skip (a : Arr) (x : ℕ) (ne : a ≠ 227)
    (start : (s.arrs a)[s.regs 157+1]? = some x)
    (mem : x < (s.arrs 227).length) (vn : (s.arrs 227).length < 2^w)
    {k} (deg : (s.arrs 223)[x]? = some k)
    (lim : s.regs 157 + 2*(k+1) < 2^w) :
    ∃ u j, Exec w (erase a) s u j ∧ j ≤ 25 ∧ Same s u ∧
      u.regs 157 = s.regs 157+2*(k+1) ∧ u.arrs 227 = (s.arrs 227).set x 0 := by
  let v := s.writeArr 227 x 0
  have hit : (target a).eval w s = some x :=
    eval_read ((eval_op (eval_reg (by omega)) (eval_const (by omega))).trans
      (binop_add (by omega))) start (by omega)
  have write := Exec.write hit (eval_const (n:=0) (by omega)) mem
  have post : (target a).eval w v = some x :=
    eval_read ((eval_op (eval_reg (show v.regs 157 < 2^w from (by change s.regs 157 < _;omega)))
      (eval_const (by omega))).trans (binop_add (by change s.regs 157 + 1 < _;omega)))
        (by rw [show v.arrs a = s.arrs a from State.writeArr_arrs_ne _ _ _ ne];exact start)
        (by omega)
  have score := eval_read (a:=223) post
    (show (v.arrs 223)[x]? = some k by
      rw [show v.arrs 223 = s.arrs 223 from State.writeArr_arrs_ne _ _ _ (by decide)];exact deg)
    (by omega)
  have inc := (eval_op (bop:=.add) score (eval_const (show 1 < 2^w by omega))).trans (binop_add (by omega))
  have dbl := (eval_op (bop:=.mul) (eval_const (show 2 < 2^w by omega)) inc).trans
    (show BinOp.eval w .mul 2 (k+1) = some (2*(k+1)) from checkWord_of_lt (by omega))
  have plus : (jump a).eval w v = some (s.regs 157+2*(k+1)) :=
    (eval_op (eval_reg (show v.regs 157 < 2^w by change s.regs 157 < _;omega)) dbl).trans
      (binop_add lim)
  have sv : Same s v := ⟨fun _ _ => rfl,fun _ h => State.writeArr_arrs_ne _ _ _ h, by simp [v]⟩
  exact ⟨_,_,write.seq (Exec.assign (r:=157) plus),by simp [jump,target],sv.trans (set v _),rfl,
    State.writeArr_arrs_self s 227 x 0⟩

theorem sameValid {l : List Chunk} {u} {b} (t : Same s u) (ok : Valid s b l) :
    Valid u b l := by
  unfold Valid;rw [t.2.2,t.2.1 223 (by decide)];exact ok

theorem body (b : Bool) (ne : a ≠ 227) (x : Chunk)
    (start : (s.arrs a)[s.regs 157+1]? = some x.1)
    (valid : if b then x.1 < (s.arrs 227).length ∧
      (s.arrs 223)[x.1]? = some x.2.length else x.2 = [])
    (vn : (s.arrs 227).length < 2^w)
    (lim : s.regs 157 + 2*(x.2.length+1) < 2^w) :
    ∃ u j, Exec w (if b then erase a else move 2) s u j ∧ j ≤ 25 ∧ Same s u ∧
      u.regs 157 = s.regs 157+2*(x.2.length+1) ∧
      ∀ y < (s.arrs 227).length, (u.arrs 227)[y]? =
        if b = true ∧ y = x.1 then some 0 else (s.arrs 227)[y]? := by
  cases b
  · have eq : x.2 = [] := valid
    rw [eq] at lim ⊢
    exact ⟨_,_,advance (w:=w) 2 lim,by decide,set _ _,rfl,fun _ _ => rfl⟩
  · simp only [ite_true] at valid ⊢
    obtain ⟨t,j,ex,tm,same,pos,arr⟩ := skip a _ ne start valid.1 vn valid.2 lim
    refine ⟨_,_,ex,tm,same,pos,?_⟩
    intro y _
    rw [arr]
    by_cases eq : x.1 = y
    · subst y; simp [List.getElem?_set_self valid.1]
    · rw [List.getElem?_set_ne eq];simp [Ne.symm eq]

theorem trace (a : Arr) (b : Bool) (ne : a ≠ 227) (l : List Chunk) (more : List ℕ)
    (src : (s.arrs a).drop (s.regs 157) = packet (words l) ++ more)
    (ok : Valid s b l) (vn : (s.arrs 227).length < 2^w)
    (fit : s.regs 157 + (packet (words l)).length < 2^w) :
    ∃ u j, Exec w (scan a b) s u j ∧ j ≤ 27*l.length+6 ∧ Same s u ∧
      u.regs 157 = s.regs 157+(packet (words l)).length ∧
      ∀ y < (s.arrs 227).length, (u.arrs 227)[y]? =
        if Used b l y then some 0 else (s.arrs 227)[y]? := by
  induction l generalizing s with
  | nil =>
    have head : (s.arrs a)[s.regs 157]? = some 0 := by
      have h := congrArg (fun l : List ℕ => l[0]?) src
      rw [List.getElem?_drop,Nat.add_zero] at h;exact h
    have c : (tag a).eval w s = some 0 := eval_read (eval_reg (by omega)) head (by omega)
    refine ⟨_,_,(Exec.while_false c).seq (advance 1 fit),le_rfl,set _ _,rfl,?_⟩
    intro y _
    simp [Used]
  | cons x l ih =>
    have eq : (packet (words (x::l))).length = 2*(x.2.length+1)+(packet (words l)).length := by
      rw [packet_size,packet_size]
      simp only [words,List.flatMap_cons,List.length_append,List.length_cons]
      omega
    rw [eq] at fit
    have head : (s.arrs a)[s.regs 157]? = some 1 := by
      have h := congrArg (fun l : List ℕ => l[0]?) src
      rw [List.getElem?_drop,Nat.add_zero] at h;exact h
    have val : (s.arrs a)[s.regs 157+1]? = some x.1 := by
      have h := congrArg (fun l : List ℕ => l[1]?) src
      rw [List.getElem?_drop] at h;exact h
    have c : (tag a).eval w s = some 1 := eval_read (eval_reg (by omega)) head (by omega)
    obtain ⟨v,k,run,tm,sv,off,one⟩ :=
      body b ne x val (ok x List.mem_cons_self) vn (by omega)
    have tail : (v.arrs a).drop (v.regs 157) = packet (words l) ++ more := by
      rw [sv.2.1 a ne,off,←List.drop_drop,src]
      let mark := fun i : ℕ => [1,i]
      have size : ((x.1::x.2).flatMap mark).length = 2*(x.2.length+1) := by
        have q := packet_size (x.1::x.2)
        unfold packet at q
        rw [List.length_append,List.length_cons] at q
        change ((x.1::x.2).flatMap mark).length + 1 = 2*(x.2.length+1)+1 at q
        omega
      simp only [words,packet,List.flatMap_cons,List.flatMap_append,List.append_assoc]
      exact List.drop_left' size
    obtain ⟨u,j,ex,time,same,pos,rest⟩ := ih tail
      (sameValid sv (fun y h => ok y (.tail _ h))) (by rw [sv.2.2];exact vn) (by omega)
    unfold scan at ex
    cases ex with
    | seq loop endRun =>
      refine ⟨_,_,(Exec.while_true c (by decide) run loop).seq endRun,?_,sv.trans same,?_,?_⟩
      · rw [show (tag a).cost = 2 from rfl,List.length_cons];omega
      · rw [eq,pos,off,Nat.add_assoc]
      · intro y hy
        rw [rest y (by rw [sv.2.2];exact hy),one _ hy]
        simp only [Used,List.map_cons,List.mem_cons]
        split_ifs <;> grind

def chunks {N : ℕ} (nb : Fin N → List ℕ) (xs : List (Fin N)) :=
  xs.map fun x => (x.val,nb x)

def passOne (a : Arr) : Cmd := .seq (scan a true) (scan a false)
def loop (a : Arr) : Cmd := .while (.op .lt (.reg 157) (.reg 147)) (passOne a)

structure Piece (N : ℕ) where
  vs : List (Fin N)
  payload : List ℕ

variable {N : ℕ} {nb : Fin N → List ℕ}

def Piece.encode (nb : Fin N → List ℕ) (p : Piece N) :=
  packet (words (chunks nb p.vs)) ++ packet p.payload

def Consistent (s : State) (nb : Fin N → List ℕ) :=
  (s.arrs 227).length = N ∧ ∀ i, (s.arrs 223)[(i : Fin N).val]? = some (nb i).length

theorem Consistent.keep {u} (cs : Consistent s nb) (h : Same s u) :
    Consistent u nb := by unfold Consistent;rw [h.2.2,h.2.1 223 (by decide)];exact cs

theorem payload_words (xs : List ℕ) :
    words (xs.map fun x => (x,[])) = xs := by
  induction xs <;> simp_all [words]

theorem one_record (p : Piece N) (rest : List ℕ) (ne : a ≠ 227)
    (src : (s.arrs a).drop (s.regs 157) = p.encode nb ++ rest)
    (cs : Consistent s nb) (vn : N < 2^w)
    (fit : s.regs 157 + (p.encode nb).length < 2^w) :
    ∃ u j, Exec w (passOne a) s u j ∧ j ≤ 27*(p.vs.length+p.payload.length)+12 ∧ Same s u ∧
      u.regs 157 = s.regs 157+(p.encode nb).length ∧
      ∀ i : Fin N, (u.arrs 227)[i.val]? =
        if i ∈ p.vs then some 0 else (s.arrs 227)[i.val]? := by
  unfold Piece.encode at src fit ⊢
  rw [List.append_assoc] at src
  rw [List.length_append] at fit
  have all : Valid s true (chunks nb p.vs) := by
    intro z m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    exact ⟨by rw [cs.1];exact i.isLt,cs.2 _⟩
  obtain ⟨v,k,ex,tm,sv,pos,marks⟩ := trace a true ne _ _ src all (by rw [cs.1];exact vn) (by omega)
  let l : List Chunk := p.payload.map fun x => (x,[])
  have payload : words l = p.payload := payload_words _
  have left : (v.arrs a).drop (v.regs 157) = packet (words l) ++ rest := by
    rw [payload,sv.2.1 _ ne,pos,← List.drop_drop,src,List.drop_left]
  have ok : Valid v false l := by
    intro x hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    exact rfl
  obtain ⟨u,j,run,time,uok,endPos,keep⟩ := trace a false ne _ _ left ok
    (by rw [sv.2.2,cs.1];exact vn) (by rw [payload];omega)
  refine ⟨u,_,ex.seq run,?_,sv.trans uok,?_,?_⟩
  · simp only [chunks,l,List.length_map] at tm time
    omega
  · rw [endPos,payload,pos,List.length_append,Nat.add_assoc]
  · intro i
    have mem : Used true (chunks nb p.vs) i.val ↔ i ∈ p.vs := by
      simp [Used,chunks,List.map_map,Function.comp_def,← Fin.ext_iff]
    have no : ¬ Used false l i.val := fun h => Bool.false_ne_true h.1
    rw [keep _ (by rw [sv.2.2,cs.1];exact i.isLt),ite_eq_right no,
      marks _ (by rw [cs.1];exact i.isLt),if_congr mem rfl rfl]

def calls (ps : List (Piece N)) := ps.flatMap Piece.vs
def cost (ps : List (Piece N)) :=
  30 * ((calls ps).length + (ps.flatMap Piece.payload).length + ps.length) + 3

theorem process (ps : List (Piece N)) (rest : List ℕ) (ne : a ≠ 227)
    (src : (s.arrs a).drop (s.regs 157) = ps.flatMap (Piece.encode nb) ++ rest)
    (limit : s.regs 147 = s.regs 157 + (ps.flatMap (Piece.encode nb)).length)
    (cs : Consistent s nb) (vn : N < 2^w) (fit : s.regs 147 < 2^w) (big : 1 < 2^w) :
    ∃ u j, Exec w (loop a) s u j ∧ j ≤ cost ps ∧ Same s u ∧
      ∀ i : Fin N, (u.arrs 227)[i.val]? =
        if i ∈ calls ps then some 0 else (s.arrs 227)[i.val]? := by
  induction ps generalizing s with
  | nil =>
    have h : s.regs 147 = s.regs 157 := limit
    have test := (eval_op (bop:=.lt) (eval_reg (r:=157) (show s.regs 157 < 2^w by omega))
      (eval_reg (r:=147) fit)).trans (binop_lt (by omega))
    rw [ite_eq_right (by omega : ¬s.regs 157 < s.regs 147)] at test
    exact ⟨s,_,Exec.while_false test,le_rfl,⟨fun _ _ => rfl,fun _ _ => rfl,rfl⟩,by simp [calls]⟩
  | cons p ps ih =>
    rw [List.flatMap_cons,List.length_append] at limit
    rw [List.flatMap_cons,List.append_assoc] at src
    have pos : s.regs 157 < s.regs 147 := by
      have hi : 0 < (p.encode nb).length := by
        rw [Piece.encode,List.length_append,packet_size];omega
      omega
    have test := (eval_op (bop:=.lt) (eval_reg (r:=157) (show s.regs 157 < 2^w by omega))
      (eval_reg (r:=147) fit)).trans (binop_lt (by omega))
    rw [ite_eq_left pos] at test
    obtain ⟨v,k,go,tm,sv,off,change⟩ := one_record p _ ne src cs vn (by omega)
    have tail : (v.arrs a).drop (v.regs 157) = ps.flatMap (Piece.encode nb) ++ rest := by
      rw [sv.2.1 _ ne,off,← List.drop_drop,src,List.drop_left]
    have keep := sv.1 147 (by decide)
    obtain ⟨u,j,run,time,su,out⟩ := ih tail (by omega) (cs.keep sv) (by omega)
    refine ⟨_,_,Exec.while_true test (by decide) go run,?_,sv.trans su,?_⟩
    · simp only [cost,calls,List.flatMap_cons,List.length_append,List.length_cons,Expr.cost_op,
        Expr.cost_reg] at time ⊢
      omega
    · intro i
      rw [out,change]
      simp only [calls,List.flatMap_cons,List.mem_append]
      split_ifs <;> grind

#print axioms process
end DFlat.Ram.Mask
