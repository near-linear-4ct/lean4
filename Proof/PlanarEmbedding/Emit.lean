module

public import Stream

@[expose] public section
namespace DFlat.Ram.Flex
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam GraphMinor.LRPlanarity Undo

variable {n : ℕ} [NeZero n] {M w : ℕ} {s : Search} {sign : Arc n → Color}
  {G : SimpleGraph (Fin n)} {r : Fin n} {a u : State}
  {o : Links} {prev : Token} {i : ℕ}

theorem sendOne_spec (E : Engine w M G s sign r a) (hi : i < s.edges.size)
    (mem : sameData u a) (addr : u.regs 82 = i+1) (st : Stream M o prev u) :
    let l := bundle s sign r i
    ∃ t k, Exec w sendOne u t k ∧ k ≤ 64*l.length ∧
      Stream M (pair o prev l) (last prev l) t ∧
      sameData t a ∧ t.regs 82 = i+1 ∧ t.regs 84 = u.regs 84 := by
  have lim := Nat.lt_of_lt_of_le hi E.limit
  have hw := E.word
  have test := eval_read (cursorEval hw lim addr)
    (show (u.arrs Field.tree.array)[i]? = some (s.edges[i]!).tree.toNat by
      rw [mem _ (by decide)];exact E.tree hi) (Nat.lt_of_le_of_lt (Bool.toNat_le _) (by omega))
  cases e : (s.edges[i]!).tree with
  | false =>
    rw [e] at test
    obtain ⟨t,put,write,m,regs⟩ := emit_spec hw st addr (by decide) lim.le false
    simp only [bundle,e,Bool.false_eq_true,↓reduceIte]
    exact ⟨_,_,Exec.ite_false test put,by simp [cursorIndex],write,m.trans mem,
      (regs 82 (by decide) (by decide)).trans addr,regs 84 (by decide) (by decide)⟩
  | true =>
    rw [e] at test
    obtain ⟨b,k,l,lt,bl,bm,bi,bv⟩ := sendSide_spec E hi .left mem addr st
    obtain ⟨c,middle,bc,cm,regs⟩ := emit_spec hw bl bi (by decide) lim.le false
    obtain ⟨t,j,right,rt,doneWriting,low,tId,tV⟩ := sendSide_spec E hi .right (cm.trans bm)
      ((regs 82 (by decide) (by decide)).trans bi) bc
    simp only [bundle,e,↓reduceIte]
    simp only [pair_append,last_append,pair,last]
    exact ⟨_,_,Exec.ite_true test (by decide) (l.seq (middle.seq right)),by
      simp only [List.length_append,List.length_singleton,
        show (Expr.read Field.tree.array (cursorIndex 82)).cost = 4 from rfl]
      omega,doneWriting,low,tId,tV.trans ((regs 84 (by decide) (by decide)).trans bv)⟩

def outgoingLoop := Cmd.while (.reg 82) (.seq sendOne (nextPtr 82 211))

theorem outgoingLoop_spec (E : Engine w M G s sign r a)
    (ids : List ℕ) (src : Chain ids (a.arrs 211))
    (safe : ∀ i ∈ ids, i < s.edges.size)
    (mem : sameData u a) (addr : u.regs 82 = ptr ids) (st : Stream M o prev u) :
    let l := ids.flatMap (bundle s sign r)
    ∃ t k, Exec w outgoingLoop u t k ∧ k ≤ 64*l.length+6*ids.length+1 ∧
      Stream M (pair o prev l) (last prev l) t ∧
      sameData t a ∧ t.regs 84 = u.regs 84 := by
  induction ids generalizing o prev u with
  | nil =>
    have z : u.regs 82 = 0 := addr
    exact ⟨_,_,Exec.while_false (show (Expr.reg 82).eval w u = some 0 by simp [z]),by simp,st,mem,rfl⟩
  | cons i ids ih =>
    have hi := safe i (.head _)
    have lim := E.limit
    have hw := E.word
    have atI : u.regs 82 = i+1 := addr
    have cond : (Expr.reg 82).eval w u = some (i+1) := by simp [atI,show i+1 < 2^w by omega]
    obtain ⟨v,j,go,time,q,low,id,root⟩ := sendOne_spec E hi mem atI st
    have rest : ∀ k ∈ ids, k < s.edges.size := fun k h => safe k (.tail _ h)
    have head : (v.arrs 211)[i]? = some (ptr ids) := by
      rw [low _ (by decide)]
      exact src _ _ (List.suffix_refl _)
    have move : Exec w (nextPtr 82 211) v (v.setReg 82 (ptr ids)) 5 :=
      Exec.assign (eval_read (cursorEval hw (Nat.lt_of_lt_of_le hi lim) id) head
        (Nat.lt_of_le_of_lt (ptr_bound rest) (by omega)))
    obtain ⟨t,k,loop,tm,doneWriting,data,h84⟩ := ih src.tail rest (u := v.setReg 82 (ptr ids))
      low rfl (streamSet q (by decide) (by decide))
    simp only [List.flatMap_cons]
    rw [pair_append,last_append]
    exact ⟨_,_,Exec.while_true cond (by omega) (go.seq move) loop,
      by rw [Expr.cost_reg,List.length_append,List.length_cons];omega,doneWriting,data,h84.trans root⟩

def sendParent := Cmd.seq (.assign 82 (.read Field.parentEdge.array (.reg 84)))
  (.ite (.reg 82) (emitDart 82 true) .skip)

theorem sendParent_spec (E : Engine w M G s sign r a)
    (v : Fin n) (mem : sameData u a) (cur : u.regs 84 = v.val) (st : Stream M o prev u) :
    ∃ t k, Exec w sendParent u t k ∧ k ≤ 38 ∧
      Stream M (pair o prev (toParent s v)) (last prev (toParent s v)) t ∧
      sameData t a ∧ t.regs 84 = u.regs 84 := by
  obtain ⟨m,ctx,d⟩ := E.source
  have hw := ctx.hw
  have sz := ctx.data.search.2.2.1
  have slot : (u.arrs Field.parentEdge.array)[v.val]? = some (optionWord (s.parentEdge[v.val]?.join)) := by
    rw [mem _ (by decide),d.mem _ (by decide),ctx.data.search.2.2.2.2.2.2.2.1.get (by simp [sz])]
    simp [sz]
  have addr : (Expr.reg 84).eval w u = some v.val := by simp [cur,show v.val < 2^w by omega]
  unfold toParent
  cases eq : s.parentEdge[v.val]?.join with
  | none =>
    rw [eq] at slot
    have load := Exec.assign (r := 82) (eval_read addr slot (show 0 < 2^w by omega))
    have test : (Expr.reg 82).eval w (u.setReg 82 0) = some 0 := by simp
    exact ⟨_,_,load.seq (Exec.ite_false test (Exec.skip _)),by decide,
      streamSet st (by decide) (by decide),mem,rfl⟩
  | some i =>
    rw [eq] at slot
    have max := ctx.data.bound
    have hi : i < s.edges.size := ctx.data.bounded.2.2.2.2.2.1 v i eq
    have load := Exec.assign (r := 82) (eval_read addr slot (show i+1 < 2^w by omega))
    have test : (Expr.reg 82).eval w (u.setReg 82 (i+1)) = some (i+1) := by
      simp [show i+1 < 2^w by omega]
    obtain ⟨t,put,rest,new,reg⟩ := emit_spec (r := 82) (i := i) E.word
      (streamSet st (r := 82) (v := i+1) (by decide) (by decide)) rfl (by decide)
      (Nat.le_trans hi.le max) true
    exact ⟨_,_,load.seq (Exec.ite_true test (by omega) put),by decide,rest,new.trans mem,
      reg 84 (by decide) (by decide)⟩

end DFlat.Ram.Flex
