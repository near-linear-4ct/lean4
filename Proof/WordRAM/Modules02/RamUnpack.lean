import RamUnpackHeader
import GraphMinor.Compute.PlanarityRamWord

/-! Decode the accepted patches into the fixed-width active rows used by
the simultaneous extension and coloring procedures. -/

namespace DFlat.Ram.Unpack
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Local Plane

private def unpackOne (d : Arr) (ring : Cmd) : Cmd :=
  .seq (parsePacket d false)
    (.seq (readId d) (.seq (moveSource 8)
      (.seq ring (.seq writeHeader (parsePacket d true)))))

def unpackProgram (d : Arr) (ring : Cmd) : Cmd :=
  .seq (.alloc 403 (.op .mul (.const 40) (.reg 145)))
    (.seq (.assign 490 (.const 0)) (.seq (.assign 491 (.const 0))
      (.seq (forUp 490 (.reg 145) (unpackOne d ring)) (.assign 455 (.reg 145)))))

variable {n e f w d C : ℕ} {G : Rotation n e f} {s : State} {ring : Cmd}

private theorem row_spec (B : Book) (r : G.Rows) (p : MatchAt n)
    (small : Structure.Size (B p.1).g) (marksBound : (offer B r p).marks.length ≤ 247)
    (lookup : ∀ u, u.regs 493 = p.1.val →
      ∃ time, Exec w ring u (u.setReg 494 (B p.1).g.ring) time ∧ time ≤ C)
    (i : ℕ) (index : s.regs 490 = i) (room : 40*i+40 ≤ (s.arrs 403).length)
    (wordFit : 40*i+40+n+8220 < 2^w) (ne : d ≠ 403)
    (zero : ∀ j : Fin 40, (s.arrs 403)[40*i+j.val]? = some 0)
    (rest : List ℕ) (data : (s.arrs d).drop (s.regs 491) = emitOne (offer B r p) ++ rest)
    (fit : s.regs 491+(emitOne (offer B r p)).length < 2^w) :
    ∃ t time, Exec w (unpackOne d ring) s t time ∧ time ≤ C+5000 ∧
      t.regs 491 = s.regs 491+(emitOne (offer B r p)).length ∧
      (t.arrs 403).length = (s.arrs 403).length ∧
      (∀ j : Fin 40, (t.arrs 403)[40*i+j.val]? = some (row B p j)) ∧
      (∀ j, (j < 40*i ∨ 40*i+40 ≤ j) → (t.arrs 403)[j]? = (s.arrs 403)[j]?) ∧
      (∀ j, j ≠ 403 → t.arrs j = s.arrs j) ∧
      ∀ j, j < 491 ∨ 494 < j → t.regs j = s.regs j := by
  let marks := (offer B r p).marks.map Fin.val
  let vertices := record (B p.1).g p.2
  let payload := encodeAt B p
  let border := (B p.1).g.ring
  have ringBound : border ≤ 18 := small.2
  have fullLen : vertices.length = border+(B p.1).g.inner := by simp [vertices,record,border]
  have payloadSize : payload.length = 4+vertices.length := by simp [payload,encodeAt,vertices,tag_size]
  have plen : (packet payload).length = 8+(packet vertices).length := by
    rw [Mask.packet_size, Mask.packet_size, payloadSize]
    omega
  have short : vertices.length ≤ 37 := by
    have hi := small.1
    rw [fullLen]
    omega
  have shape : emitOne (offer B r p) = packet marks ++ packet payload := rfl
  rw [shape, List.length_append] at fit
  rw [shape, List.append_assoc] at data
  obtain ⟨v, aTime, skip, skipCost, sv⟩ := parse_packet (w := w) false marks (packet payload ++ rest) ne data
    (by omega) (by simp)
  have sourceV : v.regs 491 = s.regs 491+(packet marks).length := sv.source
  have restV : (v.arrs d).drop (v.regs 491) = packet payload ++ rest := by
    rw [sv.arrs d ne, sourceV, ← List.drop_drop, data, List.drop_left]
  have copyV : v.arrs 403 = s.arrs 403 := by
    apply List.ext_getElem?
    intro j
    apply sv.other j
    change j < s.regs 492 ∨ s.regs 492 + 0 ≤ j
    omega
  let a := v.setReg 493 p.1.val
  let b := a.setReg 491 (a.regs 491+8)
  let c := b.setReg 494 border
  let h := headerState c i p.1.val border
  have read : Exec w (readId d) v a 26 := read_id B p rest restV (by omega) (by omega)
  have move : Exec w (moveSource 8) a b 4 := move_source _ (by
    change v.regs 491+8 < 2^w
    rw [sourceV]
    have eight : 8 ≤ (packet payload).length := by omega
    omega)
  obtain ⟨bTime, getRing, ringCost⟩ := lookup b (by simp [b,a])
  have atRow : c.regs 490 = i := by
    simpa [c,b,a] using (sv.regs 490 (by decide) (by decide)).trans index
  have capC : (c.arrs 403).length = (s.arrs 403).length := congrArg List.length copyV
  have head : Exec w writeHeader c h 16 :=
    write_header atRow (by simp [c,b,a]) (by simp [c]) (by rwa [capC])
      (by have := p.1.isLt; omega)
  have base : h.regs 492 = 40*i+2 := by simp [h,headerState]
  have off : h.regs 491 = v.regs 491+8 := rfl
  have headArr : h.arrs 403 = ((s.arrs 403).set (40*i) p.1.val).set (40*i+1) border :=
    by simp [h,headerState,c,b,a,copyV]
  have headFrame (j : ℕ) (unrelated : j ≠ 403) : h.arrs j = s.arrs j := by
    simpa [h,headerState,c,b,a,unrelated] using sv.arrs j unrelated
  have left : (h.arrs d).drop (h.regs 491) = packet vertices ++ rest := by
    rw [show h.arrs d = v.arrs d from
      (headFrame d ne).trans (sv.arrs d ne).symm, off, ← List.drop_drop, restV]
    have enough : 8 ≤ (packet payload).length := by omega
    rw [List.drop_append_of_le_length enough]
    exact congrArg (fun l : List ℕ => l ++ rest) (drop_id B p)
  have capH : (h.arrs 403).length = (s.arrs 403).length := by rw [headArr]; simp
  have fits (x : ℕ) (hx : x ∈ vertices) : x < 2^w := by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    have := (p.2 j).isLt
    omega
  obtain ⟨t, cTime, copy, copyCost, st⟩ := parse_packet (w := w) true vertices rest ne left
    (by rw [off,sourceV]; rw [plen] at fit; omega)
    (fun _ => ⟨by rw [base,capH]; omega, by rw [base]; omega, fits⟩)
  have run : Exec w (unpackOne d ring) s t (aTime+(26+(4+(bTime+(16+cTime))))) :=
    skip.seq (read.seq (move.seq (getRing.seq (head.seq copy))))
  have marksLen : marks.length ≤ 247 := by simpa [marks] using marksBound
  have before (j : ℕ) (lower : j < 40*i+2) : (t.arrs 403)[j]? = (h.arrs 403)[j]? :=
    st.other j (.inl (base.symm ▸ lower))
  have head0 : (h.arrs 403)[40*i]? = some p.1.val := by
    rw [headArr, List.getElem?_set_ne (by omega : 40*i+1 ≠ 40*i),
      List.getElem?_set_self (by omega)]
  have head1 : (h.arrs 403)[40*i+1]? = some border := by
    rw [headArr, List.getElem?_set_self (by simp; omega)]
  have headOther (j : ℕ) (notId : 40*i ≠ j) (notLen : 40*i+1 ≠ j) :
      (h.arrs 403)[j]? = (s.arrs 403)[j]? := by
    rw [headArr, List.getElem?_set_ne notLen, List.getElem?_set_ne notId]
  refine ⟨t, _, run, by omega, ?_, st.cap.trans capH, ?_, ?_,
    fun j jh => (st.arrs j jh).trans (headFrame j jh), ?_⟩
  · rw [st.source, off, sourceV, shape, List.length_append, plen]
    omega
  · intro j
    by_cases zid : j.val = 0
    · have eq : j = 0 := Fin.ext zid
      subst j
      rw [show 40*i+(0 : Fin 40).val = 40*i by simp, before _ (by omega), head0, row_kind]
    · by_cases zlen : j.val = 1
      · have eq : j = 1 := Fin.ext zlen
        subst j
        rw [show 40*i+(1 : Fin 40).val = 40*i+1 by rfl, before _ (by omega), head1, row_ring]
      · have jLo : 2 ≤ j.val := by omega
        by_cases inner : j.val-2 < vertices.length
        · have copyAt := st.copied rfl (j.val-2) inner
          rw [base, show 40*i+2+(j.val-2) = 40*i+j.val by omega] at copyAt
          have bound : j.val-2 < (B p.1).g.ring + (B p.1).g.inner := by
            rwa [fullLen] at inner
          have readAt : vertices[j.val-2]? = some (p.2 (j.val-2)).val := by
            simp only [vertices,record,List.getElem?_map]
            rw [List.getElem?_eq_getElem (by simpa using bound), List.getElem_range]
            rfl
          rw [row_vertex B p _ bound _ (by omega), copyAt, readAt]
        · have pad : 2+(B p.1).g.ring+(B p.1).g.inner ≤ j.val := by
            rw [fullLen] at inner
            omega
          have after : h.regs 492 + (if true then vertices.length else 0) ≤ 40*i+j.val := by
            change h.regs 492 + vertices.length ≤ 40*i+j.val
            rw [base]
            omega
          rw [row_padding B p j pad, st.other _ (.inr after), headOther _ (by omega) (by omega)]
          exact zero j
  · intro j hj
    have outside : j < h.regs 492 ∨ h.regs 492+(if true then vertices.length else 0) ≤ j := by
      rw [base]
      rcases hj with low | high
      · exact .inl (by omega)
      · exact .inr (by simp; omega)
    have ne₀ : 40*i ≠ j := by rcases hj with low | high <;> omega
    have ne₁ : 40*i+1 ≠ j := by rcases hj with low | high <;> omega
    exact (st.other j outside).trans (headOther j ne₀ ne₁)
  · intro j hj
    have notEq (k : ℕ) (lo : 491 ≤ k) (hi : k ≤ 494) : j ≠ k := by
      rcases hj with low | high
      · exact (low.trans_le lo).ne
      · exact (hi.trans_lt high).ne.symm
    have ne491 := notEq 491 le_rfl (by decide)
    have ne492 := notEq 492 (by decide) (by decide)
    have ne493 := notEq 493 (by decide) (by decide)
    have ne494 := notEq 494 (by decide) le_rfl
    rw [st.regs j ne491 ne492]
    simpa [h,headerState,c,b,a,ne491,ne492,ne493,ne494] using sv.regs j ne491 ne492

theorem ram_unpack (B : Book) (small : ∀ i, Structure.Size (B i).g)
    (d : Arr) (ne : d ≠ 403) :
    ∃ (cmd : Cmd) (C c : ℕ), ∀ {n e f w : ℕ} {G : Rotation n e f} {s : State}
      (r : G.Rows) (ps : List (MatchAt n)), s.regs 30 = n+1 → wordSize c (n+1) ≤ w →
      ps.length ≤ n+1 → (∀ p ∈ ps, (offer B r p).marks.length ≤ 247) →
      Written s d (ps.map (offer B r)) → s.regs 147 < 2^w →
      ∃ t time, Exec w cmd s t time ∧ time ≤ C*(n+1) ∧ Batch.Stored (format B) ps t ∧
        (∀ j, j ≠ 403 → t.arrs j = s.arrs j) ∧
        ∀ j, j ≠ 455 → (j < 490 ∨ 510 < j) → t.regs j = s.regs j := by
  obtain ⟨ring,R,lookup⟩ := ring_program B small
  refine ⟨unpackProgram d ring,R+6000,10000,?_⟩
  intro n e f w G s r ps order width many marksBound written fitWords
  let stream (xs : List (MatchAt n)) := xs.flatMap (fun p => emitOne (offer B r p))
  let extra := (s.arrs d).drop (s.regs 147)
  have count : s.regs 145 = ps.length := by simpa using written.1
  have length : s.regs 147 = (stream ps).length := by
    simpa [stream,List.flatMap_map,Function.comp_def] using written.2.1
  have output : (s.arrs d).take (s.regs 147) = stream ps := by
    simpa [stream,List.flatMap_map,Function.comp_def] using written.2.2
  have bound := linear_word_bound 9998 (n+1) w width
  let Inv (i : ℕ) (u : State) :=
    u.regs 490 = i ∧ u.regs 491 + (stream (ps.drop i)).length = s.regs 147 ∧
    (u.arrs d).drop (u.regs 491) = stream (ps.drop i) ++ extra ∧
    (u.arrs 403).length = 40*ps.length ∧
    (∀ (j : Fin ps.length), j.val < i → ∀ k : Fin 40,
      (u.arrs 403)[40*j.val+k.val]? = some (row B (ps.get j) k)) ∧
    (∀ k, 40*i ≤ k → k < 40*ps.length → (u.arrs 403)[k]? = some 0) ∧
    (∀ j, j ≠ 403 → u.arrs j = s.arrs j) ∧ ∀ j, j < 490 ∨ 510 < j → u.regs j = s.regs j
  let a := s.setArr 403 (List.replicate (40*ps.length) 0)
  let b := a.setReg 490 0
  let init := b.setReg 491 0
  have initial : Inv 0 init := by
    refine ⟨by simp [init,b], by simpa [init] using length.symm, ?_,
      by simp [init,b,a], by simp, ?_, ?_, ?_⟩
    · simp only [init,b,State.setReg_regs_self,State.setReg_arrs,List.drop_zero]
      rw [State.setArr_arrs_ne _ _ ne, ← output]
      exact (List.take_append_drop _ _).symm
    · intro k _ limit
      simp [init,b,a,limit]
    · intro j ne'
      simp [init,b,a,ne']
    · intro j high
      have ne490 : j ≠ 490 := fun eq => by subst j; simp at high
      have ne491 : j ≠ 491 := fun eq => by subst j; simp at high
      simp [init,b,a,ne490,ne491]
  have test (i : ℕ) (_ : i ≤ ps.length) (u : State) (h : Inv i u) :
      u.regs 490 = i ∧ (Expr.reg 145).eval w u = some ps.length := by
    refine ⟨h.1, ?_⟩
    have cnt := (h.2.2.2.2.2.2.2 145 (by decide)).trans count
    simp [cnt,show ps.length < 2^w by omega]
  have step : ∀ i < ps.length, ⦃Inv i⦄[w] unpackOne d ring
      ⦃fun t => Inv (i+1) (t.setReg 490 (i+1)) ∧ t.regs 490 = i⦄ ≤ fun _ => R+5000 := by
    rintro i hi u ⟨cursor, limit, data, cap, rows, unused, oldArr, oldReg⟩
    let ix : Fin ps.length := ⟨i,hi⟩
    let p := ps.get ix
    have tail : ps.drop i = p :: ps.drop (i+1) := List.drop_eq_getElem_cons hi
    rw [tail] at limit data
    simp only [stream,List.flatMap_cons,List.length_append,List.append_assoc] at limit data
    have room : 40*i+40 ≤ (u.arrs 403).length := by omega
    have rowWord : 40*i+40+n+8220 < 2^w := by omega
    have zero (j : Fin 40) : (u.arrs 403)[40*i+j.val]? = some 0 :=
      unused _ (by omega) (by omega)
    obtain ⟨t,time,run,tm,pos,len,newRow,other,arr,reg⟩ :=
      row_spec (s := u) B r p (small p.1) (marksBound p (ps.get_mem ix))
        (fun v atId => lookup v w p.1 atId (by omega)) i cursor room rowWord ne zero
        (stream (ps.drop (i+1)) ++ extra) data (by omega)
    refine ⟨t, time, run, tm, ⟨by simp, ?_, ?_, len.trans cap, ?_, ?_, ?_, ?_⟩,
      (reg 490 (by decide)).trans cursor⟩
    · rw [State.setReg_regs_ne _ _ (by decide), pos, Nat.add_assoc, limit]
    · rw [State.setReg_arrs, State.setReg_regs_ne _ _ (by decide), arr d ne, pos,
        ← List.drop_drop, data, List.drop_left]
    · intro j hj k
      by_cases earlier : j.val < i
      · rw [State.setReg_arrs, other (40*j.val+k.val) (.inl (by omega))]
        exact rows j earlier k
      · have same : j = ix := Fin.ext (by dsimp [ix]; omega)
        subst j
        exact newRow k
    · intro k hk last
      rw [State.setReg_arrs, other k (.inr (by omega))]
      exact unused k (by omega) last
    · intro j ne'
      exact (arr j ne').trans (oldArr j ne')
    · intro j high
      have ne490 : j ≠ 490 := fun eq => by subst j; simp at high
      rw [State.setReg_regs_ne _ _ ne490, reg j
        (high.imp (fun h => h.trans (by decide : 490 < 491)) (fun h => (by decide : 494 < 510).trans h))]
      exact oldReg j high
  obtain ⟨u,k,loop,cost,_,_,_,len,rows,_,arrs,regs⟩ :=
    Triple.forUp_const Inv ps.length (R+5000) (by omega) (by omega) test step _ initial
  have readCount : (Expr.reg 145).eval w s = some ps.length := by
    simp [count,show ps.length < 2^w by omega]
  have alloc : Exec w (.alloc 403 (.op .mul (.const 40) (.reg 145))) s a (3+40*ps.length) :=
    .alloc ((eval_op (eval_const (show 40 < 2^w by omega)) readCount).trans
      (checkWord_of_lt (by omega)))
  have bootI : Exec w (.assign 490 (.const 0)) a b 2 := exec_setc (by omega)
  have bootP : Exec w (.assign 491 (.const 0)) b init 2 := exec_setc (by omega)
  let t := u.setReg 455 ps.length
  have readFinal : (Expr.reg 145).eval w u = some ps.length := by
    simp [(regs 145 (by decide)).trans count,show ps.length < 2^w by omega]
  have finish : Exec w (.assign 455 (.reg 145)) u t 2 := .assign readFinal
  have run : Exec w (unpackProgram d ring) s t (3+40*ps.length+(2+(2+(k+2)))) :=
    alloc.seq (bootI.seq (bootP.seq (loop.seq finish)))
  have loopCost : k ≤ 3+ps.length*(7+(R+5000)) := cost
  have linear : ps.length*(7+(R+5000)) ≤ (n+1)*(7+(R+5000)) :=
    Nat.mul_le_mul_right _ many
  refine ⟨t,_,run,?_,⟨by simp [t],by rw [State.setReg_arrs,len],fun i j => rows i i.isLt j⟩,
    arrs,?_⟩
  · have slack : (n+1)*(7+(R+5000))+(n+1)*993 = (n+1)*(R+6000) := by
      have add : (7+(R+5000))+993 = R+6000 := by omega
      rw [← Nat.mul_add, add]
    rw [Nat.mul_comm (R+6000), ← slack]
    omega
  · intro j no high
    exact (State.setReg_regs_ne _ _ no).trans (regs j high)

end DFlat.Ram.Unpack
