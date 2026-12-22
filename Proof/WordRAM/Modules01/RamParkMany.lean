import RamArenaView

/-! Park several parent arrays once, keeping the start and length of
each window in dedicated registers. -/

namespace DFlat.Ram.Dispatch
open GraphMinor.Compute

def baseReg (a : Arr) : Reg := 900+2*a
def lengthReg (a : Arr) : Reg := baseReg a+1

private theorem base_high (a : Arr) : 900 ≤ baseReg a := Nat.le_add_right _ _
private theorem length_high (a : Arr) : 900 ≤ lengthReg a := (base_high a).trans (Nat.le_succ _)

private theorem offset_apart (a b : Nat) : 900+2*a ≠ 900+2*b+1 := by omega
private theorem offset_inj (a b : Nat) (h : 900+2*a = 900+2*b) : a = b := by omega

def slotRegs (keys : List Arr) : List Reg :=
  keys.flatMap fun a => [baseReg a,lengthReg a]

def parkedLayout (keys : List Arr) : Rebase.Layout where
  arena := buf
  slot a := if a ∈ keys then some (baseReg a,lengthReg a) else none
  reserved := (slotRegs keys).toFinset
  slot_regs a p eq := by
    by_cases h : a ∈ keys
    · have e := Option.some.inj (by simpa [h] using eq)
      subst p
      exact ⟨List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨a,h,by simp⟩),
        List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨a,h,by simp⟩)⟩
    · simp [h] at eq

def parkMany : List Arr → Cmd
  | [] => .skip
  | a::as => .seq (park a (baseReg a) (lengthReg a)) (parkMany as)

def parkWords (data : List (Arr × List Nat)) : List Nat :=
  data.flatMap fun p => p.2 ++ [p.2.length]

theorem ram_park_many {w cap : Nat} {old : List Nat} {s : State} (data : List (Arr × List Nat))
    (distinct : (data.map Prod.fst).Nodup) (stack : held cap old s)
    (safe : ∀ p ∈ data, p.1 ≠ buf ∧ s.regs (lengthReg p.1) = p.2.length ∧
      (s.arrs p.1).take p.2.length = p.2 ∧ ∀ x ∈ p.2, x < 2^w)
    (room : old.length+(parkWords data).length ≤ cap) (fit : cap+10 < 2^w) :
    ∃ t time, Exec w (parkMany (data.map Prod.fst)) s t time ∧ time ≤ 42*(parkWords data).length+1 ∧
      held cap (old ++ parkWords data) t ∧
      (∀ first key words rest, data = first++(key,words)::rest →
        t.regs (baseReg key) = old.length+(parkWords first).length ∧
          t.regs (lengthReg key) = words.length) ∧
      (∀ a, a ≠ buf → t.arrs a = s.arrs a) ∧
      ∀ r, r ≠ 94 → r ≠ sp → (∀ a ∈ data.map Prod.fst, r ≠ baseReg a) → t.regs r = s.regs r := by
  induction data generalizing old s with
  | nil => exact ⟨s,1,.skip _,by simp [parkWords],by simpa [parkWords] using stack,
      by intro first a xs rest h; rcases first with _|_ <;> simp at h,fun _ _ => rfl,fun _ _ _ _ => rfl⟩
  | cons p tail ih =>
    let a := p.1
    let xs := p.2
    let payload := old ++ xs ++ [xs.length]
    obtain ⟨ne,size,source,fits⟩ := safe p List.mem_cons_self
    have baseSp : baseReg a ≠ sp := ((by decide : sp < 900).trans_le (base_high a)).ne.symm
    have base94 : baseReg a ≠ 94 := ((by decide : 94 < 900).trans_le (base_high a)).ne.symm
    have lenSp : lengthReg a ≠ sp := ((by decide : sp < 900).trans_le (length_high a)).ne.symm
    have len94 : lengthReg a ≠ 94 := ((by decide : 94 < 900).trans_le (length_high a)).ne.symm
    have baseLen (a b : Arr) : baseReg a ≠ lengthReg b := offset_apart a b
    have firstRoom : old.length+xs.length+1 ≤ cap := by
      simp only [parkWords,List.flatMap_cons,List.length_append,List.length_singleton] at room
      unfold xs
      omega
    obtain ⟨u,ku,runU,feeU,heldU,baseU,memU,regsU⟩ :=
      ram_park ⟨ne,baseSp,base94,baseLen a a,lenSp,len94⟩ source size stack firstRoom fit fits
    have nextRoom : payload.length+(parkWords tail).length ≤ cap := by
      simpa only [payload,xs,parkWords,List.flatMap_cons,List.length_append,List.length_singleton,Nat.add_assoc]
        using room
    have nextSafe (q : Arr × List Nat) (hq : q ∈ tail) : q.1 ≠ buf ∧
        u.regs (lengthReg q.1) = q.2.length ∧ (u.arrs q.1).take q.2.length = q.2 ∧
          ∀ x ∈ q.2, x < 2^w := by
      obtain ⟨separate,sz,read,fw⟩ := safe q (List.mem_cons_of_mem _ hq)
      have lenRSp : lengthReg q.1 ≠ sp := ((by decide : sp < 900).trans_le (length_high _)).ne.symm
      have lenR94 : lengthReg q.1 ≠ 94 := ((by decide : 94 < 900).trans_le (length_high _)).ne.symm
      exact ⟨separate,(regsU _ (baseLen a q.1).symm lenRSp lenR94).trans sz,
        by rw [memU q.1 separate]; exact read,fw⟩
    have tailNd := (List.nodup_cons.mp distinct).2
    obtain ⟨t,kt,runT,feeT,heldT,baseT,memT,regsT⟩ := ih tailNd heldU nextSafe nextRoom
    refine ⟨t,ku+kt,runU.seq runT,?_,?_,?_,
      fun j h => (memT j h).trans (memU j h),?_⟩
    · simp only [parkWords,List.flatMap_cons,List.length_append,List.length_singleton,Nat.mul_add]
      change ku ≤ 2+40*(xs.length+1) at feeU
      change ku+kt ≤ 42*(xs.length+1)+(42*(parkWords tail).length+1)
      omega
    · simpa only [parkWords,List.flatMap_cons,List.append_assoc] using heldT
    · intro first key words rest split
      cases first with
      | nil =>
        simp only [List.nil_append,List.cons.injEq] at split
        obtain ⟨rfl,rfl⟩ := split
        have head := (List.nodup_cons.mp distinct).1
        have neq (b : Arr) (hb : b ∈ tail.map Prod.fst) : baseReg key ≠ baseReg b := by
          intro eq
          have eq' : key = b := offset_inj key b eq
          exact head (eq'.symm ▸ hb)
        have atBase := (regsT _ base94 baseSp neq).trans baseU
        have atLen := (regsT _ len94 lenSp (fun j _ => (baseLen j key).symm)).trans
          ((regsU (lengthReg key) (baseLen key key).symm lenSp len94).trans size)
        exact ⟨by simpa [parkWords] using atBase,atLen⟩
      | cons fst first =>
        simp only [List.cons_append,List.cons.injEq] at split
        obtain ⟨rfl,eq⟩ := split
        obtain ⟨base,len⟩ := baseT first key words rest eq
        exact ⟨by simpa only [payload,xs,parkWords,List.flatMap_cons,List.length_append,
          List.length_singleton,Nat.add_assoc] using base,len⟩
    · intro r h94 hsp fresh
      exact (regsT r h94 hsp (fun j hj => fresh j (List.mem_cons_of_mem _ hj))).trans
        (regsU r (fresh a List.mem_cons_self) hsp h94)

theorem parked_array {w cap : Nat} {s virtual : State} {old : List Nat}
    (data : List (Arr × List Nat)) (stack : held cap (old ++ parkWords data) s)
    (fit : cap < 2^w) (regs : virtual.regs = s.regs)
    (ordinary : ∀ a, a ≠ buf → a ∉ data.map Prod.fst → s.arrs a = virtual.arrs a)
    (arrays : ∀ p ∈ data, virtual.arrs p.1 = p.2)
    (positions : ∀ first key words rest, data = first++(key,words)::rest →
      s.regs (baseReg key) = old.length+(parkWords first).length ∧
        s.regs (lengthReg key) = words.length) :
    Rebase.View (parkedLayout (data.map Prod.fst)) w old.length virtual s := by
  let keys := data.map Prod.fst
  have access (a : Arr) (p : Reg × Reg) (h : (parkedLayout keys).slot a = some p) :
      a ∈ keys ∧ p = (baseReg a,lengthReg a) := by
    by_cases yes : a ∈ keys
    · exact ⟨yes,(Option.some.inj (by simpa [parkedLayout,yes] using h)).symm⟩
    · simp [parkedLayout,yes] at h
  have split_at (i : Fin data.length) :
      data = data.take i.val ++ data[i.val] :: data.drop (i.val+1) := by
    calc
      _ = data.take (i.val+1) ++ data.drop (i.val+1) := (List.take_append_drop _ _).symm
      _ = _ := by rw [List.take_succ_eq_append_getElem i.isLt,List.append_assoc]; rfl
  have pos (i : Fin data.length) :
      s.regs (baseReg (data.get i).1) = old.length+(parkWords (data.take i.val)).length ∧
        s.regs (lengthReg (data.get i).1) = (data.get i).2.length := by
    have cut := split_at i
    have pair : ((data.get i).1,(data.get i).2) = data[i.val] := Prod.eta _
    exact positions _ _ _ _ (by rw [pair]; exact cut)
  have select (a : Arr) (h : a ∈ keys) :
      ∃ i : Fin data.length, (data.get i).1 = a := by
    obtain ⟨p,mem,eq⟩ := List.mem_map.mp h
    obtain ⟨i,hi,hit⟩ := List.mem_iff_getElem.mp mem
    exact ⟨⟨i,hi⟩,(congrArg Prod.fst hit).trans eq⟩
  have order (i j : Fin data.length) (lt : i.val < j.val) :
      (parkWords (data.take i.val)).length+(data.get i).2.length ≤
        (parkWords (data.take j.val)).length := by
    have eql : data.take j.val = data.take (i.val+1)++(data.take j.val).drop (i.val+1) := by
      have take : (data.take j.val).take (i.val+1) = data.take (i.val+1) := by
        rw [List.take_take,Nat.min_eq_left (by omega)]
      rw [← take,List.take_append_drop]
    have final := congrArg (fun xs => (parkWords xs).length) eql
    rw [List.take_succ_eq_append_getElem i.isLt] at final
    simp only [parkWords,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.length_append,List.length_singleton] at final
    change (parkWords (data.take j.val)).length =
      (parkWords (data.take i.val)).length+((data.get i).2.length+1)+_ at final
    omega
  refine Rebase.view_of_held stack rfl fit regs ?_ ?_ ?_
  · intro a ne slot
    apply ordinary a ne
    intro h
    simp [parkedLayout,h] at slot
  · intro a p h
    obtain ⟨mem,rfl⟩ := access a p h
    obtain ⟨i,tie⟩ := select a mem
    have spec := pos i
    rw [tie] at spec
    have image := arrays (data.get i) (data.get_mem i)
    rw [tie] at image
    refine ⟨old ++ parkWords (data.take i.val),
      (data.get i).2.length :: parkWords (data.drop (i.val+1)),?_,
      by simpa only [List.length_append] using spec.1,by simp,
      spec.2.trans (congrArg List.length image).symm⟩
    have eq := congrArg parkWords (split_at i)
    change parkWords data = parkWords (data.take i.val ++ data.get i :: data.drop (i.val+1)) at eq
    simp only [parkWords,List.flatMap_append,List.flatMap_cons] at eq
    rw [image]
    simpa only [parkWords,List.append_assoc,List.singleton_append] using congrArg (old ++ ·) eq
  · intro a b p q ne pa qb
    obtain ⟨ha,rfl⟩ := access a p pa
    obtain ⟨hb,rfl⟩ := access b q qb
    obtain ⟨i,atA⟩ := select a ha
    obtain ⟨j,atB⟩ := select b hb
    have posA := pos i
    have posB := pos j
    rw [atA] at posA
    rw [atB] at posB
    have diff : i.val ≠ j.val := by
      intro same
      have eq : i = j := Fin.ext same
      exact ne (atA.symm.trans (eq ▸ atB))
    rcases Nat.lt_or_gt_of_ne diff with h|h
    · left
      have fee := order i j h
      rw [posA.1,posA.2,posB.1]
      omega
    · right
      have fee := order j i h
      rw [posA.1,posB.1,posB.2]
      omega

theorem parked_room {s : State} {old : List Nat} {data : List (Arr × List Nat)}
    (positions : ∀ first key words rest, data = first++(key,words)::rest →
      s.regs (baseReg key) = old.length+(parkWords first).length ∧
        s.regs (lengthReg key) = words.length) :
    ∀ a p, (parkedLayout (data.map Prod.fst)).slot a = some p →
      s.regs p.1+s.regs p.2 ≤ (old ++ parkWords data).length := by
  intro a p slot
  by_cases existsSlot : a ∈ data.map Prod.fst
  · have eq := Option.some.inj
      (show some (baseReg a,lengthReg a) = some p by simpa [parkedLayout,existsSlot] using slot)
    subst p
    obtain ⟨q,mem,name⟩ := List.mem_map.mp existsSlot
    obtain ⟨i,hi,found⟩ := List.mem_iff_getElem.mp mem
    have split : data = data.take i ++ q :: data.drop (i+1) := by
      calc
        _ = data.take (i+1) ++ data.drop (i+1) := (List.take_append_drop _ _).symm
        _ = _ := by rw [List.take_succ_eq_append_getElem hi,found,List.append_assoc]; rfl
    have prep := positions (data.take i) a q.2 (data.drop (i+1)) (by
      rw [← name,Prod.eta]
      exact split)
    have h := congrArg (fun xs => (parkWords xs).length) split
    simp only [parkWords,List.flatMap_append,List.flatMap_cons,List.length_append,
      List.length_singleton] at h
    change (parkWords data).length =
      (parkWords (data.take i)).length+(q.2.length+1+(parkWords (data.drop (i+1))).length) at h
    rw [prep.1,prep.2,List.length_append,h]
    omega
  · simp [parkedLayout,existsSlot] at slot

end DFlat.Ram.Dispatch
