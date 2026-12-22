import RamFinite
import RamEmitBlock
import RamVote
import DFlat.Simultaneous.FirstPattern

/-! A fixed boundary lookup and a padded request packet. Comparisons of
label words select the partition and positions. The labels themselves are
read from the chosen positions when the packet is written. -/
namespace DFlat.Ram.Pattern
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam DFlat.Ram.Probe Simultaneous
open Simultaneous.FirstPattern

def FieldsAt (a : Arr) (s : State) (offset : ℕ) (r : Request) : Prop :=
  (s.arrs a)[offset]? = some r.partition.val ∧
  (s.arrs a)[offset+1]? = some r.scope.length ∧
    ∀ j (h : j < r.scope.length),
      (s.arrs a)[offset+(2+2*j)]? = some r.scope[j] ∧
      (s.arrs a)[offset+(3+2*j)]? = some (r.want r.scope[j]).toNat

theorem fields_at_vote {s : State} {offset : ℕ} {r : Request} :
    FieldsAt 450 s offset r ↔ Vote.Fields s offset r := Iff.rfl

private def pairs (w : Picks) (scope : List ℕ) : List ℕ :=
  scope.flatMap fun x => [x,(w x).toNat]

private theorem pairs_length (w : Picks) (scope : List ℕ) :
    (pairs w scope).length = 2*scope.length := by
  induction scope with
  | nil => simp [pairs]
  | cons x xs ih =>
    simp only [pairs,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at *
    omega

private theorem pairs_at (w : Picks) (scope : List ℕ) (j) (hj : j < scope.length) :
    (pairs w scope)[2*j]? = some scope[j] ∧
      (pairs w scope)[2*j+1]? = some (w scope[j]).toNat := by
  induction scope generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero => exact ⟨rfl,rfl⟩
    | succ j =>
      have tail := ih j (Nat.lt_of_succ_lt_succ hj)
      simpa only [pairs,List.flatMap_cons,List.cons_append,List.nil_append,Nat.mul_succ,
        List.getElem?_cons_succ,List.getElem_cons_succ] using tail

def encode (r : Request) : List ℕ :=
  r.partition.val :: r.scope.length ::
    (pairs r.want r.scope ++ List.replicate (36-2*r.scope.length) 0)

theorem encode_length {r : Request} (short : r.scope.length ≤ 18) : (encode r).length = 38 := by
  simp only [encode,List.length_cons,List.length_append,List.length_replicate,pairs_length]
  omega

theorem encode_fields {a : Arr} {s : State} {r : Request} (out : s.arrs a = encode r) :
    FieldsAt a s 0 r := by
  unfold FieldsAt
  rw [out]
  refine ⟨rfl,rfl,?_⟩
  intro j hj
  have first : 2*j < (pairs r.want r.scope).length := by rw [pairs_length]; omega
  have second : 2*j+1 < (pairs r.want r.scope).length := by rw [pairs_length]; omega
  rw [show 0+(2+2*j) = (2*j+1)+1 by omega,show 0+(3+2*j) = ((2*j+1)+1)+1 by omega]
  simp only [encode,List.getElem?_cons_succ,List.getElem?_append_left first,
    List.getElem?_append_left second]
  exact pairs_at r.want r.scope j hj

/-- Pick the last occurrence of each label, as in Simultaneous.distinct. -/
private def lastAt (labels : List ℕ) (j : ℕ) : Bool :=
  (List.range labels.length).all fun i => !(decide (j < i) && (labels[j]? == labels[i]?))

private def retained (labels : List ℕ) : List ℕ :=
  (List.range labels.length).filter (lastAt labels)

private theorem retained_index {labels : List ℕ} {j : ℕ} (h : j ∈ retained labels) :
    j < labels.length := List.mem_range.mp (List.mem_filter.mp h).1

private theorem lastAt_spec (labels : List ℕ) (j : ℕ) :
    lastAt labels j = true ↔ ∀ i < labels.length, j < i → labels[j]? ≠ labels[i]? := by
  simp only [lastAt,List.all_eq_true,List.mem_range]
  constructor
  · intro ok i bound lt eq
    have h := ok i bound
    simp [lt,eq] at h
  · intro ok i bound
    by_cases lt : j < i
    · simp [lt,ok i bound lt]
    · simp [lt]

private theorem lastAt_tail (a : ℕ) (labels : List ℕ) (j : ℕ) :
    lastAt (a::labels) (j+1) = lastAt labels j := by
  simp only [lastAt,List.length_cons,List.range_succ_eq_map,List.all_cons,List.all_map,
    Function.comp_def,Nat.succ_eq_add_one,List.getElem?_cons_succ,Nat.not_lt_zero,decide_false,
    Bool.false_and,Bool.not_false,Bool.true_and,Nat.add_lt_add_iff_right]

private theorem lastAt_head (a : ℕ) (labels : List ℕ) :
    lastAt (a::labels) 0 = decide (a ∉ labels) := by
  apply Bool.eq_iff_iff.mpr
  rw [lastAt_spec,decide_eq_true_eq]
  constructor
  · intro all mem
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp mem
    exact (all (j+1) (Nat.succ_lt_succ hj) (Nat.zero_lt_succ j))
      (by simp [List.getElem?_eq_getElem hj,eq])
  · intro miss j hj pos
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    intro eq
    have hi := Nat.lt_of_succ_lt_succ hj
    have he : labels[i] = a := by simpa [List.getElem?_eq_getElem hi] using eq.symm
    exact miss (he ▸ List.getElem_mem hi)

private theorem retained_distinct (labels : List ℕ) :
    (retained labels).map (fun j => labels[j]?.getD 0) = distinct labels := by
  induction labels with
  | nil => rfl
  | cons a labels ih =>
    unfold retained at ih ⊢
    have pred : lastAt (a::labels) ∘ Nat.succ = lastAt labels := funext (lastAt_tail a labels)
    have value : (fun j => (a::labels)[j]?.getD 0) ∘ Nat.succ = fun j => labels[j]?.getD 0 := by
      funext j
      rfl
    simp only [List.length_cons,List.range_succ_eq_map,List.filter_cons,lastAt_head,
      List.filter_map,pred,distinct]
    by_cases h : a ∈ labels
    · simpa [h,List.map_map,value] using ih
    · simp [h,List.map_map,value,ih]

abbrev labelArray (t : Fin 3) : Arr := 461+t.val

structure View (k : ℕ) where
  s : State
  w : ℕ
  wide : 38 < 2^w
  colors : List Outside.Color
  labels : Fin 3 → List ℕ
  colors_size : colors.length = k
  labels_size : ∀ t, (labels t).length = k
  colors_at : ∀ j < k, (s.arrs 460)[j]? = some (colors[j]?.getD 0).val
  labels_at : ∀ t j, j < k → (s.arrs (labelArray t))[j]? = some ((labels t)[j]?.getD 0)
  labels_fit : ∀ t x, x ∈ labels t → x < 2^w

def key {k : ℕ} (v : View k) : Key := Key.ofLists v.colors v.labels

private def world (k : ℕ) : Model (View k) := ⟨View.s,View.w,fun v => by have := v.wide; omega⟩

private def color {k : ℕ} (v : View k) (j : ℕ) := v.colors[j]?.getD 0
private def label {k : ℕ} (v : View k) (t : Fin 3) (j : ℕ) := (v.labels t)[j]?.getD 0

private theorem readColor {k : ℕ} (short : k ≤ 18) {P : View k → Prop} (j : ℕ) (hj : j < k) :
    Fixed (world k) P (fun v => color v j) := by
  have word : Word (world k) P (fun v => (color v j).val) :=
    Word.read (Word.const j (fun v _ => by have := v.wide; change j < 2^v.w; omega)) 460
      (fun v _ => v.colors_at j hj) (fun v _ => by
        have := v.wide
        have := (color v j).isLt
        change (color v j).val < 2^v.w
        omega)
  have known := word.finite (k:=3) (fun v _ => by have := (color v j).isLt; omega)
    (fun v _ => by have := v.wide; change 3 < 2^v.w; omega)
  exact (known.map (fun x => (⟨x%4,Nat.mod_lt _ (by decide)⟩ : Outside.Color))).congr
    fun v _ => Fin.ext (Nat.mod_eq_of_lt (color v j).isLt)

private theorem readLabel {k : ℕ} (short : k ≤ 18) {P : View k → Prop}
    (t : Fin 3) (j : ℕ) (hj : ∀ v, P v → j < k) :
    Word (world k) P (fun v => label v t j) := by
  apply Word.read (Word.const j (fun v h => by
    have := v.wide; have := hj v h; change j < 2^v.w; omega)) (labelArray t)
  · exact fun v h => v.labels_at t j (hj v h)
  · intro v h
    have ix : j < (v.labels t).length := by rw [v.labels_size]; exact hj v h
    change label v t j < 2^v.w
    simpa [label,List.getElem?_eq_getElem ix] using v.labels_fit t _ (List.getElem_mem ix)

private theorem compare {k : ℕ} (short : k ≤ 18) {P : View k → Prop}
    (t : Fin 3) {i j : ℕ} (hi : i < k) (hj : j < k) :
    Known (world k) P (fun v => (v.labels t)[i]? == (v.labels t)[j]?) := by
  apply ((readLabel short t i (fun _ _ => hi)).eq (readLabel short t j (fun _ _ => hj))).congr
  intro v _
  have a : i < (v.labels t).length := by simpa [v.labels_size] using hi
  have b : j < (v.labels t).length := by simpa [v.labels_size] using hj
  apply Bool.eq_iff_iff.mpr
  simp [label,List.getElem?_eq_getElem a,List.getElem?_eq_getElem b]

private theorem readKey {k : ℕ} (short : k ≤ 18) {P : View k → Prop} :
    Fixed (world k) P key := by
  have colors : Fixed (world k) P View.colors := by
    apply (Fixed.list (List.range k) (fun j hj => readColor short j (List.mem_range.mp hj))).congr
    intro v _
    apply List.ext_getElem (by simp [v.colors_size])
    intro j left right
    rw [List.getElem_map,List.getElem_range,color,List.getElem?_eq_getElem right]
    rfl
  have equality (t : Fin 3) : Fixed (world k) P (fun v => (key v).equality t) := by
    have f (a : ℕ × ℕ) (ha : a ∈ positions k) :
        Fixed (world k) P (fun v => (v.labels t)[a.1]? == (v.labels t)[a.2]?) := by
      have bounds := mem_positions.mp ha
      exact compare short t bounds.1 bounds.2
    apply (Fixed.list (positions k) f).congr
    intro v _
    simp [key,Key.ofLists,v.colors_size]
  exact (colors.op (Fixed.vector equality) Key.mk).congr fun _ _ => rfl

private theorem readRetained {k : ℕ} (short : k ≤ 18) {P : View k → Prop} (t : Fin 3) :
    Fixed (world k) P (fun v => retained (v.labels t)) := by
  have flag (j : ℕ) (hj : j < k) : Known (world k) P (fun v => lastAt (v.labels t) j) := by
    have test (i : ℕ) (hi : i ∈ List.range k) : Known (world k) P
        (fun v => !(decide (j < i) && (v.labels t)[j]? == (v.labels t)[i]?)) := by
      by_cases later : j < i
      · exact ((compare short t hj (List.mem_range.mp hi)).not).congr (fun _ _ => by simp [later])
      · exact (Known.fixed _ _ true).congr (fun _ _ => by simp [later])
    exact (Known.all (List.range k) test).congr (fun v _ => by rw [lastAt,v.labels_size])
  have filter (js : List ℕ) (valid : ∀ j ∈ js, j < k) :
      Fixed (world k) P (fun v => js.filter (lastAt (v.labels t))) := by
    induction js with
    | nil => exact Fixed.const []
    | cons j js ih =>
      apply (Fixed.op (flag j (valid j List.mem_cons_self))
        (ih fun x hx => valid x (List.mem_cons_of_mem _ hx))
        (fun keep tail => if keep then j :: tail else tail)).congr
      intro v _
      rw [List.filter_cons]
  exact (filter (List.range k) (fun _ => List.mem_range.mp)).congr
    (fun v _ => by rw [retained,v.labels_size])

private def chosen {k : ℕ} (v : View k) (test : List Outside.Color → Bool) : FirstPattern.Pattern :=
  (select (key v) test).getD ⟨0,[]⟩

def request {k : ℕ} (v : View k) (test : List Outside.Color → Bool) : Request :=
  toRequest v.labels (chosen v test)

private def raw {k : ℕ} (v : View k) (p : FirstPattern.Pattern) (js : List ℕ) : List ℕ :=
  p.partition.val :: js.length ::
    (js.flatMap (fun j => [label v p.partition j,(p.bit j).toNat]) ++
      List.replicate (36-2*js.length) 0)

private def layout {k : ℕ} (v : View k) (test : List Outside.Color → Bool) :
    FirstPattern.Pattern × List ℕ :=
  let p := chosen v test
  (p,retained (v.labels p.partition))

private theorem scope_short {k : ℕ} (short : k ≤ 18) (v : View k) (test) :
    (request v test).scope.length ≤ 18 := by
  unfold request toRequest
  have le := length_distinct (v.labels (chosen v test).partition)
  simpa [v.labels_size] using Nat.le_trans le (by rw [v.labels_size]; exact short)

private theorem raw_correct {k : ℕ} (v : View k) (test : List Outside.Color → Bool)
    (valid : select (key v) test ≠ none) :
    raw v (layout v test).1 (layout v test).2 = encode (request v test) := by
  let p := chosen v test
  let js := retained (v.labels p.partition)
  have picked : select (key v) test = some p := by
    cases e : select (key v) test with
    | none => exact (valid e).elim
    | some q => simp [p,chosen,e]
  have compat : p.compatible (key v) = true :=
    (Bool.and_eq_true_iff.mp (select_first picked).1).1
  have scope : (request v test).scope = js.map (label v p.partition) :=
    (retained_distinct (v.labels p.partition)).symm
  have bit (j : ℕ) (mem : j ∈ js) : (request v test).want (label v p.partition j) = p.bit j := by
    have hj : j < (v.labels p.partition).length := retained_index mem
    have size : (v.labels p.partition).length = v.colors.length := by rw [v.labels_size,v.colors_size]
    have atPos := want_at p compat size hj
    change (toRequest v.labels p).want (label v p.partition j) = p.bit j
    simpa [label,List.getElem?_eq_getElem hj] using atPos
  have values : pairs (request v test).want (js.map (label v p.partition)) =
      js.flatMap (fun j => [label v p.partition j,(p.bit j).toNat]) := by
    rw [pairs,List.flatMap_map]
    apply congrArg List.flatten
    exact List.map_congr_left fun j hj => by rw [bit j hj]
  change raw v p js = encode (request v test)
  rw [raw,encode,scope,List.length_map,values]
  rfl

private def outputExprs (p : FirstPattern.Pattern) (js : List ℕ) : List Expr :=
  .const p.partition.val :: .const js.length ::
    (js.flatMap (fun j => [.read (labelArray p.partition) (.const j),.const (p.bit j).toNat]) ++
      List.replicate (36-2*js.length) (.const 0))

private theorem output_values {k : ℕ} (short : k ≤ 18) (v : View k) (p : FirstPattern.Pattern)
    (js : List ℕ) (bounds : ∀ j ∈ js, j < k) (len : js.length ≤ k) :
    List.Forall₂ (fun e x => Has (world k) v e x) (outputExprs p js) (raw v p js) := by
  let rel := fun e x => Has (world k) v e x
  have hi : 38 < 2^((world k).w v) := v.wide
  have body (xs : List ℕ) (inside : ∀ j ∈ xs, j < k)
      {es : List Expr} {vs : List ℕ} (tail : List.Forall₂ rel es vs) :
      List.Forall₂ rel
        (xs.flatMap (fun j => [.read (labelArray p.partition) (.const j),.const (p.bit j).toNat]) ++ es)
        (xs.flatMap (fun j => [label v p.partition j,(p.bit j).toNat]) ++ vs) := by
    induction xs with
    | nil => exact tail
    | cons j xs ih =>
      have hj := inside j List.mem_cons_self
      have fit : label v p.partition j < 2^v.w := by
        have ix : j < (v.labels p.partition).length := by rwa [v.labels_size]
        simpa [label,List.getElem?_eq_getElem ix] using
          v.labels_fit p.partition _ (List.getElem_mem ix)
      have read : rel (.read (labelArray p.partition) (.const j)) (label v p.partition j) :=
        eval_read (eval_const (by omega)) (v.labels_at p.partition j hj) fit
      have bit : rel (.const (p.bit j).toNat) (p.bit j).toNat :=
        eval_const ((Bool.toNat_le _).trans_lt (by omega))
      exact .cons read (.cons bit (ih fun i hi => inside i (List.mem_cons_of_mem _ hi)))
  have padding (d : ℕ) : List.Forall₂ rel (List.replicate d (.const 0)) (List.replicate d 0) := by
    induction d with
    | zero => exact .nil
    | succ d ih =>
      rw [List.replicate_succ,List.replicate_succ]
      exact .cons (eval_const (by omega)) ih
  have partition : p.partition.val < 2^((world k).w v) := by have := p.partition.isLt; omega
  exact .cons (eval_const partition) (.cons (eval_const (by omega))
    (body js bounds (padding _)))

private theorem output_plan {k : ℕ} (short : k ≤ 18) (test : List Outside.Color → Bool) :
    Block (world k) (fun v => select (key v) test ≠ none) (fun v => encode (request v test)) := by
  let P : View k → Prop := fun v => select (key v) test ≠ none
  have p := (readKey (P:=P) short).map (fun key => (select key test).getD ⟨0,[]⟩)
  have fixed : Fixed (world k) P (fun v => layout v test) :=
    p.op (Fixed.vector (readRetained short)) (fun chosen positions => (chosen,positions chosen.partition))
  apply Plan.bind fixed
  rintro ⟨p,js⟩
  refine .leaf (outputExprs p js) ?_
  intro v h
  have q : (layout v test).1 = p := congrArg Prod.fst h.2
  have pos : retained (v.labels p.partition) = js := by
    have eq := congrArg Prod.snd h.2
    change retained (v.labels (layout v test).1.partition) = js at eq
    rwa [q] at eq
  have fits (j) (mem : j ∈ js) : j < k := by
    rw [← pos] at mem
    simpa [v.labels_size] using retained_index mem
  have count : js.length ≤ k := by
    rw [← pos,retained]
    exact (List.length_filter_le _ _).trans (by rw [List.length_range,v.labels_size])
  have eq : raw v p js = encode (request v test) := by
    rw [← q,← pos,← q]
    exact raw_correct v test h.1
  change List.Forall₂ (fun e x => Has (world k) v e x) (outputExprs p js) (encode (request v test))
  rw [← eq]
  exact output_values short v p js fits count

/-- The command and its time bound depend only on the ring size and its
fixed test. Labels in the resulting 38-word record are the original words. -/
theorem ram_pattern (k : ℕ) (short : k ≤ 18) (test : List Outside.Color → Bool) :
    ∃ A L C : ℕ, ∀ a : Arr, A ≤ a → ∃ cmd : Cmd,
      ∀ v : View k, select (key v) test ≠ none → L < 2^v.w →
        ∃ t time, Exec v.w cmd v.s t time ∧ time ≤ C ∧
          t.arrs a = encode (request v test) ∧ (t.arrs a).length = 38 ∧
          FieldsAt a t 0 (request v test) ∧ t.regs = v.s.regs ∧
          ∀ j, j ≠ a → t.arrs j = v.s.arrs j := by
  obtain ⟨A,L,C,emit⟩ := (output_plan short test).emit
  refine ⟨max 464 A,L,C,fun a h => ?_⟩
  obtain ⟨cmd,run⟩ := emit a ((Nat.le_max_right _ _).trans h)
  refine ⟨cmd,fun v ok fits => ?_⟩
  obtain ⟨t,k,ex,tm,out,_,regs,other⟩ := run v ok fits
  exact ⟨t,k,ex,tm,out,by rw [out,encode_length (scope_short short v test)],
    encode_fields out,regs,other⟩

/-- An improving Kempe move ensures that the fixed command emits a request
which passes its test on the original boundary and component tags. -/
theorem ram_request (k : ℕ) (short : k ≤ 18) (test : List Outside.Color → Bool) :
    ∃ A L C : ℕ, ∀ a : Arr, A ≤ a → ∃ cmd : Cmd,
      ∀ {n : ℕ} {H : Fin n → Fin n → Prop} {c : Fin n → Outside.Color}
        (T : Tags H c) (border : List (Fin n)) (_size : border.length = k) (w : ℕ) (s : State),
        38 < 2^w → L < 2^w →
        (∀ j < k, (s.arrs 460)[j]? = some ((border.map c)[j]?.getD 0).val) →
        (∀ t j, j < k → (s.arrs (labelArray t))[j]? = some ((labelsOn T border t)[j]?.getD 0)) →
        (∀ t x, x ∈ labelsOn T border t → x < 2^w) →
        (∃ d, Outside.Kempe H c d ∧ test (border.map d) = true) →
        ∃ u time q, Exec w cmd s u time ∧ time ≤ C ∧ u.arrs a = encode q ∧
          (u.arrs a).length = 38 ∧ FieldsAt a u 0 q ∧
          FirstPattern.request T border test = some q ∧
          q.scope = tagsOn T border q.partition ∧ q.scope.length ≤ 18 ∧
          passes T border test q = true ∧ u.regs = s.regs ∧
          ∀ j, j ≠ a → u.arrs j = s.arrs j := by
  obtain ⟨A,L,C,program⟩ := ram_pattern k short test
  refine ⟨A,L,C,fun a room => ?_⟩
  obtain ⟨cmd,run⟩ := program a room
  refine ⟨cmd,?_⟩
  intro n H c T border size w s wide fit colors labels values can
  let v : View k := ⟨s,w,wide,border.map c,labelsOn T border,
    by simpa using size,fun _ => by simpa [labelsOn] using size,colors,labels,values⟩
  obtain ⟨p,picked,_,req,_,scope,small,pass,_⟩ :=
    FirstPattern.request_spec T border test (by rwa [size]) can
  have selectOk : select (key v) test = some p := picked
  obtain ⟨u,time,ex,tm,out,len,fields,regs,keep⟩ := run v (by simp [selectOk]) fit
  have requestEq : request v test = toRequest (labelsOn T border) p := by
    simp only [request,chosen,selectOk,Option.getD_some]
    rfl
  rw [requestEq] at out fields
  exact ⟨u,time,_,ex,tm,out,len,fields,req,scope,small,pass,regs,keep⟩

end DFlat.Ram.Pattern
