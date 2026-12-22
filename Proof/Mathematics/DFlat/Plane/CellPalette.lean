import DFlat.Plane.CellReply

/-! Rename a saved palette and select the first compatible palette and
renaming from the finite search. -/

namespace DFlat.Plane.Rotation.Laminar
open Outside DFlat.Cycles CellModes

variable {n e f : Nat} {G : Rotation n e f} {L : List (List (Dart e))}
  {D : Domains n L} {c : Part n L} {plans : Plans n L} {u : Palette n}

private theorem allows_permute {V : Type} {f : Color → Color} (hf : Permutes f)
    (move : Replacement V) {paint : V → Color} (allowed : move.allows paint) : move.allows (f ∘ paint) := by
  cases move with
  | chords a targets => exact fun x hx same => allowed x hx (hf.inj same)
  | identify a b => exact congrArg f allowed
  | apex xs =>
    obtain ⟨color,avoid⟩ := allowed
    exact ⟨f color,fun x hx same => avoid x hx (hf.inj same)⟩

theorem LocalPaint.permute {f : Color → Color} (hf : Permutes f) (paint : LocalPaint G D c plans u) :
    LocalPaint G D c plans (f ∘ u) :=
  ⟨fun x hx y hy edge same => paint.1 x hx y hy edge (hf.inj same),
    fun i hi => allows_permute hf _ (paint.2 i hi)⟩

private abbrev ColorTable := Color × Color × Color × Color

private def decode : ColorTable → Color → Color
  | (a,_,_,_), 0 => a
  | (_,b,_,_), 1 => b
  | (_,_,c,_), 2 => c
  | (_,_,_,d), _ => d

private def colorTables : List ColorTable :=
  let colors := List.finRange 4
  colors.flatMap fun a => colors.flatMap fun b => colors.flatMap fun c => colors.map fun d => (a,b,c,d)

private def keepTable (t : ColorTable) : Bool := decide (∀ x y, decode t x = decode t y → x = y)

def colorPermutations : List (Color → Color) := (colorTables.filter keepTable).map decode

theorem colorPermutations_length : colorPermutations.length = 24 := by decide +kernel

private theorem decode_onto (a b c d z : Color) :
    keepTable (a,b,c,d) = true → ∃ x : Color, decode (a,b,c,d) x = z := by decide +kernel +revert

private theorem decode_permutes (t : ColorTable) (h : keepTable t = true) : Permutes (decode t) := by
  have inj : ∀ x y, decode t x = decode t y → x = y := of_decide_eq_true h
  obtain ⟨a,b,c,d⟩ := t
  let inv (z : Color) := (decode_onto a b c d z h).choose
  have back (z : Color) : decode (a,b,c,d) (inv z) = z := (decode_onto a b c d z h).choose_spec
  exact ⟨inv,fun x => inj _ _ (back (decode (a,b,c,d) x)),back⟩

theorem mem_colorPermutations (f : Color → Color) : f ∈ colorPermutations ↔ Permutes f := by
  constructor
  · intro mem
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp mem
    exact decode_permutes t (List.mem_filter.mp ht).2
  · intro perm
    let t : ColorTable := (f 0,f 1,f 2,f 3)
    have eq : decode t = f := by
      funext x
      match x with
      | 0 | 1 | 2 | 3 => rfl
    have mem : t ∈ colorTables :=
      List.mem_flatMap.mpr ⟨f 0,List.mem_finRange _,List.mem_flatMap.mpr
        ⟨f 1,List.mem_finRange _,List.mem_flatMap.mpr ⟨f 2,List.mem_finRange _,List.mem_map.mpr
          ⟨f 3,List.mem_finRange _,rfl⟩⟩⟩⟩
    have valid : keepTable t = true := by
      apply decide_eq_true
      rw [eq]
      exact fun _ _ h => perm.inj h
    exact List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨mem,valid⟩,eq⟩

def paletteCandidates (saved : List (Palette n)) : List (Palette n × (Color → Color)) :=
  saved.flatMap fun u => colorPermutations.map fun f => (u,f)

theorem paletteCandidates_length (saved : List (Palette n)) :
    (paletteCandidates saved).length = 24*saved.length := by
  induction saved with
  | nil => rfl
  | cons u saved ih =>
    rw [paletteCandidates,List.flatMap_cons,List.length_append,List.length_map,colorPermutations_length]
    rw [show (saved.flatMap fun u => colorPermutations.map fun f => (u,f)).length =
      (paletteCandidates saved).length from rfl, ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

private theorem mem_candidates {saved : List (Palette n)} {u : Palette n} {f : Color → Color} :
    (u,f) ∈ paletteCandidates saved ↔ u ∈ saved ∧ f ∈ colorPermutations := by
  constructor
  · intro mem
    obtain ⟨a,ha,found⟩ := List.mem_flatMap.mp mem
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp found
    cases eq
    exact ⟨ha,hb⟩
  · rintro ⟨hu,hf⟩
    exact List.mem_flatMap.mpr ⟨u,hu,List.mem_map.mpr ⟨f,hf,rfl⟩⟩

private def agreesPalette (ring : List (Fin (n+1))) (right : Palette n)
    (a : Palette n × (Color → Color)) : Bool :=
  ring.all fun x => a.2 (a.1 x) == right x

def choosePalette (ring : List (Fin (n+1))) (right : Palette n) (saved : List (Palette n)) :
    Option (Palette n × (Color → Color)) :=
  (paletteCandidates saved).find? (agreesPalette ring right)

theorem Reply.choose {i : Label L} {request : RingRequest (Fin (n+1))} {saved : List (Palette n)}
    (reply : Reply G D c plans request saved) (key : c.key = some i) (right : Palette n)
    (proper : ProperOn G (i.val.map G.tail) right) (allowed : (request.rule (i.val.map G.tail)).allows right) :
    saved.length ≤ 7 ∧ ∃ u f, choosePalette (i.val.map G.tail) right saved = some (u,f) ∧
      u ∈ saved ∧ f ∈ colorPermutations ∧ Permutes f ∧
      (∀ x ∈ i.val.map G.tail, f (u x) = right x) ∧ LocalPaint G D c plans (f ∘ u) := by
  have menu : Menu G i.val (LocalPaint G D c plans) request saved := by simpa [Reply,key] using reply
  obtain ⟨u,hu,f,hf,agree⟩ := menu.cover right proper allowed
  have mem : (u,f) ∈ paletteCandidates saved := mem_candidates.mpr ⟨hu,(mem_colorPermutations f).mpr hf⟩
  have test : agreesPalette (i.val.map G.tail) right (u,f) = true :=
    List.all_eq_true.mpr (fun x hx => beq_iff_eq.mpr (agree x hx))
  refine ⟨menu.bound,?_⟩
  cases found : choosePalette (i.val.map G.tail) right saved with
  | none => exact (List.find?_eq_none.mp found (u,f) mem test).elim
  | some pair =>
    obtain ⟨a,b⟩ := pair
    have selected := mem_candidates.mp (List.mem_of_find?_eq_some found)
    have pass : agreesPalette (i.val.map G.tail) right (a,b) = true := List.find?_some found
    have perm := (mem_colorPermutations b).mp selected.2
    exact ⟨a,b,rfl,selected.1,selected.2,perm,fun x hx => beq_iff_eq.mp (List.all_eq_true.mp pass x hx),
      (menu.good a selected.1).permute perm⟩

end DFlat.Plane.Rotation.Laminar
