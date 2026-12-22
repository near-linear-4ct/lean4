import RamPaletteSelect

namespace DFlat.Ram.Peel
open Plane Plane.Rotation Plane.Rotation.Laminar Plane.Rotation.Laminar.CellModes
  DFlat.Cycles DFlat.Outside

variable {n e f : ℕ} {G : Rotation n e f} {ds : List (List (Plane.Dart e))}
    {D : Domains n ds} {cell : Part n ds} {plans : Plans n ds}

structure BoundaryMeaning (i : BoundaryMemory) (boundary : List (Fin (n+1)))
    (paint : List (Palette n)) (right : Palette n) : Prop where
  menu : i.count = paint.length
  rim : i.length = boundary.length
  saved : ∀ j : Fin paint.length, ∀ x : Fin boundary.length, i.saved j.val x.val = (paint.get j) (boundary.get x)
  given : ∀ x : Fin boundary.length, i.given x.val = right (boundary.get x)

private theorem BoundaryMemory.accepts_iff (i : BoundaryMemory) (p : Fin 7) (f : Color → Color) :
    i.accepts p f = true ↔ p.val < i.count ∧ ∀ j < i.length, f (i.saved p.val j) = i.given j := by
  simp only [BoundaryMemory.accepts,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  constructor
  · rintro ⟨hp,tests⟩
    exact ⟨hp,fun j hj => by simpa [hj] using tests j (hj.trans_le i.short)⟩
  · rintro ⟨hp,agree⟩
    exact ⟨hp,fun j _ => by by_cases h : j < i.length <;> simp [h,agree]⟩

theorem BoundaryMeaning.selected {i : BoundaryMemory} {boundary : List (Fin (n+1))}
    {paint : List (Palette n)} {right : Palette n} (mem : BoundaryMeaning i boundary paint right)
    {a : Candidate} (found : i.pick paletteChoices = some a) :
    ∃ j : Fin paint.length, j.val = a.1.val ∧
      Permutes a.2 ∧ ∀ x ∈ boundary, a.2 (paint.get j x) = right x := by
  have eqFind : List.find? (fun c : Candidate => i.accepts c.1 c.2) paletteChoices = some a := found
  have test := List.find?_some eqFind
  have live := (i.accepts_iff a.1 a.2).mp test
  let j : Fin paint.length := ⟨a.1.val,mem.menu ▸ live.1⟩
  have entry : a ∈ paletteChoices := List.mem_of_find?_eq_some found
  obtain ⟨p,_,chosen⟩ := List.mem_flatMap.mp entry
  obtain ⟨f,h,eq⟩ := List.mem_map.mp chosen
  have proper := (mem_colorPermutations a.2).mp (congrArg Prod.snd eq ▸ h)
  refine ⟨j,rfl,proper,?_⟩
  intro x occurs
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp occurs
  let z : Fin boundary.length := ⟨k,hk⟩
  change a.2 (paint.get j (boundary.get z)) = right (boundary.get z)
  rw [← mem.saved j z,← mem.given z]
  exact live.2 k (mem.rim.symm ▸ hk)

theorem BoundaryMeaning.find {i : BoundaryMemory} {boundary : List (Fin (n+1))}
    {paint : List (Palette n)} {right : Palette n} (mem : BoundaryMeaning i boundary paint right)
    (haveFit : ∃ u ∈ paint, ∃ f : Color → Color, Permutes f ∧ ∀ x ∈ boundary, f (u x) = right x) :
    ∃ a, i.pick paletteChoices = some a := by
  obtain ⟨u,hu,f,hf,agree⟩ := haveFit
  obtain ⟨j,hj,h⟩ := List.mem_iff_getElem.mp hu
  let q : Fin 7 := ⟨j,hj.trans_le (mem.menu ▸ i.few)⟩
  have entry : (q,f) ∈ paletteChoices := List.mem_flatMap.mpr
    ⟨q,List.mem_finRange q,List.mem_map_of_mem ((mem_colorPermutations f).mpr hf)⟩
  have test : i.accepts q f = true := (i.accepts_iff q f).mpr ⟨mem.menu.symm ▸ hj,fun k hk => by
    let atK : Fin boundary.length := ⟨k,mem.rim ▸ hk⟩
    rw [mem.saved ⟨j,hj⟩ atK,mem.given atK]
    change f (paint[j] (boundary.get atK)) = right (boundary.get atK)
    rw [h]
    exact agree _ (List.get_mem _ atK)⟩
  cases found : i.pick paletteChoices with
  | none => exact (List.find?_eq_none.mp found _ entry test).elim
  | some a => exact ⟨a,rfl⟩

theorem BoundaryMeaning.reply {i : BoundaryMemory} {ring : Label ds}
    {paint : List (Palette n)} {right : Palette n} (mem : BoundaryMeaning i (ring.val.map G.tail) paint right)
    {request : RingRequest (Fin (n+1))}
    (reply : Reply G D cell plans request paint) (key : cell.key = some ring)
    (proper : ProperOn G (ring.val.map G.tail) right)
    (allows : (request.rule (ring.val.map G.tail)).allows right) :
    ∃ (a : Candidate) (j : Fin paint.length), i.pick paletteChoices = some a ∧ j.val = a.1.val ∧
      LocalPaint G D cell plans (a.2 ∘ paint.get j) ∧
      ∀ x ∈ ring.val.map G.tail, a.2 (paint.get j x) = right x := by
  have menu : Menu G ring.val (LocalPaint G D cell plans) request paint := by simpa [Reply,key] using reply
  obtain ⟨a,hit⟩ := mem.find (menu.cover _ proper allows)
  obtain ⟨j,eq,perm,agree⟩ := mem.selected hit
  exact ⟨a,j,hit,eq,(menu.good _ (List.get_mem _ j)).permute perm,agree⟩

end DFlat.Ram.Peel
