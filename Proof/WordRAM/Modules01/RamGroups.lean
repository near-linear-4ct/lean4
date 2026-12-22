import RamTag
import RamPickPass
import RamPatchOffer
import RamCycleOffer

namespace DFlat.Ram.Local
open Plane Structure DFlat.Find

abbrev Book := Fin 8202 → Descriptor
abbrev MatchAt (n : ℕ) := Fin 8202 × MapV n
variable {n m f : ℕ} {G : Rotation n m f} (B : Book) (r : G.Rows)

def tests (i : Fin 8202) (x : Fin (n+1)) :=
  let d := B i
  (Find.enumerate r [d.a.1] (fun _ => x) (routes d.g 5)).filter
    (fun v => Find.check r d.g d.a d.l v && inducedAt r d.g v)

def group (x : Fin (n+1)) : List (MatchAt n) :=
  (List.finRange 8202).flatMap fun i => (tests B r i x).map (fun v => (i,v))

def placements : List (MatchAt n) := (List.finRange (n+1)).flatMap (group B r)

def supportOf (p : MatchAt n) := (vertices (B p.1).g).map p.2
def encodeAt (p : MatchAt n) := tag p.1 ++ record (B p.1).g p.2
def offer (p : MatchAt n) := item r (supportOf B p) (encodeAt B p)
def offers (x : Fin (n+1)) := (group B r x).map (offer B r)

theorem seed_in_group (x) (p) (h : p ∈ group B r x) : x ∈ supportOf B p := by
  obtain ⟨i,_,m⟩ := List.mem_flatMap.mp h
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp m
  exact patch_seed_mem r (B i).belt x (List.mem_filter.mp hv).1

theorem placements_iff (i : Fin 8202) (v : MapV n) :
    (i,v) ∈ placements B r ↔
    v ∈ ((Find.candidates r (B i).g (B i).a (B i).l).filter (inducedAt r (B i).g)) := by
  simp only [placements,group,tests,List.mem_flatMap,List.mem_finRange,List.mem_map,
    List.mem_filter,Prod.mk.injEq,Bool.and_eq_true,candidates]
  constructor
  · rintro ⟨x,_,j,_,p,⟨h,g,y⟩,rfl,rfl⟩
    exact ⟨⟨⟨x,trivial,h⟩,g⟩,y⟩
  · rintro ⟨⟨⟨x,_,h⟩,g⟩,y⟩
    exact ⟨x,trivial,i,trivial,v,⟨h,g,y⟩,rfl,rfl⟩

theorem inspect_patches : Inspectable (fun r => offers B r) := by
  intro P x seed ready
  have solve (ids : List (Fin 8202)) :
      Live P (fun i => (ids.flatMap fun j => (tests B (row i) j (x i)).map
        fun v => (j,v)).map (offer B (row i))) := by
    induction ids with
    | nil => exact Live.nil _
    | cons j ids ih =>
      apply ((patch_live seed ready (B j).belt (tag j) (tag_small j)).append ih).congr
      intro i _
      simp only [List.flatMap_cons,List.map_append,List.map_map]
      rfl
  exact solve (List.finRange 8202)

theorem inspect_cycles : Inspectable (fun r => cycleGroup r) :=
  fun {_ _} seed ready => cycle_live seed ready

#print axioms inspect_patches
end DFlat.Ram.Local
