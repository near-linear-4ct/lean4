import RamBatch
import RamGreedy

namespace DFlat.Ram.Local
open DFlat.Ram.Probe Physical GraphMinor.Compute Plane
noncomputable section

abbrev Items := ∀ i : Site, List (Entry (i.n+1))

def flags (i : Site) (x : V i) : Bool := ((i.s.arrs 225)[x.val]?.getD 0 == 1)
def Ready (i : Site) : Prop := ∀ x, (i.s.arrs 225)[(x : V i).val]? = some (flags i x).toNat

def emitOne {N : ℕ} (e : Entry N) := packet (e.marks.map Fin.val) ++ packet e.data
def emitChoice {N : ℕ} (o : Option (Entry N)) := o.toList.flatMap emitOne

def Live (P : Site → Prop) (items : Items) :=
  Kn P (fun i => (chooseOne (items i) (flags i)).isSome) ∧
  Block model P (fun i => emitChoice (chooseOne (items i) (flags i)))

variable {P Q : Site → Prop} {xs ys : Items} {x : Node}

theorem Live.mono (p : Live P xs) (sub : ∀ i, Q i → P i) : Live Q xs :=
  ⟨p.1.mono sub,p.2.mono sub⟩

theorem Live.congr (p : Live P xs) (eq : ∀ i, P i → xs i = ys i) : Live P ys :=
  ⟨p.1.congr fun i h => by rw [eq i h],sameBlock p.2 fun i h => by rw [eq i h]⟩

theorem Live.nil (P : Site → Prop) : Live P (fun _ => []) :=
  ⟨Known.fixed _ _ false, Block.nil _ _⟩

theorem Live.branch {v} (test : Kn P v)
    (yes : Live (fun i => P i ∧ v i = true) xs) (no : Live (fun i => P i ∧ v i = false) xs) :
    Live P xs := ⟨test.branch yes.1 no.1,test.branch yes.2 no.2⟩

theorem Live.bind {α : Type} {R : Site → α → Prop} (p : Plan model R P)
    (k : ∀ a, Live (fun i => P i ∧ R i a) xs) : Live P xs :=
  ⟨p.bind fun a => (k a).1,p.bind fun a => (k a).2⟩

theorem Live.append (p : Live P xs) (q : Live P ys) :
    Live P (fun i => xs i ++ ys i) := by
  have same (i) := show chooseOne (xs i ++ ys i) (flags i) =
      (chooseOne (xs i) (flags i)).or (chooseOne (ys i) (flags i)) by
    simp only [chooseOne,List.find?_append]
  apply Live.branch p.1
  · have eq (i) (h : (chooseOne (xs i) (flags i)).isSome = true) :
        chooseOne (xs i ++ ys i) (flags i) = chooseOne (xs i) (flags i) := by
      rw [same]; cases e : chooseOne (xs i) (flags i) <;> simp_all
    exact ⟨(p.1.mono fun _ h => h.1).congr fun i h => by rw [eq i h.2],
      sameBlock (p.2.mono fun _ h => h.1) fun i h => by rw [eq i h.2]⟩
  · have eq (i) (h : (chooseOne (xs i) (flags i)).isSome = false) :
        chooseOne (xs i ++ ys i) (flags i) = chooseOne (ys i) (flags i) := by
      rw [same]; cases e : chooseOne (xs i) (flags i) <;> simp_all
    exact ⟨(q.1.mono fun _ h => h.1).congr fun i h => by rw [eq i h.2],
      sameBlock (q.2.mono fun _ h => h.1) fun i h => by rw [eq i h.2]⟩

theorem Vertex.blocked (hx : Vertex P x) (ready : ∀ i, P i → Ready i) :
    Kn P (fun i => flags i (x i)) := by
  have read := Word.read (v:=fun i => (flags i (x i)).toNat) hx 225
    (fun i h => ready i h _) (fun i _ => Nat.lt_of_le_of_lt (Bool.toNat_le _) (model.wide _))
  apply (read.eq (Word.const 1 fun _ _ => model.wide _)).congr
  intro i _
  cases flags i (x i) <;> rfl

def neighbourhood {n m f} {G : Rotation n m f} (r : G.Rows) (x) :=
  x :: ((r.incident x).map G.head)

def item {n m f} {G : Rotation n m f} (r : G.Rows) (vs : List (Fin (n+1))) (data : List ℕ) :
    Entry (n+1) := ⟨vs,vs.flatMap (neighbourhood r),data⟩

theorem Vertex.neighbours (hx : Vertex P x)
    (low : ∀ i, P i → ((row i).incident (x i)).length ≤ 12) :
    Block model P (fun i => (neighbourhood (row i) (x i)).map Fin.val) := by
  refine Block.cons hx ?_
  apply Plan.bind (hx.lengthPlan low)
  intro k
  apply sameBlock (symbolic (List.range k)
    (words:=fun i j => (i.G.head (atD i (x i) j)).val)
    (fun j _ => ((hx.dart j).head.mono fun _ h => h.1)))
  intro i h
  simp [row_eq i (x i) k h.2,Function.comp_def]

theorem Live.single (l : List Node)
    (read : ∀ x ∈ l, Vertex P x)
    (low : ∀ i, P i → ∀ x ∈ l, ((row i).incident (x i)).length ≤ 12)
    (ready : ∀ i, P i → Ready i) {v} (data : Block model P v) :
    Live P (fun i => [item (row i) (l.map (fun x => x i)) (v i)]) := by
  have bad := Known.any l (f:=fun i a => flags i (a i)) (fun x h => (read x h).blocked ready)
  have marks := outputList l (words:=fun i a => (neighbourhood (row i) (a i)).map Fin.val)
    (fun x m => (read x m).neighbours fun i h => low i h x m)
  constructor
  · apply bad.not.congr
    intro i _
    cases e : l.any (fun a => flags i (a i)) <;> simp [chooseOne,item,Function.comp_def,e]
  · apply bad.branch
    · apply sameBlock (Block.nil _ _)
      intro i h
      simp [chooseOne,item,Function.comp_def,h.2,emitChoice]
    · apply sameBlock (((emitPacket marks).append (emitPacket data)).mono (fun _ h => h.1))
      intro i h
      simp [chooseOne,item,Function.comp_def,h.2,emitChoice,emitOne,List.map_flatMap,List.flatMap_map]

end
end DFlat.Ram.Local
