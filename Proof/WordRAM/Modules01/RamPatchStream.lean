import RamRecognize
import RamEnumerate
import RamListProbe

/-! Compile the exact, ordered list of valid assignments at one seed.
The data stream for a patch has a fixed record length, preserving
all ring labels including repeated vertices. -/
namespace DFlat.Ram.Local
open DFlat.Ram.Probe Structure Trace DFlat.Find
noncomputable section
variable {P Q : Site → Prop} {u v : Site → List ℕ} {x : Node} {g : Patch}

theorem sameBlock (p : Block model P u) (eq : ∀ i, P i → u i = v i) :
    Block model P v :=
  Plan.map p id fun i _ h m => eq i h ▸ m

theorem outputList {α : Type} (l : List α) {words : Site → α → List ℕ}
    (body : ∀ a ∈ l, Block model P (fun i => words i a)) :
    Block model P (fun i => l.flatMap (words i)) := by
  induction l with
  | nil => exact Block.nil _ _
  | cons a l ih => exact (body a List.mem_cons_self).append (ih (fun b m => body b (.tail _ m)))

theorem filtered {α : Type} (l : List α) (guard : Site → α → Bool)
    (words : Site → α → List ℕ)
    (test : ∀ a ∈ l, Kn P (fun i => guard i a))
    (output : ∀ a ∈ l, Block model (fun i => P i ∧ guard i a = true) (fun i => words i a)) :
    Block model P (fun i => (l.filter (guard i)).flatMap (words i)) := by
  apply sameBlock (u:=fun i => l.flatMap fun a => if guard i a then words i a else [])
  · apply outputList
    intro a m
    apply (test a m).branch
    · exact sameBlock (output a m) (fun _ h => by rw [ite_eq_left h.2])
    · exact .leaf [] (fun _ h => by simp [h.2])
  intro i _
  induction l with
  | nil => rfl
  | cons a l ih =>
    have eq := ih (fun b m => test b (.tail _ m)) (fun b m => output b (.tail _ m))
    cases h : guard i a <;> simp [h,eq]

theorem symbolic {α : Type} (l : List α) {words : Site → α → ℕ}
    (body : ∀ a ∈ l, Word model P (fun i => words i a)) :
    Block model P (fun i => l.map (words i)) := by
  induction l with
  | nil => exact Block.nil _ _
  | cons a l ih => exact Block.cons (body a List.mem_cons_self) (ih (fun b m => body b (.tail _ m)))

def record (g : Patch) {n : Nat} (v : MapV n) :=
  (List.range (g.ring+g.inner)).map (fun j => (v j).val)

def patchStream (i : Site) (g : Patch) (a : Spoke) (l : List Spoke) (x : V i) :=
  let candidates := Find.enumerate (row i) [a.1] (fun _ => x) (routes g 5)
  (candidates.filter (valid i g a l)).flatMap (record g)

/-- A fixed code for the entire enumeration, validity and induced
subgraph checks and the recording of successful assignments. -/
theorem Vertex.patches (seed : Vertex P x) {a l} (belt : Belt g a l) :
    Block model P (fun i => patchStream i g a l (x i)) := by
  apply Plan.bind (enumerateConstPlan (routes g 5) [a.1] x seed)
  intro vs
  let Q := fun i : Site => P i ∧
    Find.enumerate (row i) [a.1] (fun _ => x i) (routes g 5) = vs.map (fun b j => b.1 j i) ∧
    ∀ b ∈ vs, Assigned i b
  let value := fun (i : Site) (b : Assignment) => fun j => b.1 j i
  have known (b) (m : b ∈ vs) (j) : Vertex Q (b.1 j) := Assigned.vertex (fun i h => h.2.2 b m) j
  apply sameBlock (filtered (P:=Q) vs (fun i b => valid i g a l (value i b))
    (fun i b => record g (value i b)) (fun b m => recognize (known b m) belt) ?_)
  · intro i hi
    simp only [patchStream,hi.2.1,List.filter_map,List.flatMap_map,Function.comp_def,value]
  · intro b m
    apply symbolic (List.range (g.ring+g.inner)) (words:=fun i j => (b.1 j i).val)
    exact fun j _ => (known b m j).mono (fun _ h => h.1)

#print axioms Vertex.patches
end
end DFlat.Ram.Local
