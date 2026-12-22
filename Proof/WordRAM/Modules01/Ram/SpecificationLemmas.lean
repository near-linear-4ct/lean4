module

public import Ram.Specification
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

@[expose] public section
namespace DFlat.Ram
open GraphMinor.Compute

variable {n : ℕ}

theorem exists_planar_csr_input (G : SimpleGraph (Fin n)) (h : Planar G) :
    ∃ x : List ℕ, CSR G x ∧ (∃ I : PlanarCSRInput, I.csrWords = x) := by
  obtain ⟨x,p⟩ := CSR.exists_encoding G
  exact ⟨x,p,⟨n,G,x,h,p⟩,rfl⟩

theorem PlanarCSRInput.eq_of_csrWords_eq (a b : PlanarCSRInput) (h : a.csrWords = b.csrWords) : a = b := by
  obtain ⟨n,G,x,pg,hg⟩ := a
  obtain ⟨m,F,y,pf,hf⟩ := b
  change x = y at h
  subst y
  obtain rfl := hg.unique_order hf
  obtain rfl := hg.unique hf
  rfl

theorem four_coloring_output_iff_coloring (G : SimpleGraph (Fin n)) (y : List ℕ) :
    IsFourColoringOutput G y ↔ ∃ f : G.Coloring (Fin 4), y = List.ofFn (fun i => (f i).val) := by
  constructor
  · rintro ⟨f,e,h⟩
    exact ⟨.mk f (fun {_ _} p => h _ _ p),e⟩
  · rintro ⟨f,e⟩
    exact ⟨f,e,fun _ _ h => f.valid h⟩

theorem IsFourColoringOutput.shape {G : SimpleGraph (Fin n)} {y : List ℕ} (h : IsFourColoringOutput G y) :
    y.length = n ∧ ∀ a ∈ y, a < 4 := by
  obtain ⟨f,rfl,_⟩ := h
  refine ⟨List.length_ofFn,?_⟩
  intro a p
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp p
  exact (f i).isLt

def fourColoringTimeScale (n : ℕ) := (n+1) * (Nat.log 2 (n+2)+1)

/-- The finite step bound used to prove the asymptotic theorem. -/
def HasNLogNFourColoringAlgorithm : Prop :=
  ∃ program : Cmd,
    ComputesArrRelInTime PlanarCSRInput.vertexCount PlanarCSRInput.csrWords
      (fun input => IsFourColoringOutput input.graph) program fourColoringTimeScale

/-- Operational form of the finite step bound. Larger word sizes follow
from the monotonicity of Exec, with exactly the same run and cost. -/
theorem four_coloring_algorithm_iff_exec : HasNLogNFourColoringAlgorithm ↔
    ∃ (P : Cmd) (C c : ℕ), 1 ≤ C ∧ 1 ≤ c ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (x : List ℕ), Planar G → CSR G x →
      ∀ w, wordSize c n ≤ w → ∀ s : State, s.arrs inArr = x →
      ∃ s' t, Exec w P s s' t ∧ t ≤ C * (n+1) * (Nat.log 2 (n+2)+1) ∧
        ∃ f : Fin n → Fin 4, s'.arrs outArr = List.ofFn (fun i => (f i).val) ∧
          ∀ u v, G.Adj u v → f u ≠ f v := by
  constructor
  · rintro ⟨P,C,c,hC,hc,run⟩
    refine ⟨P,C,c,hC,hc,?_⟩
    intro n G x pg hx w hw s hs
    obtain ⟨s',t,e,le,out⟩ := run ⟨n,G,x,pg,hx⟩ s hs
    exact ⟨s',t,Exec.mono_wordSize hw e,by simpa only [fourColoringTimeScale,Nat.mul_assoc] using le,out⟩
  · rintro ⟨P,C,c,hC,hc,run⟩
    refine ⟨P,C,c,hC,hc,?_⟩
    rintro ⟨n,G,x,pg,hx⟩ s hs
    obtain ⟨s',t,e,le,out⟩ := run n G x pg hx _ (Nat.le_refl _) s hs
    exact ⟨s',t,e,by simpa only [fourColoringTimeScale,Nat.mul_assoc] using le,out⟩

/-- The specification implies the mathematical coloring assertion even
though no embedding or special initial workspace is provided. -/
theorem HasNLogNFourColoringAlgorithm.colorable (h : HasNLogNFourColoringAlgorithm) {G : SimpleGraph (Fin n)} (pg : Planar G) :
    Nonempty (G.Coloring (Fin 4)) := by
  obtain ⟨x,hx⟩ := CSR.exists_encoding G
  obtain ⟨_,_,_,_,_,run⟩ := four_coloring_algorithm_iff_exec.mp h
  obtain ⟨s,_,_,_,out⟩ := run n G x pg hx _ (Nat.le_refl _) (initState x)
    (State.initState_arrs_inArr _)
  obtain ⟨f,_⟩ := (four_coloring_output_iff_coloring G (s.arrs outArr)).mp out
  exact ⟨f⟩

end DFlat.Ram
