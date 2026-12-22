module

public import SplitRam

/-! Interface of the component splitter. Arrays 305/306 are inverse
maps between component ids and representatives. 310 is the inverse
map from numbered vertices to the input. 311 is a single concatenation
of the independent CSR arrays, with 309 recording their start positions. -/

@[expose] public section
namespace DFlat.Ram.Parts
open GraphMinor.Compute
variable {n : ℕ} {G : SimpleGraph (Fin n)} {R : Fin n → Fin n}
  {r : Rows n} {b : Fin n} {t : State}

theorem planar_piece (plane : Planar G) (R : Fin n → Fin n) (b : Fin n) :
    Planar (graph R G b) := by
  obtain ⟨P⟩ := plane
  let f := vertex R b
  have inj : Function.Injective f := List.nodup_iff_injective_get.mp (nd_group R b)
  refine ⟨⟨P.pt ∘ f,fun x y => P.line (f x) (f y),Set.finite_univ,?_,
    fun x y => P.line_comm _ _,?_,?_,?_⟩⟩
  · intro x _ y _ e
    exact inj (P.injOn (Set.mem_univ _) (Set.mem_univ _) e)
  · intro x _ y _ e
    exact P.isLine _ (Set.mem_univ _) _ (Set.mem_univ _) e
  · intro x _ y _ u _ v _ e d ne z m
    have diff : s(f x,f y) ≠ s(f u,f v) := by
      intro same
      apply ne
      exact Sym2.eq_iff.mpr ((Sym2.eq_iff.mp same).imp
        (fun h => ⟨inj h.1,inj h.2⟩) (fun h => ⟨inj h.1,inj h.2⟩))
    obtain ⟨w,⟨a,c⟩,eq⟩ := P.inter _ (Set.mem_univ _) _ (Set.mem_univ _)
      _ (Set.mem_univ _) _ (Set.mem_univ _) e d diff m
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at a c
    rcases a with rfl|rfl
    · exact ⟨x,⟨by simp,by simpa using c.imp (fun p => inj p) (fun p => inj p)⟩,eq⟩
    · exact ⟨y,⟨by simp,by simpa using c.imp (fun p => inj p) (fun p => inj p)⟩,eq⟩
  · intro x _ y _ e z _ m
    exact (P.avoid _ (Set.mem_univ _) _ (Set.mem_univ _) e _ (Set.mem_univ _) m).imp (fun p => inj p) (fun p => inj p)

def payload (R : Fin n → Fin n) (r : Rows n) (b : Fin n) (t : State) :=
  ((t.arrs 311).drop (start R r b.val)).take ((block R r b).length)

theorem payload_eq (h : Layout G r R t) (all : ∀ v, Written R r v t)
    (key : size R b ≠ 0) : payload R r b t = encode (rows R r b) := by
  have room : start R r b.val + (block R r b).length ≤ (t.arrs 311).length := by
    rw [h.payload,packed_size]
    exact Nat.le_trans (Nat.le_of_eq (prefix_step (fun u => (block R r u).length) b).symm)
      (mono _ b.isLt)
  have eq : block R r b = encode (rows R r b) := ite_eq_right key
  apply List.ext_getElem?
  intro i
  rw [payload,List.getElem?_take,List.getElem?_drop]
  split
  · exact packed_rows all b key i (by assumption)
  · rw [← eq,List.getElem?_eq_none (by omega)]

theorem all_vertices (all : ∀ v, Written R r v t) (b : Fin n) (j : Fin (size R b)) :
    (t.arrs 310)[base R b.val + j.val]? = some (vertex R b j).val := by
  have h := (all (vertex R b j)).inverseWord.trans (inverse_at R _)
  rw [position,vertex_mem R b j,index_vertex] at h
  exact h

theorem starts_disjoint (R : Fin n → Fin n) (r : Rows n) {b c : Fin n}
    (lt : idOf R b.val < idOf R c.val) :
    start R r b.val + (block R r b).length ≤ start R r c.val := by
  have e : b.val < c.val := by
    by_contra! e
    exact Nat.not_lt_of_ge (mono (bits R) e) lt
  exact Nat.le_trans (Nat.le_of_eq (prefix_step (fun u => (block R r u).length) b).symm)
    (mono _ e)

structure Split (G : SimpleGraph (Fin n)) (R : Fin n → Fin n) (r : Rows n)
    (t : State) : Prop where
  labels : Labels G R t
  total : t.regs 91 = idOf R n
  words : (t.arrs 311).length = start R r n
  space : (t.arrs 311).length ≤ 4*n+2*Nat.card G.edgeSet
  dense : ∀ j < t.regs 91, ∃! b, size R b ≠ 0 ∧ idOf R b.val = j
  roots : ∀ b, size R b ≠ 0 ↔ R b = b
  lookup : ∀ b, size R b ≠ 0 →
    (t.arrs 305)[idOf R b.val]? = some b.val ∧
    (t.arrs 306)[b.val]? = some (idOf R b.val) ∧
    (t.arrs 307)[b.val]? = some (base R b.val) ∧
    (t.arrs 308)[b.val]? = some (start R r b.val) ∧
    (t.arrs 309)[idOf R b.val]? = some (start R r b.val)
  forward : ∀ v : Fin n, (t.arrs 303)[v.val]? = some (index R v)
  backward : ∀ b (i : Fin (size R b)), (t.arrs 310)[base R b.val + i.val]? = some (vertex R b i).val
  sizes : ∀ b : Fin n, (t.arrs 301)[b.val]? = some (size R b) ∧
    (t.arrs 302)[b.val]? = some (degreeSum R r n b)
  valid : ∀ b, size R b ≠ 0 → CSR (graph R G b) (payload R r b t)
  connected : ∀ b, size R b ≠ 0 → (graph R G b).Connected
  planar : Planar G → ∀ b, Planar (graph R G b)

theorem split_components {w : ℕ} {a : State} {x : List ℕ}
    (h : CSR G x) (width : wordSize 6 n ≤ w) (input : a.arrs inArr = x) :
    ∃ t k, Exec w splitProgram a t k ∧ k ≤ 1200 * (Nat.card G.edgeSet+n+1) ∧
      t.arrs inArr = x ∧ ∃ R r, IsAdjListFamily G r ∧ encode r = x ∧ Split G R r t := by
  obtain ⟨z,k,run,tm,Q,lists,adj,e,L,written⟩ := split_spec h width input
  have cat := L.catalog
  have rep := L.state.label
  refine ⟨z,k,run,tm,L.state.input.trans e,Q,lists,adj,e,rep,cat.num,
    L.payload.trans (packed_size _ _),?_,?_,?_,fun b m => cat.atKey b b.isLt m,
    fun v => L.state.localId v v.isLt,all_vertices written,
    fun b => ⟨L.state.countAt b,L.state.volAt b⟩,?_,
    fun b m => graph_connected Q rep b (Nat.pos_of_ne_zero m),fun p b => planar_piece p Q b⟩
  · rw [L.payload,packed_size,← entries_length adj]
    exact start_bound _ _ (Nat.le_refl _)
  · rw [cat.num]
    intro j hj
    obtain ⟨b,active,id⟩ := id_onto Q hj
    exact ⟨b,⟨active,id⟩,fun _ t => id_inj Q t.1 active (t.2.trans id.symm)⟩
  · intro b
    constructor
    · intro valid
      obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos (Nat.pos_of_ne_zero valid))
      have eq := (mem_group Q b v).mp hv
      rw [← eq,rep.fixed]
    · intro fix
      simpa [fix] using block_active Q b
  · intro b active
    exact ⟨rows Q lists b,rows_valid rep adj b,(payload_eq L written active).symm⟩

end DFlat.Ram.Parts
