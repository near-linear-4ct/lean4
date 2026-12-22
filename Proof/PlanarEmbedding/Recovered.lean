module

public import UndoRam
public import RamEmbedding
import GraphMinor.LRPlanarity.ContourSigned

/-! The recovered indexed assignment meets the alignment constraints
of the actual search. The time theorem starts at the stored log and
accounts for every RAM instruction of its backward traversal. -/

@[expose] public section
namespace DFlat.Ram
open GraphMinor GraphMinor.Compute GraphMinor.LRPlanarity Undo

variable {n : ℕ} {G : SimpleGraph (Fin n)} {x : List ℕ} {s : Search}

private theorem search_size (h : CSR G x)
    (eq : depthFirstSearch (List.ofFn (rowView n x)).toArray = some s) :
    s.edges.size ≤ Nat.card G.edgeSet := by
  classical
  obtain ⟨record,total⟩ := searchRecordsStatement n G (rowView n x) s h.rows eq
  have dfs : (s.forest n).IsDFS G := by
    obtain ⟨u,p,d⟩ := searchStatement n G (rowView n x) h.rows
    rw [eq] at p
    exact Option.some.inj p ▸ d
  have ends (i : Fin s.edges.size) :
      ∃ a : Arc n, G.Adj a.1 a.2 ∧ s.edges[i.val]!.source = a.1.val ∧
        s.edges[i.val]!.target = a.2.val := by
    obtain ⟨a,l,r,⟨_,p⟩|⟨_,p⟩⟩ := record i i.isLt
    · exact ⟨_,(dfs.2.1 _ _ p).1,l,r⟩
    · exact ⟨_,p.1,l,r⟩
  choose a ha hs ht using ends
  let index : Fin s.edges.size → G.edgeSet := fun i => ⟨s((a i).1,(a i).2),G.mem_edgeSet.mpr (ha i)⟩
  rw [← Nat.card_fin s.edges.size]
  apply Nat.card_le_card_of_injective index
  intro i j e
  apply (total _ _ (ha i)).unique (y₁ := i) (y₂ := j)
  · exact .inl ⟨hs i,ht i⟩
  · have d := Sym2.eq_iff.mp (congrArg Subtype.val e)
    rw [hs j,ht j]
    rcases d with ⟨p,q⟩|⟨p,q⟩
    · exact .inl ⟨congrArg Fin.val p.symm,congrArg Fin.val q.symm⟩
    · exact .inr ⟨congrArg Fin.val q.symm,congrArg Fin.val p.symm⟩

def Recorded (s : Search) (c : Paint) (color : Coloring n) :=
  ∀ i, i < s.edges.size → ∀ u v : Fin n,
    s.edges[i]!.source = u.val → s.edges[i]!.target = v.val → color (u,v) = c i

theorem CSR.recover (h : CSR G x) (plane : Planar G)
    (eq : depthFirstSearch (List.ofFn (rowView n x)).toArray = some s) :
    ∃ p, script n s = some p ∧ safe s.edges.size p ∧ (dst p).Nodup ∧
      p.length ≤ s.edges.size ∧ s.edges.size ≤ 3*n ∧ probeCount n s ≤ 27*n ∧ RegularRun n s (FitsSlot G s) ∧
      ∃ color : Coloring n, Recorded s (run p (fun _ => .left)) color ∧
        Signed G (s.forest n) color := by
  have size := Nat.le_trans (search_size h eq) (planar_sparse plane)
  obtain ⟨t,e,inv,all⟩ := depthFirstSearch_spec (G := G) (lists := rowView n x) h.rows
  obtain rfl := Option.some.inj (e.symm.trans eq)
  have dfs := inv.isDFS_of_nil all
  cases Nat.eq_zero_or_pos n with
  | inl zero =>
    subst n
    have empty : t.postorder = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro i m
      exact Nat.not_lt_zero _ (inv.postorder_lt i m)
    let color : Coloring 0 := fun _ => .left
    have fork : (t.forest 0).ForkConstraints G color := fun v => Fin.elim0 v
    have align : (t.forest 0).WeakAlignment G color := fun a => Fin.elim0 a.1
    refine ⟨[],?_,by simp [safe],by simp [dst],by simp,size,?_,?_,color,
      fun _ _ u => Fin.elim0 u,dfs,fork,align,signedContour_proved _ _ _ _ dfs fork align⟩
    · simp [script,empty,forward]
    · simp [probeCount,empty,cost]
    · simp [RegularRun,empty,Regular]
  | inr hn =>
    let : NeZero n := ⟨Nat.ne_of_gt hn⟩
    obtain ⟨p,logged,safeLog,unique,len,budget,reg,fork,align⟩ :=
      script_ok (G := G) (lists := rowView n x) h.rows e (h.lr_pass plane)
    let c := run p (fun _ => .left)
    let color := toColoring n t c
    have nd : t.postorder.Nodup := by simpa using inv.nodup_verts
    have le := nd.length_le_of_subset (l₂ := List.range n)
      (fun i m => List.mem_range.mpr (inv.postorder_lt i m))
    rw [List.length_range] at le
    have fee : probeCount n {t with postorder := t.postorder.reverse} ≤ 27*n := by
      apply Nat.le_trans budget
      simp only [List.length_reverse]
      change p.length ≤ t.edges.size at len
      change t.edges.size ≤ 3*n at size
      omega
    refine ⟨p,logged,safeLog,unique,len,size,fee,reg,color,?_,dfs,fork,align,
      signedContour_proved _ _ _ _ dfs fork align⟩
    intro i hi u v su tv
    have same : arcOfIdx n t i = (u,v) := Prod.ext
      (Fin.ext ((arcOfIdx_fst_val inv hi).trans su))
      (Fin.ext ((arcOfIdx_snd_val inv hi).trans tv))
    rw [← same]
    exact toColoring_arcOfIdx inv c hi

/-- At most one instruction per edge. Replay uses at most 96n+10
RAM steps including allocation and initialization of the output array.
The first M cells store the left/right bits in edge-record order. -/
theorem CSR.replay (h : CSR G x) (plane : Planar G)
    (eq : depthFirstSearch (List.ofFn (rowView n x)).toArray = some s) :
    ∃ p, script n s = some p ∧ p.length ≤ 3*n ∧
      ∀ w, wordSize 2 n ≤ w → ∀ t : State, t.regs 27 = s.edges.size →
        Stored s.edges.size p t → ∃ t' steps, Exec w play t t' steps ∧ steps ≤ 96*n+10 ∧
          ∃ color : Coloring n, Signed G (s.forest n) color ∧
            ∀ i, i < s.edges.size → ∀ u v : Fin n,
              s.edges[i]!.source = u.val → s.edges[i]!.target = v.val →
              (t'.arrs outArr)[i]? = some (bit (color (u,v))) := by
  obtain ⟨p,log,rng,_,le,size,_,_,color,recEq,valid⟩ := h.recover plane eq
  refine ⟨p,log,Nat.le_trans le size,?_⟩
  intro w hw t hdr stored
  have fit := Nat.lt_of_lt_of_le (sq_lt_two_pow_wordSize (n := n) (by decide : 2 ≤ 2))
    (Nat.pow_le_pow_right (by decide) hw)
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm n 2] at fit
  obtain ⟨t',k,run,tm,_,_,out⟩ := play_spec rng (by omega) (by omega)
    (show 2 < 2^w by omega) t ⟨hdr,stored⟩
  refine ⟨_,_,run,?_,color,valid,?_⟩
  · change k ≤ s.edges.size+31*p.length+10 at tm
    omega
  · intro i hi u v hu hv
    rw [recEq i hi u v hu hv]
    exact out i hi.le

end DFlat.Ram
