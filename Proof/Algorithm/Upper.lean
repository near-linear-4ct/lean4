import Lower
import RamFillMany
import RamRefilter

/-! The upward pass assembles a constant number of possible
component-label scans with local insertions. The fixed loop uses
the stored number of unresolved records as its sole guard. -/
namespace DFlat.Ram.Recovery
open Physical Physical.KempeGraph GraphMinor.Compute Local Structure Outside Plane Simultaneous
noncomputable section
variable {n e f w : ℕ} {G : Rotation n e f} {s : State} {t : G.Triangulated}
    {xs ys : List (PlacementData n)} {c : Fin (n+1) → Color}

theorem load_remaining (t : G.Triangulated) (apart : Restore.Separated G xs)
    (state : StateOK G (FillMany.remaining xs ys) c s)
    (saved : Saved xs s) (short : xs.length ≤ n+1) (width : wordSize 22 (n+1) ≤ w) :
    ∃ v k, Exec w (.seq Batch.restore Batch.refilter) s v k ∧ k ≤ 3880*(n+1) ∧
      StateOK G (FillMany.remaining xs ys) c v ∧ Rows (FillMany.remaining xs ys) v := by
  obtain ⟨big,_,fit⟩ := bounds short width
  have fields (x) (_ : x ∈ xs) := row_words big x
  obtain ⟨u,j,reload,tm,stored,arr,reg⟩ := Batch.ram_restore saved fields (by omega)
  have base := state.keep (u:=u) ⟨reg _ (by decide) (by decide),reg _ (by decide) (by decide)⟩
    (fun i h => arr i (by omega : i ≠ 403))
  obtain ⟨v,k,scan,cost,done,mem,regs⟩ := Batch.ram_refilter firstInside _ stored
    (fun p _ => located p) base.colors.mask fields (by omega)
  rw [first_filter t apart] at done
  exact ⟨_,_,reload.seq scan,by omega,base.keep
    ⟨regs _ (by decide) (by decide),regs _ (by decide) (by decide)⟩
    (fun i h => mem i (by omega : i ≠ 403)),done⟩

theorem small : ∀ i, (book i).g.ring + (book i).g.inner ≤ 37 := by
  intro i
  obtain ⟨lo,hi⟩ := smallBook i
  omega

theorem one_batch :
    ∃ (cmd : Cmd) (L C : ℕ), ∀ {n e f w} {G : Rotation n e f} (t : G.Triangulated)
      {xs : List (PlacementData n)} {c : Fin (n+1) → Color} {s : State},
      wordSize 22 (n+1) ≤ w → L < 2^w → (∀ x ∈ xs, patchOK t x) →
      Restore.Separated G xs → StateOK G xs c s → Rows xs s →
      ∃ u k, Exec w cmd s u k ∧ k ≤ C*(n+1) ∧
        ∃ zs : List (PlacementData n), zs.Sublist xs ∧
          xs.length ≤ scale*(xs.length-zs.length) ∧
          ∃ d, StateOK G zs d u ∧ Rows zs u := by
  obtain ⟨lower,L,C,prep⟩ := lower
  obtain ⟨fill,A,go⟩ := FillMany.ram_fill_many book small
  refine ⟨.seq lower (.seq fill (.seq Batch.restore Batch.refilter)),L,C+2*A+3880,?_⟩
  intro n e f w G t xs c s width fit ok apart state rows
  have short := selection_size ok apart
  have room := (bounds short width).2.2
  obtain ⟨v,k,run,time,saved,z,hz,_,ys,active,sub,many,ready⟩ :=
    prep t width fit ok apart state rows
  have le := sub.length_le
  obtain ⟨u,l,d,ex,tm,col,atU,_,frame,regs⟩ :=
    go G ys xs z v active sub (sep apart) (fun p h => place (ok p (sub.subset h)))
      hz.proper hz.colors ready (by omega : n+1+8202+40*ys.length+40 < 2^w)
  have valid : StateOK G (FillMany.remaining xs ys) d u := by
    refine ⟨(regs _ (by decide) (by decide)).trans hz.N,
      ⟨(regs _ (by decide) (by decide)).trans hz.ends.1,?_⟩,atU,col⟩
    intro a;rw [frame _ (by split <;> decide) (by split <;> decide)];exact hz.ends.2 a
  have copied := kept_backup saved (regs 499 (by decide) (by decide)) (frame 404 (by decide) (by decide))
  obtain ⟨a,j,next,fee,good,layout⟩ := load_remaining t apart valid copied short width
  have drop := size_drop sub apart
  refine ⟨_,_,run.seq (ex.seq next),?_,FillMany.remaining xs ys,List.filter_sublist,?_,d,good,layout⟩
  · have := Nat.mul_le_mul_left A (show ys.length+1 ≤ 2*(n+1) by omega)
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_comm 2 A,Nat.mul_assoc A]
    omega
  · rwa [show xs.length-(FillMany.remaining xs ys).length = ys.length by omega]

def Invariant (t : G.Triangulated) (m : ℕ) (s : State) : Prop :=
  ∃ xs : List (PlacementData n), xs.length = m ∧ (∀ x ∈ xs, patchOK t x) ∧
    Restore.Separated G xs ∧ ∃ c, StateOK G xs c s ∧ Rows xs s

theorem restore_all :
    ∃ (cmd : Cmd) (L C : ℕ), ∀ {n e f w} {G : Rotation n e f} (t : G.Triangulated)
      {xs : List (PlacementData n)} {c : Fin (n+1) → Color} {s : State},
      wordSize 22 (n+1) ≤ w → L < 2^w → (∀ x ∈ xs, patchOK t x) →
      Restore.Separated G xs → StateOK G xs c s → Rows xs s →
      ∃ u k, Exec w cmd s u k ∧ k ≤ C*(n+1)*((n+1).log2+1) ∧ u.regs 30 = n+1 ∧
        ∃ d : Fin (n+1) → Fin 4, Coloring G.H d ∧ ∀ i : Fin (n+1), (u.arrs 401)[i.val]? = some (d i).val := by
  obtain ⟨cmd,L,C,run⟩ := one_batch
  refine ⟨Repeat.loop cmd,L,(C+1)*scale+1,?_⟩
  intro n e f w G t xs c s width fit good apart start rows
  have progress : Repeat.Progress w scale (C*(n+1)) (Invariant t) cmd := by
    constructor
    · exact Nat.pow_pos (by decide)
    · rintro x u ⟨ys,rfl,ok,sep,d,_,data⟩
      have lim := (bounds (selection_size ok sep) width).2.2
      exact ⟨data.count,by omega⟩
    · rintro x u ⟨ys,rfl,ok,sep,d,valid,data⟩ _
      obtain ⟨v,j,step,cost,zs,sub,p,e,post,stored⟩ := run t width fit ok sep valid data
      exact ⟨v,j,zs.length,step,cost,
        ⟨zs,rfl,fun x h => ok x (sub.subset h),sep.sublist sub,e,post,stored⟩,sub.length_le,p⟩
  have init : Invariant t xs.length s := ⟨_,rfl,good,apart,c,start,rows⟩
  have size := selection_size good apart
  obtain ⟨u,k,go,time,ys,empty,_,_,d,last,_⟩ :=
    Repeat.done progress init ((n+1).log2+1) (Nat.lt_of_le_of_lt size Nat.lt_log2_self)
  have eq : ys = [] := List.length_eq_zero_iff.mp empty
  subst ys
  have col := last.proper
  rw [Restore.suspended,Simultaneous.remove_nil] at col
  refine ⟨_,_,go,?_,last.N,d,col,last.colors.colors⟩
  have lo : C*(n+1)+1 ≤ (C+1)*(n+1) := by rw [Nat.add_mul];omega
  have rate := Nat.mul_le_mul_right ((n+1).log2+1) (Nat.mul_le_mul_right scale lo)
  rw [Nat.mul_right_comm (C+1) (n+1) scale] at rate
  rw [Nat.add_mul (_*scale) 1,Nat.one_mul,Nat.add_mul]
  have pos := Nat.mul_pos (show 0 < n+1 by omega) (show 0 < (n+1).log2+1 by omega)
  omega

#print axioms restore_all
end
end DFlat.Ram.Recovery
