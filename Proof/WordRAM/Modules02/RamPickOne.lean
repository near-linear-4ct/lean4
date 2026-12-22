import RamOffer
import RamFold
import RamMark

namespace DFlat.Ram.Local
open DFlat.Ram.Probe Physical GraphMinor.Compute Plane
noncomputable section

abbrev Groups := ∀ {n m f : ℕ} {G : Rotation n m f}, G.Rows → Fin (n+1) → List (Entry (n+1))
def Inspectable (F : Groups) := ∀ {P : Site → Prop} {x : Node}, Vertex P x →
  (∀ i, P i → Ready i) → Live P (fun i => F (row i) (x i))

def one (F : Groups) (L C a : ℕ) (cmd : Cmd) :=
  ∀ {n m f} {G : Rotation n m f} {r : G.Rows} {s : State} {w b} {z : FoldState (n+1)},
    G.Triangulated → Frame w G r s → Rep b s z → 13 < 2^w → L < 2^w →
    ∀ x, s.regs 135 = (x : Fin (n+1)).val →
    let data := emitChoice (chooseOne (F r x) z.used)
    ∃ t k, Exec w cmd s t k ∧ k ≤ C ∧ t.arrs a = data ∧
      data.length ≤ L ∧ (∀ v ∈ data, v < 2^w) ∧ t.regs = s.regs ∧
      ∀ j, j ≠ a → t.arrs j = s.arrs j

theorem local_pick {F : Groups} (h : Inspectable F) :
    ∃ A L C, ∀ a, A ≤ a → ∃ cmd, one F L C a cmd := by
  have p := (h (P:=fun i => inRange i ∧ Ready i) (canSeed.mono fun _ h => h.1)
    (fun _ h => h.2)).2
  obtain ⟨A,L,C,out⟩ := p.emit
  refine ⟨A,L,C,?_⟩
  intro a ha
  obtain ⟨cmd,run⟩ := out a ha
  refine ⟨cmd,?_⟩
  intro n m f G r s w b z t base stored big fit x start
  obtain ⟨tab,rep,eq⟩ := base
  let i : Site := ⟨n,m,f,G,t,w,s,tab,big,rep⟩
  have ok : inRange i := by change s.regs 135 < n+1;rw [start];exact x.isLt
  have ss : seed i = x := by
    apply Fin.ext
    rw [seed,dite_eq_left ok]
    exact start
  have rr : row i = r := eq
  have ff : flags i = z.used := by
    funext y
    change ((s.arrs 225)[y.val]?.getD 0 == 1) = z.used y
    rw [stored.2.1 y]
    cases z.used y <;> rfl
  have ready : Ready i := fun y => by rw [ff];exact stored.2.1 y
  obtain ⟨u,k,ex,tm,mem,len,reg,arr⟩ := run i ⟨ok,ready⟩ fit
  have values := words_fit p i ⟨ok,ready⟩
  dsimp only at mem len values
  rw [rr,ss,ff] at mem len values
  exact ⟨_,_,ex,tm,mem,len,values,reg,arr⟩

variable {N a b w : ℕ} {s : State} {z : FoldState N}

theorem mark_step (above : 225 < a) (o : Option (Entry N))
    (layout : s.arrs a = emitChoice o) (stored : Rep b s z)
    (scr : (s.arrs a).length + 10 < 2^w) (fit : N+10 < 2^w) (cnt : z.count ≤ N) :
    ∃ t k, Exec w (markProgram a) s t k ∧ k ≤ 100*((s.arrs a).length+1) ∧
      t.regs 138 = z.count+o.toList.length ∧ (t.arrs 225).length = N ∧
      (∀ i, (t.arrs 225)[(i : Fin N).val]? = some (advance z.used o i).toNat) ∧
      (∀ j, j ≠ 225 → t.arrs j = s.arrs j) ∧
      ∀ j : ℕ, j ≠ 138 → j ≠ 139 → t.regs j = s.regs j := by
  obtain ⟨len,values,_,_,count⟩ := stored
  cases o with
  | none =>
    exact ⟨s,_,ram_mark_empty layout scr,by omega,count,len,values,fun _ _ => rfl,fun _ _ _ => rfl⟩
  | some e =>
    have arr : s.arrs a = packet (e.marks.map Fin.val) ++ packet e.data := by
      simpa [emitChoice,emitOne] using layout
    obtain ⟨t,k,ex,tm,reg,sz,changed,other,regs⟩ :=
      ram_mark above arr scr (by omega) (by omega) (by
        intro x hx
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
        rw [len];exact i.isLt)
    refine ⟨t,k,ex,tm,reg.trans (by rw [count];rfl),sz.trans len,?_,other,regs⟩
    intro i
    rw [changed _ (by rw [len];exact i.isLt),values]
    have mem : i.val ∈ e.marks.map Fin.val ↔ i ∈ e.marks := by simp [← Fin.ext_iff]
    have step : advance z.used (some e) i = true ↔ z.used i = true ∨ i ∈ e.marks :=
      Find.mem_add _ _ _
    cases b : z.used i <;> cases d : advance z.used (some e) i <;> simp [b,d] at step <;>
      simp_all

#print axioms local_pick
#print axioms mark_step
end
end DFlat.Ram.Local
