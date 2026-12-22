import RamPickPass
import RamSelectFinish

/-! Run two stateful scans, resetting the blocked-vertex table. The
second scan does not touch the first output or its recorded dimensions. -/
namespace DFlat.Ram.Local
open Physical GraphMinor.Compute Plane
variable {n m f : ℕ} {G : Rotation n m f} {r : G.Rows} {s : State}

def Written {N} (s : State) (b : ℕ) (l : List (Entry N)) :=
  s.regs 145 = l.length ∧ s.regs 147 = (l.flatMap emitOne).length ∧
    (s.arrs b).take (s.regs 147) = l.flatMap emitOne

def Winner (s : State) (b d : ℕ) {N} (l h : List (Entry N)) :=
  if l.length < h.length then s.regs 146 = 1 ∧ Written s d h
  else s.regs 146 = 0 ∧ Written s b l

def Selects (F J : Groups) :=
  ∃ (prog : Cmd) (b d : Arr) (C c : ℕ), 225 < b ∧ b < d ∧ 0 < c ∧
    ∀ {n m f} {G : Rotation n m f} {w : ℕ} {s : State},
    G.Triangulated → wordSize c (n+1) ≤ w → s.regs 30 = n+1 →
    Endpoints s G → Arrays s G → Degrees s G →
    ∃ t k, Exec w prog s t k ∧ k ≤ C*(n+1+1) ∧ t.regs 30 = n+1 ∧
    ∃ r : G.Rows, Frame w G r t ∧ Winner t b d (chosen F r) (chosen J r)

def Reserved (F J : Groups) :=
  ∃ (prog : Cmd) (b d : Arr) (C c : ℕ), 800 < b ∧ b < d ∧ 0 < c ∧
    ∀ {n m f} {G : Rotation n m f} {w : ℕ} {s : State},
    G.Triangulated → wordSize c (n+1) ≤ w → s.regs 30 = n+1 →
    Endpoints s G → Arrays s G → Degrees s G →
    ∃ t k, Exec w prog s t k ∧ k ≤ C*(n+1+1) ∧ t.regs 30 = n+1 ∧
    ∃ r : G.Rows, Frame w G r t ∧ t.regs 147 < 2^w ∧ Winner t b d (chosen F r) (chosen J r)

theorem reserved_pass {F J : Groups} (first : Inspectable F) (second : Inspectable J) :
    Reserved F J := by
  obtain ⟨prog,b,C,c,lim,_,one⟩ := pass first (by decide : 225 < 800)
  have bound : 225 < b := Nat.lt_trans (by decide : 225 < 800) lim
  obtain ⟨more,d,B,e,room,_,two⟩ := pass second bound
  refine ⟨.seq First.init (.seq prog (.seq save (.seq more finish))),b,d,
    110+C+B,2+c+e,lim,room,by omega,?_⟩
  intro n m f G w s tri width size ends table deg
  have wide := Nat.le_trans (wordSize_mono_left (show 2 ≤ 2+c+e by omega) _) width
  have wf := Nat.le_trans (wordSize_mono_left (show c ≤ 2+c+e by omega) _) width
  have wj := Nat.le_trans (wordSize_mono_left (show e ≤ 2+c+e by omega) _) width
  obtain ⟨u,k,run,fee,_,rep,N,en,ar,de,_⟩ := ram_first size ends table deg tri wide
  have space := Reserve.fit wide
  have edges := tri.euler
  rw [tri.handshaking] at edges
  let r := ramRows (s:=u) (R:=G) rep
  have frame : Frame w G r u := ⟨⟨by omega,by omega,en,ar,de⟩,rep,rfl⟩
  obtain ⟨v,l,a,tm,hv,_,vn,len,cnt,n1,e1,mem1⟩ := one tri wf N frame
  obtain ⟨y,g,store,cost,ay,ny,ey,w1,z1⟩ := save_spec len cnt
  have hy : Frame w G r y := hv.keep ey (fun _ _ => congrFun ay _)
  obtain ⟨z,j,rest,time,hz,keep,zn,sz,num,n2,e2,mem2⟩ := two tri wj (ny.trans vn) hy
  have len1 := keep.2.1.trans w1
  have cnt1 := keep.2.2.trans z1
  have yes : 1 < 2^w := by omega
  obtain ⟨t,h,choose,tc,arr,order,edge,howMany,flag,used⟩ :=
    finish_spec yes (len1.symm ▸ len) (cnt1.symm ▸ cnt) sz num
  refine ⟨t,_,run.seq (a.seq (store.seq (rest.seq choose))),?_,order.trans zn,r,
    hz.keep edge (fun _ _ => congrFun arr _),?_,?_⟩
  · rw [Nat.add_mul,Nat.add_mul];omega
  · rw [used];split <;> omega
  · rw [cnt1,n1,n2] at howMany flag used
    unfold Winner
    split
    next hi =>
      rw [ite_eq_left hi] at howMany flag used
      exact ⟨flag,howMany,used.trans e2,by rw [arr,used];exact mem2⟩
    next lo =>
      rw [ite_eq_right lo] at howMany flag used
      exact ⟨flag,howMany,used.trans (len1.trans e1),by
        rw [arr,used,len1,keep.1,ay];exact mem1⟩

theorem two_pass {F J : Groups} (first : Inspectable F) (second : Inspectable J) :
    Selects F J := by
  obtain ⟨cmd,b,d,C,c,big,sep,pos,go⟩ := reserved_pass first second
  refine ⟨cmd,b,d,C,c,Nat.lt_trans (by decide : 225 < 800) big,sep,pos,?_⟩
  intro n m f G w s tri width size ends table deg
  obtain ⟨t,k,run,tm,order,r,frame,_,out⟩ := go tri width size ends table deg
  exact ⟨t,k,run,tm,order,r,frame,out⟩

#print axioms two_pass
end DFlat.Ram.Local
