import DFlat.Plane.CellReply
import DFlat.Cycles.FiveCost

/-! A certified square or pentagon palette list yields the exact request
chosen by the boundary program. -/
namespace DFlat.Plane.Rotation.Laminar.CellModes
open Outside DFlat.Cycles Tile
variable {n e f : Nat} {G : Rotation n e f} {ds : List (Dart e)}
  {W : Type} {H : W → W → Prop} {read : Fin (n+1) → W} {ok : Palette n → Prop}

theorem triangle_menu_certified (cy : G.Cycle ds) (len : ds.length = 3)
    {base : Fin (n+1)} (on : base ∈ ds.map G.tail)
    {u : Palette n} (good : ok u) (paint : ProperOn G (ds.map G.tail) u) :
    Menu G ds ok ⟨0,base,none⟩ [u] := by
  obtain _|⟨a,_|⟨b,_|⟨c,_|⟨_,_⟩⟩⟩⟩ := ds <;> simp at len
  let x := G.tail a
  let y := G.tail b
  let z := G.tail c
  have boundary : [a,b,c].map G.tail = [x,y,z] := rfl
  refine ⟨⟨rfl,on,fun _ h => by cases h⟩,by simp [hub],by simp,?_,?_⟩
  · intro v mem
    rw [List.mem_singleton.mp mem]
    exact good
  · intro right proper _
    have distinct (p : Palette n) (h : ProperOn G ([a,b,c].map G.tail) p) :
        p x ≠ p y ∧ p y ≠ p z ∧ p z ≠ p x := by
      have arcs := proper_arcs cy h
      rw [boundary_arcs cy boundary] at arcs
      exact ⟨arcs (x,y) (by simp [chain]),arcs (y,z) (by simp [chain]),arcs (z,x) (by simp [chain])⟩
    obtain ⟨xy,yz,zx⟩ := distinct u paint
    obtain ⟨xy',yz',zx'⟩ := distinct right proper
    let pairs := [(u x,right x),(u y,right y),(u z,right z)]
    have consistent (a b : Color × Color) (ha : a ∈ pairs) (hb : b ∈ pairs) :
        a.1 = b.1 ↔ a.2 = b.2 := by
      simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at ha hb
      rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
        simp [xy,yz,zx,Ne.symm xy,Ne.symm yz,Ne.symm zx,xy',yz',zx',Ne.symm xy',Ne.symm yz',Ne.symm zx']
    obtain ⟨f,perm,agree⟩ := Four.extend pairs (fun a ha b hb => consistent a b ha hb)
    refine ⟨u,List.mem_cons_self,f,perm,?_⟩
    rw [boundary]
    intro p hp
    have mem : (u p,right p) ∈ pairs := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl <;> simp [pairs]
    exact agree (u p,right p) mem

theorem square_menu_certified (cy : G.Cycle ds) (free : G.Chordless ds) {a b d g}
    (boundary : ds.map G.tail = [a,b,d,g]) {paint alt : W → Color}
    (hc : Coloring H paint) (hd : Coloring H alt)
    (lift : ∀ u, Coloring H u → ok (u ∘ read))
    (j : Four.Diagonal) (m : Four.Mode) (coverage : Four.covers (read a) (read b) (read d) (read g) paint alt j m) :
    Menu G ds ok (square a b d g j m) [paint ∘ read,alt ∘ read] := by
  obtain ⟨valid,fan,accepts⟩ := square_spec cy free boundary j m
  refine ⟨valid,by simp [fan],by simp,?_,?_⟩
  · intro u hu
    rcases List.mem_cons.mp hu with rfl|rest
    · exact lift _ hc
    · rw [List.mem_singleton.mp rest]
      exact lift _ hd
  · intro right h allow
    have arc := proper_arcs cy h
    rw [boundary_arcs cy boundary] at arc
    have proper : Four.Proper (right a) (right b) (right d) (right g) :=
      ⟨arc (a,b) (by simp [chain]),arc (b,d) (by simp [chain]),
        arc (d,g) (by simp [chain]),arc (g,a) (by simp [chain])⟩
    obtain ⟨u,f,mem,perm,_,x,y,z,w⟩ := coverage.extend hc hd proper (accepts right allow)
    refine ⟨u ∘ read,?_,f,perm,?_⟩
    · rcases mem with rfl|rfl <;> simp
    · rw [boundary]
      intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl <;> assumption

theorem pentagon_menu_certified (cy : G.Cycle ds) (free : G.Chordless ds)
    {r s : Five.Ring (Fin (n+1))} (boundary : ds.map G.tail = r.vertices)
    (disk : (transport read r).Disk H)
    (lift : ∀ u, Coloring H u → ok (u ∘ read))
    {l : List (W → Color)} (size : l.length ≤ 7) (legal : ∀ u ∈ l, Coloring H u)
    (shift : Five.Shift r s) (mode : Five.Mode) (cov : Five.Covers (transport read s) l mode) :
    Menu G ds ok (pentagon s mode) (l.map (· ∘ read)) := by
  obtain ⟨valid,accepts⟩ := pentagon_spec cy free boundary shift mode
  have slide : Five.Shift (transport read r) (transport read s) := by
    rcases shift with rfl|rfl|rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (.inl rfl)))
    · exact .inr (.inr (.inr (.inr rfl)))
  refine ⟨valid,fun _ => by simpa [Five.Ring.vertices] using congrArg List.length boundary,
    by simpa using size,?_,?_⟩
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
    exact lift _ (legal _ hx)
  · intro right h allow
    have arc := proper_arcs cy h
    rw [boundary_arcs cy boundary] at arc
    have base : Five.Proper (right ∘ r.atPos) :=
      ⟨arc (r.a,r.b) (by simp [chain]),arc (r.b,r.c) (by simp [chain]),
        arc (r.c,r.d) (by simp [chain]),arc (r.d,r.e) (by simp [chain]),arc (r.e,r.a) (by simp [chain])⟩
    have proper : Five.Proper (right ∘ s.atPos) := by
      rcases shift with rfl|rfl|rfl|rfl|rfl <;>
        simp [Five.Proper,Five.Ring.atPos,Five.Ring.rot] at base ⊢ <;> grind
    obtain ⟨d,hd,code⟩ := cov _ proper ((accepts right).mp allow)
    obtain ⟨f,perm,_,align⟩ := align_fin _ (transport read s).atPos (legal d hd)
      (Five.same_partition proper ((slide.disk disk).proper (legal d hd)) code.symm)
    refine ⟨_,List.mem_map_of_mem (f:=fun z => z ∘ read) hd,f,perm,?_⟩
    intro x hx
    rw [boundary,← shift.invariant] at hx
    obtain ⟨i,rfl⟩ := Five.Ring.index hx
    exact (congrArg (fun z => f (d z)) (at_transport s i).symm).trans (align i)

end DFlat.Plane.Rotation.Laminar.CellModes
