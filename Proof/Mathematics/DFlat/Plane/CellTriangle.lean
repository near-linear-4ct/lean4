import DFlat.Plane.CellMenu
import DFlat.Plane.CellRim

/-! A proper triangle determines a partial bijection of the palette.
Its original coloring alone suffices for the boundary menu. -/
namespace DFlat.Plane.Rotation.Laminar.CellModes
open Outside DFlat.Cycles Tile
variable {n e f : Nat} {G : Rotation n e f} {ds ds' : List (Dart e)}
    {ok ok' : Palette n → Prop} {q : RingRequest (Fin (n+1))} {saved : List (Palette n)}

theorem Menu.mono (m : Menu G ds ok q saved) (weak : ∀ u, ok u → ok' u) :
    Menu G ds ok' q saved :=
  ⟨m.valid,m.star,m.bound,fun u h => weak u (m.good u h),m.cover⟩

/-- The menu depends on the length and vertex set of the ring. -/
theorem Menu.transport (m : Menu G ds' ok q saved) (size : ds'.length = ds.length)
    (mem : ∀ x, x ∈ ds'.map G.tail ↔ x ∈ ds.map G.tail) : Menu G ds ok q saved := by
  refine ⟨(RingRequest.valid_congr size mem).mp m.valid,fun h => size.symm.trans (m.star h),
    m.bound,m.good,?_⟩
  intro right proper allows
  have proper' : ProperOn G (ds'.map G.tail) right := fun x hx y hy =>
    proper x ((mem x).mp hx) y ((mem y).mp hy)
  have allows' := (q.allows_congr mem right).mpr allows
  obtain ⟨u,hu,p,hp,agree⟩ := m.cover right proper' allows'
  exact ⟨u,hu,p,hp,fun x hx => agree x ((mem x).mpr hx)⟩

theorem triangle_menu (cy : G.Cycle ds) (len : ds.length = 3)
    {u : Palette n} (good : ok u) (proper : ProperOn G (ds.map G.tail) u) :
    ∃ q saved, Menu G ds ok q saved := by
  obtain _|⟨a,_|⟨b,_|⟨c,_|⟨_,_⟩⟩⟩⟩ := ds <;> simp at len
  let x := G.tail a
  let y := G.tail b
  let z := G.tail c
  have boundary : [a,b,c].map G.tail = [x,y,z] := rfl
  let q : RingRequest (Fin (n+1)) := ⟨0,x,none⟩
  have valid : q.Valid G [a,b,c] :=
    ⟨rfl,List.mem_cons_self,fun _ h => by contradiction⟩
  refine ⟨q,[u],valid,?_,by simp,?_,?_⟩
  · intro h
    simp [q,hub] at h
  · intro u' h
    rw [List.mem_singleton.mp h]
    exact good
  · intro right h _
    have distinct (p : Palette n) (h : ProperOn G ([a,b,c].map G.tail) p) :
        p x ≠ p y ∧ p y ≠ p z ∧ p z ≠ p x := by
      have arcs := proper_arcs cy h
      rw [boundary_arcs cy boundary] at arcs
      exact ⟨arcs (x,y) (by simp [chain]),arcs (y,z) (by simp [chain]),arcs (z,x) (by simp [chain])⟩
    obtain ⟨xy,yz,zx⟩ := distinct u proper
    obtain ⟨xy',yz',zx'⟩ := distinct right h
    let pairs := [(u x,right x),(u y,right y),(u z,right z)]
    have same (a b : Color × Color) (ha : a ∈ pairs) (hb : b ∈ pairs) : a.1 = b.1 ↔ a.2 = b.2 := by
      simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at ha hb
      rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
        simp [xy,yz,zx,Ne.symm xy,Ne.symm yz,Ne.symm zx,xy',yz',zx',Ne.symm xy',Ne.symm yz',Ne.symm zx']
    obtain ⟨f,perm,agree⟩ := Four.extend pairs (fun a ha b hb => same a b ha hb)
    refine ⟨u,List.mem_cons_self,f,perm,?_⟩
    intro w hw
    rw [boundary] at hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact agree (u x,right x) (by simp [pairs])
    · exact agree (u y,right y) (by simp [pairs])
    · exact agree (u z,right z) (by simp [pairs])

end DFlat.Plane.Rotation.Laminar.CellModes
