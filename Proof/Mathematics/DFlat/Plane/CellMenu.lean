import DFlat.Plane.CellModes

/-! At most seven colorings of the current cell suffice for all
accepted boundary assignments. No descendant is recolored here. -/
namespace DFlat.Plane.Rotation.Laminar.CellModes
open Outside DFlat.Cycles Tile
variable {n e f : Nat} {G : Rotation n e f} {ds : List (Dart e)}
  {W : Type} {H : W → W → Prop} {paint : W → Color}
abbrev Palette (n : Nat) := Fin (n+1) → Color

def ProperOn (G : Rotation n e f) (xs : List (Fin (n+1))) (u : Palette n) :=
  ∀ x ∈ xs, ∀ y ∈ xs, G.H x y → u x ≠ u y

structure Menu (G : Rotation n e f) (ds : List (Dart e)) (ok : Palette n → Prop)
    (q : RingRequest (Fin (n+1))) (saved : List (Palette n)) : Prop where
  valid : q.Valid G ds
  star : hub q.kind = true → ds.length = 5
  bound : saved.length ≤ 7
  good : ∀ u ∈ saved, ok u
  cover : ∀ right, ProperOn G (ds.map G.tail) right → (q.rule (ds.map G.tail)).allows right →
    ∃ u ∈ saved, ∃ f, Permutes f ∧ ∀ x ∈ ds.map G.tail, f (u x) = right x

theorem proper_arcs (cy : G.Cycle ds) {right} (h : ProperOn G (ds.map G.tail) right) :
    ∀ a ∈ ds.map G.arc, right a.1 ≠ right a.2 := by
  intro a ha
  obtain ⟨d,mem,rfl⟩ := List.mem_map.mp ha
  exact h _ (List.mem_map_of_mem mem) _ (cy.head_on mem) ⟨d,rfl,rfl⟩

variable {ok : Palette n → Prop} {read : Fin (n+1) → W}

theorem square_menu (cy : G.Cycle ds) (free : G.Chordless ds) {a b d g}
    (boundary : ds.map G.tail = [a,b,d,g])
    (disk : DiskOrder H [(read a,read b),(read b,read d),(read d,read g),(read g,read a)])
    (edges : Edges H [(read a,read b),(read b,read d),(read d,read g),(read g,read a)])
    (hc : Coloring H paint) (lift : ∀ u, Coloring H u → ok (u ∘ read)) :
    ∃ q saved, Menu G ds ok q saved := by
  obtain ⟨i,r,j,m,_,col,_,coverage⟩ := Four.reduce_disk disk edges hc
  let alt := Four.exchange H paint i r
  obtain ⟨valid,fan,accepts⟩ := square_spec cy free boundary j m
  refine ⟨square a b d g j m,[paint ∘ read,alt ∘ read],valid,by simp [fan],by simp,?_,?_⟩
  · intro u mem
    rcases List.mem_cons.mp mem with rfl|t
    · exact lift _ hc
    · rw [List.mem_singleton.mp t]; exact lift _ col
  intro right h allow
  have arc := proper_arcs cy h
  rw [boundary_arcs cy boundary] at arc
  have proper : Four.Proper (right a) (right b) (right d) (right g) :=
    ⟨arc (a,b) (by simp [chain]),arc (b,d) (by simp [chain]),
      arc (d,g) (by simp [chain]),arc (g,a) (by simp [chain])⟩
  obtain ⟨u,f,mem,perm,_,x,y,z,w⟩ := coverage.extend hc col proper (accepts right allow)
  refine ⟨u ∘ read,?_,f,perm,?_⟩
  · rcases mem with rfl|rfl <;> simp [alt]
  · rw [boundary]
    intro p hp
    simp at hp
    rcases hp with rfl|rfl|rfl|rfl <;> assumption

def transport (read : Fin (n+1) → W) (r : Five.Ring (Fin (n+1))) : Five.Ring W :=
  ⟨read r.a,read r.b,read r.c,read r.d,read r.e⟩

theorem moved {r : Five.Ring (Fin (n+1))} {s : Five.Ring W}
    (shift : Five.Shift (transport read r) s) :
    ∃ p, Five.Shift r p ∧ s = transport read p := by
  rcases shift with rfl|rfl|rfl|rfl|rfl
  · exact ⟨r,.inl rfl,rfl⟩
  · exact ⟨r.rot,.inr (.inl rfl),rfl⟩
  · exact ⟨r.rot.rot,.inr (.inr (.inl rfl)),rfl⟩
  · exact ⟨r.rot.rot.rot,.inr (.inr (.inr (.inl rfl))),rfl⟩
  · exact ⟨r.rot.rot.rot.rot,.inr (.inr (.inr (.inr rfl))),rfl⟩

theorem at_transport (r : Five.Ring (Fin (n+1))) (i : Fin 5) :
    (transport read r).atPos i = read (r.atPos i) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 => rfl

theorem pentagon_menu (cy : G.Cycle ds) (free : G.Chordless ds)
    {r : Five.Ring (Fin (n+1))} (boundary : ds.map G.tail = r.vertices)
    (disk : (transport read r).Disk H) (hc : Coloring H paint)
    (three : Five.Three (paint ∘ (transport read r).atPos))
    (lift : ∀ u, Coloring H u → ok (u ∘ read)) :
    ∃ q saved, Menu G ds ok q saved := by
  obtain ⟨xs,hist,le,s,sh,m,cover⟩ := Five.reduce_disk hc disk three
  obtain ⟨p,shift,rfl⟩ := moved sh
  obtain ⟨valid,accepts⟩ := pentagon_spec cy free boundary shift m
  refine ⟨pentagon p m,xs.map (· ∘ read),valid,?_,by simpa using le,?_,?_⟩
  · intro _
    simpa [Five.Ring.vertices] using congrArg List.length boundary
  · intro u mem
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    exact lift _ (hist.proper x hx)
  intro right h allow
  have arc := proper_arcs cy h
  rw [boundary_arcs cy boundary] at arc
  have base : Five.Proper (right ∘ r.atPos) :=
    ⟨arc (r.a,r.b) (by simp [chain]),arc (r.b,r.c) (by simp [chain]),
      arc (r.c,r.d) (by simp [chain]),arc (r.d,r.e) (by simp [chain]),
      arc (r.e,r.a) (by simp [chain])⟩
  have proper : Five.Proper (right ∘ p.atPos) := by
    rcases shift with rfl|rfl|rfl|rfl|rfl <;>
      simp [Five.Proper,Five.Ring.atPos,Five.Ring.rot] at base ⊢ <;> grind
  obtain ⟨u,mem,f,perm,_,align⟩ := cover _ proper ((accepts right).mp allow)
  refine ⟨_,List.mem_map_of_mem (f:=fun z => z ∘ read) mem,f,perm,?_⟩
  intro x hx
  rw [boundary,← shift.invariant] at hx
  obtain ⟨i,rfl⟩ := Five.Ring.index hx
  exact (congrArg (fun z => f (u z)) (at_transport p i).symm).trans (align i)

end DFlat.Plane.Rotation.Laminar.CellModes
