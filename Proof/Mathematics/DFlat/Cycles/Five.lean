import DFlat.Cycles.FiveStep
import DFlat.Cycles.Merge

/-! Lemma 13.2 of arXiv:2603.24880v4. A 5-cycle whose initial coloring
uses three colors. Every move exchanges exactly one bichromatic component.
There are at most three successful rotations before a blocked rotation
requires up to three more moves. Four successful rotations already give
all five three-color partitions. -/
namespace DFlat.Cycles.Five
open Outside
variable {V : Type} {H : V → V → Prop} {r : Ring V} {c : V → Color}

private theorem from_start (hc : Coloring H c) (disk : r.Disk H)
    (h : code (c ∘ r.atPos) = start) :
    ∃ xs, Saved H c xs ∧ xs.length ≤ 7 ∧ Result r xs := by
  have s₀ : Saved H c [c] := .start hc
  have p₀ : Have r [c] start := ⟨c,List.mem_cons_self,h⟩
  rcases advance s₀ List.mem_cons_self h disk with ⟨xs,hs,n,out⟩|⟨x,s₁,hx⟩
  · exact ⟨xs,hs,by simp at n; omega,out⟩
  have p₁ : Have r.rot [x,c] start := ⟨x,List.mem_cons_self,hx⟩
  rcases advance s₁ List.mem_cons_self hx disk.rot with ⟨xs,hs,n,out⟩|⟨y,s₂,hy⟩
  · exact ⟨xs,hs,by simp at n; omega,out.back⟩
  have p₂ : Have r.rot.rot [y,x,c] start := ⟨y,List.mem_cons_self,hy⟩
  rcases advance s₂ List.mem_cons_self hy disk.rot.rot with ⟨xs,hs,n,out⟩|⟨z,s₃,hz⟩
  · exact ⟨xs,hs,by simp at n; omega,out.back.back⟩
  have p₃ : Have r.rot.rot.rot [z,y,x,c] start := ⟨z,List.mem_cons_self,hz⟩
  rcases advance s₃ List.mem_cons_self hz disk.rot.rot.rot with ⟨xs,hs,n,out⟩|⟨w,s₄,hw⟩
  · exact ⟨xs,hs,by simp at n; omega,out.back.back.back⟩
  have p₄ : Have r.rot.rot.rot.rot [w,z,y,x,c] start := ⟨w,List.mem_cons_self,hw⟩
  have out := Result.three p₄ p₃.push.rot p₂.push.push.rot.rot
    p₁.push.push.push.rot.rot.rot p₀.push.push.push.push.rot.rot.rot.rot
  exact ⟨_,s₄,by simp,out.back.back.back.back⟩

/-- At most six single changes. In modes single and equal, the returned
cyclic shift s puts the distinguished vertex at position zero. Colors are
compared by their partitions on the ring, so all global renamings are free. -/
theorem lemma13_2 (hc : Coloring H c) (disk : r.Disk H) (three : Three (c ∘ r.atPos)) :
    ∃ xs, Saved H c xs ∧ xs.length ≤ 7 ∧ ∃ s, Shift r s ∧ ∃ m,
      ∀ p, Proper p → Matches m p →
        ∃ d ∈ xs, ∀ i j, p i = p j ↔ d (s.atPos i) = d (s.atPos j) := by
  obtain ⟨u,sh,ready⟩ := align (disk.proper hc) three
  obtain ⟨xs,hist,size,out⟩ := from_start hc (sh.disk disk) ready
  have res : Result r xs := by
    rcases sh with rfl|rfl|rfl|rfl|rfl
    · exact out
    · exact out.back
    · exact out.back.back
    · exact out.back.back.back
    · exact out.back.back.back.back
  exact ⟨xs,hist,size,res.outputs hist disk⟩

/-- Any proper exterior boundary coloring accepted by the chosen mode
is realized *exactly* after a palette permutation of one saved coloring. -/
theorem reduce_disk (hc : Coloring H c) (disk : r.Disk H) (three : Three (c ∘ r.atPos)) :
    ∃ xs, Saved H c xs ∧ xs.length ≤ 7 ∧ ∃ s, Shift r s ∧ ∃ m,
      ∀ p, Proper p → Matches m p → ∃ d ∈ xs, ∃ f, Permutes f ∧
        Coloring H (f ∘ d) ∧ ∀ i, f (d (s.atPos i)) = p i := by
  obtain ⟨xs,hist,le,s,sh,m,coverage⟩ := lemma13_2 hc disk three
  refine ⟨xs,hist,le,s,sh,m,?_⟩
  intro p hp ok
  obtain ⟨d,hd,h⟩ := coverage p hp ok
  exact ⟨d,hd,align_fin p s.atPos (hist.proper _ hd) h⟩

theorem Shift.invariant {s : Ring V} (h : Shift r s) (v : V) :
    v ∈ s.vertices ↔ v ∈ r.vertices := by
  rcases h with rfl|rfl|rfl|rfl|rfl <;> simp [Ring.vertices,Ring.rot] <;> grind

theorem Ring.index {v : V} (h : v ∈ r.vertices) : ∃ i, r.atPos i = v := by
  simp only [vertices,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩

open Plane

/-- Glue over a 5-cycle. Every choice accepted by the reduction extends
without changing any color of the exterior. -/
theorem reduce_sides {n e f} {G : Rotation n e f} {ds : List (Dart e)}
    (sides : G.Sides ds) {r : Ring (Fin (n+1))} (boundary : ds.map G.tail = r.vertices)
    {c : Fin (n+1) → Color} (hc : Coloring (sides.restrict true) c)
    (disk : r.Disk (sides.restrict true)) (three : Three (c ∘ r.atPos)) :
    ∃ xs, Saved (sides.restrict true) c xs ∧ xs.length ≤ 7 ∧ ∃ s, Shift r s ∧ ∃ m,
      ∀ right, Coloring (sides.restrict false) right → Matches m (right ∘ s.atPos) →
        ∃ d ∈ xs, ∃ full, Coloring G.H full ∧
          (∀ v, sides.region false v → full v = right v) ∧
          ∃ f, Permutes f ∧ ∀ v, sides.region true v → full v = f (d v) := by
  obtain ⟨xs,hist,le,s,sh,m,cov⟩ := lemma13_2 hc disk three
  refine ⟨xs,hist,le,s,sh,m,?_⟩
  intro right good ok
  have transfer {x y} (h : sides.restrict true x y)
      (hx : x ∈ s.vertices) (hy : y ∈ s.vertices) : right x ≠ right y := by
    rw [sh.invariant,← boundary] at hx hy
    exact good x y ⟨h.1,.inl hx,.inl hy⟩
  have proper : Proper (right ∘ s.atPos) := by
    have he := (sh.disk disk).1
    change right s.a ≠ right s.b ∧ right s.b ≠ right s.c ∧ right s.c ≠ right s.d ∧
      right s.d ≠ right s.e ∧ right s.e ≠ right s.a
    refine ⟨transfer (he (s.a,s.b) ?_) ?_ ?_,transfer (he (s.b,s.c) ?_) ?_ ?_,
      transfer (he (s.c,s.d) ?_) ?_ ?_,transfer (he (s.d,s.e) ?_) ?_ ?_,
      transfer (he (s.e,s.a) ?_) ?_ ?_⟩ <;> simp [Ring.vertices,Ring.arcs,chain]
  obtain ⟨d,hd,agree⟩ := cov _ proper ok
  refine ⟨d,hd,sides.glue (hist.proper d hd) good ?_⟩
  intro i hi j hj
  rw [boundary,← sh.invariant] at hi hj
  obtain ⟨a,rfl⟩ := Ring.index hi
  obtain ⟨b,rfl⟩ := Ring.index hj
  exact agree a b

end DFlat.Cycles.Five
