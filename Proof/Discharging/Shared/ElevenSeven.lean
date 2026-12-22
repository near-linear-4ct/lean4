import ElevenCases
import DFlat.Cartwheel.SevenTotal

namespace DFlat.Structure
open Plane Rules Rules.Wheel Rules.Rotation Cartwheel
namespace Diamonds
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def faces : Triples := [(0,1,2),(2,0,1),(1,2,0),(0,2,3),(3,0,2),(2,3,0)]

private def mark (i : Fin 8202) : Stamp := ⟨i,standard i,[3,2,1,0]⟩

private theorem first : Wheel.check (catalogue 0) (start 0) (rest 0) (mark 0)
    [5,5,5,5] faces = true := by decide +kernel
private theorem second : Wheel.check (catalogue 1) (start 1) (rest 1) (mark 1)
    [5,5,6,5] faces = true := by decide +kernel

variable {n e f : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}
    {x : Fin (n+1)}

theorem no_diamond (t : G.Triangulated) (no : ¬found G (t.graph.Ball x 2)) :
    Seven.NoDiamond t x := by
  intro m a b c xm dm p q da lo hi dc
  let v : Nat → Fin (n+1)
    | 0 => m
    | 1 => a
    | 2 => b
    | _ => c
  let k := t.graph.degree b
  have need : ∃ i, Wheel.check (catalogue i) (start i) (rest i) (mark i)
      [5,5,k,5] faces = true := by
    have or : k = 5 ∨ k = 6 := by unfold k; omega
    rcases or with e|e
    · rw [e]; exact ⟨0,first⟩
    · rw [e]; exact ⟨1,second⟩
  obtain ⟨i,hit⟩ := need
  have ball (j : Nat) (hj : j < 4) : t.graph.Ball x 2 (v j) := by
    have near {z} (e : G.H m z) (low : t.graph.degree z ≤ 8) : t.graph.Ball x 2 z := by
      exact ⟨.step (.step (.self 0) (.inl rfl) ((t.adjacency _ _).mpr xm))
        (.inr (by omega)) ((t.adjacency _ _).mpr e),.inr low⟩
    match j with
    | 0 => exact ⟨.step (.self 1) (.inl rfl) ((t.adjacency _ _).mpr xm),.inr (by change t.graph.degree m ≤ 8; omega)⟩
    | 1 => exact near (z:=a) p.edge (by omega)
    | 2 => exact near (z:=b) q.edge (by omega)
    | 3 => exact near (z:=c) q.again.choose_spec.edge (by omega)
    | j+4 => omega
  have model : Model t x v [5,5,k,5] faces := by
    refine ⟨?_,fun j hj => (ball j hj).1.near,?_⟩
    · intro j d he
      have h : j < 4 := (List.getElem?_eq_some_iff.mp he).choose
      match j with
      | 0 => simpa [v,dm] using (show 5 = d from Option.some.inj he)
      | 1 => simpa [v,da] using (show 5 = d from Option.some.inj he)
      | 2 => exact Option.some.inj he
      | 3 => simpa [v,dc] using (show 5 = d from Option.some.inj he)
      | j+4 => omega
    · intro z hz
      simp only [faces,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
      · exact p
      · exact p.rotate t
      · exact (p.rotate t).rotate t
      · exact q
      · exact q.rotate t
      · exact (q.rotate t).rotate t
  obtain ⟨w,al,within⟩ := Wheel.realizeOn (m := mark i) model hit (P:=t.graph.Ball x 2) ball
  have check := (Bool.and_eq_true_iff.mp hit).1
  have sub (y) (h : Plane.Rotation.interior (catalogue i) w y) : t.graph.Ball x 2 y := by
    obtain ⟨z,l,r,rfl⟩ := h
    exact within z ⟨l,r⟩
  apply no
  by_cases h : ShortIn (catalogue i) G w
  · obtain ⟨ds,obs,short,incl⟩ := h
    refine ⟨.inl ds,.inl ⟨obs,short⟩,?_,fun u hm => sub u (incl u hm)⟩
    have sz := obs.1.length
    cases ds with
    | nil => simp at sz
    | cons d ds => exact ⟨G.tail d,by simp [support]⟩
  have imm := al.immersion check
  have app : Appears G i w := ⟨imm.embed t h (catalogue_properties i).diameter,
    imm.toStars,fun _ => al.neighbor check,al.direction check (catalogue_belt i)⟩
  have z := (catalogue_belt i).linked _
    (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  exact ⟨.inr (i,w),.inr app,⟨_,(start i).1,z.1.1,z.1.2,rfl⟩,sub⟩
end Diamonds

theorem eleven_seven {n e f : Nat} {G : Plane.Rotation n e f} (t : G.Triangulated)
    {x : Fin (n+1)} {v : Nat → Fin (n+1)}
    (deg : t.graph.degree x = 11) (pos : 0 ≤ t.graph.finalCharge (phi t) x)
    (h : Arranged t x v) (mem : WordAt t v ∈ deep11)
    (w : ∃ i ∈ rim 11, t.graph.degree (v i) = 7 ∧ phi t (v i) x = 5) :
    found G (t.graph.Ball x 2) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨i,m,d,e⟩ := w
  exact Seven.impossible h deg (bounded_at t (by omega) no) pos mem
    (fun _ _ eq => equal_five t no eq) (Diamonds.no_diamond t no) m d e

#print axioms eleven_seven
end DFlat.Structure
