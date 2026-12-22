import DFlat.Orientation.Model

/-! A cut yields at least two different transitions from internal to
external neighbors in the cyclic row. This finite check bounds the
number of such rows and the number of exterior labels on them. -/

namespace DFlat.CutVertex
open Trace Structure Orientation

def rim (g : Patch) (rs : Rows) (a : Nat) :=
  (row g rs a).filter fun y => y < g.ring

def gaps (g : Patch) (rs : Rows) (a : Nat) :=
  (Rules.turns (row g rs a)).filter fun p => g.ring ≤ p.1 && p.2 < g.ring

def marked (g : Patch) (rs : Rows) :=
  (vertices g).filter fun a => 2 ≤ (gaps g rs a).length

def verified (g : Patch) (rs : Rows) : Bool :=
  let found := marked g rs
  found.length ≤ 1 && found.all (fun i => (rim g rs i).length == 2)

def test : List Patch → List Rows → Bool
  | [],[] => true
  | g::gs,r::rs => verified g r && test gs rs
  | _,_ => false

structure All (gs : List Patch) (rs : List Rows) : Prop where
  length : gs.length = rs.length
  one : ∀ i (hg : i < gs.length) (hr : i < rs.length), verified gs[i] rs[i] = true

variable {gs gs' : List Patch} {rs rs' : List Rows}

theorem sound (h : test gs rs = true) : All gs rs := by
  induction gs generalizing rs with
  | nil => cases rs with
    | nil => exact ⟨rfl,by simp⟩
    | cons => contradiction
  | cons g gs ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      rw [test,Bool.and_eq_true] at h
      have other := ih h.2
      refine ⟨by simp [other.length],?_⟩
      intro i hg hr
      cases i
      · exact h.1
      · exact other.one _ (Nat.lt_of_succ_lt_succ hg) (Nat.lt_of_succ_lt_succ hr)

theorem append (a : All gs rs) (b : All gs' rs') : All (gs++gs') (rs++rs') := by
  refine ⟨by simp [a.length,b.length],?_⟩
  intro i hg hr
  by_cases h : i < gs.length
  · rw [List.getElem_append_left h,List.getElem_append_left (by rw [← a.length]; exact h)]
    exact a.one _ _ _
  · have eq := a.length
    rw [List.getElem_append_right (by omega),List.getElem_append_right (by rw [← a.length];omega)]
    simpa only [a.length] using b.one (i-gs.length) (by rw [List.length_append] at hg;omega)
      (by rw [List.length_append] at hr; rw [a.length];omega)

end DFlat.CutVertex
