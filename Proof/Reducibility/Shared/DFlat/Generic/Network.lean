import DFlat.Generic.Shape
namespace DFlat.Slice
open Probe Trace

private theorem undo {gap mask : Nat} (h : mask &&& (mask <<< gap) = 0) (p : Nat) :
    fromLayer (fromLayer p (gap,mask)) (gap,mask) = p := by
  have hd (q) (hq : (mask <<< gap).testBit q = true) : mask.testBit q = false := by
    have e := congrArg (fun x : Nat => x.testBit q) h
    simpa [hq] using e
  unfold fromLayer
  by_cases hp : mask.testBit p = true
  · have hq : (mask <<< gap).testBit (gap+p) = true := by
      simp [Nat.testBit_shiftLeft,hp]
    simp [hp,hd _ hq,hq]
  by_cases hq : (mask <<< gap).testBit p = true
  · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hq
    simp [hp,hq.2,Nat.testBit_shiftLeft,hq.1,Nat.add_sub_of_le hq.1]
  · simp [hp,hq]

theorem reverse_source {net : List Layer} (hn : disjoint net = true) (p : Nat) :
    source net.reverse (source net p) = p := by
  induction net with
  | nil => rfl
  | cons a tail ih =>
    obtain ⟨gap,mask⟩ := a
    simp only [disjoint,List.all_cons,Bool.and_eq_true,beq_iff_eq] at hn
    simp only [List.reverse_cons,source,List.foldr_append,List.foldr_cons,List.foldr_nil,
      undo hn.1]
    exact ih hn.2

theorem source_reverse {net : List Layer} (hn : disjoint net = true) (p : Nat) :
    source net (source net.reverse p) = p := by
  have hr : disjoint net.reverse = true := by simpa [disjoint] using hn
  simpa using reverse_source hr p

def transport (net : List Layer) (cs : Planes) : Planes :=
  cs.map fun c => (net.foldl exchange c.1,net.foldl exchange c.2)

theorem transported {net : List Layer} (hn : disjoint net = true) (cs : Planes) (p : Nat) :
    read (transport net cs) p = read cs (source net p) := by
  simp [read,transport,List.map_map,Function.comp_def,digit,network_read hn]

/-- 01 → 10 → 11 → 01. Check two Boolean columns per coordinate. -/
def checkCycle (dom : Nat) (net : List Layer) (cs : Planes) :=
  net.foldl exchange dom == dom &&
  cs.all fun (hi,lo) => agrees dom (hi ||| lo) dom &&
    agrees dom (net.foldl exchange hi) lo &&
    agrees dom (net.foldl exchange lo) (hi ^^^ lo)

variable {dom p : Nat} {net : List Layer} {cs : Planes}

theorem cycle_prev (hn : disjoint net = true) (h : checkCycle dom net cs = true)
    (hp : dom.testBit p = true) :
    read cs p = rotate (read cs (source net p)) ∧
    read cs (source net p) = rotate (rotate (read cs p)) := by
  rw [checkCycle,Bool.and_eq_true,List.all_eq_true] at h
  simp only [read,rotate,List.map_map,Function.comp_def]
  suffices ∀ c ∈ cs, digit p c = digit (source net p) c % 3 + 1 ∧
      digit (source net p) c = (digit p c % 3 + 1) % 3 + 1 from
    ⟨List.map_congr_left (fun c hc => (this c hc).1),
      List.map_congr_left (fun c hc => (this c hc).2)⟩
  rintro ⟨a,b⟩ hc
  have he := h.2 _ hc
  simp only [Bool.and_eq_true] at he
  have good := agrees_at he.1.1 hp
  have hi := agrees_at he.1.2 hp
  have lo := agrees_at he.2 hp
  simp only [Nat.testBit_or,Nat.testBit_xor,network_read hn,hp] at good hi lo
  simp only [digit,hi,lo]
  cases ha : a.testBit p <;> cases hb : b.testBit p <;>
    simp [ha,hb] at good ⊢

theorem cycle_next (hn : disjoint net = true) (h : checkCycle dom net cs = true)
    (hp : dom.testBit p = true) :
    read cs (source net.reverse p) = rotate (read cs p) := by
  have eq := h
  rw [checkCycle,Bool.and_eq_true,beq_iff_eq] at eq
  have hv : dom.testBit (source net.reverse p) = true := by
    have hq := network_read hn dom (source net.reverse p)
    rwa [eq.1,source_reverse hn,hp] at hq
  simpa only [source_reverse hn] using (cycle_prev hn h hv).1

end DFlat.Slice
