import RamDispatch
import RamVoteAll

/-! A batch of rings is stored in array 403, with stride 40.
The tag and boundary length occupy the first two words. Ring labels
are read before the optional interior labels. -/
namespace DFlat.Ram.Batch
open Simultaneous Physical Physical.KempeGraph GraphMinor.Compute Outside
variable {N M K : ℕ} {H : Fin N → Fin N → Prop} {c : Fin N → Color}
  {s : State} {T : Tags H c} {ids : Fin M → Fin K} {border : Fin M → List (Fin N)}
  {tests : Fin K → List Color → Bool}

structure Rows (s : State) (ids : Fin M → Fin K) (border : Fin M → List (Fin N)) : Prop where
  idAt : ∀ i : Fin M, (s.arrs 403)[40*i.val]? = some (ids i).val
  lenAt : ∀ i : Fin M, (s.arrs 403)[40*i.val+1]? = some (border i).length
  vertex : ∀ i, ∀ j : Fin (border i).length,
    (s.arrs 403)[40*i.val+2+j.val]? = some (border i)[j.val].val

structure Input (T : Tags H c) (ids : Fin M → Fin K) (border : Fin M → List (Fin N))
    (s : State) : Prop where
  rows : Rows s ids border
  count : s.regs 455 = M
  order : s.regs 30 = N
  color : ∀ x : Fin N, (s.arrs 401)[x.val]? = some (c x).val
  label : ∀ t (x : Fin N), (s.arrs (tagArray t))[x.val]? = some (T.label t x)
  bound : ∀ t x, T.label t x < N

theorem Input.keep {u : State} (p : Input T ids border s)
    (ar : ∀ i : ℕ, i < 450 → u.arrs i = s.arrs i) (order : u.regs 30 = s.regs 30)
    (num : u.regs 455 = s.regs 455) : Input T ids border u := by
  refine ⟨?_,num.trans p.count,order.trans p.order,?_,?_,p.bound⟩
  · exact ⟨fun i => by rw [ar 403 (by decide)];exact p.rows.idAt i,
      fun i => by rw [ar 403 (by decide)];exact p.rows.lenAt i,
      fun i j => by rw [ar 403 (by decide)];exact p.rows.vertex i j⟩
  · rw [ar 401 (by decide)];exact p.color
  · intro t x
    have lt : tagArray t < 450 := by change 413+t.val < 450;omega
    rw [ar _ lt];exact p.label _ _

def Can (H : Fin N → Fin N → Prop) (c : Fin N → Color)
    (ids : Fin M → Fin K) (border : Fin M → List (Fin N))
    (tests : Fin K → List Color → Bool) :=
  ∀ i, ∃ d, Kempe H c d ∧ tests (ids i) ((border i).map d) = true

def Requests (T : Tags H c) (ids : Fin M → Fin K) (border : Fin M → List (Fin N))
    (tests : Fin K → List Color → Bool) (q : Fin M → Request) :=
  ∀ i, FirstPattern.request T (border i) (tests (ids i)) = some (q i) ∧
    (q i).scope = tagsOn T (border i) (q i).partition ∧
    passes T (border i) (tests (ids i)) (q i) = true

theorem prepare (T : Tags H c) (can : Can H c ids border tests)
    (len : ∀ i, (border i).length ≤ 18) (limit : ∀ t x, T.label t x < N) :
    ∃ q : Fin M → Request, Requests T ids border tests q ∧ Vote.Valid N q := by
  have each (i) : ∃ r : Request,
      FirstPattern.request T (border i) (tests (ids i)) = some r ∧
      r.scope = tagsOn T (border i) r.partition ∧
      passes T (border i) (tests (ids i)) r = true ∧ r.scope.length ≤ 18 := by
    obtain ⟨p,_,_,eq,_,scope,n,ok,_⟩ :=
      FirstPattern.request_spec T _ _ (len i) (can i)
    exact ⟨_,eq,scope,ok,n⟩
  choose q eq labels ok short using each
  refine ⟨q,fun i => ⟨eq i,labels i,ok i⟩,short,?_,?_⟩
  · intro i x hx
    rw [labels i,tagsOn,mem_distinct] at hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
    exact limit _ _
  · intro i
    rw [labels i]
    exact nodup_distinct _

#print axioms prepare
end DFlat.Ram.Batch
