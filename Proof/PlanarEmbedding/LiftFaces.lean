module

public import TreeGaps

/-! Extend a glued port-word labeling to every directed edge of a
connected nontrivial tree expansion. The local vertex rotations are the
ones recovered by `DFlat.Ram.localOrder`. -/

@[expose] public section
namespace DFlat.Ram.PortEuler
open GraphMinor.LRPlanarity GraphMinor.LRPlanarity.ContourWord

variable {n : ℕ} {T : Forest n} {G : SimpleGraph (Fin n)} {order : ContourOrder n}
  {r v u : Fin n}

noncomputable def position (T : Forest n) (order : ContourOrder n) (v u : Fin n) :=
  if T.parent v = some u then finish T order v
  else if T.parent u = some v then start T order u
  else if T.depth u < T.depth v then (contourWord T order).idxOf ⟨(v,u),true⟩
  else (contourWord T order).idxOf ⟨(u,v),false⟩

noncomputable def label (Y : Label T G (contourWord T order)) (v u : Fin n) := Y.val (position T order v u)

variable (dfs : T.IsDFS G) (ok : ValidContourOrder T G order) (one : roots T = [r])

private theorem back_positions (dfs : T.IsDFS G) {u v : Fin n} (b : T.BackEdge G (u,v)) :
    position T order u v = (contourWord T order).idxOf ⟨(u,v),true⟩ ∧
    position T order v u = (contourWord T order).idxOf ⟨(u,v),false⟩ := by
  have lt : T.depth v < T.depth u := b.2.2.1
  have n1 : T.parent u ≠ some v := b.2.2.2
  have n2 : T.parent v ≠ some u := by intro h;have := (dfs.2.1 u v h).2;omega
  simp [position,n1,n2,lt,Nat.not_lt_of_ge lt.le]

private theorem parent_positions (dfs : T.IsDFS G) (h : T.parent u = some v) :
    position T order v u = start T order u ∧ position T order u v = finish T order u := by
  have ne : T.parent v ≠ some u := by
    intro g
    have := (dfs.2.1 u v g).2
    have := (dfs.2.1 v u h).2
    omega
  simp [position,h,ne]

include dfs ok one
theorem eventEnds (Y : Label T G (contourWord T order)) {a : ContourEvent n}
    (mem : a ∈ order v) :
    let i := start T order v + before T order v a
    label Y v (neighbor a) = Y.val i ∧
    label Y (neighbor a) v = Y.val (i + (expand (subtreeWord T order) a).length) := by
  dsimp only
  unfold label
  cases a with
  | child w =>
    have pw := (mem_order_child ok).mp mem
    have ends := parent_positions (order := order) dfs pw
    rw [neighbor,ends.1,ends.2,← start_child dfs pw]
    exact ⟨rfl,rfl⟩
  | port p =>
    rw [← port_at dfs ok one mem]
    obtain ⟨good,home⟩ := (mem_order_port ok).mp mem
    obtain ⟨⟨x,y⟩,b⟩ := p
    let e : Back T G := ⟨(x,y),good⟩
    obtain ⟨pos,neg⟩ := back_positions (order := order) dfs (u := x) (v := y) good
    cases b
    · rw [portHome_target] at home
      subst v
      rw [neighbor,neg,pos]
      exact ⟨rfl,Y.property.2 e true⟩
    · rw [portHome_source] at home
      subst v
      rw [neighbor,pos,neg]
      exact ⟨rfl,Y.property.2 e false⟩

def row (Y : Label T G (contourWord T order)) (v : Fin n) (a : Bool) : List (Fin n) → Bool → Prop
  | [],b => a = b
  | x::xs,b => a = label Y v x ∧ row Y v (label Y x v) xs b

theorem localRow (Y : Label T G (contourWord T order)) (v : Fin n) :
    ∃ x, row Y v x (localOrder T order v) x := by
  let E := expand (subtreeWord T order)
  have linear (l t : List (ContourEvent n)) (h : order v = l ++ t) :
      row Y v (Y.val (start T order v + width T order l)) (t.map neighbor)
        (Y.val (finish T order v)) := by
    induction t generalizing l with
    | nil =>
      rw [List.append_nil] at h
      rw [List.map_nil,row,finish,subtreeWord_eq dfs ok v,h]
      rfl
    | cons a t ih =>
      have m : a ∈ order v := h.symm ▸ List.mem_append_right _ (.head _)
      have data := eventEnds dfs ok one Y m
      dsimp only at data
      rw [before_eq ok h] at data
      rw [List.map_cons,row]
      refine ⟨data.1.symm,?_⟩
      have step := ih (l++[a]) (by simp [h])
      have len : width T order (l++[a]) = width T order l + (E a).length := by
        simp [width,E]
      rw [len,← Nat.add_assoc] at step
      rw [data.2]
      exact step
  have tail := linear [] (order v) rfl
  change row Y v (Y.val (start T order v)) _ _ at tail
  unfold localOrder
  cases p : T.parent v with
  | some u =>
    have e := parent_positions (order := order) dfs p
    refine ⟨Y.val (finish T order v),?_,?_⟩
    · exact congrArg Y.val e.2.symm
    · rw [label,e.1]
      exact tail
  | none =>
    have mem := mem_roots.mpr p
    rw [one,List.mem_singleton] at mem
    subst v
    have eq := root_open (order := order) dfs one
    have close : Y.val (finish T order r) = Y.val (start T order r) := by
      rw [eq.1,eq.2];exact Y.property.1 _ (Nat.le_refl _)
    rw [close] at tail
    exact ⟨_,tail⟩

omit dfs ok one
private theorem row_append {Y : Label T G (contourWord T order)} {l t : List (Fin n)} {a b : Bool} :
    row Y v a (l ++ t) b ↔ ∃ i, row Y v a l i ∧ row Y v i t b := by
  induction l generalizing a with
  | nil => simp [row]
  | cons x l ih =>
    rw [List.cons_append,row,ih]
    simp only [row]
    exact ⟨fun ⟨h,i,p,q⟩ => ⟨i,⟨h,p⟩,q⟩,fun ⟨i,⟨h,p⟩,q⟩ => ⟨h,i,p,q⟩⟩

private theorem row_turn {Y : Label T G (contourWord T order)} {l : List (Fin n)} {i : Bool}
    (nd : l.Nodup) (m : u ∈ l) (h : row Y v i l i) : label Y u v = label Y v (l.formPerm u) := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem m
  obtain ⟨j,l,r⟩ := row_append.mp h
  have rotate : row Y v j ((u::b)++a) j := row_append.mpr ⟨i,r,l⟩
  have nd' := List.perm_append_comm.nodup nd
  rw [List.formPerm_eq_of_isRotated nd List.isRotated_append,List.cons_append]
  rw [List.cons_append] at rotate nd'
  generalize b ++ a = xs at *
  cases xs with
  | nil =>
    rw [row,row] at rotate
    rw [List.formPerm_singleton]
    exact rotate.2.trans rotate.1
  | cons y ys =>
    rw [List.formPerm_apply_head _ _ _ nd']
    exact rotate.2.1

abbrev FaceLabel {n : ℕ} {G : SimpleGraph (Fin n)} {T : Forest n} {order : ContourOrder n}
    (dfs : T.IsDFS G) (ok : ValidContourOrder T G order) :=
  {a : Dart G → Bool // ∀ d, a (faceStep dfs ok d) = a d}

noncomputable def liftLabel (one : roots T = [r]) (Y : Label T G (contourWord T order)) : FaceLabel dfs ok :=
  ⟨fun a => label Y a.val.1 a.val.2,by
    rintro ⟨⟨u,v⟩,h⟩
    obtain ⟨_,row⟩ := localRow dfs ok one Y v
    exact (row_turn (localOrder_nodup dfs ok v)
      ((localOrder_mem dfs ok v u).mpr h.symm) row).symm⟩

include dfs ok one
theorem lift_injective (nontrivial : Nonempty (Dart G)) :
    Function.Injective (liftLabel dfs ok one) := by
  intro Y Z same
  have all (v u : Fin n) (h : G.Adj v u) : label Y v u = label Z v u :=
    congrFun (congrArg Subtype.val same) ⟨(v,u),h⟩
  have bit (i : ℕ) (hi : i < (contourWord T order).length) : Y.val i = Z.val i := by
    let W := contourWord T order
    have p := (isPortWord dfs ok).2 W[i] |>.mp (List.getElem_mem hi)
    have pos : W.idxOf W[i] = i := (nodup_contourWord dfs ok).idxOf_getElem i hi
    generalize W[i] = evt at p pos
    obtain ⟨⟨x,y⟩,b⟩ := evt
    have e : T.BackEdge G (x,y) := p
    have atEdge := back_positions (order := order) dfs e
    cases b
    · have h := all y x e.1.symm
      unfold label at h
      rw [atEdge.2,pos] at h
      exact h
    · have h := all x y e.1
      unfold label at h
      rw [atEdge.1,pos] at h
      exact h
  have root : Y.val 0 = Z.val 0 := by
    by_cases h : 0 < (contourWord T order).length
    · exact bit _ h
    · obtain ⟨⟨⟨u,v⟩,hu⟩⟩ := nontrivial
      have e := all u v hu
      unfold label at e
      rw [Y.property.1 _ (by omega),Z.property.1 _ (by omega)] at e
      exact e
  apply Subtype.ext
  funext i
  by_cases h : i < (contourWord T order).length
  · exact bit i h
  · rw [Y.property.1 _ (by omega),Z.property.1 _ (by omega),root]

theorem lower (nontrivial : Nonempty (Dart G)) (na : Nonalternating (contourWord T order)) :
    2^(Nat.card (Back T G)+1) ≤ Nat.card (FaceLabel dfs ok) := by
  classical
  rw [← card_labels (isPortWord dfs ok) na]
  exact Nat.card_le_card_of_injective _ (lift_injective dfs ok one nontrivial)

end DFlat.Ram.PortEuler
