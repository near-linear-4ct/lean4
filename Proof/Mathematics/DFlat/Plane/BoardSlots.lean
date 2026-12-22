import DFlat.Plane.BoardOrder

/-! Numeric slots and a matching for designated fan chords. -/
namespace DFlat.Plane.Tile.Board

variable {n e f : Nat} {G : Rotation n e f} {B : Board G} {o : B.Ordering}

def vertexBase (B : Board G) (o : B.Ordering) (i : Nat) : Nat :=
  (B.vertexPrefix (o.rings.take i)).length

def edgeBase (B : Board G) (o : B.Ordering) (i : Nat) : Nat :=
  (B.edgePrefix (o.rings.take i)).length

theorem vertexBase_succ (i : Fin o.rings.length) :
    B.vertexBase o (i.val+1) = B.vertexBase o i.val + (hub (B.kind (o.rings.get i))).toNat := by
  rw [vertexBase,List.take_succ_eq_append_getElem i.isLt,B.vertexPrefix_append,List.length_append]
  simp [vertexBase]

theorem edgeBase_succ (i : Fin o.rings.length) :
    B.edgeBase o (i.val+1) = B.edgeBase o i.val + added (B.kind (o.rings.get i)) := by
  rw [edgeBase,List.take_succ_eq_append_getElem i.isLt,B.edgePrefix_append,List.length_append]
  simp [edgeBase]

theorem vertex_size (i : Nat) : B.vertexBase o i ≤ n+1+i := by
  unfold vertexBase vertexPrefix
  simp only [List.length_append,List.length_map,List.length_finRange]
  have aux (l : List (J f)) : (l.flatMap B.moreVertices).length ≤ l.length := by
    induction l with
    | nil => simp
    | cons j js ih =>
      simp only [List.flatMap_cons,List.length_append,B.moreVertices_length,List.length_cons]
      have := Bool.toNat_le (hub (B.kind j))
      omega
  have := aux (o.rings.take i)
  rw [List.length_take] at this
  omega

theorem edge_size (i : Nat) : B.edgeBase o i ≤ e+5*i := by
  unfold edgeBase edgePrefix
  simp only [List.length_append,List.length_map,List.length_finRange]
  have aux (l : List (J f)) : (l.flatMap B.moreEdges).length ≤ 5*l.length := by
    induction l with
    | nil => simp
    | cons j js ih =>
      simp only [List.flatMap_cons,List.length_append,B.moreEdges_length,List.length_cons]
      have bound := (counts (B.kind j)).2.1
      unfold added
      split <;> omega
  have := aux (o.rings.take i)
  rw [List.length_take] at this
  omega

private theorem vertex_pos : 0 < B.vertices.length := by
  have := List.length_pos_of_mem (B.inl_mem_vertices (0 : Fin (n+1)))
  exact this

theorem vertexBase_end : B.vertexBase o o.rings.length = B.vertices.length-1+1 := by
  simp [vertexBase,(B.vertex_order o).length_eq,Nat.sub_add_cancel (by have := vertex_pos (B:=B); omega : 1 ≤ B.vertices.length)]

theorem edgeBase_end : B.edgeBase o o.rings.length = B.edges.length := by
  simp [edgeBase,(B.edge_order o).length_eq]

private theorem split_at {α : Type} (l : List α) (i : Fin l.length) :
    l = l.take i.val ++ (l.get i :: l.drop (i.val+1)) := by
  change l = l.take i.val ++ ([l[i.val]] ++ l.drop (i.val+1))
  rw [← List.append_assoc,← List.take_succ_eq_append_getElem i.isLt,List.take_append_drop]

namespace OrderedFilling

variable (F : B.OrderedFilling o)

private theorem vertex_key {v : V n f} {x : Nat} (h : (B.vertexPrefix o.rings)[x]? = some v) :
    (F.vi.key v).val = x := by
  obtain ⟨hx,_⟩ := List.getElem?_eq_some_iff.mp h
  have ht : x < B.vertices.length-1+1 := by
    rw [(B.vertex_order o).length_eq] at hx
    have := vertex_pos (B:=B)
    omega
  let i : Fin (B.vertices.length-1+1) := ⟨x,ht⟩
  have eq : F.vi.read i = v := Option.some.inj ((F.vertexRead i).symm.trans h)
  exact congrArg Fin.val ((congrArg F.vi.key eq.symm).trans (F.vi.key_read i))

private theorem edge_key {a : E e f} {x : Nat} (h : (B.edgePrefix o.rings)[x]? = some a) :
    (F.ei.key a).val = x := by
  obtain ⟨hx,_⟩ := List.getElem?_eq_some_iff.mp h
  have ht : x < B.edges.length := (B.edge_order o).length_eq ▸ hx
  let i : Fin B.edges.length := ⟨x,ht⟩
  have eq : F.ei.read i = a := Option.some.inj ((F.edgeRead i).symm.trans h)
  exact congrArg Fin.val ((congrArg F.ei.key eq.symm).trans (F.ei.key_read i))

@[simp] theorem old_vertex_key (x : Fin (n+1)) : (F.vi.key (.inl x)).val = x.val := by
  apply F.vertex_key
  rw [vertexPrefix,List.getElem?_append_left (by simp [x.isLt]),List.getElem?_map]
  rw [List.getElem?_eq_getElem (by simp),List.getElem_finRange]
  rfl

@[simp] theorem old_edge_key (i : Fin e) : (F.ei.key (.inl i)).val = i.val := by
  apply F.edge_key
  rw [edgePrefix,List.getElem?_append_left (by simp [i.isLt]),List.getElem?_map]
  rw [List.getElem?_eq_getElem (by simp),List.getElem_finRange]
  rfl

theorem new_vertex_key (i : Fin o.rings.length) (star : hub (B.kind (o.rings.get i)) = true) :
    (F.vi.key (.inr (o.rings.get i))).val = B.vertexBase o i.val := by
  apply F.vertex_key
  unfold vertexBase
  conv => lhs; arg 1; arg 2; rw [split_at o.rings i]
  rw [B.vertexPrefix_append,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rw [List.flatMap_cons,moreVertices,if_pos star]
  rfl

theorem new_edge_key (i : Fin o.rings.length) {a : Nat} (h : a < added (B.kind (o.rings.get i))) :
    (F.ei.key (.inr (o.rings.get i,a))).val = B.edgeBase o i.val+a := by
  apply F.edge_key
  unfold edgeBase
  conv => lhs; arg 1; arg 2; rw [split_at o.rings i]
  rw [B.edgePrefix_append,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.flatMap_cons,List.getElem?_append_left (by simpa using h),moreEdges,List.getElem?_map]
  rw [List.getElem?_range h]
  rfl

theorem tail_code {a : A e f} (h : B.valid a.1) :
    F.result.tail (Cut.code F.ei a) = F.vi.key (B.tail a) := by
  rw [← F.vi.key_read (F.result.tail _),F.tails,Cut.arc_code _ _ ((B.mem_edges _).mpr h)]

theorem step_code {a : A e f} (h : B.valid a.1) :
    F.result.step (Cut.code F.ei a) = Cut.code F.ei (B.next a) := by
  rw [← Cut.code_arc (w:=F.ei) (d:=F.result.step _),F.successors,
    Cut.arc_code _ _ ((B.mem_edges _).mpr h)]

theorem triangle_next (j : J f) (kind : B.kind j = 0) {a : Dart e} (on : G.face a = j) :
    B.next (old a) = old (G.step a) := by
  have pos := B.position a
  have lt : B.pos a < span (B.kind (G.face a)) := by unfold span; omega
  rw [on] at pos
  rw [← B.old_at a,B.next_at lt,on]
  have step0 (k : Kind) (eq : k = 0) {p : Nat} (h : p < rim k) :
      step k p = successor k p := by
    subst k
    have test : ∀ i : Fin 3, step (0 : Kind) i = successor (0 : Kind) i := by decide
    exact test ⟨_,h⟩
  have room := (around _ _ pos.1).2.2.2
  rw [step0 _ kind pos.1,atD,ite_eq_left room,← (B.poly j).next _ pos.1,pos.2]

end OrderedFilling
end DFlat.Plane.Tile.Board
