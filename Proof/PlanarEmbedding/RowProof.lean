module

public import WireRow

/-! The streaming writer closes exactly the prescribed cycles.
The same code handles one-element rows and absent dummy rows. -/

@[expose] public section
namespace DFlat.Ram.Flex

variable {x a b : Token} {p t : List Token} {o : Links} {M : ℕ}

theorem last_mem (a : Token) (p : List Token) : last a p ∈ a::p := by
  induction p generalizing a with
  | nil => exact .head _
  | cons x p ih => exact .tail _ (ih x)

theorem pair_other (h : x ∉ a::p) :
    pair o a p x = o x ∧ x ≠ last a p := by
  refine ⟨?_,fun e => h (e.symm ▸ last_mem a p)⟩
  induction p generalizing o a with
  | nil => rfl
  | cons b p ih =>
    rw [List.mem_cons,not_or] at h
    rw [pair,ih h.2,assign,ite_eq_right h.1]

theorem close_other (a : Token) (outside : a ≠ dummy M) (h : a ∉ p) :
    closeRow M o p a = o a := by
  obtain ⟨eq,ne⟩ := pair_other (o := o) (x := a) (a := dummy M) (p := p)
    (fun m => (List.mem_cons.mp m).elim outside h)
  rw [closeRow,assign,ite_eq_right ne,eq]

theorem first_link (x : Token) (t : List Token) (miss : dummy M ∉ x::t) :
    pair o (dummy M) (x::t) (dummy M) = Token.id x := by
  rw [pair,(pair_other miss).1,assign,ite_eq_left rfl]

private theorem preceding {a b : Token} (m : (p++a::b::t).Nodup) :
    a ∉ b::t := (List.nodup_cons.mp (List.nodup_append.mp m).2.1).1

theorem closedCycle (l : List Token) (nd : l.Nodup) (miss : dummy M ∉ l)
    (x : Token) (h : x ∈ l) : closeRow M o l x = Token.id (l.formPerm x) := by
  obtain ⟨p,t,rfl⟩ := List.append_of_mem h
  have nd' := List.perm_append_comm.nodup nd
  rw [List.formPerm_eq_of_isRotated nd List.isRotated_append,List.cons_append]
  rw [List.cons_append] at nd'
  cases t with
  | cons y t =>
    rw [List.cons_append] at nd' ⊢
    rw [List.formPerm_apply_head _ _ _ nd',closeRow]
    have ne := preceding nd
    dsimp only
    rw [pair_append,last_append,pair,pair,last,last]
    rw [assign,ite_eq_right (pair_other (o := o) ne).2,(pair_other ne).1]
    simp [assign]
  | nil =>
    rw [List.nil_append] at nd' ⊢
    have fin : last (dummy M) (p++[x]) = x := by rw [last_append,last,last]
    rw [closeRow]
    dsimp only
    rw [fin,assign,ite_eq_left rfl]
    cases p with
    | nil =>
      rw [List.nil_append,List.formPerm_singleton]
      exact first_link _ _ miss
    | cons y t =>
      rw [List.formPerm_apply_head _ _ _ nd',List.cons_append]
      exact first_link _ _ miss

theorem map_successor {V : Type} [DecidableEq V] (f : Token → V) (l : List Token)
    (nd : l.Nodup) (img : (l.map f).Nodup) (m : x ∈ l) :
    f (l.formPerm x) = (l.map f).formPerm (f x) := by
  obtain ⟨p,t,rfl⟩ := List.append_of_mem m
  rw [List.map_append] at img
  have nd' := List.perm_append_comm.nodup nd
  have img' := List.perm_append_comm.nodup img
  rw [List.map_append,List.formPerm_eq_of_isRotated nd List.isRotated_append,
    List.formPerm_eq_of_isRotated img List.isRotated_append,← List.map_append,List.cons_append]
  rw [← List.map_append,List.cons_append] at img'
  rw [List.cons_append] at nd'
  generalize t++p = l at nd' img' ⊢
  cases l with
  | nil => simp
  | cons y ys =>
    simp only [List.map_cons] at img' ⊢
    rw [List.formPerm_apply_head _ _ _ nd',List.formPerm_apply_head _ _ _ img']

end DFlat.Ram.Flex
