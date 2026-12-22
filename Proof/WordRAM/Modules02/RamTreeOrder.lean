import RamTreeView
import RamPeelUnique
import RamPeelOrder

/-! The postorder really is a postorder of the geometric decomposition.
No edge orientation, depth, or root is given to the input machine. -/
namespace DFlat.Ram.Peel
open GraphMinor.Compute Physical Plane Plane.Rotation Plane.Rotation.Laminar
variable {n m f w : ℕ} {G : Rotation n m f} {ds : List (List (Plane.Dart m))}
  {s u : State} {obs : ∀ d ∈ ds, G.Obstructing d}

structure Ordered (G : Rotation n m f) (ds : List (List (Plane.Dart m))) (s : State) where
  rings : CycleUnpack.Tables G ds s
  labels : RingComponents.Labels G ds s
  root : Fin (n+1)
  domains : Domains n ds
  cells : List (Part n ds)
  decomposition : Decomposition G ds root domains cells
  tree : Tree (n+1) ds.length
  initial : tree.root = labels.root root
  names : Named G cells labels.root tree
  output : Status (n+1) ds.length
  memory : Memory tree output s
  all : output.output.Perm (List.finRange ds.length)
  earlier : ∀ i j : Fin output.output.length,
    tree.parent (output.output.get i) = tree.child (output.output.get j) → i.val < j.val

theorem orientations {T U : Tree (n+1) ds.length} {cs : List (Part n ds)}
    {lab : Fin (n+1) → Fin (n+1)} (t : TreeAt T s) (u : TreeAt U s)
    (root : T.root = U.root) (named : Named G cs lab T) : Named G cs lab U := by
  obtain ⟨child,parent⟩ := t.unique u root
  unfold Named at *
  rw [←root,←child,←parent]
  exact named

def orderProgram := Cmd.seq prepare peelOrderProgram

theorem ram_order (tri : G.Triangulated) (obs : ∀ d ∈ ds, G.Obstructing d)
    (free : ∀ d ∈ ds, G.Chordless d) (sep : Apart G ds)
    (tab : CycleUnpack.Tables G ds s) (order : s.regs 30 = n+1)
    (ends : Endpoints s G) (arr : Arrays s G) (width : wordSize 4 (n+1) ≤ w) :
    ∃ t k, Exec w orderProgram s t k ∧ k ≤ 6560*(n+1) ∧
      t.regs 30 = n+1 ∧ Endpoints t G ∧ Arrays t G ∧
      (∀ i : ℕ, 619 < i → t.arrs i = s.arrs i) ∧ Nonempty (Ordered G ds t) := by
  have count := CycleUnpack.cycle_count_le obs sep
  have wide := Nat.lt_of_lt_of_le (pow_lt_two_pow_wordSize (by decide : 1 ≤ 4) (n+1))
    (Nat.pow_le_pow_right (by decide) width)
  have N := tri.order
  have sq : (n+1)^2 ≤ (n+1+2)^2 := Nat.pow_le_pow_left (by omega) 2
  have b1 : 36 ≤ (n+1+2)^2 := Nat.pow_le_pow_left (by omega : 6 ≤ n+1+2) 2
  have b2 : (ds.length + 1)^2 ≤ (n+1+2)^2 := Nat.pow_le_pow_left (by omega) 2
  have b3 : n+1+2 ≤ (n+1+2)^2 := Nat.le_self_pow (by decide) _
  have b4 := Nat.mul_le_mul_right ((n+1+2)^2) b1
  rw [show 4 = 2+2 from rfl,Nat.pow_add] at wide
  have edges := tri.size_exact
  obtain ⟨u,k,go,tm,size,en,ar,old,⟨view⟩⟩ :=
    ram_prepare (obs:=obs) tri free sep tab order ends arr width (by omega)
  obtain ⟨v,j,root,T,p,run,time,⟨x,off,choice,_⟩,rt,⟨orient⟩,mem,all,post,keep,regs⟩ :=
    ram_peel_order view.labels.root (offRings G ds) size view.rings.count
      (flags view.rings (by omega : ds.length < 2^w)) (fun i _ => view.labels.atLabel i)
      (root_exists tri ds obs sep) (view.rooted tri free sep) (by omega)
  have low (i : ℕ) (lim : i ≤ 609) : v.arrs i = u.arrs i :=
    keep i (by omega : i ≠ 610) (by omega : i ≠ 611) (by omega : i ≠ 612)
      (by omega : i ≠ 613) (by omega : i ≠ 614) (by omega : i ≠ 615)
  have reg (i : ℕ) (lim : i ≤ 609) : v.regs i = u.regs i :=
    regs _ (.inl (Nat.lt_succ_of_le lim))
  have tables := transport view.rings (reg 600 (by decide)) (low 600 (by decide))
    (low 601 (by decide)) (low 602 (by decide))
  let labels : RingComponents.Labels G ds v :=
    ⟨view.labels.root,fun i => by rw [low 603 (by decide)];exact view.labels.atLabel i,view.labels.component⟩
  obtain ⟨D,cs,dec⟩ := decompose_at tri obs free sep off
  obtain ⟨U,eq,_,_,named,⟨witness⟩⟩ := tree_named dec tri obs free sep view.labels _ view.incidence
  have same : T.root = view.labels.root x := rt.trans choice
  have link := orientations witness orient (eq.trans same.symm) named
  refine ⟨_,_,go.seq run,by omega,(reg _ (by decide)).trans size,
    ⟨(reg _ (by decide)).trans en.1,?_⟩,?_,?_,
    ⟨tables,labels,x,D,cs,dec,T,same,link,p,mem,all,post⟩⟩
  · intro i;rw [low _ (by split <;> decide)];exact en.2 i
  · intro i;rw [low 220 (by decide),low 221 (by decide)];exact ar i
  · intro i hi
    exact (keep i (by omega : i ≠ 610) (by omega : i ≠ 611) (by omega : i ≠ 612)
      (by omega : i ≠ 613) (by omega : i ≠ 614) (by omega : i ≠ 615)).trans (old i (by omega))

#print axioms ram_order
end DFlat.Ram.Peel
