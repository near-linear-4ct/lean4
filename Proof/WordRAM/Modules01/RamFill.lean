import RamFinite
import DFlat.Simultaneous.Fill

/-! A fixed catalogue chooses a patch by the stored record id and tests
its boundary coloring. Successful leaves write only the interior colors
and active bits; unsuccessful leaves only set a status word. -/
namespace DFlat.Ram.Fill
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam DFlat.Ram.Probe
open Outside Trace Simultaneous
variable {K : ℕ} {g : Fin K → Patch}

structure View (g : Fin K → Patch) where
  s : State
  w : ℕ
  N : ℕ
  record : ℕ
  id : Fin K
  address : ℕ → ℕ
  color : ℕ → Color
  fit : N+K+40*record+40 < 2^w
  cursor : s.regs 481 = record
  id_at : (s.arrs 403)[40*record]? = some id.val
  length_at : (s.arrs 403)[40*record+1]? = some (g id).ring
  vertex_at : ∀ j < (g id).ring+(g id).inner, (s.arrs 403)[40*record+2+j]? = some (address j)
  vertex_fit : ∀ j < (g id).ring+(g id).inner, address j < N
  active_room : N ≤ (s.arrs 400).length
  color_at : ∀ x < N, (s.arrs 401)[x]? = some (color x).val

def borderColors (v : View g) : List Color :=
  (List.range (g v.id).ring).map fun j => v.color (v.address j)

private def interiors (p : Patch) : List ℕ := (List.range p.inner).map fun i => p.ring+i

private theorem mem_interiors (p : Patch) (j : ℕ) :
    j ∈ interiors p ↔ p.ring ≤ j ∧ j < p.ring+p.inner := by
  constructor
  · rintro h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have := List.mem_range.mp hi
    omega
  · rintro ⟨low,top⟩
    exact List.mem_map.mpr ⟨j-p.ring,List.mem_range.mpr (by omega),by omega⟩

private def writeVertex (s : State) (addr : ℕ) (value : Color) : State :=
  (s.writeArr 400 addr 1).writeArr 401 addr value.val

private def paintVertices (addr : ℕ → ℕ) (paint : ℕ → Color) (s : State) (js : List ℕ) : State :=
  js.foldl (fun u j => writeVertex u (addr j) (paint j)) s

noncomputable def edited (v : View g) : State :=
  paintVertices v.address (fill (g v.id) (borderColors v)) v.s (interiors (g v.id))

private theorem vertex_regs (s : State) (a : ℕ) (c : Color) : (writeVertex s a c).regs = s.regs := rfl

private theorem vertex_keep (s : State) (a : ℕ) (c : Color) {j : Arr} (h₀ : j ≠ 400) (h₁ : j ≠ 401) :
    (writeVertex s a c).arrs j = s.arrs j := by
  rw [writeVertex,State.writeArr_arrs_ne _ _ _ h₁,State.writeArr_arrs_ne _ _ _ h₀]

private theorem vertex_lengths (s : State) (a : ℕ) (c : Color) (j : Arr) :
    ((writeVertex s a c).arrs j).length = (s.arrs j).length := by
  by_cases h₀ : j = 400
  · subst j
    rw [writeVertex,State.writeArr_arrs_ne _ _ _ (by decide : (400 : Arr) ≠ 401),
      State.writeArr_arrs_self,List.length_set]
  by_cases h₁ : j = 401
  · subst j
    rw [writeVertex,State.writeArr_arrs_self,List.length_set,State.writeArr_arrs_ne _ _ _ h₀]
  rw [vertex_keep _ _ _ h₀ h₁]

private theorem paint_frame (addr : ℕ → ℕ) (paint : ℕ → Color) (s : State) (js : List ℕ) :
    (paintVertices addr paint s js).regs = s.regs ∧
      ∀ j : Arr, j ≠ 400 → j ≠ 401 → (paintVertices addr paint s js).arrs j = s.arrs j := by
  induction js generalizing s with
  | nil => exact ⟨rfl,fun _ _ _ => rfl⟩
  | cons j js ih =>
    obtain ⟨regs,arrays⟩ := ih (writeVertex s (addr j) (paint j))
    exact ⟨regs.trans (vertex_regs _ _ _),
      fun a h₀ h₁ => (arrays a h₀ h₁).trans (vertex_keep _ _ _ h₀ h₁)⟩

private def world (g : Fin K → Patch) : Model (View g) :=
  ⟨View.s,View.w,fun v => by have := v.fit; omega⟩

private def base : Expr := .op .mul (.const 40) (.reg 481)
private def vertexAddr (j : ℕ) : Expr := .read 403 (.op .add base (.const (2+j)))

private theorem eval_base (v : View g) {s : State} (saved : s.regs 481 = v.record) :
    base.eval v.w s = some (40*v.record) := by
  have fit := v.fit
  have idx : (Expr.reg 481).eval v.w s = some v.record := by
    simp [saved,show v.record < 2^v.w by omega]
  exact (eval_op (eval_const (by omega : 40 < 2^v.w)) idx).trans (checkWord_of_lt (by omega))

private theorem eval_vertex (short : ∀ i, (g i).ring+(g i).inner ≤ 37) (v : View g)
    {s : State} (cursor : s.regs 481 = v.record) (row : s.arrs 403 = v.s.arrs 403)
    (j : ℕ) (hj : j < (g v.id).ring+(g v.id).inner) :
    (vertexAddr j).eval v.w s = some (v.address j) := by
  have small := short v.id
  have fit := v.fit
  have addr := eval_base v cursor
  have slot : (Expr.op .add base (.const (2+j))).eval v.w s = some (40*v.record+2+j) := by
    have ev := (eval_op (bop:=.add) addr (eval_const (show 2+j < 2^v.w by omega))).trans
      (checkWord_of_lt (show 40*v.record+(2+j) < 2^v.w by omega))
    simpa only [Nat.add_assoc] using ev
  exact eval_read slot (by rw [row]; exact v.vertex_at j hj)
    (by have := v.vertex_fit j hj; omega)

private theorem read_id (g : Fin K → Patch) : Fixed (world g) (fun _ => True) (fun v => some v.id) := by
  have word : Word (world g) (fun _ => True) (fun v => v.id.val) :=
    .leaf (.read 403 base) fun v _ => eval_read (eval_base v v.cursor) v.id_at (by
      have := v.fit
      have := v.id.isLt
      change v.id.val < 2^v.w
      omega)
  have finite := word.finite (k:=K) (fun v _ => v.id.isLt.le) (fun v _ => by
    have := v.fit; change K < 2^v.w; omega)
  exact (finite.map (fun j => if h : j < K then some (⟨j,h⟩ : Fin K) else none)).congr
    fun v _ => by simp [v.id.isLt]

private theorem read_boundary (short : ∀ i, (g i).ring+(g i).inner ≤ 37) (i : Fin K) :
    Fixed (world g) (fun v => v.id = i) borderColors := by
  have one (j : ℕ) (hj : j ∈ List.range (g i).ring) :
      Fixed (world g) (fun v => v.id = i) (fun v => v.color (v.address j)) := by
    have inside (v : View g) (valid : v.id = i) : j < (g v.id).ring+(g v.id).inner := by
      have lt := List.mem_range.mp hj
      rw [valid]
      omega
    have addr : Word (world g) (fun v => v.id = i) (fun v => v.address j) :=
      .leaf (vertexAddr j) fun v h => eval_vertex short v v.cursor rfl j (inside v h)
    have value : Word (world g) (fun v => v.id = i) (fun v => (v.color (v.address j)).val) := by
      apply Word.read addr 401
      · intro v h
        exact v.color_at _ (v.vertex_fit _ (inside v h))
      · intro v _
        have := (v.color (v.address j)).isLt
        have := v.fit
        change (v.color (v.address j)).val < 2^v.w
        omega
    have finite := value.finite (k:=3) (fun v _ => by have := (v.color (v.address j)).isLt; omega)
      (fun v _ => by have := v.fit; change 3 < 2^v.w; omega)
    exact (finite.map (fun x => (⟨x%4,Nat.mod_lt _ (by decide)⟩ : Color))).congr
      fun v _ => Fin.ext (Nat.mod_eq_of_lt (v.color (v.address j)).isLt)
  exact (Fixed.list (List.range (g i).ring) one).congr fun v h => by rw [borderColors,h]

private def writeColors (paint : ℕ → Color) : List ℕ → Cmd
  | [] => .skip
  | j::js => .seq (.write 400 (vertexAddr j) (.const 1))
      (.seq (.write 401 (vertexAddr j) (.const (paint j).val)) (writeColors paint js))

private theorem writeColors_exec (short : ∀ i, (g i).ring+(g i).inner ≤ 37)
    (v : View g) (paint : ℕ → Color) (js : List ℕ)
    (valid : ∀ j ∈ js, j < (g v.id).ring+(g v.id).inner)
    {s : State} (cursor : s.regs 481 = v.record) (row : s.arrs 403 = v.s.arrs 403)
    (act : v.N ≤ (s.arrs 400).length) (colors : v.N ≤ (s.arrs 401).length) :
    Exec v.w (writeColors paint js) s (paintVertices v.address paint s js) (16*js.length+1) := by
  induction js generalizing s with
  | nil => exact Exec.skip _
  | cons j js ih =>
    have jval := valid j List.mem_cons_self
    have idx := eval_vertex short v cursor row j jval
    have top := v.vertex_fit j jval
    let u := s.writeArr 400 (v.address j) 1
    let t := writeVertex s (v.address j) (paint j)
    have big := v.fit
    have bump := Exec.write (a:=400) idx (eval_const (by omega : 1 < 2^v.w)) (top.trans_le act)
    have second : (vertexAddr j).eval v.w u = some (v.address j) :=
      eval_vertex short v (s:=u) cursor (by
        rw [show u.arrs 403 = s.arrs 403 from State.writeArr_arrs_ne _ _ _ (by decide),row]) j jval
    have col : (paint j).val < 2^v.w := by have := (paint j).isLt; omega
    have room : v.address j < (u.arrs 401).length := by
      rw [show u.arrs 401 = s.arrs 401 from State.writeArr_arrs_ne _ _ _ (by decide)]
      exact top.trans_le colors
    have put := Exec.write (a:=401) second (eval_const col) room
    have rest := ih (fun i hi => valid i (List.mem_cons_of_mem _ hi))
      (s:=t) cursor ((vertex_keep s _ _ (by decide) (by decide)).trans row)
      (by rwa [vertex_lengths]) (by rwa [vertex_lengths])
    have go := bump.seq (put.seq rest)
    change Exec v.w _ s (paintVertices v.address paint t js) _
    have cost : 16*(j::js).length+1 = 8+(8+(16*js.length+1)) := by simp; omega
    rw [cost]
    exact go

private theorem color_room (v : View g) : v.N ≤ (v.s.arrs 401).length := by
  by_contra! short
  have read := v.color_at _ short
  rw [List.getElem?_eq_none le_rfl] at read
  contradiction

private theorem paint_miss (addr : ℕ → ℕ) (paint : ℕ → Color) (s : State)
    (js : List ℕ) (x : ℕ) (miss : ∀ j ∈ js, addr j ≠ x) :
    ((paintVertices addr paint s js).arrs 400)[x]? = (s.arrs 400)[x]? ∧
      ((paintVertices addr paint s js).arrs 401)[x]? = (s.arrs 401)[x]? := by
  induction js generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons j js ih =>
    have ne := miss j List.mem_cons_self
    let u := writeVertex s (addr j) (paint j)
    have rest := ih u (fun i hi => miss i (List.mem_cons_of_mem _ hi))
    have left : (u.arrs 400)[x]? = (s.arrs 400)[x]? := by
      simp only [u]
      rw [writeVertex,State.writeArr_arrs_ne _ _ _ (by decide : (400 : Arr) ≠ 401),
        State.writeArr_arrs_self,List.getElem?_set_ne ne]
    have right : (u.arrs 401)[x]? = (s.arrs 401)[x]? := by
      simp only [u]
      rw [writeVertex,State.writeArr_arrs_self,
        State.writeArr_arrs_ne _ _ _ (by decide : (401 : Arr) ≠ 400),List.getElem?_set_ne ne]
    exact ⟨rest.1.trans left,rest.2.trans right⟩

private theorem paint_hit (addr : ℕ → ℕ) (paint : ℕ → Color) (s : State)
    (js : List ℕ) (j : ℕ) (hit : j ∈ js)
    (inj : ∀ i ∈ js, ∀ l ∈ js, addr i = addr l → i = l)
    (act : ∀ i ∈ js, addr i < (s.arrs 400).length)
    (colors : ∀ i ∈ js, addr i < (s.arrs 401).length) :
    ((paintVertices addr paint s js).arrs 400)[addr j]? = some 1 ∧
      ((paintVertices addr paint s js).arrs 401)[addr j]? = some (paint j).val := by
  induction js generalizing s with
  | nil => simp at hit
  | cons i js ih =>
    let u := writeVertex s (addr i) (paint i)
    by_cases later : j ∈ js
    · exact ih u later (fun l hl r hr => inj l (List.mem_cons_of_mem _ hl) r (List.mem_cons_of_mem _ hr))
        (fun k hk => by rw [vertex_lengths]; exact act k (List.mem_cons_of_mem _ hk))
        (fun k hk => by rw [vertex_lengths]; exact colors k (List.mem_cons_of_mem _ hk))
    · obtain rfl := (List.mem_cons.mp hit).resolve_right later
      have miss (l) (hl : l ∈ js) : addr l ≠ addr j := by
        intro eq
        exact later (inj l (List.mem_cons_of_mem _ hl) j List.mem_cons_self eq ▸ hl)
      have rest := paint_miss addr paint u js (addr j) miss
      have a : (u.arrs 400)[addr j]? = some 1 := by
        simp only [u]
        rw [writeVertex,State.writeArr_arrs_ne _ _ _ (by decide : (400 : Arr) ≠ 401),
          State.writeArr_arrs_self,List.getElem?_set_self (act j List.mem_cons_self)]
      have b : (u.arrs 401)[addr j]? = some (paint j).val := by
        simp only [u]
        rw [writeVertex,State.writeArr_arrs_self,
          State.writeArr_arrs_ne _ _ _ (by decide : (401 : Arr) ≠ 400),
          List.getElem?_set_self (colors j List.mem_cons_self)]
      exact ⟨rest.1.trans a,rest.2.trans b⟩

theorem edited_at (v : View g)
    (inj : ∀ i j, (g v.id).ring ≤ i → i < (g v.id).ring+(g v.id).inner →
      (g v.id).ring ≤ j → j < (g v.id).ring+(g v.id).inner → v.address i = v.address j → i = j)
    (j : ℕ) (lo : (g v.id).ring ≤ j) (hi : j < (g v.id).ring+(g v.id).inner) :
    ((edited v).arrs 400)[v.address j]? = some 1 ∧
      ((edited v).arrs 401)[v.address j]? = some (fill (g v.id) (borderColors v) j).val := by
  apply paint_hit _ _ _ _ _ ((mem_interiors _ _).mpr ⟨lo,hi⟩)
  · intro i a j b eq
    obtain ⟨ia,ib⟩ := (mem_interiors _ _).mp a
    obtain ⟨ja,jb⟩ := (mem_interiors _ _).mp b
    exact inj i j ia ib ja jb eq
  · exact fun i hi => (v.vertex_fit i ((mem_interiors _ _).mp hi).2).trans_le v.active_room
  · exact fun i hi => (v.vertex_fit i ((mem_interiors _ _).mp hi).2).trans_le (color_room v)

theorem edited_elsewhere (v : View g) (x : ℕ)
    (outside : ∀ j, (g v.id).ring ≤ j → j < (g v.id).ring+(g v.id).inner → v.address j ≠ x) :
    ((edited v).arrs 400)[x]? = (v.s.arrs 400)[x]? ∧
      ((edited v).arrs 401)[x]? = (v.s.arrs 401)[x]? := by
  apply paint_miss
  intro j hj
  exact outside j ((mem_interiors _ _).mp hj).1 ((mem_interiors _ _).mp hj).2

open Classical in
private noncomputable def result (v : View g) : State :=
  if Extendible (g v.id) 0 (borderColors v) then (edited v).setReg 482 1 else v.s.setReg 482 0

private theorem compile_fill (short : ∀ i, (g i).ring+(g i).inner ≤ 37) :
    Realizes (world g) (fun _ => True) (fun v u => u = result v) := by
  classical
  apply Plan.compile (read_id g)
  intro branch
  cases branch with
  | none =>
    refine ⟨.skip,0,?_⟩
    intro v h
    have e : some v.id = none := h.2
    simp at e
  | some i =>
    have color := (read_boundary short i).mono
      (Q:=fun v : View g => True ∧ some v.id = some i) (fun _ h => Option.some.inj h.2)
    apply Plan.compile color
    intro xs
    by_cases level : Extendible (g i) 0 xs
    · let js := interiors (g i)
      let paint := fill (g i) xs
      refine ⟨.seq (writeColors paint js) (.assign 482 (.const 1)),16*js.length+3,?_⟩
      intro v h
      have id := Option.some.inj h.1.2
      have word := h.2
      have ok : Extendible (g v.id) 0 (borderColors v) := by rwa [id,word]
      have mem (j) (hj : j ∈ js) : j < (g v.id).ring+(g v.id).inner :=
        id.symm ▸ ((mem_interiors _ _).mp hj).2
      have write := writeColors_exec short v paint js mem v.cursor rfl v.active_room (color_room v)
      have hi : 1 < 2^v.w := by have := v.fit; omega
      have done := Exec.assign (r:=482) (s:=paintVertices v.address paint v.s js) (eval_const hi)
      refine ⟨_,_,write.seq done,?_,?_⟩
      · change (16*js.length+1)+(1+1) ≤ 16*js.length+3
        omega
      · change (paintVertices v.address paint v.s js).setReg 482 1 = result v
        rw [result,ite_eq_left ok]
        simp only [edited,id,word,paint,js]
    · refine ⟨.assign 482 (.const 0),2,?_⟩
      intro v h
      have no : ¬ Extendible (g v.id) 0 (borderColors v) := by
        rw [Option.some.inj h.1.2,h.2]
        exact level
      have go := Exec.assign (r:=482) (s:=v.s) (eval_const (show 0 < 2^v.w by have := v.fit; omega))
      refine ⟨_,_,go,le_rfl,?_⟩
      change v.s.setReg 482 0 = result v
      rw [result,ite_eq_right no]

/-- A single fixed command for the catalogue. Register 481 identifies the
record in array 403. On success the command reports 1 in register 482 and
reinstates the interior. On failure it reports 0 with no further changes. -/
theorem ram_fill (g : Fin K → Patch) (short : ∀ i, (g i).ring+(g i).inner ≤ 37) :
    ∃ cmd : Cmd, ∃ C : ℕ, ∀ v : View g,
      ∃ u time, Exec v.w cmd v.s u time ∧ time ≤ C ∧
        (Extendible (g v.id) 0 (borderColors v) → u = (edited v).setReg 482 1) ∧
        (¬ Extendible (g v.id) 0 (borderColors v) → u = v.s.setReg 482 0) ∧
        (∀ j : Arr, j ≠ 400 → j ≠ 401 → u.arrs j = v.s.arrs j) ∧
        ∀ r : Reg, r ≠ 482 → u.regs r = v.s.regs r := by
  classical
  obtain ⟨cmd,C,run⟩ := compile_fill short
  refine ⟨cmd,C,fun v => ?_⟩
  obtain ⟨u,time,ex,bound,eq⟩ := run v trivial
  have frame := paint_frame v.address (fill (g v.id) (borderColors v)) v.s (interiors (g v.id))
  refine ⟨u,time,ex,bound,fun h => by rw [eq,result,ite_eq_left h],
    fun h => by rw [eq,result,ite_eq_right h],?_,?_⟩
  · intro j h₀ h₁
    rw [eq,result]
    split
    · exact frame.2 j h₀ h₁
    · rfl
  · intro r ne
    rw [eq,result]
    split <;> rw [State.setReg_regs_ne _ _ ne]
    · exact congrFun frame.1 r

end DFlat.Ram.Fill
