import DFlat.Rules.RimBoundSearch
import DFlat.Cartwheel.Slack

/-!
A five-unit transfer from a 7-neighbor has a 5-neighbor on one side
which cannot simultaneously attain the rim bound four. In either
orientation, the third or fourth rule would exhibit a diamond.
-/
namespace DFlat.Cartwheel.Seven
open Plane Rules Rules.Rotation
variable {n e f : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}
  {x y a b d q : Fin (n+1)}

def NoDiamond (t : G.Triangulated) (y : Fin (n+1)) :=
  ∀ m a b c, G.H y m → t.graph.degree m = 5 →
    Turn G m a b → Turn G m b c → t.graph.degree a = 5 →
    5 ≤ t.graph.degree b → t.graph.degree b ≤ 6 → t.graph.degree c = 5 → False

private theorem atMostThree (L : Turn G y a x) (R : Turn G y x b)
    (dy : t.graph.degree y = 11) (dx : t.graph.degree x = 5)
    (da : t.graph.degree a = 5 ∨ t.graph.degree a = 7)
    (db : t.graph.degree b = 5 ∨ t.graph.degree b = 7)
    (excluded : ∀ c ∈ candidates, Rim.possible (min (t.graph.degree a) 9) 5
      (min (t.graph.degree b) 9) c.rule = true →
      Applies (frame t) x y c.rule →
      (c.id = 3 ∨ c.id = 4 ∨ c.id = 5 ∨ c.id = 6) → False)
    (different : t.graph.degree a ≠ t.graph.degree b) : phi t x y ≤ 3 := by
  let test (c : Candidate) := Rim.possible (min (t.graph.degree a) 9) 5
    (min (t.graph.degree b) 9) c.rule && !(3 ≤ c.id && c.id ≤ 6)
  let P := Applies (frame t) x y
  have filter (xs : List Candidate) (sub : xs ⊆ candidates) :
      total P (xs.filter test) = total P xs := by
    induction xs with
    | nil => rfl
    | cons c xs ih =>
      specialize ih (fun a h => sub (.tail _ h))
      rw [List.filter_cons]
      split
      · simp [ih]
      · next h =>
        have no : ¬ P c.rule := by
          intro yes
          have poss := Rim.possible_of_applies (t:=t) (by omega) L R yes
          rw [dx] at poss
          change Rim.possible _ 5 _ c.rule = true at poss
          simp only [test,poss,Bool.true_and,Bool.not_eq_true',Bool.and_eq_false_iff,
            decide_eq_false_iff_not] at h
          exact excluded _ (sub (.head _)) poss yes (by omega)
        simp [ih,sent,no]
  have lim : weight (candidates.filter test) ≤ 3 := by
    unfold test
    rcases da with da|da <;> rcases db with db|db <;> rw [da,db] <;>
      first | omega | decide +kernel
  unfold phi
  rw [← projection]
  change (total P candidates : Int) ≤ 3
  rw [← filter candidates (fun _ h => h)]
  exact Int.ofNat_le.mpr (Nat.le_trans (total_le _) lim)

private theorem shape {r : Rule} {f : Nat → Fin (n+1)}
    (p : Match (frame t) x y r f) (k : Nat) (lo : (r.row k).lo = 5)
    (hi : (r.row k).hi = 6) : 5 ≤ t.graph.degree (f k) ∧ t.graph.degree (f k) ≤ 6 := by
  have d := p.degree k
  unfold Row.allows at d
  rw [lo,hi] at d
  exact ⟨d.1,d.2.resolve_left (by decide)⟩

private theorem left (L : Turn G y d a) (R : Turn G y a x) (T : Turn G a q x)
    (dy : t.graph.degree y = 11) (dx : t.graph.degree x = 7)
    (dd : t.graph.degree d = 5) (da : t.graph.degree a = 5) (dq : t.graph.degree q = 5)
    (no : NoDiamond t y) : phi t a y ≤ 3 := by
  apply atMostThree L R dy da (.inl dd) (.inr dx) _ (by omega)
  intro c mem poss act h
  have pick := aligned tags c mem
  rw [projection] at pick
  have t0 : Turn G a y d := L.rotate t
  have t1 : Turn G a x y := (R.rotate t).rotate t
  rw [dd,dx] at poss
  rcases h with h|h|h|h <;> rw [h] at pick
  · have eq : c.rule = rule003_1 := (Option.some.inj pick.symm)
    rw [eq] at poss
    exact (by decide : Rim.possible 5 5 7 rule003_1 ≠ true) poss
  · have eq : c.rule = rule003_2 := (Option.some.inj pick.symm)
    rw [eq] at act
    obtain ⟨f,m⟩ := act
    have step : Turn G (f 1) (f 2) (f 3) := m.forward 1 2 3 (by decide) (by decide) rfl
    rw [m.source,m.target] at step
    have e := step.next t t0
    have dp : Turn G (f 1) (f 3) (f 4) := m.forward 1 3 4 (by decide) (by decide) rfl
    rw [m.source,e] at dp
    have pq := Propagation.close5 t da T t1 t0 dp
    have dp5 : t.graph.degree (f 4) = 5 := m.exact 4 5 rfl rfl (by decide)
    exact no _ _ _ _ R.edge da dp pq dd (by omega) (by omega) dq
  · have eq : c.rule = rule004_1 := (Option.some.inj pick.symm)
    rw [eq] at poss
    exact (by decide : Rim.possible 5 5 7 rule004_1 ≠ true) poss
  · have eq : c.rule = rule004_2 := (Option.some.inj pick.symm)
    rw [eq] at act
    obtain ⟨f,m⟩ := act
    have step : Turn G (f 1) (f 2) (f 3) := m.forward 1 2 3 (by decide) (by decide) rfl
    rw [m.source,m.target] at step
    have e := step.next t t0
    have p : Turn G (f 3) (f 5) (f 4) := m.forward 3 5 4 (by decide) (by decide) rfl
    have q : Turn G (f 3) (f 4) (f 1) := m.forward 3 4 1 (by decide) (by decide) rfl
    rw [e] at p q
    rw [m.source] at q
    have b := shape m 4 rfl rfl
    exact no _ _ _ _ L.edge dd p q (m.exact 5 5 rfl rfl (by decide)) b.1 b.2 da

private theorem right (L : Turn G y x a) (R : Turn G y a d) (T : Turn G a x q)
    (dy : t.graph.degree y = 11) (dx : t.graph.degree x = 7)
    (dd : t.graph.degree d = 5) (da : t.graph.degree a = 5) (dq : t.graph.degree q = 5)
    (no : NoDiamond t y) : phi t a y ≤ 3 := by
  apply atMostThree L R dy da (.inr dx) (.inl dd) _ (by omega)
  intro c mem poss act h
  have pick := aligned tags c mem
  rw [projection] at pick
  have t0 : Turn G a d y := (R.rotate t).rotate t
  have t1 : Turn G a y x := L.rotate t
  rw [dx,dd] at poss
  rcases h with h|h|h|h <;> rw [h] at pick
  · have eq : c.rule = rule003_1 := Option.some.inj pick.symm
    rw [eq] at act
    obtain ⟨f,m⟩ := act
    have step : Turn G (f 1) (f 3) (f 2) := m.forward 1 3 2 (by decide) (by decide) rfl
    rw [m.source,m.target] at step
    have e := step.prev t t0
    have pd : Turn G (f 1) (f 4) (f 3) := m.forward 1 4 3 (by decide) (by decide) rfl
    rw [m.source,e] at pd
    have qp := Propagation.close5 t da pd t0 t1 T
    have dp5 : t.graph.degree (f 4) = 5 := m.exact 4 5 rfl rfl (by decide)
    exact no _ _ _ _ R.edge da qp pd dq (by omega) (by omega) dd
  · have eq : c.rule = rule003_2 := Option.some.inj pick.symm
    rw [eq] at poss
    exact (by decide : Rim.possible 7 5 5 rule003_2 ≠ true) poss
  · have eq : c.rule = rule004_1 := Option.some.inj pick.symm
    rw [eq] at act
    obtain ⟨f,m⟩ := act
    have step : Turn G (f 1) (f 3) (f 2) := m.forward 1 3 2 (by decide) (by decide) rfl
    rw [m.source,m.target] at step
    have e := step.prev t t0
    have p : Turn G (f 3) (f 1) (f 4) := m.forward 3 1 4 (by decide) (by decide) rfl
    have q : Turn G (f 3) (f 4) (f 5) := m.forward 3 4 5 (by decide) (by decide) rfl
    rw [e] at p q
    rw [m.source] at p
    have b := shape m 4 rfl rfl
    exact no _ _ _ _ R.again.choose_spec.edge dd p q da b.1 b.2
      (m.exact 5 5 rfl rfl (by decide))
  · have eq : c.rule = rule004_2 := Option.some.inj pick.symm
    rw [eq] at poss
    exact (by decide : Rim.possible 7 5 5 rule004_2 ≠ true) poss

theorem sender {p : PC} {F : Nat → Fin (n+1)}
    (mem : p ∈ survivors) (g : Glued t p x y F)
    (dy : t.graph.degree y = 11) (dx : t.graph.degree x = 7) :
    p = pc809 ∨ p = pc889 := by
  have d := g.degree p.source
  have e := g.degree p.target
  rw [Function.comp_apply,g.source,dx] at d
  rw [Function.comp_apply,g.target,dy] at e
  simp only [survivors,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact .inl rfl | exact .inr rfl |
    exact (False.elim ((by decide : ¬(5 ≤ 7 ∧ (5 = 0 ∨ 7 ≤ 5))) d)) |
    exact (False.elim ((by decide : ¬(6 ≤ 7 ∧ (6 = 0 ∨ 7 ≤ 6))) d)) |
    exact (False.elim ((by decide : ¬(7 ≤ 11 ∧ (7 = 0 ∨ 11 ≤ 7))) e))

theorem loses {p : PC} {F : Nat → Fin (n+1)} {r s : Fin (n+1)}
    (mem : p ∈ survivors) (g : Glued t p x y F)
    (dy : t.graph.degree y = 11) (dx : t.graph.degree x = 7)
    (L : Turn G y a x) (R : Turn G y x b) (L' : Turn G y r a) (R' : Turn G y b s)
    (da : t.graph.degree a = 5) (db : t.graph.degree b = 5)
    (dr : t.graph.degree r = 5) (ds : t.graph.degree s = 5)
    (no : NoDiamond t y) : phi t a y ≤ 3 ∨ phi t b y ≤ 3 := by
  rcases sender mem g dy dx with rfl|rfl
  · have first := g.turn 4 1 3 (by decide) (by decide) rfl
    have q := g.turn 1 2 3 (by decide) (by decide) rfl
    have h : F 3 = x := g.source
    have k : F 4 = y := g.target
    rw [k,h] at first
    rw [first.prev t L,h] at q
    have deg := g.degree 2
    change 5 ≤ t.graph.degree (F 2) ∧ (5 = 0 ∨ t.graph.degree (F 2) ≤ 5) at deg
    exact .inl (left L' L q dy dx dr da (by omega) no)
  · have first := g.turn 4 3 1 (by decide) (by decide) rfl
    have q := g.turn 1 3 2 (by decide) (by decide) rfl
    have h : F 3 = x := g.source
    have k : F 4 = y := g.target
    rw [k,h] at first
    rw [first.next t R,h] at q
    have deg := g.degree 2
    change 5 ≤ t.graph.degree (F 2) ∧ (5 = 0 ∨ t.graph.degree (F 2) ≤ 5) at deg
    exact .inr (right R R' q dy dx ds db (by omega) no)

end DFlat.Cartwheel.Seven

