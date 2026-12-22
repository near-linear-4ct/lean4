import DFlat.Cycles.FiveCost
import DFlat.Cycles.Four

/-! A finite command schedule for the five-ring oracle. Palettes have
numbered slots, and each search uses one current mask. -/
namespace DFlat.Cycles.Five
open Outside

inductive QueryColor (V : Type) where
  | at : Nat → V → QueryColor V
  | unused : Nat → V → V → V → QueryColor V
  | swapped : Nat → Fin 3 → V → QueryColor V

inductive Replay (V : Type) where
  | returned : List Nat → Replay V
  | probe : Nat → QueryColor V → QueryColor V → V → Replay V → Replay V
  | save : Nat → Replay V → Replay V
  | test : V → Replay V → Replay V → Replay V

namespace Replay
variable {V : Type}
abbrev Bank (V : Type) := Nat → V → Color

def mapColor {W : Type} (map : V → W) : QueryColor V → QueryColor W
  | .at i a => .at i (map a)
  | .unused i a b c => .unused i (map a) (map b) (map c)
  | .swapped i p a => .swapped i p (map a)

def map {W : Type} (f : V → W) : Replay V → Replay W
  | .returned l => .returned l
  | .probe i a b x next => .probe i (mapColor f a) (mapColor f b) (f x) (map f next)
  | .save i next => .save i (map f next)
  | .test x yes no => .test (f x) (map f yes) (map f no)

def validColor : QueryColor V → Prop
  | .at i _ | .unused i _ _ _ | .swapped i _ _ => i < 7

def wellPlaced : Replay V → Prop
  | .returned l => l = (List.range l.length).reverse ∧ l.length ≤ 7
  | .probe i a b _ next => i < 7 ∧ validColor a ∧ validColor b ∧ wellPlaced next
  | .save i next => i < 7 ∧ wellPlaced next
  | .test _ yes no => wellPlaced yes ∧ wellPlaced no

def QueryColor.eval (bank : Bank V) : QueryColor V → Color
  | .at i x => bank i x
  | .unused i x y z => unusedColor (bank i x) (bank i y) (bank i z)
  | .swapped i p x => Four.pair p (bank i x)

def put (bank : Bank V) (i : Nat) (paint : V → Color) : Bank V :=
  fun j => if j = i then paint else bank j

@[simp] theorem put_self (bank : Bank V) (i : Nat) (paint : V → Color) :
    put bank i paint i = paint := by simp [put]

theorem put_other (bank : Bank V) {i j : Nat} (h : j ≠ i) (paint : V → Color) :
    put bank i paint j = bank j := by simp [put,h]

theorem put_old (bank : Bank V) {i : Nat} {l : List Nat}
    (before : ∀ j ∈ l, j < i) (paint : V → Color) :
    l.map (put bank i paint) = l.map bank :=
  List.map_congr_left fun j h => put_other bank (Nat.ne_of_lt (before j h)) paint

def eval (o : Oracle V) : Replay V → Bank V → (V → Bool) → (V → Color) → List (V → Color)
  | .returned slots, bank, _, _ => slots.map bank
  | .probe src a b x next, bank, _, _ =>
    let A := QueryColor.eval bank a
    let B := QueryColor.eval bank b
    let mask := o (bank src) A B x
    eval o next bank mask (recolor (bank src) A B mask)
  | .save dst next, bank, mask, alt =>
    eval o next (put bank dst alt) mask alt
  | .test x yes no, bank, mask, alt => if mask x then eval o yes bank mask alt else eval o no bank mask alt

def resolve (r : Ring V) (cur : Nat) (olds : List Nat) : Replay V :=
  let a := QueryColor.at cur r.a
  let b := QueryColor.at cur r.b
  let c := QueryColor.at cur r.c
  let d := QueryColor.unused cur r.a r.b r.c
  let one := cur+1
  let two := cur+2
  let three := cur+3
  .probe cur c d r.c (.save one (
    .probe cur b d r.b (.test r.d
      (.probe cur a c r.a (.save two (.returned (two::one::olds))))
      (.save two (.probe two c d r.e (.test r.c
        (.probe two b a r.d (.save three (.returned (three::two::one::olds))))
        (.save three (.returned (three::two::one::olds)))))))))

def play : Nat → Ring V → Nat → List Nat → Replay V
  | 0, _, _, olds => .returned olds
  | n+1, r, cur, olds =>
    let a := QueryColor.at cur r.a
    let b := QueryColor.at cur r.b
    .probe cur b a r.d (.test r.a (resolve r cur olds)
      (.save (cur+1) (play n r.rot (cur+1) ((cur+1)::olds))))

theorem resolve_eq (o : Oracle V) (r : Ring V) (cur : Nat) (olds : List Nat)
    (bank : Bank V) (mask : V → Bool) (alt : V → Color) (used : ∀ j ∈ olds, j ≤ cur) :
    eval o (resolve r cur olds) bank mask alt =
      Plan.eval o (Five.resolve r (bank cur) (bank cur r.a) (bank cur r.b) (bank cur r.c)
        (unusedColor (bank cur r.a) (bank cur r.b) (bank cur r.c)) (olds.map bank)) := by
  have h₁ : ∀ j ∈ olds, j < cur+1 := fun j h => Nat.lt_succ_of_le (used j h)
  have h₂ : ∀ j ∈ olds, j < cur+2 := fun j h => Nat.lt_trans (h₁ j h) (by omega)
  have h₃ : ∀ j ∈ olds, j < cur+3 := fun j h => Nat.lt_trans (h₂ j h) (by omega)
  have n₁ : cur ≠ cur+1 := by omega
  have n₂ : cur ≠ cur+2 := by omega
  have a₁ : cur+1 ≠ cur+2 := by omega
  have a₂ : cur+1 ≠ cur+3 := by omega
  have a₃ : cur+2 ≠ cur+3 := by omega
  simp only [resolve,eval,QueryColor.eval,Plan.eval,Five.resolve,put_other _ n₁,
    put_other _ n₂,put_other _ a₁,put_other _ a₂,put_other _ a₃,
    put_self,List.map_cons,put_old _ h₁,put_old _ h₂,put_old _ h₃]
  split <;> simp_all [Plan.eval]
  split <;> simp_all [Plan.eval]

theorem play_eq (o : Oracle V) (n : Nat) (r : Ring V) (cur : Nat) (olds : List Nat)
    (bank : Bank V) (mask : V → Bool) (alt : V → Color) (used : ∀ j ∈ olds, j ≤ cur) :
    eval o (play n r cur olds) bank mask alt = Plan.eval o (Five.play n r (bank cur) (olds.map bank)) := by
  induction n generalizing r cur olds bank mask alt with
  | zero => rfl
  | succ n ih =>
    simp only [play,eval,QueryColor.eval,Five.play,Plan.eval]
    by_cases hit : o (bank cur) (bank cur r.b) (bank cur r.a) r.d r.a = true
    · simp only [hit,↓reduceIte]
      exact resolve_eq o r cur olds bank _ _ used
    · have off : o (bank cur) (bank cur r.b) (bank cur r.a) r.d r.a = false :=
        by cases h : o (bank cur) (bank cur r.b) (bank cur r.a) r.d r.a <;> simp_all
      simp only [off,Bool.false_eq_true,↓reduceIte]
      rw [ih _ _ _ _ _ _ ?_,List.map_cons,put_self]
      · rw [put_old _ (fun j h => Nat.lt_succ_of_le (used j h))]
      · intro j h
        rcases List.mem_cons.mp h with rfl|old
        · exact Nat.le_refl _
        · exact Nat.le_trans (used _ old) (Nat.le_succ _)

def decideSchedule (r : Ring V) (paint : V → Color) :=
  play 4 (normalize r paint) 0 [0]

theorem map_resolve {W : Type} (f : V → W) (r : Ring V) (cur : Nat) (l : List Nat) :
    map f (resolve r cur l) = resolve ⟨f r.a,f r.b,f r.c,f r.d,f r.e⟩ cur l := rfl

theorem map_play {W : Type} (f : V → W) (r : Ring V) (cur : Nat) (l : List Nat) (n : Nat) :
    map f (play n r cur l) = play n ⟨f r.a,f r.b,f r.c,f r.d,f r.e⟩ cur l := by
  induction n generalizing r cur l with
  | zero => rfl
  | succ n ih =>
    simp only [play,map,mapColor,map_resolve,ih]
    rfl

private theorem range_reverse_succ (i : Nat) :
    (List.range (i+1)).reverse = i :: (List.range i).reverse := by
  rw [List.range_succ,List.reverse_append]
  rfl

theorem placed_resolve (r : Ring V) (cur : Nat) (h : cur ≤ 3) :
    wellPlaced (resolve r cur (List.range (cur+1)).reverse) := by
  simp only [resolve,wellPlaced,validColor,List.length_cons,List.length_reverse,List.length_range]
  have second : cur+2 = (cur+1)+1 := by omega
  have third : cur+3 = ((cur+1)+1)+1 := by omega
  simp only [second,third,range_reverse_succ]
  repeat' apply And.intro
  all_goals first | exact True.intro | rfl | omega

theorem placed_play (r : Ring V) (n cur : Nat) (size : n+cur ≤ 4) :
    wellPlaced (play n r cur (List.range (cur+1)).reverse) := by
  induction n generalizing r cur with
  | zero => simp [play,wellPlaced]; omega
  | succ n ih =>
    change cur < 7 ∧ cur < 7 ∧ cur < 7 ∧
      (wellPlaced (resolve r cur (List.range (cur+1)).reverse) ∧
        (cur+1 < 7 ∧ wellPlaced (play n r.rot (cur+1) ((cur+1)::(List.range (cur+1)).reverse)))) 
    exact ⟨by omega,by omega,by omega,placed_resolve r cur (by omega),by omega,
      range_reverse_succ (cur+1) ▸ ih r.rot (cur+1) (by omega)⟩

theorem placed_schedule (r : Ring V) (paint : V → Color) :
    wellPlaced (decideSchedule r paint) := placed_play _ 4 0 (by decide)

theorem schedule_eq (o : Oracle V) (r : Ring V) (bank : Bank V) (mask : V → Bool) (alt : V → Color) :
    eval o (decideSchedule r (bank 0)) bank mask alt = Plan.eval o (schedule r (bank 0)) := by
  apply play_eq
  intro i hi
  simp_all

end Replay
end DFlat.Cycles.Five
