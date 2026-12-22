import DFlat.Flat.Stage
namespace DFlat.Flat

theorem splitStage {t : Test} {xs ys : List State} (a b : Nat)
    (p : Stage t (xs.take a) (ys.take b))
    (q : Stage t (xs.drop a) (ys.drop b)) : Stage t xs ys := by
  simpa only [List.take_append_drop] using join p q

theorem concat {t : Test} (xs ys : List State)
    {a b : Nat} (c d : Nat) (p : Stage t ((xs.drop a).take c) ((ys.drop b).take d))
    (q : Stage t (xs.drop (a+c)) (ys.drop (b+d))) :
    Stage t (xs.drop a) (ys.drop b) :=
  splitStage c d p (by simpa only [List.drop_drop] using q)

end DFlat.Flat
