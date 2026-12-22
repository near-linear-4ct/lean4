namespace DFlat.Rules

/-- Incoming transfer bound when the recipient's degree is at least 9.
Arguments are the degrees, capped at 9, of predecessor, sender and
successor around that vertex. Domain of the theorem: 5 through 9. -/
def rimBound (a x b : Nat) : Nat :=
  let row := match x with
    | 5 => [5,4,4,4,4,4,4,3,3,3,4,3,2,2,2,4,3,2,2,2,4,3,2,2,2]
    | 6 => [5,4,3,3,3,4,4,2,2,2,3,2,0,0,0,3,2,0,0,0,3,2,0,0,0]
    | 7 => [5,4,4,3,3,4,4,3,3,3,4,3,1,0,0,3,3,0,0,0,3,3,0,0,0]
    | 8 => [2,1,1,1,1,1,1,1,1,1,1,1,0,0,0,1,1,0,0,0,1,1,0,0,0]
    | _ => []
  (row[(a-5)*5+(b-5)]?).getD 0

end DFlat.Rules
