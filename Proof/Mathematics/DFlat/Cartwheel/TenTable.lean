import DFlat.Cartwheel.TenTree
import DFlat.Cartwheel.NineFan
import DFlat.Rules.RimBound

namespace DFlat.Cartwheel.Tree
open Rules Wheel Flow

def letter (word : List Nat) (i : Nat) := (word[i-1]?).getD 0

def localCap (w : List Nat) (i : Nat) :=
  rimBound (letter w (Fan.prev w.length i)) (letter w i) (letter w (Fan.succ w.length i))

def row (word : List Nat) (i : Nat) :=
  (localCap word i,compileRow (flow word i))

def table (word : List Nat) : Table :=
  (rim word.length).map (row word)

def passes (w : List Nat) (cs : Clauses) (code : Nat) : Bool :=
  (run (table w) (w.length*10-60) cs 64 0 code).isSome

def batch (w : List (List Nat)) (cs : List Clauses) (stream : List Nat) : Bool :=
  (w.length == stream.length) &&
    ((w.zip cs).zip stream).all (fun p => passes p.1.1 p.1.2 p.2)

end DFlat.Cartwheel.Tree
