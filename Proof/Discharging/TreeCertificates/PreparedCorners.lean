import CornerLiteral
namespace DFlat.Cartwheel.Minor
open Flow
set_option maxRecDepth 300000
set_option maxHeartbeats 0
private def d7_false : CornerCandidates := corner_table% 7 false
private def d7_true : CornerCandidates := corner_table% 7 true
private def d8_false : CornerCandidates := corner_table% 8 false
private def d8_true : CornerCandidates := corner_table% 8 true
private def d9_false : CornerCandidates := corner_table% 9 false
private def d9_true : CornerCandidates := corner_table% 9 true
private def d10_false : CornerCandidates := corner_table% 10 false
private def d10_true : CornerCandidates := corner_table% 10 true

private def table : Nat → Bool → CornerCandidates
  | 7, false => d7_false
  | 7, true => d7_true
  | 8, false => d8_false
  | 8, true => d8_true
  | 9, false => d9_false
  | 9, true => d9_true
  | 10, false => d10_false
  | 10, true => d10_true
  | d, b => compiledCornerTable d b

private theorem table_eq (d : Nat) (b : Bool) : table d b = compiledCornerTable d b := by
  unfold table
  split <;> first | rfl | decide +kernel

def fastCorner (word : List Nat) (a b : Nat) (back : Bool) :=
  (cornerChoices (table word.length back) a b).findSome?
    (fun p => if applicable word p then some p.2.2 else none)

theorem fastCorner_eq (word : List Nat) (a b : Nat) (back : Bool) :
    fastCorner word a b back = corner (Fan.triangles word) a b back := by
  simp only [fastCorner,table_eq,← compiledCorner_eq,compiledCorner]

end DFlat.Cartwheel.Minor
