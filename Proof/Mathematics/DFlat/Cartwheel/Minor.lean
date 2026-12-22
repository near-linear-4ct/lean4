import DFlat.Cartwheel.MinorProgram

namespace DFlat.Cartwheel.Minor
open Plane Rules Rules.Rotation Rules.Wheel

/-- Each program corresponds to the directed rule at the same index.
The stack layout and the final angle checks are verified separately
from the host graph. -/
def plans : List Program := [
  ⟨2,5,5,5,9,[],[]⟩,
  ⟨1,5,6,7,9,[⟨1,2,false,3,5,5⟩],[(1,2,3)]⟩,
  ⟨1,5,6,7,9,[⟨1,2,true,3,5,5⟩],[(1,3,2)]⟩,
  ⟨1,5,6,5,9,[⟨1,2,true,3,5,6⟩,⟨1,3,true,4,5,5⟩],[(1,3,2),(1,4,3)]⟩,
  ⟨1,5,6,5,9,[⟨1,2,false,3,5,6⟩,⟨1,3,false,4,5,5⟩],[(1,2,3),(1,3,4)]⟩,
  ⟨1,5,6,6,9,[⟨1,2,true,3,5,6⟩,⟨1,3,true,4,5,6⟩,⟨3,4,false,5,5,5⟩],[(1,3,2),(1,4,3),(3,4,5)]⟩,
  ⟨1,5,6,6,9,[⟨1,2,false,3,5,6⟩,⟨1,3,false,4,5,6⟩,⟨3,4,true,5,5,5⟩],[(1,2,3),(1,3,4),(3,5,4)]⟩,
  ⟨1,6,6,6,9,[⟨1,2,false,3,6,6⟩,⟨1,3,false,4,5,6⟩,⟨3,4,true,5,5,6⟩,⟨3,5,true,6,5,5⟩],[(1,2,3),(1,3,4),(3,5,4),(3,6,5)]⟩,
  ⟨1,6,6,6,9,[⟨1,2,true,3,6,6⟩,⟨1,3,true,4,5,6⟩,⟨3,4,false,5,5,6⟩,⟨3,5,false,6,5,5⟩],[(1,3,2),(1,4,3),(3,4,5),(3,5,6)]⟩,
  ⟨1,6,6,7,9,[⟨1,2,true,4,5,5⟩,⟨1,4,true,3,6,6⟩,⟨2,4,false,5,5,5⟩,⟨3,4,true,6,5,6⟩],[(1,3,4),(1,4,2),(2,4,5),(3,6,4),(4,6,5)]⟩,
  ⟨1,6,6,7,9,[⟨1,2,false,4,5,5⟩,⟨1,4,false,3,6,6⟩,⟨2,4,true,5,5,5⟩,⟨3,4,false,6,5,6⟩],[(1,2,4),(1,4,3),(2,5,4),(3,4,6),(4,5,6)]⟩,
  ⟨1,6,6,7,9,[⟨1,2,true,3,6,6⟩,⟨1,3,true,4,6,6⟩,⟨2,3,false,7,5,5⟩,⟨3,4,false,5,5,6⟩,⟨3,5,false,6,5,6⟩],[(1,3,2),(1,4,3),(2,3,7),(3,4,5),(3,5,6),(3,6,7)]⟩,
  ⟨1,6,6,7,9,[⟨1,2,false,3,6,6⟩,⟨1,3,false,4,6,6⟩,⟨2,3,true,7,5,5⟩,⟨3,7,false,6,5,6⟩,⟨3,6,false,5,5,6⟩],[(1,2,3),(1,3,4),(2,7,3),(3,5,4),(3,6,5),(3,7,6)]⟩,
  ⟨1,7,7,7,9,[⟨1,2,true,3,5,6⟩,⟨1,3,true,4,5,5⟩],[(1,3,2),(1,4,3)]⟩,
  ⟨1,7,7,7,9,[⟨1,2,false,3,5,6⟩,⟨1,3,false,4,5,5⟩],[(1,2,3),(1,3,4)]⟩,
  ⟨1,7,7,7,9,[⟨1,2,true,3,5,6⟩,⟨1,3,true,4,5,6⟩,⟨1,4,true,5,5,5⟩],[(1,3,2),(1,4,3),(1,5,4)]⟩,
  ⟨1,7,7,7,9,[⟨1,2,false,3,5,6⟩,⟨1,3,false,4,5,6⟩,⟨1,4,false,5,5,5⟩],[(1,2,3),(1,3,4),(1,4,5)]⟩,
  ⟨1,7,7,7,9,[⟨1,2,true,4,5,6⟩,⟨1,4,true,5,5,6⟩,⟨1,2,false,3,5,5⟩,⟨4,5,false,6,5,5⟩],[(1,2,3),(1,4,2),(1,5,4),(4,5,6)]⟩,
  ⟨1,7,7,7,9,[⟨1,2,true,3,5,5⟩,⟨1,2,false,4,5,6⟩,⟨1,4,false,5,5,6⟩,⟨4,5,true,6,5,5⟩],[(1,2,4),(1,3,2),(1,4,5),(4,6,5)]⟩,
  ⟨1,7,7,7,9,[⟨1,2,true,3,7,7⟩,⟨1,3,true,5,5,5⟩,⟨1,2,false,4,5,5⟩,⟨3,5,false,6,5,5⟩],[(1,2,4),(1,3,2),(1,5,3),(3,5,6)]⟩,
  ⟨1,7,7,7,9,[⟨1,2,true,4,5,5⟩,⟨1,2,false,3,7,7⟩,⟨1,3,false,5,5,5⟩,⟨3,5,true,6,5,5⟩],[(1,2,3),(1,3,5),(1,4,2),(3,6,5)]⟩,
  ⟨1,7,7,8,9,[⟨1,2,true,5,5,5⟩,⟨1,5,true,6,6,6⟩,⟨1,2,false,3,5,5⟩,⟨1,3,false,4,5,5⟩,⟨5,6,false,7,5,5⟩],[(1,2,3),(1,3,4),(1,5,2),(1,6,5),(5,6,7)]⟩,
  ⟨1,7,7,8,9,[⟨1,2,true,3,5,5⟩,⟨1,3,true,4,5,5⟩,⟨1,2,false,5,5,5⟩,⟨1,5,false,6,6,6⟩,⟨5,6,true,7,5,5⟩],[(1,2,5),(1,3,2),(1,4,3),(1,5,6),(5,7,6)]⟩,
  ⟨1,7,7,8,9,[⟨1,2,true,5,5,5⟩,⟨1,5,true,7,7,7⟩,⟨1,2,false,3,5,5⟩,⟨1,3,false,4,5,5⟩,⟨5,7,false,6,5,5⟩],[(1,2,3),(1,3,4),(1,5,2),(1,7,5),(5,7,6)]⟩,
  ⟨1,7,7,8,9,[⟨1,2,true,3,5,5⟩,⟨1,3,true,4,5,5⟩,⟨1,2,false,5,5,5⟩,⟨1,5,false,7,7,7⟩,⟨5,7,true,6,5,5⟩],[(1,2,5),(1,3,2),(1,4,3),(1,5,7),(5,6,7)]⟩,
  ⟨1,7,7,7,9,[⟨1,2,true,3,6,6⟩,⟨1,3,true,4,6,6⟩,⟨1,4,true,5,5,5⟩,⟨1,5,true,6,5,5⟩,⟨3,4,false,7,6,9⟩],[(1,3,2),(1,4,3),(1,5,4),(1,6,5),(3,4,7)]⟩,
  ⟨1,7,7,7,9,[⟨1,2,false,3,6,6⟩,⟨1,3,false,4,6,6⟩,⟨1,4,false,5,5,5⟩,⟨1,5,false,6,5,5⟩,⟨3,4,true,7,6,9⟩],[(1,2,3),(1,3,4),(1,4,5),(1,5,6),(3,7,4)]⟩,
  ⟨1,7,7,7,7,[⟨1,2,true,3,5,5⟩,⟨1,3,true,4,6,6⟩,⟨1,4,true,5,5,5⟩,⟨1,2,false,7,6,9⟩,⟨1,7,false,8,6,9⟩,⟨3,4,false,6,5,5⟩],[(1,2,7),(1,3,2),(1,4,3),(1,5,4),(1,7,8),(3,4,6)]⟩,
  ⟨1,7,7,7,7,[⟨1,2,true,7,6,9⟩,⟨1,7,true,8,6,9⟩,⟨1,2,false,3,5,5⟩,⟨1,3,false,4,6,6⟩,⟨1,4,false,5,5,5⟩,⟨3,4,true,6,5,5⟩],[(1,2,3),(1,3,4),(1,4,5),(1,7,2),(1,8,7),(3,6,4)]⟩,
  ⟨1,7,7,7,9,[⟨1,2,true,3,6,6⟩,⟨1,3,true,4,5,5⟩,⟨1,4,true,5,5,5⟩,⟨1,5,true,6,6,6⟩,⟨1,6,true,7,5,5⟩,⟨3,4,false,8,7,9⟩],[(1,3,2),(1,4,3),(1,5,4),(1,6,5),(1,7,6),(3,4,8)]⟩,
  ⟨1,7,7,7,9,[⟨1,2,false,3,6,6⟩,⟨1,3,false,4,5,5⟩,⟨1,4,false,5,5,5⟩,⟨1,5,false,6,6,6⟩,⟨1,6,false,7,5,5⟩,⟨3,4,true,8,7,9⟩],[(1,2,3),(1,3,4),(1,4,5),(1,5,6),(1,6,7),(3,8,4)]⟩,
  ⟨1,7,7,7,9,[⟨1,2,true,4,5,5⟩,⟨1,4,true,5,5,5⟩,⟨1,5,true,6,6,6⟩,⟨1,6,true,7,5,5⟩,⟨1,2,false,3,6,9⟩,⟨2,4,false,8,6,9⟩],[(1,2,3),(1,4,2),(1,5,4),(1,6,5),(1,7,6),(2,4,8)]⟩,
  ⟨1,7,7,7,9,[⟨1,2,true,3,6,9⟩,⟨1,2,false,4,5,5⟩,⟨1,4,false,5,5,5⟩,⟨1,5,false,6,6,6⟩,⟨1,6,false,7,5,5⟩,⟨2,4,true,8,6,9⟩],[(1,2,4),(1,3,2),(1,4,5),(1,5,6),(1,6,7),(2,8,4)]⟩,
  ⟨1,7,7,8,9,[⟨1,2,true,3,5,5⟩,⟨1,3,true,6,6,6⟩,⟨1,6,true,7,5,5⟩,⟨2,3,false,4,5,5⟩,⟨3,6,false,5,5,5⟩],[(1,3,2),(1,6,3),(1,7,6),(2,3,4),(3,5,4),(3,6,5)]⟩,
  ⟨1,7,7,8,9,[⟨1,2,false,3,5,5⟩,⟨1,3,false,6,6,6⟩,⟨1,6,false,7,5,5⟩,⟨2,3,true,4,5,5⟩,⟨3,4,false,5,5,5⟩],[(1,2,3),(1,3,6),(1,6,7),(2,4,3),(3,4,5),(3,5,6)]⟩,
  ⟨1,7,7,7,9,[⟨1,2,true,3,6,6⟩,⟨1,3,true,4,5,5⟩,⟨1,4,true,5,6,6⟩,⟨1,5,true,6,5,5⟩,⟨1,6,true,7,6,6⟩],[(1,3,2),(1,4,3),(1,5,4),(1,6,5),(1,7,6)]⟩,
  ⟨1,7,7,7,9,[⟨1,2,false,3,6,6⟩,⟨1,3,false,4,5,5⟩,⟨1,4,false,5,6,6⟩,⟨1,5,false,6,5,5⟩,⟨1,6,false,7,6,6⟩],[(1,2,3),(1,3,4),(1,4,5),(1,5,6),(1,6,7)]⟩,
  ⟨1,7,7,7,9,[⟨1,2,true,3,6,6⟩,⟨1,3,true,4,6,6⟩,⟨1,4,true,5,6,6⟩,⟨1,5,true,6,5,5⟩,⟨1,6,true,7,5,5⟩,⟨3,4,false,8,6,9⟩],[(1,3,2),(1,4,3),(1,5,4),(1,6,5),(1,7,6),(3,4,8)]⟩,
  ⟨1,7,7,7,9,[⟨1,2,false,3,6,6⟩,⟨1,3,false,4,6,6⟩,⟨1,4,false,5,6,6⟩,⟨1,5,false,6,5,5⟩,⟨1,6,false,7,5,5⟩,⟨3,4,true,8,6,9⟩],[(1,2,3),(1,3,4),(1,4,5),(1,5,6),(1,6,7),(3,8,4)]⟩,
  ⟨1,7,7,7,7,[⟨1,2,true,3,6,6⟩,⟨1,3,true,6,5,5⟩,⟨2,3,false,4,6,6⟩,⟨2,4,false,5,5,5⟩,⟨2,5,false,7,6,9⟩],[(1,3,2),(1,6,3),(2,3,4),(2,4,5),(2,5,7)]⟩,
  ⟨1,7,7,7,7,[⟨1,2,false,3,6,6⟩,⟨1,3,false,6,5,5⟩,⟨2,3,true,4,6,6⟩,⟨2,4,true,5,5,5⟩,⟨2,5,true,7,6,9⟩],[(1,2,3),(1,3,6),(2,4,3),(2,5,4),(2,7,5)]⟩,
  ⟨1,7,7,7,9,[⟨1,2,true,3,6,6⟩,⟨1,2,false,8,5,5⟩,⟨1,8,false,7,5,5⟩,⟨1,7,false,6,7,9⟩,⟨1,6,false,5,5,5⟩,⟨1,5,false,4,5,5⟩,⟨3,4,false,10,6,6⟩,⟨3,10,false,11,6,9⟩,⟨7,8,false,9,6,9⟩],[(1,2,8),(1,3,2),(1,4,3),(1,5,4),(1,6,5),(1,7,6),(1,8,7),(3,4,10),(3,10,11),(7,8,9)]⟩,
  ⟨1,7,7,7,9,[⟨1,2,true,8,5,5⟩,⟨1,2,false,3,6,6⟩,⟨1,3,false,4,5,5⟩,⟨1,4,false,5,5,5⟩,⟨1,5,false,6,7,9⟩,⟨1,6,false,7,5,5⟩,⟨3,4,true,10,6,6⟩,⟨3,10,true,11,6,9⟩,⟨7,8,true,9,6,9⟩],[(1,2,3),(1,3,4),(1,4,5),(1,5,6),(1,6,7),(1,7,8),(1,8,2),(3,10,4),(3,11,10),(7,9,8)]⟩,
  ⟨1,7,7,7,9,[⟨1,2,true,3,5,5⟩,⟨1,3,true,4,5,5⟩,⟨1,4,true,5,5,5⟩,⟨3,4,false,6,7,9⟩],[(1,3,2),(1,4,3),(1,5,4),(3,4,6)]⟩,
  ⟨1,7,7,7,9,[⟨1,2,false,3,5,5⟩,⟨1,3,false,4,5,5⟩,⟨1,4,false,5,5,5⟩,⟨3,4,true,6,7,9⟩],[(1,2,3),(1,3,4),(1,4,5),(3,6,4)]⟩,
  ⟨1,7,7,7,9,[⟨1,2,true,3,5,5⟩,⟨1,3,true,4,6,6⟩,⟨1,4,true,5,6,6⟩,⟨1,5,true,6,5,5⟩],[(1,3,2),(1,4,3),(1,5,4),(1,6,5)]⟩,
  ⟨1,7,7,7,9,[⟨1,2,false,3,5,5⟩,⟨1,3,false,4,6,6⟩,⟨1,4,false,5,6,6⟩,⟨1,5,false,6,5,5⟩],[(1,2,3),(1,3,4),(1,4,5),(1,5,6)]⟩,
  ⟨1,7,7,7,7,[⟨1,2,false,9,7,9⟩,⟨1,9,false,8,6,6⟩,⟨1,8,false,7,5,5⟩,⟨1,7,false,6,5,5⟩,⟨1,6,false,5,5,5⟩,⟨1,5,false,3,6,6⟩,⟨2,3,false,4,5,5⟩],[(1,2,9),(1,3,2),(1,5,3),(1,6,5),(1,7,6),(1,8,7),(1,9,8),(2,3,4)]⟩,
  ⟨1,7,7,7,7,[⟨1,2,true,9,7,9⟩,⟨1,2,false,3,6,6⟩,⟨1,3,false,5,5,5⟩,⟨1,5,false,6,5,5⟩,⟨1,6,false,7,5,5⟩,⟨1,7,false,8,6,6⟩,⟨2,3,true,4,5,5⟩],[(1,2,3),(1,3,5),(1,5,6),(1,6,7),(1,7,8),(1,8,9),(1,9,2),(2,4,3)]⟩,
  ⟨1,7,7,7,9,[⟨1,2,true,3,5,5⟩,⟨1,3,true,4,6,6⟩,⟨1,4,true,5,5,5⟩,⟨1,5,true,6,5,5⟩,⟨1,6,true,7,7,9⟩,⟨3,4,false,8,6,9⟩],[(1,3,2),(1,4,3),(1,5,4),(1,6,5),(1,7,6),(3,4,8)]⟩,
  ⟨1,7,7,7,9,[⟨1,2,false,3,5,5⟩,⟨1,3,false,4,6,6⟩,⟨1,4,false,5,5,5⟩,⟨1,5,false,6,5,5⟩,⟨1,6,false,7,7,9⟩,⟨3,4,true,8,6,9⟩],[(1,2,3),(1,3,4),(1,4,5),(1,5,6),(1,6,7),(3,8,4)]⟩,
  ⟨1,7,7,7,7,[⟨1,2,true,3,7,7⟩,⟨1,3,true,4,5,5⟩,⟨1,2,false,6,5,5⟩,⟨2,6,true,7,6,6⟩,⟨2,3,false,5,6,9⟩,⟨6,7,false,8,7,9⟩],[(1,2,6),(1,3,2),(1,4,3),(2,3,5),(2,7,6),(6,7,8)]⟩,
  ⟨1,7,7,7,7,[⟨1,2,true,6,5,5⟩,⟨1,2,false,3,7,7⟩,⟨1,3,false,4,5,5⟩,⟨2,3,true,5,6,9⟩,⟨2,6,false,7,6,6⟩,⟨6,7,true,8,7,9⟩],[(1,2,3),(1,3,4),(1,6,2),(2,5,3),(2,6,7),(6,8,7)]⟩,
  ⟨1,7,7,8,9,[⟨1,2,true,3,7,7⟩,⟨1,3,true,4,5,5⟩,⟨1,2,false,7,5,5⟩,⟨3,4,false,5,6,6⟩,⟨3,5,false,6,5,5⟩],[(1,2,7),(1,3,2),(1,4,3),(3,4,5),(3,5,6)]⟩,
  ⟨1,7,7,8,9,[⟨1,2,true,7,5,5⟩,⟨1,2,false,3,7,7⟩,⟨1,3,false,4,5,5⟩,⟨3,4,true,5,6,6⟩,⟨3,5,true,6,5,5⟩],[(1,2,3),(1,3,4),(1,7,2),(3,5,4),(3,6,5)]⟩,
  ⟨1,7,7,7,7,[⟨1,2,true,3,6,6⟩,⟨1,2,false,6,7,9⟩,⟨1,6,false,9,5,5⟩,⟨1,9,false,8,5,5⟩,⟨1,8,false,7,6,6⟩,⟨1,7,false,5,5,5⟩,⟨2,3,false,4,5,5⟩],[(1,2,6),(1,3,2),(1,5,3),(1,6,9),(1,7,5),(1,8,7),(1,9,8),(2,3,4)]⟩,
  ⟨1,7,7,7,7,[⟨1,2,true,6,7,9⟩,⟨1,2,false,3,6,6⟩,⟨1,3,false,5,5,5⟩,⟨1,5,false,7,6,6⟩,⟨1,7,false,8,5,5⟩,⟨1,8,false,9,5,5⟩,⟨2,3,true,4,5,5⟩],[(1,2,3),(1,3,5),(1,5,7),(1,6,2),(1,7,8),(1,8,9),(1,9,6),(2,4,3)]⟩,
  ⟨1,7,7,8,9,[⟨1,2,true,3,7,7⟩,⟨1,3,true,4,6,6⟩,⟨1,2,false,6,5,5⟩,⟨3,4,false,5,5,5⟩],[(1,2,6),(1,3,2),(1,4,3),(3,4,5)]⟩,
  ⟨1,7,7,8,9,[⟨1,2,true,6,5,5⟩,⟨1,2,false,3,7,7⟩,⟨1,3,false,4,6,6⟩,⟨3,4,true,5,5,5⟩],[(1,2,3),(1,3,4),(1,6,2),(3,5,4)]⟩,
  ⟨1,7,7,7,9,[⟨1,2,true,3,7,7⟩,⟨1,2,false,8,6,6⟩,⟨1,8,false,7,5,5⟩,⟨1,7,false,6,6,6⟩,⟨1,6,false,5,5,5⟩,⟨1,5,false,4,5,5⟩,⟨2,3,false,12,6,9⟩,⟨3,4,false,9,6,6⟩,⟨3,9,false,10,6,6⟩,⟨3,10,false,11,5,5⟩],[(1,2,8),(1,3,2),(1,4,3),(1,5,4),(1,6,5),(1,7,6),(1,8,7),(2,3,12),(3,4,9),(3,9,10),(3,10,11),(3,11,12)]⟩,
  ⟨1,7,7,7,9,[⟨1,2,true,8,6,6⟩,⟨1,8,true,7,5,5⟩,⟨1,2,false,3,7,7⟩,⟨1,3,false,4,5,5⟩,⟨1,4,false,5,5,5⟩,⟨1,5,false,6,6,6⟩,⟨2,3,true,12,6,9⟩,⟨3,12,false,11,5,5⟩,⟨3,11,false,10,6,6⟩,⟨3,10,false,9,6,6⟩],[(1,2,3),(1,3,4),(1,4,5),(1,5,6),(1,6,7),(1,7,8),(1,8,2),(2,12,3),(3,9,4),(3,10,9),(3,11,10),(3,12,11)]⟩,
  ⟨1,7,7,7,7,[⟨1,2,true,3,5,5⟩,⟨1,3,true,4,7,7⟩,⟨1,4,true,6,5,5⟩,⟨1,2,false,7,5,5⟩,⟨2,7,true,8,6,9⟩,⟨3,4,false,5,5,5⟩],[(1,2,7),(1,3,2),(1,4,3),(1,6,4),(2,8,7),(3,4,5)]⟩,
  ⟨1,7,7,7,7,[⟨1,2,true,7,5,5⟩,⟨1,2,false,3,5,5⟩,⟨1,3,false,4,7,7⟩,⟨1,4,false,6,5,5⟩,⟨2,7,false,8,6,9⟩,⟨3,4,true,5,5,5⟩],[(1,2,3),(1,3,4),(1,4,6),(1,7,2),(2,7,8),(3,5,4)]⟩,
  ⟨1,7,7,7,7,[⟨1,2,true,3,7,7⟩,⟨1,3,true,4,5,5⟩,⟨1,2,false,5,5,5⟩,⟨1,5,false,10,8,9⟩,⟨2,3,false,8,6,9⟩,⟨2,8,false,9,6,9⟩,⟨2,9,false,7,5,5⟩,⟨2,7,false,6,6,6⟩],[(1,2,5),(1,3,2),(1,4,3),(1,5,10),(2,3,8),(2,6,5),(2,7,6),(2,8,9),(2,9,7)]⟩,
  ⟨1,7,7,7,7,[⟨1,2,true,5,5,5⟩,⟨1,5,true,10,8,9⟩,⟨1,2,false,3,7,7⟩,⟨1,3,false,4,5,5⟩,⟨2,5,false,6,6,6⟩,⟨2,6,false,7,5,5⟩,⟨2,7,false,9,6,9⟩,⟨2,9,false,8,6,9⟩],[(1,2,3),(1,3,4),(1,5,2),(1,10,5),(2,5,6),(2,6,7),(2,7,9),(2,8,3),(2,9,8)]⟩,
  ⟨1,7,7,7,9,[⟨1,2,true,3,7,7⟩,⟨1,3,true,4,6,6⟩,⟨1,4,true,5,5,5⟩,⟨1,2,false,8,7,7⟩,⟨1,8,false,9,5,5⟩,⟨3,4,false,6,5,5⟩,⟨3,6,false,7,6,9⟩,⟨8,9,true,10,5,5⟩],[(1,2,8),(1,3,2),(1,4,3),(1,5,4),(1,8,9),(3,4,6),(3,6,7),(8,10,9)]⟩,
  ⟨1,7,7,7,9,[⟨1,2,true,8,7,7⟩,⟨1,8,true,9,5,5⟩,⟨1,2,false,3,7,7⟩,⟨1,3,false,4,6,6⟩,⟨1,4,false,5,5,5⟩,⟨3,4,true,6,5,5⟩,⟨3,6,true,7,6,9⟩,⟨8,9,false,10,5,5⟩],[(1,2,3),(1,3,4),(1,4,5),(1,8,2),(1,9,8),(3,6,4),(3,7,6),(8,9,10)]⟩,
  ⟨1,7,7,7,7,[⟨1,2,true,3,7,7⟩,⟨1,3,true,4,5,5⟩,⟨1,4,true,5,5,5⟩,⟨1,2,false,10,5,5⟩,⟨2,10,true,11,7,9⟩,⟨2,3,false,9,6,9⟩,⟨3,4,false,6,6,6⟩,⟨3,6,false,7,5,5⟩,⟨3,7,false,8,6,9⟩,⟨10,11,false,12,6,9⟩],[(1,2,10),(1,3,2),(1,4,3),(1,5,4),(2,3,9),(2,11,10),(3,4,6),(3,6,7),(3,7,8),(3,8,9),(10,11,12)]⟩,
  ⟨1,7,7,7,7,[⟨1,2,true,10,5,5⟩,⟨1,2,false,3,7,7⟩,⟨1,3,false,4,5,5⟩,⟨1,4,false,5,5,5⟩,⟨2,3,true,9,6,9⟩,⟨2,10,false,11,7,9⟩,⟨3,9,false,8,6,9⟩,⟨3,8,false,7,5,5⟩,⟨3,7,false,6,6,6⟩,⟨10,11,true,12,6,9⟩],[(1,2,3),(1,3,4),(1,4,5),(1,10,2),(2,9,3),(2,10,11),(3,6,4),(3,7,6),(3,8,7),(3,9,8),(10,12,11)]⟩,
  ⟨1,7,7,7,7,[⟨1,2,true,3,6,6⟩,⟨1,3,true,4,6,6⟩,⟨1,4,true,5,5,5⟩,⟨1,2,false,8,7,9⟩,⟨2,8,true,9,6,6⟩,⟨2,3,false,7,5,5⟩,⟨3,4,false,6,5,5⟩],[(1,2,8),(1,3,2),(1,4,3),(1,5,4),(2,3,7),(2,9,8),(3,4,6)]⟩,
  ⟨1,7,7,7,7,[⟨1,2,true,8,7,9⟩,⟨1,2,false,3,6,6⟩,⟨1,3,false,4,6,6⟩,⟨1,4,false,5,5,5⟩,⟨2,3,true,7,5,5⟩,⟨2,8,false,9,6,6⟩,⟨3,4,true,6,5,5⟩],[(1,2,3),(1,3,4),(1,4,5),(1,8,2),(2,7,3),(2,8,9),(3,6,4)]⟩,
  ⟨1,7,7,7,9,[⟨1,2,true,3,7,7⟩,⟨1,2,false,4,7,7⟩,⟨1,4,false,8,6,6⟩,⟨1,8,false,7,6,6⟩,⟨1,7,false,6,5,5⟩,⟨1,6,false,5,6,6⟩,⟨3,5,false,9,5,5⟩,⟨3,9,false,11,6,9⟩,⟨4,8,true,10,5,5⟩,⟨4,10,true,12,6,9⟩],[(1,2,4),(1,3,2),(1,4,8),(1,5,3),(1,6,5),(1,7,6),(1,8,7),(3,5,9),(3,9,11),(4,10,8),(4,12,10)]⟩,
  ⟨1,7,7,7,9,[⟨1,2,true,3,7,7⟩,⟨1,2,false,4,7,7⟩,⟨1,4,false,6,6,6⟩,⟨1,6,false,12,5,5⟩,⟨1,12,false,11,6,6⟩,⟨1,11,false,5,6,6⟩,⟨3,5,false,7,5,5⟩,⟨3,7,false,9,6,9⟩,⟨4,6,true,8,5,5⟩,⟨4,8,true,10,6,9⟩],[(1,2,4),(1,3,2),(1,4,6),(1,5,3),(1,6,12),(1,11,5),(1,12,11),(3,5,7),(3,7,9),(4,8,6),(4,10,8)]⟩,
  ⟨1,7,7,7,7,[⟨1,2,true,3,5,5⟩,⟨1,3,true,5,7,7⟩,⟨1,2,false,4,7,7⟩,⟨1,4,false,8,6,6⟩,⟨2,4,true,9,6,9⟩,⟨2,3,false,7,6,6⟩,⟨3,5,false,6,7,9⟩,⟨4,9,false,10,6,9⟩],[(1,2,4),(1,3,2),(1,4,8),(1,5,3),(2,3,7),(2,9,4),(3,5,6),(3,6,7),(4,9,10)]⟩,
  ⟨1,7,7,7,7,[⟨1,2,true,4,7,7⟩,⟨1,4,true,8,6,6⟩,⟨1,2,false,3,5,5⟩,⟨1,3,false,5,7,7⟩,⟨2,3,true,7,6,6⟩,⟨2,4,false,9,6,9⟩,⟨3,7,false,6,7,9⟩,⟨4,9,true,10,6,9⟩],[(1,2,3),(1,3,5),(1,4,2),(1,8,4),(2,4,9),(2,7,3),(3,6,5),(3,7,6),(4,10,9)]⟩,
  ⟨1,7,7,7,7,[⟨1,2,true,3,6,6⟩,⟨1,3,true,4,5,5⟩,⟨1,2,false,9,7,9⟩,⟨2,3,false,5,5,5⟩,⟨2,5,false,6,6,6⟩,⟨2,6,false,7,5,5⟩,⟨2,7,false,8,6,6⟩],[(1,2,9),(1,3,2),(1,4,3),(2,3,5),(2,5,6),(2,6,7),(2,7,8),(2,8,9)]⟩,
  ⟨1,7,7,7,7,[⟨1,2,true,9,7,9⟩,⟨1,2,false,3,6,6⟩,⟨1,3,false,4,5,5⟩,⟨2,9,false,8,6,6⟩,⟨2,8,false,7,5,5⟩,⟨2,7,false,6,6,6⟩,⟨2,6,false,5,5,5⟩],[(1,2,3),(1,3,4),(1,9,2),(2,5,3),(2,6,5),(2,7,6),(2,8,7),(2,9,8)]⟩,
  ⟨1,8,8,7,9,[⟨1,2,true,3,5,5⟩,⟨1,3,true,4,5,5⟩,⟨1,2,false,5,5,5⟩,⟨1,5,false,6,5,5⟩],[(1,2,5),(1,3,2),(1,4,3),(1,5,6)]⟩,
  ⟨1,8,8,7,9,[⟨1,2,true,3,5,5⟩,⟨1,3,true,4,6,6⟩,⟨1,4,true,5,5,5⟩,⟨1,2,false,8,5,5⟩,⟨1,8,false,9,5,5⟩,⟨1,9,false,10,7,9⟩,⟨2,3,false,7,6,9⟩,⟨3,4,false,6,5,5⟩,⟨8,9,true,11,6,9⟩],[(1,2,8),(1,3,2),(1,4,3),(1,5,4),(1,8,9),(1,9,10),(2,3,7),(3,4,6),(3,6,7),(8,11,9)]⟩,
  ⟨1,8,8,7,9,[⟨1,2,true,8,5,5⟩,⟨1,8,true,9,5,5⟩,⟨1,9,true,10,7,9⟩,⟨1,2,false,3,5,5⟩,⟨1,3,false,4,6,6⟩,⟨1,4,false,5,5,5⟩,⟨2,3,true,7,6,9⟩,⟨3,7,false,6,5,5⟩,⟨8,9,false,11,6,9⟩],[(1,2,3),(1,3,4),(1,4,5),(1,8,2),(1,9,8),(1,10,9),(2,7,3),(3,6,4),(3,7,6),(8,9,11)]⟩,
  ⟨1,8,8,7,9,[⟨1,2,true,3,6,6⟩,⟨1,3,true,4,5,5⟩,⟨1,4,true,5,5,5⟩,⟨1,5,true,6,5,5⟩,⟨1,6,true,7,5,5⟩],[(1,3,2),(1,4,3),(1,5,4),(1,6,5),(1,7,6)]⟩,
  ⟨1,8,8,7,9,[⟨1,2,false,3,6,6⟩,⟨1,3,false,4,5,5⟩,⟨1,4,false,5,5,5⟩,⟨1,5,false,6,5,5⟩,⟨1,6,false,7,5,5⟩],[(1,2,3),(1,3,4),(1,4,5),(1,5,6),(1,6,7)]⟩,
  ⟨1,8,8,7,9,[⟨1,2,true,3,5,5⟩,⟨1,3,true,4,5,5⟩,⟨1,4,true,5,5,5⟩,⟨1,5,true,6,5,5⟩,⟨1,6,true,7,7,9⟩,⟨1,7,true,8,5,5⟩,⟨2,3,false,9,6,9⟩],[(1,3,2),(1,4,3),(1,5,4),(1,6,5),(1,7,6),(1,8,7),(2,3,9)]⟩,
  ⟨1,8,8,7,9,[⟨1,2,false,3,5,5⟩,⟨1,3,false,4,5,5⟩,⟨1,4,false,5,5,5⟩,⟨1,5,false,6,5,5⟩,⟨1,6,false,7,7,9⟩,⟨1,7,false,8,5,5⟩,⟨2,3,true,9,6,9⟩],[(1,2,3),(1,3,4),(1,4,5),(1,5,6),(1,6,7),(1,7,8),(2,9,3)]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem plans_ok : audited rules plans = true := by decide +kernel

def income (word : List Nat) (i : Nat) :=
  applyAll false (word.length::word) (Fan.triangles word) i 0 plans

def payment (word : List Nat) (i : Nat) :=
  applyAll true (word.length::word) (Fan.triangles word) 0 i plans

variable {n e f : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}
    {F : Nat → Fin (n+1)} {word : List Nat} {i : Nat} {x : Fin (n+1)}
    {tri : Triples} {d : List Nat}

private theorem upperAll (data : MapData t F d tri) (root : 0 < d.length)
    (le : i < d.length) (rs : List Rule) (ps : List Program) (ok : audited rs ps = true) :
    transfer rs (Applies (frame t) (F i) (F 0)) ≤
      Flow.score (amount t F) (applyAll false d tri i 0 ps) := by
  induction ps generalizing rs with
  | nil =>
    cases rs
    · exact Nat.le_refl _
    · contradiction
  | cons p ps ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
    obtain ⟨test,tails⟩ := Bool.and_eq_true_iff.mp ok
    have smaller := ih _ tails
    let P := Applies (frame t) (F i) (F 0)
    change sent P r + transfer rs P ≤ _
    rw [applyAll,List.filterMap_cons]
    by_cases h : P r
    · obtain ⟨g,m⟩ := h
      obtain ⟨req,eq,ok⟩ := incoming_ok data le root test m
      rw [eq,sent,ite_eq_left (show P r from ⟨g,m⟩)]
      exact Nat.add_le_add (by rw [ite_eq_left ok]; exact Nat.le_refl _) smaller
    · rw [sent,ite_eq_right h,Nat.zero_add]
      cases probe false d tri i 0 p with
      | none => exact smaller
      | some => exact Nat.le_trans smaller (Nat.le_add_left _ _)

private theorem lowerAll (data : MapData t F d tri) (root : 0 < d.length)
    (le : i < d.length) (edge : G.H (F 0) (F i))
    (rs : List Rule) (ps : List Program) (ok : audited rs ps = true) (sub : rs ⊆ rules) :
    Flow.score (amount t F) (applyAll true d tri 0 i ps) ≤
      transfer rs (Applies (frame t) (F 0) (F i)) := by
  induction ps generalizing rs with
  | nil =>
    cases rs
    · exact Nat.le_refl _
    · contradiction
  | cons p ps ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
    obtain ⟨test,tails⟩ := Bool.and_eq_true_iff.mp ok
    have smaller := ih _ tails (fun _ h => sub (List.mem_cons_of_mem _ h))
    let P := Applies (frame t) (F 0) (F i)
    change _ ≤ sent P r + transfer rs P
    rw [applyAll,List.filterMap_cons]
    cases h : probe true d tri 0 i p with
    | none => exact Nat.le_trans smaller (Nat.le_add_left _ _)
    | some ch =>
      obtain ⟨w,req⟩ := ch
      dsimp only
      rw [Flow.score]
      apply Nat.add_le_add _ smaller
      split
      · next yes =>
        obtain ⟨cost,u,ok⟩ := emerges data root le edge test h yes
        rw [sent,ite_eq_left (ok.applies data (sub List.mem_cons_self))]
        exact Nat.le_of_eq cost
      · exact Nat.zero_le _

private theorem chart (t : G.Triangulated)
    (hd : word.length = 7 ∨ word.length = 8) (deg : t.graph.degree x = word.length)
    (root : F 0 = x) (letters : (rim word.length).map (stamp t ∘ F) = word)
    (angles : ∀ p ∈ Fan.triangles word, Turn G (F p.1) (F p.2.1) (F p.2.2))
    (min : ∀ y, t.graph.Ext x 2 y → 5 ≤ t.graph.degree y) :
    MapData t F (word.length::word) (Fan.triangles word) := by
  refine ⟨?_,angles,by rw [root]; exact min⟩
  intro i hi
  cases i with
  | zero =>
    change word.length = stamp t (F 0)
    rw [root,stamp,deg,Nat.min_eq_left (by omega)]
  | succ j =>
    rw [List.getElem?_cons_succ]
    have lt : j < word.length := Nat.lt_of_succ_lt_succ hi
    have ht : j < (rim word.length).length := by simpa [rim] using lt
    have key := congrArg (fun l : List Nat => l[j]?) letters
    simp only [List.getElem?_map,List.getElem?_eq_getElem ht,Option.map_some,
      Function.comp_apply] at key
    rw [← key]
    simp [rim,Nat.add_comm]

private theorem spoke {w : List Nat}
    (angles : ∀ p ∈ Fan.triangles w, Turn G (F p.1) (F p.2.1) (F p.2.2))
    (hi : i ∈ rim w.length) : G.H (F 0) (F i) := by
  have h : i ∈ (turns (rim w.length)).map Prod.fst := by
    unfold turns
    rw [List.map_fst_zip]
    · exact hi
    · simp only [List.length_append,List.length_drop,List.length_take]; omega
  obtain ⟨⟨j,k⟩,m,rfl⟩ := List.mem_map.mp h
  have turn : Turn G (F 0) (F j) (F k) := angles (0,j,k)
    (List.mem_append_left _ (List.mem_flatMap.mpr ⟨(j,k),m,List.mem_cons_self⟩))
  exact turn.edge

theorem upper (t : G.Triangulated) {x : Fin (n+1)} {F : Nat → Fin (n+1)}
    {word : List Nat} {i : Nat}
    (hd : word.length = 7 ∨ word.length = 8) (deg : t.graph.degree x = word.length)
    (root : F 0 = x) (letters : (rim word.length).map (stamp t ∘ F) = word)
    (angles : ∀ p ∈ Fan.triangles word, Turn G (F p.1) (F p.2.1) (F p.2.2))
    (min : ∀ y, t.graph.Ext x 2 y → 5 ≤ t.graph.degree y) (hi : i ∈ rim word.length) :
    phi t (F i) x ≤ (Flow.score (fun j => max 5 (stamp t (F j))) (income word i) : Int) := by
  have data := chart t hd deg root letters angles min
  obtain ⟨j,hj,eq⟩ := List.mem_range'.mp hi
  rw [← root]
  exact Int.ofNat_le.mpr (upperAll data (by simp) (i:=i) (by simp; omega) _ _ plans_ok)

theorem lower (t : G.Triangulated) {x : Fin (n+1)} {F : Nat → Fin (n+1)}
    {word : List Nat} {i : Nat}
    (hd : word.length = 7 ∨ word.length = 8) (deg : t.graph.degree x = word.length)
    (root : F 0 = x) (letters : (rim word.length).map (stamp t ∘ F) = word)
    (angles : ∀ p ∈ Fan.triangles word, Turn G (F p.1) (F p.2.1) (F p.2.2))
    (min : ∀ y, t.graph.Ext x 2 y → 5 ≤ t.graph.degree y) (hi : i ∈ rim word.length) :
    (Flow.score (fun j => max 5 (stamp t (F j))) (payment word i) : Int) ≤ phi t x (F i) := by
  have data := chart t hd deg root letters angles min
  obtain ⟨j,hj,eq⟩ := List.mem_range'.mp hi
  rw [← root]
  exact Int.ofNat_le.mpr (lowerAll data (by simp) (i:=i) (by simp; omega) (spoke angles hi)
    _ _ plans_ok (fun _ h => h))

end DFlat.Cartwheel.Minor
