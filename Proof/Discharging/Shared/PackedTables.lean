import NineProof
/-! Fixed-width fields with a variable number of six-bit labels.
A proposal is accepted only by the original kernel-checked table_sound.
Both the proposal and the resulting key list can be read from literals. -/
namespace DFlat.Cartwheel.Cover

def keysFrom (d : Nat) : Nat → Nat → List Key
  | 0,_ => []
  | k+1,b =>
    let n := b % 32
    let a := (b >>> 5) % 2^34
    let z := (b >>> 39) % 2^(9*n)
    raw d a n z :: keysFrom d k (b >>> (39+9*n))

def proofsFrom : Nat → Nat → List Probe.Evidence
  | 0,_ => []
  | k+1,b =>
    let n := b % 64
    let m := (b >>> 6) % 512
    let i := (b >>> 15) % 16384
    let a := (b >>> 29) % 2^(6*n)
    let z := (b >>> (29+6*n)) % 2^(6*m)
    evidence (Fin.ofNat 8202 i) n a m z :: proofsFrom k (b >>> (29+6*n+6*m))

end DFlat.Cartwheel.Cover
