import Lean

/-! Construct the data for the D-reducibility routing checker. The mask
constructors run during elaboration. The proofs in `Routes*` check the
resulting numerals in the kernel. -/

namespace DFlat.RoutingMasks

private def countBits (value : UInt32) : Nat :=
  let a := value - ((value >>> 1) &&& (0x55555555 : UInt32))
  let b := (a &&& (0x33333333 : UInt32)) + ((a >>> 2) &&& (0x33333333 : UInt32))
  let c := (b + (b >>> 4)) &&& (0x0f0f0f0f : UInt32)
  ((c * 0x01010101) >>> 24).toNat

private def deposit (value mask : UInt32) : UInt32 := Id.run do
  let mut value := value
  let mut mask := mask
  let mut result : UInt32 := 0
  while mask != 0 do
    if value &&& 1 != 0 then
      result := result ||| (mask &&& (0 - mask))
    mask := mask &&& (mask - 1)
    value := value >>> 1
  return result

private def extract (value mask : UInt32) : UInt32 := Id.run do
  let mut mask := mask
  let mut bit : UInt32 := 1
  let mut result : UInt32 := 0
  while mask != 0 do
    if value &&& (mask &&& (0 - mask)) != 0 then
      result := result ||| bit
    mask := mask &&& (mask - 1)
    bit := bit <<< 1
  return result

private def zeros (size : Nat) : ByteArray := Id.run do
  let block : ByteArray := ⟨Array.replicate (min size 65536) 0⟩
  let mut data := ByteArray.empty
  while data.size < size do
    data := block.copySlice 0 data data.size (size - data.size) false
  return data

private def setSwitch (masks : ByteArray) (stride layer position : Nat) : ByteArray :=
  let i := layer * stride + position / 8
  let bit := (1 : UInt8) <<< (UInt8.ofNat (position % 8))
  let value := masks[i]! ||| bit
  masks.set! i value

private def emptySlot : UInt32 := 0xffffffff

-- Route a permutation by alternating input and output pairs. The two
-- resulting half-size permutations occupy disjoint ranges of each layer.
private partial def route (stride layers depth start : Nat)
    (perm : Array UInt32) (masks : ByteArray) : ByteArray := Id.run do
  let half := perm.size / 2
  if half == 1 then
    return if perm[0]! == 0 then masks else setSwitch masks stride depth start
  let mut masks := masks
  let mut inverse : Array UInt32 := Array.replicate perm.size 0
  for i in [0:perm.size] do
    inverse := inverse.set! perm[i]!.toNat (UInt32.ofNat i)
  let mut lower : Array UInt32 := Array.replicate half emptySlot
  let mut upper : Array UInt32 := Array.replicate half 0
  for begin in [0:half] do
    if lower[begin]! == emptySlot then
      let mut i := begin
      repeat
        let j := perm[i]!.toNat
        let x := i &&& (half - 1)
        let y := j &&& (half - 1)
        if i >= half then
          masks := setSwitch masks stride depth (start + x)
        if j >= half then
          masks := setSwitch masks stride (layers - 1 - depth) (start + y)
        let other := perm[i ^^^ half]!
        lower := lower.set! x (UInt32.ofNat y)
        upper := upper.set! x (other &&& UInt32.ofNat (half - 1))
        i := inverse[(other.toNat ^^^ half)]!.toNat
        if i == begin then break
  masks := route stride layers (depth + 1) start lower masks
  return route stride layers (depth + 1) (start + half) upper masks

private def ceilPower₂ (n : Nat) : Nat :=
  if n ≤ 1 then 1 else 1 <<< ((n - 1).log2 + 1)

private def fillUnused (perm : Array UInt32) : Array UInt32 := Id.run do
  let mut used := zeros perm.size
  for destination in perm do
    if destination != emptySlot then
      used := used.set! destination.toNat 1
  let mut perm := perm
  let mut next := 0
  for source in [0:perm.size] do
    if perm[source]! == emptySlot then
      while used[next]! != 0 do
        next := next + 1
      perm := perm.set! source (UInt32.ofNat next)
      next := next + 1
  return perm

private def unpack (data : @& ByteArray) (start size : Nat) : Nat :=
  let rec read (start size : Nat) : Nat := Id.run do
    if size ≤ 64 then
      let mut result := 0
      for i in [0:size / 8] do
        let mut word : UInt64 := 0
        for j in [0:8] do
          word := (word <<< 8) ||| data[start + size - 1 - 8*i - j]!.toUInt64
        result := (result <<< 64) + word.toNat
      for i in [0:size % 8] do
        result := (result <<< 8) + data[start + size % 8 - 1 - i]!.toNat
      return result
    let mid := size / 2
    return read start mid ||| (read (start + mid) (size - mid) <<< (8 * mid))
  termination_by size
  decreasing_by all_goals omega
  read start size

private def network (ring : Nat) (conversion : Bool) : Array Nat := Id.run do
  let all := (1 <<< ring) - 1
  let mut index : Array Nat := Array.replicate (all + 1) 0
  let mut sizes : Array Nat := Array.replicate (ring / 2 + 1) 0
  for a in [0:all + 1] do
    let count := ring - countBits (UInt32.ofNat a)
    if count % 2 == 0 then
      let grade := count / 2
      let size := sizes[grade]!
      index := index.set! a size
      sizes := sizes.set! grade (size + 1)
  let mut width := 0
  let mut offsets : Array Nat := #[]
  let mut batches : Array Nat := #[]
  for grade in [0:sizes.size] do
    let size := max 1 sizes[grade]!
    let batch := if size ≤ 256 then ceilPower₂ size else 32 * ((size + 31) / 32)
    let rows := 1 <<< (2 * grade - 1)
    offsets := offsets.push width
    batches := batches.push batch
    width := width + 32 * max 1 (rows * batch / 32)
  let address := fun (a color : UInt32) =>
    let grade := (ring - countBits a) / 2
    let row := (extract color (UInt32.ofNat all ^^^ a)).toNat / 2
    offsets[grade]! + row * batches[grade]! + index[a.toNat]!
  let length := ceilPower₂ (if conversion then max width (3 ^ (ring - 1)) else width)
  let depth := length.log2
  let layers := 2 * depth - 1
  let stride := length / 8
  let mut perm : Array UInt32 := if conversion then Array.replicate length emptySlot else
    Id.run do
      let mut p := Array.mkEmpty length
      for i in [0:length] do
        p := p.push (UInt32.ofNat i)
      return p
  for a in [0:all + 1] do
    let a := UInt32.ofNat a
    let rest := UInt32.ofNat all ^^^ a
    let count := countBits rest
    if count % 2 == 0 && !(count == 0 && ring % 2 == 1) then
      for row in [0:1 <<< (count - 1)] do
        let color := deposit (UInt32.ofNat (2 * row + ((ring ^^^ countBits (UInt32.ofNat row)) % 2))) rest
        let other := rest ^^^ color
        if conversion then
          let mut source := 0
          for i in [0:ring - 1] do
            let shift := UInt32.ofNat (ring - 2 - i)
            source := 3 * source + (((color >>> shift) &&& 1) * 2 + ((other >>> shift) &&& 1)).toNat
          perm := perm.set! source (UInt32.ofNat (address a color))
        else
          perm := perm.set! (address a color) (UInt32.ofNat (address color other))
  if conversion then
    perm := fillUnused perm
  let masks := route stride layers 0 0 perm (zeros (stride * layers))
  let mut result := Array.mkEmpty layers
  for i in [0:layers] do
    result := result.push (unpack masks (stride * i) stride)
  return result

private def planes (ring : Nat) (conversion : Array Nat) (part : Nat) : Array Nat := Id.run do
  let mut result := Array.mkEmpty ring
  let mut parity := 0
  let middle := conversion.size / 2
  for i in [0:ring - 1] do
    let mut stride := 3 ^ i
    let block := (1 <<< stride) - 1
    let mut value := (block <<< (stride * (2 - part))) ||| (block <<< (2 * stride))
    for _ in [0:ring - 2 - i] do
      stride := 3 * stride
      value := value ||| (value <<< stride) ||| (value <<< (2 * stride))
    for j in [0:conversion.size] do
      let gap := 1 <<< ((j - middle) + (middle - j))
      let switches := (value ^^^ (value >>> gap)) &&& conversion[j]!
      value := value ^^^ switches ^^^ (switches <<< gap)
    parity := parity ^^^ value
    result := result.push value
  return result.push parity

structure Data where
  conversion : Array Nat
  permutation : Array Nat
  firstPlane : Array Nat
  secondPlane : Array Nat

def generate (ring : Nat) : Data :=
  let conversion := network ring true
  ⟨conversion, network ring false, planes ring conversion 1, planes ring conversion 2⟩

end DFlat.RoutingMasks
