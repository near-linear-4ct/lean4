import FlatSteps
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private def good (xs : List State) := xs.all (fun s => Edge.soundWord s.word)

private theorem pieces (xs : List State) (a b : Nat)
    (h : good ((xs.drop a).take b) = true)
    (k : good (xs.drop (a+b)) = true) : good (xs.drop a) = true := by
  have eq := List.take_append_drop b (xs.drop a)
  unfold good at *
  rw [← eq,List.all_append,h,List.drop_drop,k]; rfl

private theorem block0 : good ((pool3.drop 0).take 16) = true := by decide +kernel
private theorem block16 : good ((pool3.drop 16).take 16) = true := by decide +kernel
private theorem block32 : good ((pool3.drop 32).take 16) = true := by decide +kernel
private theorem block48 : good ((pool3.drop 48).take 16) = true := by decide +kernel
private theorem block64 : good ((pool3.drop 64).take 16) = true := by decide +kernel
private theorem block80 : good ((pool3.drop 80).take 16) = true := by decide +kernel
private theorem block96 : good ((pool3.drop 96).take 16) = true := by decide +kernel
private theorem block112 : good ((pool3.drop 112).take 16) = true := by decide +kernel
private theorem block128 : good ((pool3.drop 128).take 16) = true := by decide +kernel
private theorem block144 : good ((pool3.drop 144).take 16) = true := by decide +kernel
private theorem block160 : good ((pool3.drop 160).take 16) = true := by decide +kernel
private theorem block176 : good ((pool3.drop 176).take 16) = true := by decide +kernel
private theorem block192 : good ((pool3.drop 192).take 16) = true := by decide +kernel
private theorem block208 : good ((pool3.drop 208).take 16) = true := by decide +kernel
private theorem block224 : good ((pool3.drop 224).take 16) = true := by decide +kernel
private theorem block240 : good ((pool3.drop 240).take 16) = true := by decide +kernel
private theorem block256 : good ((pool3.drop 256).take 16) = true := by decide +kernel
private theorem block272 : good ((pool3.drop 272).take 16) = true := by decide +kernel
private theorem block288 : good ((pool3.drop 288).take 16) = true := by decide +kernel
private theorem block304 : good ((pool3.drop 304).take 16) = true := by decide +kernel
private theorem block320 : good ((pool3.drop 320).take 16) = true := by decide +kernel
private theorem block336 : good ((pool3.drop 336).take 16) = true := by decide +kernel
private theorem block352 : good ((pool3.drop 352).take 16) = true := by decide +kernel
private theorem block368 : good ((pool3.drop 368).take 16) = true := by decide +kernel
private theorem block384 : good ((pool3.drop 384).take 16) = true := by decide +kernel
private theorem block400 : good ((pool3.drop 400).take 16) = true := by decide +kernel
private theorem block416 : good (pool3.drop 416) = true := by decide +kernel

theorem valid3 : ∀ s ∈ pool3, Edge.soundWord s.word = true :=
  List.all_eq_true.mp (show good pool3 = true from
    pieces pool3 0 16 block0 (
    pieces pool3 16 16 block16 (
    pieces pool3 32 16 block32 (
    pieces pool3 48 16 block48 (
    pieces pool3 64 16 block64 (
    pieces pool3 80 16 block80 (
    pieces pool3 96 16 block96 (
    pieces pool3 112 16 block112 (
    pieces pool3 128 16 block128 (
    pieces pool3 144 16 block144 (
    pieces pool3 160 16 block160 (
    pieces pool3 176 16 block176 (
    pieces pool3 192 16 block192 (
    pieces pool3 208 16 block208 (
    pieces pool3 224 16 block224 (
    pieces pool3 240 16 block240 (
    pieces pool3 256 16 block256 (
    pieces pool3 272 16 block272 (
    pieces pool3 288 16 block288 (
    pieces pool3 304 16 block304 (
    pieces pool3 320 16 block320 (
    pieces pool3 336 16 block336 (
    pieces pool3 352 16 block352 (
    pieces pool3 368 16 block368 (
    pieces pool3 384 16 block384 (
    pieces pool3 400 16 block400 (block416)))))))))))))))))))))))))))

#print axioms valid3
end DFlat.Flat
