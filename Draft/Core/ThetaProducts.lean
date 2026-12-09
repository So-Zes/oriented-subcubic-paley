module

public import Draft.Core.ThetaCodes
public import Draft.Core.LimbWordIndex

@[expose] public section

/-! Products over the possible hub colours of the one-site limb. -/

namespace Seven.Theta.FiveMasks.Words
open EndGate.Compute

def center (s : Fin 8) : Nat := (#[
    0xbeea3e744680, 0x1451d11a351ff, 0x1eb758f8b3100, 0xb2c2cc58ac7e,
    0x6a3466869a7e, 0x119a3e35daf00, 0x1158b117145ff, 0xc45cf8aefa80] : Array Nat)[s.val]?.getD 0

def product (s : Fin 8) (left right : Array Nat) : Nat :=
  any7 fun a => any7 fun b =>
    let j := 7*a.val+b.val
    guarded ((center s).testBit j) ((left[j]?.getD 0) * (right[j]?.getD 0))

def covered (s : Fin 8) (t u : Fin 32) : Bool :=
  let mask := word s t u
  mask &&& product s (LimbMasks.scatteredTable t) (LimbMasks.denseTable u) == mask

theorem sorted32 : ∀ t : Fin 32, t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=14 ∨ t=15 ∨ t=16 ∨ t=17 ∨ t=18 ∨ t=19 ∨ t=20 ∨ t=21 ∨ t=22 ∨ t=23 ∨ t=24 ∨ t=25 ∨ t=26 ∨ t=27 ∨ t=28 ∨ t=29 ∨ t=30 ∨ t=31 := by decide +kernel

end Seven.Theta.FiveMasks.Words
