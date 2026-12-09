module

public import Draft.Core.PentLimbKernel

@[expose] public section

/-! # Two-site limb words for a fixed sign and both hub colours -/

namespace Seven.LimbMasks.Words

def check (dense scattered : Array Nat) (s : Fin 32) : Bool :=
  (List.finRange 7).all fun a => (List.finRange 7).all fun b =>
    let j := 7*a.val+b.val
    let d := dense[j]?.getD 0
    d == ThreeLimb.Words.two s.val a b && decide (d < 2^49) &&
      scattered[j]?.getD 0 == Slice.copies 49 1 d 49

end Seven.LimbMasks.Words
