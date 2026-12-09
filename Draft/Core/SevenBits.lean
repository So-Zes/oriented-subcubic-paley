module

public import Std

@[expose] public section

/-! # Packing the seven orientations of a small pentagon chart -/

namespace Seven

theorem seven_bits (a b c d e f g : Bool) : ∃ s : Fin 128,
    s.val.testBit 0 = a ∧ s.val.testBit 1 = b ∧ s.val.testBit 2 = c ∧ s.val.testBit 3 = d ∧
      s.val.testBit 4 = e ∧ s.val.testBit 5 = f ∧ s.val.testBit 6 = g := by
  refine ⟨⟨(a.toNat+2*b.toNat+4*c.toNat+8*d.toNat+16*e.toNat+32*f.toNat+64*g.toNat)%128,
    Nat.mod_lt _ (by decide)⟩,?_⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> decide +kernel

end Seven
