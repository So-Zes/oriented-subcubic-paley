module

public import Draft.Core.GrownCheck

@[expose] public section

/-!
# Closed numerical operands for each enlarged-square check

The square and the secondary strategy masks are certified separately.
The test of the 343 boundary assignments can then use the two literal
numbers directly. This bounds the live reduction at each row.
-/

namespace Seven.SquareGrow

theorem Row.certify (r : Row) (sq ac : ℕ)
    (m : (SquareMasks.squareMask r.o.val == sq) = true)
    (a : (r.choice.mask == ac) = true)
    (test : (decide r.choice.Legal && ((requests r.choice).isEmpty &&
      decide (∀ x y z : Fin 7, r.sample sq ac x y z = true))) = true) : r.valid=true := by
  have hs : SquareMasks.squareMask r.o.val = sq := beq_iff_eq.mp m
  have ha : r.choice.mask = ac := beq_iff_eq.mp a
  unfold Row.valid
  rw [hs,ha]
  exact test

end Seven.SquareGrow
