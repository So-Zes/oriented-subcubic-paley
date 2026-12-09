module

public import Draft.Core.ThroughContactClaims

@[expose] public section

/-! A selected column certifies the contact edges for the same witness key. -/

namespace Seven.Through.Frame.Pattern

theorem Rule.mask_at (r : Rule) {keys : Nat → Nat} {count fixed top i c : Nat}
    {xs codes : List Nat} {t : Chart} (columns : t.Agrees codes) (entry : codes[i]? = some c)
    (seen : (r.area keys count fixed top xs t).testBit i = true) :
    r.key < count ∧ keys r.key &&& (fixed ||| contactBits xs c) = keys r.key := by
  unfold Rule.area at seen
  split at seen
  next yes =>
    obtain ⟨small, mask⟩ := Bool.and_eq_true_iff.1 yes
    have contains := beq_iff_eq.1 mask
    have ports := intersection_read columns entry seen
    refine ⟨of_decide_eq_true small, ?_⟩
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    cases bit : (keys r.key).testBit j with
    | false => rfl
    | true =>
      have old := congrArg (fun k : Nat => k.testBit j) contains
      simp only [Nat.testBit_and, bit, Bool.true_and, Nat.testBit_or, Bool.or_eq_true] at old
      rw [Bool.true_and, Nat.testBit_or, Bool.or_eq_true]
      exact old.imp_right (required_read ports)
  next => simp at seen

end Seven.Through.Frame.Pattern
