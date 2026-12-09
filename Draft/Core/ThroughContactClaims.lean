module

public import Draft.Core.ThroughPatternNumeric
public import Draft.Core.ThroughPortCodes

@[expose] public section

/-!
# Contact edges used by one through-pentagon witness

An erased edge has two numbered ends. A request specifies which end is
attached to which of the five patch vertices. The bits of its column
are the physical port orders satisfying that request.
-/

namespace Seven.Through.Frame.Pattern


theorem column_read {codes : List Nat} {slot digit i code : Nat}
    (at_i : codes[i]? = some code) (hit : (column slot digit codes).testBit i = true) :
    portDigit code slot = digit := by
  induction codes generalizing i with
  | nil => simp at at_i
  | cons c cs ih =>
    cases i with
    | zero =>
      have eq : c = code := Option.some.inj at_i
      subst code
      by_contra miss
      simp [column, miss, Nat.testBit_zero] at hit
    | succ i =>
      apply ih (show cs[i]? = some code from at_i)
      rw [Nat.testBit_succ, column] at hit
      have lower : ((if portDigit c slot = digit then 1 else 0) + 2 * column slot digit cs) / 2 =
          column slot digit cs := by split <;> omega
      rwa [lower] at hit


theorem intersection_read {top : Nat} {t : Chart} {codes : List Nat} {rs : List Request}
    {code i : Nat} (agrees : t.Agrees codes) (entry : codes[i]? = some code)
    (hit : (intersection top t rs).testBit i = true) :
    ∀ r ∈ rs, portDigit code r.1.val = 9+r.2.val := by
  induction rs with
  | nil => simp
  | cons q qs ih =>
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.1 ((Nat.testBit_and ..) ▸ hit)
    intro r membership
    rcases List.mem_cons.1 membership with same | rest
    · subst r
      apply column_read entry
      rwa [← agrees q.1 q.2]
    · exact ih tail r rest


private theorem contact_bit {xs : List Nat} {pos x digit code i : Nat}
    (entry : xs[pos]? = some x) (aligned : portDigit code pos = digit)
    (hit : (2 ^ (16*x+digit) : Nat).testBit i = true) : (contactBits xs code).testBit i = true := by
  induction xs generalizing pos code with
  | nil => simp at entry
  | cons y ys ih =>
    rw [contactBits, Nat.testBit_or, Bool.or_eq_true]
    cases pos with
    | zero =>
      have eq : y = x := Option.some.inj entry
      change code%16 = digit at aligned
      exact Or.inl (by simpa only [eq, aligned] using hit)
    | succ pos => exact Or.inr (ih (show ys[pos]? = some x from entry) aligned)

theorem required_read {rs : List Request} {xs : List Nat} {code i : Nat}
    (aligned : ∀ r ∈ rs, portDigit code r.1.val = 9+r.2.val)
    (hit : (required xs rs).testBit i = true) : (contactBits xs code).testBit i = true := by
  induction rs with
  | nil => simp [required] at hit
  | cons r rs ih =>
    rw [required, Nat.testBit_or, Bool.or_eq_true] at hit
    rcases hit with one | tail
    · cases h : xs[r.1.val]? with
      | none => simp [edge, h] at one
      | some x =>
        exact contact_bit h (aligned r (.head rs)) (by simpa only [edge, h] using one)
    · exact ih (fun a ha => aligned a (.tail r ha)) tail

end Seven.Through.Frame.Pattern
