module

public import Draft.Core.GateRequestIndex

@[expose] public section

/-! # Equality of mixed-radix words on their indexed coordinates -/

namespace Seven.GateTable

theorem encoded_agree (r : List ℕ) (a b : ℕ → ℕ) (h : ∀ j < r.length, a j=b j) :
    Slice.enc r a=Slice.enc r b := by
  induction r generalizing a b with
  | nil => rfl
  | cons x r ih =>
    change a 0*Slice.size r+Slice.enc r _=b 0*Slice.size r+Slice.enc r _
    rw [h 0 (by simp)]
    exact congrArg (b 0*Slice.size r+·) (ih _ _ (fun j hj => h (j+1) (by simpa using hj)))

end Seven.GateTable
