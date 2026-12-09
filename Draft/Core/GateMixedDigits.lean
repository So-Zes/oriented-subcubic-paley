module

public import Draft.Core.GateDigits

@[expose] public section

/-! # Mixed-radix coordinates of an arbitrary in-range boundary index -/

namespace Seven.GateTable

private theorem tail_positive {b w : Nat} {bs : List Nat} (h : w < Slice.size (b::bs)) : 0 < Slice.size bs := by
  by_cases pos : 0 < Slice.size bs
  · exact pos
  · have z : Slice.size bs=0 := by omega
    simp [Slice.size,z] at h

theorem fetch_ok {bs : List Nat} {w : Nat} (h : w < Slice.size bs) : Slice.Ok bs (fetch bs w) := by
  induction bs generalizing w with
  | nil => intro j hj; simp at hj
  | cons b bs ih =>
    intro j hj
    have pos := tail_positive h
    have tail := Nat.mod_lt w pos
    cases j with
    | zero =>
      change w/Slice.size bs < b
      exact (Nat.div_lt_iff_lt_mul pos).2 h
    | succ j => exact ih tail j (by simpa using hj)

theorem encode_fetch {bs : List Nat} {w : Nat} (h : w < Slice.size bs) : Slice.enc bs (fetch bs w)=w := by
  induction bs generalizing w with
  | nil => simp [Slice.size] at h; change 0=w; omega
  | cons b bs ih =>
    have pos := tail_positive h
    change w/Slice.size bs*Slice.size bs+Slice.enc bs (fetch bs (w%Slice.size bs))=w
    rw [ih (Nat.mod_lt _ pos),Nat.div_add_mod']

end Seven.GateTable
