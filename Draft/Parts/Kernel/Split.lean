module

public import Draft.Parts.Kernel.Slice

@[expose] public section

/-!
# Splitting a table over orientations

A table over all `2^m` orientations of a large graph can be split into parts in which the directions of the
first `k` edges are fixed.  In a part the first `k` digits have the radix 1 (they are always 0), and the fixed
edges are written as plain arcs `A.when (arcN x y) (A.dig 0 1)` in the program, in the direction of the part.

* `fixD k o`: the digit vector of the orientation `o` in a part.
* `ok_fix`: it is in range for the radices `1, …, 1, 2, …, 2`.
* `fit_of`: an edge with a free direction gives `Fit`, as `edge_fit` does for unsplit tables.
* `fit_true`, `fit_false`: a fixed edge gives `Fit` when the direction of the orientation is the fixed one.
-/
namespace Seven.Slice

/-- the digits of an orientation in a part with `k` fixed edges -/
def fixD (k : Nat) (o : Nat → Bool) (j : Nat) : Nat := if j < k then 0 else (o j).toNat

theorem ok_fix (k m : Nat) (o : Nat → Bool) : Ok (List.replicate k 1 ++ List.replicate m 2) (fixD k o) := by
  intro j hj
  simp only [List.length_append, List.length_replicate] at hj
  rw [List.getD_eq_getElem?_getD]
  by_cases h : j < k
  · have e : (List.replicate k 1 ++ List.replicate m 2)[j]? = some 1 := by
      rw [List.getElem?_append_left (by simpa using h)]
      simp [h]
    rw [e]
    simp [fixD, h]
  · have e : (List.replicate k 1 ++ List.replicate m 2)[j]? = some 2 := by
      rw [List.getElem?_append_right (by simp; omega)]
      simp [List.getElem?_replicate] <;> omega
    rw [e]
    cases e' : o j <;> simp [fixD, h, e']

theorem fit_of {o : Nat → Bool} {k x y p : Nat} (hp : k ≤ p) (h : edge (sem (fixD k o)) x y p) :
    Fit (o p) x y := by
  have e : fixD k o p = (o p).toNat := by
    unfold fixD
    split <;> first | rfl | omega
  have h1 : (arcN x y ≠ 0 ∧ Nat.testBit 2 (fixD k o p) = true) ∨
      (arcN y x ≠ 0 ∧ Nat.testBit 1 (fixD k o p) = true) := h
  rw [e] at h1
  exact edge_fit (o := o) h1

theorem fit_true {o : Nat → Bool} {p x y : Nat} (ho : o p = true) (h : arcN x y ≠ 0) : Fit (o p) x y := by
  rw [ho]
  exact arcN_ne_zero.1 h

theorem fit_false {o : Nat → Bool} {p x y : Nat} (ho : o p = false) (h : arcN y x ≠ 0) : Fit (o p) x y := by
  rw [ho]
  exact arcN_ne_zero.1 h

end Seven.Slice
