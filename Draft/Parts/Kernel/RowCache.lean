module

public import Draft.Parts.Kernel.Rows

@[expose] public section

/-!
# Checking the coverage of a gate row with cached columns

`coverage rad rs words` (copied in `Parts.Kernel.Rows`) builds the column `Slice.dig rad j m` of every rule anew for
every word: the kernel does not share a column between two words, because the mask `m` is written with the colours
of the word.  Here the columns of a rule are computed once, for all 49 pairs of colours of its two ends (`tableAt`),
and a row reads them from this list (`cell`, `rowT`, `covT`).

* `Slice.fdig`: `Slice.dig` with fewer intermediate numbers.  `Slice.dig` builds a column with one addition per copy
  and the kernel keeps every intermediate sum, so one level of radix `b` costs about `b / 2` numbers of the full
  width; `Slice.spread` builds the same sum in halves (about `log₂ b` numbers).  `Slice.fdig_eq`: `fdig = dig`.
* `Full rad pre rs ws B`: the statement for the digit vectors whose first digits are `pre`; the columns are those of
  the remaining radices `rad.drop pre.length`, and a column of a fixed digit is all or nothing.  The slices are
  assembled in `Parts.Kernel.RowSplit`.
* `full_iff`: the statement for `pre = []` is the equation of `coverage`; `coverageCached_eq`.
* `exceptions_bit`: the bits of `exceptions B` are the members of `B`; `sliceBad S t B`: the members of `B` in the
  slice `t` (of width `S`), shifted to the slice.
-/
namespace Seven.Slice

/-- the copies of the block `v` (width `w`) at the members `lo + k`, `k < 2 ^ d`, of `D`, in halves -/
def spread (w v D : Nat) : Nat → Nat → Nat
  | 0, lo => if D.testBit lo then v else 0
  | d + 1, lo => spread w v D d lo + (spread w v D d (lo + 2 ^ d)) <<< (2 ^ d * w)

/-- `Slice.dig` with `spread` on every level -/
def fdig : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | b :: r, 0, D => spread (size r) (ones r) (D % 2 ^ b) (b.log2 + 1) 0
  | b :: r, j + 1, D => spread (size r) (fdig r j D) ((2 ^ b - 1) % 2 ^ b) (b.log2 + 1) 0

theorem copies_append (w v E m : Nat) :
    ∀ n, copies w v E (m + n) = copies w v E m + 2 ^ (m * w) * copies w v (E >>> m) n
  | 0 => by simp [copies]
  | n + 1 => by
    rw [← Nat.add_assoc, copies_succ, copies_append w v E m n, copies_succ, Nat.testBit_shiftRight,
      Nat.add_mul, Nat.pow_add]
    generalize 2 ^ (m * w) = A
    generalize 2 ^ (n * w) = B
    rw [Nat.mul_add, Nat.mul_assoc]
    omega

theorem copies_congr {w v D E : Nat} : ∀ {n}, (∀ k, k < n → D.testBit k = E.testBit k) →
    copies w v D n = copies w v E n
  | 0, _ => rfl
  | n + 1, h => by
    rw [copies_succ, copies_succ, h n (by omega), copies_congr (fun k hk => h k (by omega))]

theorem spread_eq (w v D : Nat) : ∀ d lo, spread w v D d lo = copies w v (D >>> lo) (2 ^ d)
  | 0, lo => by
    show (if D.testBit lo then v else 0) = copies w v (D >>> lo) 1
    rw [copies_succ, Nat.testBit_shiftRight]
    simp [copies]
  | d + 1, lo => by
    show spread w v D d lo + (spread w v D d (lo + 2 ^ d)) <<< (2 ^ d * w) = _
    rw [spread_eq w v D d lo, spread_eq w v D d (lo + 2 ^ d), Nat.pow_succ, Nat.mul_two, copies_append,
      Nat.shiftLeft_eq, Nat.shiftRight_add, Nat.mul_comm (copies _ _ _ _) (2 ^ _)]

theorem spread_mod {w v D b d : Nat} (h : b ≤ 2 ^ d) : spread w v (D % 2 ^ b) d 0 = copies w v D b := by
  rw [spread_eq, Nat.shiftRight_zero, show 2 ^ d = b + (2 ^ d - b) by omega, copies_append,
    Nat.shiftRight_eq_zero _ _ (Nat.mod_lt _ (Nat.two_pow_pos b))]
  have z : ∀ n, copies w v 0 n = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [copies_succ, ih]; simp
  rw [z, Nat.mul_zero, Nat.add_zero]
  apply copies_congr
  intro k hk
  rw [Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and]

theorem fdig_eq : ∀ (rad : List Nat) (j D : Nat), fdig rad j D = dig rad j D
  | [], _, _ => rfl
  | b :: r, 0, D => spread_mod (Nat.le_of_lt Nat.lt_log2_self)
  | b :: r, j + 1, D => by
    show spread (size r) (fdig r j D) ((2 ^ b - 1) % 2 ^ b) (b.log2 + 1) 0 =
      copies (size r) (dig r j D) (Nat.sub (Nat.pow 2 b) 1) b
    rw [spread_mod (Nat.le_of_lt Nat.lt_log2_self), fdig_eq r j D]
    rfl

end Seven.Slice

namespace Seven.GateMirror

/-- the column of a port of kind `k` at digit `j` for the colour pair `(q / 7, q % 7)`, after fixing the digits `pre` -/
def colAt (pre rad : List Nat) (k : Kind) (j q : Nat) : Nat :=
  if j < pre.length then
    (if (k.atPort j (Fin.ofNat 7 (q / 7)) (Fin.ofNat 7 (q % 7))).testBit (pre.getD j 0) then
      Slice.ones (rad.drop pre.length) else 0)
  else Slice.fdig (rad.drop pre.length) (j - pre.length) (k.atPort j (Fin.ofNat 7 (q / 7)) (Fin.ofNat 7 (q % 7)))

/-- the 49 columns of a rule; empty for a direct arc -/
def tableAt (pre rad : List Nat) : Rule → List Nat
  | .direct .. => []
  | .port k _ _ j => (List.range 49).map (colAt pre rad k j)

/-- one entry of a row: a direct arc gives `top` or 0, a port reads its table -/
def cell (top : Nat) (c : Nat → Fin 7) (r : Rule) (t : List Nat) : Nat :=
  match r with
  | .direct x y => if Slice.arcN (c x).val (c y).val = 0 then 0 else top
  | .port _ x y _ => t.getD (7 * (c x).val + (c y).val) 0

/-- `row` with the columns read from tables -/
def rowT (top word : Nat) : List (Rule × List Nat) → Nat
  | [] => top
  | e :: es => cell top (colour word) e.1 e.2 &&& rowT top word es

/-- `coverage` with the columns read from tables -/
def covT (top : Nat) (rts : List (Rule × List Nat)) : List Nat → Nat
  | [] => 0
  | w :: ws => rowT top w rts ||| covT top rts ws

/-- the rules with their tables after fixing the digits `pre` -/
def tablesAt (pre rad : List Nat) (rs : List Rule) : List (Rule × List Nat) := rs.map fun r => (r, tableAt pre rad r)

/-- the table statement for the digit vectors that begin with `pre` -/
def Full (rad pre : List Nat) (rs : List Rule) (ws B : List Nat) : Prop :=
  covT (Slice.ones (rad.drop pre.length)) (tablesAt pre rad rs) ws ||| exceptions B = Slice.ones (rad.drop pre.length)

instance (rad pre : List Nat) (rs : List Rule) (ws B : List Nat) : Decidable (Full rad pre rs ws B) :=
  inferInstanceAs (Decidable (_ = _))

/-- the members of `B` in the slice number `t` of width `S`, shifted to the slice -/
def sliceBad (S t : Nat) (B : List Nat) : List Nat :=
  B.filterMap fun n => if t * S ≤ n ∧ n < t * S + S then some (n - t * S) else none

/-! ## Basic facts -/

theorem getD_map_range {f : Nat → Nat} {n q : Nat} (h : q < n) : ((List.range n).map f).getD q 0 = f q := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]

theorem pair_lt (c : Nat → Fin 7) (x y : Nat) : 7 * (c x).val + (c y).val < 49 := by
  have := (c x).isLt
  have := (c y).isLt
  omega

theorem exceptions_bit (B : List Nat) (n : Nat) : (exceptions B).testBit n = true ↔ n ∈ B := by
  induction B with
  | nil => simp [exceptions]
  | cons i B ih =>
    simp only [exceptions, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, ih,
      List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h

theorem mem_sliceBad {S t i : Nat} (hi : i < S) (B : List Nat) : i ∈ sliceBad S t B ↔ t * S + i ∈ B := by
  unfold sliceBad
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨n, hn, h⟩
    by_cases c : t * S ≤ n ∧ n < t * S + S
    · rw [ite_eq_left_iff.mpr (fun x => absurd c x)] at h
      · have e : n - t * S = i := Option.some.inj h
        have : n = t * S + i := by omega
        exact this ▸ hn
    · simp [c] at h
  · intro h
    refine ⟨t * S + i, h, ?_⟩
    have c : t * S ≤ t * S + i ∧ t * S + i < t * S + S := ⟨by omega, by omega⟩
    simp [c]

theorem ones_bit_iff (rad : List Nat) (n : Nat) : (Slice.ones rad).testBit n = decide (n < Slice.size rad) := by
  show (2 ^ Slice.size rad - 1).testBit n = _
  exact Nat.testBit_two_pow_sub_one _ _

theorem size_cons (b : Nat) (r : List Nat) : Slice.size (b :: r) = b * Slice.size r := rfl

theorem slot_lt {b S t i : Nat} (ht : t < b) (hi : i < S) : t * S + i < b * S := by
  have : (t + 1) * S ≤ b * S := Nat.mul_le_mul_right _ ht
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

theorem drop_succ {l r : List Nat} {n b : Nat} (h : l.drop n = b :: r) : l.drop (n + 1) = r := by
  rw [← List.drop_drop, h]
  rfl

/-! ## The statement without fixed digits is the equation of `coverage` -/

theorem cell_zero (rad : List Nat) (c : Nat → Fin 7) (r : Rule) :
    cell (Slice.ones rad) c r (tableAt [] rad r) = r.column rad c := by
  cases r with
  | direct x y => rfl
  | port k x y j =>
    have e1 : (7 * (c x).val + (c y).val) / 7 = (c x).val := by have := (c y).isLt; omega
    have e2 : (7 * (c x).val + (c y).val) % 7 = (c y).val := by have := (c y).isLt; omega
    show ((List.range 49).map (colAt [] rad k j)).getD (7 * (c x).val + (c y).val) 0 = _
    rw [getD_map_range (pair_lt c x y)]
    simp [colAt, e1, e2, Rule.column, Slice.fdig_eq]

theorem rowT_zero (rad : List Nat) (word : Nat) :
    ∀ rs : List Rule, rowT (Slice.ones rad) word (tablesAt [] rad rs) = row rad word rs
  | [] => rfl
  | r :: rs => by
    show cell (Slice.ones rad) (colour word) r (tableAt [] rad r) &&& rowT (Slice.ones rad) word (tablesAt [] rad rs) = _
    rw [cell_zero, rowT_zero rad word rs]
    rfl

theorem covT_zero (rad : List Nat) (rs : List Rule) :
    ∀ ws : List Nat, covT (Slice.ones rad) (tablesAt [] rad rs) ws = coverage rad rs ws
  | [] => rfl
  | w :: ws => by
    show rowT (Slice.ones rad) w (tablesAt [] rad rs) ||| covT (Slice.ones rad) (tablesAt [] rad rs) ws = _
    rw [rowT_zero, covT_zero rad rs ws]
    rfl

theorem full_iff (rad : List Nat) (rs : List Rule) (ws B : List Nat) :
    coverage rad rs ws ||| exceptions B = Slice.ones rad ↔ Full rad [] rs ws B := by
  show _ ↔ covT (Slice.ones rad) (tablesAt [] rad rs) ws ||| exceptions B = Slice.ones rad
  rw [covT_zero]

/-! ## The names used by the tables -/

/-- `coverage` with the columns read from the tables of all 49 colour pairs -/
def coverageCached (rad : List Nat) (rs : List Rule) (ws : List Nat) : Nat :=
  covT (Slice.ones rad) (tablesAt [] rad rs) ws

theorem coverageCached_eq (rad : List Nat) (rs : List Rule) (ws : List Nat) :
    coverageCached rad rs ws = coverage rad rs ws :=
  covT_zero rad rs ws

end Seven.GateMirror
