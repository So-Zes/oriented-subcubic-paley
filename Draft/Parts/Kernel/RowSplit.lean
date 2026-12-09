module

public import Draft.Parts.Kernel.RowCache

@[expose] public section

/-!
# Gate rows checked in slices of their leading digits

A large table `coverage rad rs ws ||| exceptions B = Slice.ones rad` is checked as `Full rad [] rs ws B`
(`full_iff`), and `Full rad pre rs ws B` follows from the statements for the slices `pre ++ [t]`, `t < b`, where
`b` is the radix of the next digit:

* `full_of_slices`: all slices with the same words;
* `full_of_slices_sub`: each slice with its own words, all of them among `ws`.

The proof compares bits: bit `t · S + i` of a statement at `pre` is bit `i` of the statement at `pre ++ [t]`
(`covT_slice`), and the bounds `covT_lt` say that no bit is set above the width.
-/
namespace Seven.GateMirror

/-! ## Slices -/

section Slice
variable {pre rad r : List Nat} {b t i : Nat}

theorem colAt_slice (hd : rad.drop pre.length = b :: r) (ht : t < b) (hi : i < Slice.size r) (k : Kind) (j q : Nat) :
    (colAt pre rad k j q).testBit (t * Slice.size r + i) = (colAt (pre ++ [t]) rad k j q).testBit i := by
  have hd' : rad.drop (pre ++ [t]).length = r := by
    rw [List.length_append, List.length_singleton]
    exact drop_succ hd
  have top : (Slice.ones (b :: r)).testBit (t * Slice.size r + i) = true := by
    rw [ones_bit_iff, size_cons]
    exact decide_eq_true (slot_lt ht hi)
  have low : (Slice.ones r).testBit i = true := by
    rw [ones_bit_iff]
    exact decide_eq_true hi
  unfold colAt
  simp only [Slice.fdig_eq]
  rw [hd, hd']
  generalize k.atPort j (Fin.ofNat 7 (q / 7)) (Fin.ofNat 7 (q % 7)) = M
  by_cases h1 : j < pre.length
  · have h2 : j < (pre ++ [t]).length := by simp; omega
    have g : (pre ++ [t]).getD j 0 = pre.getD j 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h1]
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2), g]
    by_cases m : M.testBit (pre.getD j 0) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true m), ite_eq_left_of_eq_true _ _ (eq_true m), top, low]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false m), ite_eq_right_of_eq_false _ _ (eq_false m)]
      simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    by_cases h3 : j = pre.length
    · subst h3
      have h2 : pre.length < (pre ++ [t]).length := by simp
      have g : (pre ++ [t]).getD pre.length 0 = t := by simp [List.getD_eq_getElem?_getD]
      rw [ite_eq_left_of_eq_true _ _ (eq_true h2), g, Nat.sub_self]
      show (Slice.copies (Slice.size r) (Slice.ones r) M b).testBit (t * Slice.size r + i) = _
      rw [Slice.copies_bit M (Slice.ones_lt r) hi ht, low, Bool.and_true]
      by_cases m : M.testBit t = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true m), low, m]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false m)]
        simp [m]
    · have h2 : ¬ j < (pre ++ [t]).length := by simp; omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
      have e : j - pre.length = (j - (pre ++ [t]).length) + 1 := by simp; omega
      rw [e]
      show (Slice.copies (Slice.size r) (Slice.dig r (j - (pre ++ [t]).length) M) (Nat.sub (Nat.pow 2 b) 1) b).testBit
        (t * Slice.size r + i) = _
      rw [Slice.copies_bit _ (Slice.dig_lt r _ M) hi ht]
      have e2 : (Nat.sub (Nat.pow 2 b) 1) = 2 ^ b - 1 := rfl
      rw [e2, Nat.testBit_two_pow_sub_one, decide_eq_true ht, Bool.true_and]

theorem table_slice (hd : rad.drop pre.length = b :: r) (ht : t < b) (hi : i < Slice.size r) (rule : Rule) (q : Nat)
    (hq : q < 49) :
    ((tableAt pre rad rule).getD q 0).testBit (t * Slice.size r + i) =
      ((tableAt (pre ++ [t]) rad rule).getD q 0).testBit i := by
  cases rule with
  | direct x y => simp [tableAt]
  | port k x y j =>
    show (((List.range 49).map (colAt pre rad k j)).getD q 0).testBit _ =
      (((List.range 49).map (colAt (pre ++ [t]) rad k j)).getD q 0).testBit _
    rw [getD_map_range hq, getD_map_range hq]
    exact colAt_slice hd ht hi k j q

theorem cell_slice (hd : rad.drop pre.length = b :: r) (ht : t < b) (hi : i < Slice.size r) (c : Nat → Fin 7)
    (rule : Rule) :
    (cell (Slice.ones (b :: r)) c rule (tableAt pre rad rule)).testBit (t * Slice.size r + i) =
      (cell (Slice.ones r) c rule (tableAt (pre ++ [t]) rad rule)).testBit i := by
  cases rule with
  | direct x y =>
    show (if Slice.arcN (c x).val (c y).val = 0 then 0 else Slice.ones (b :: r)).testBit _ =
      (if Slice.arcN (c x).val (c y).val = 0 then 0 else Slice.ones r).testBit _
    by_cases h : Slice.arcN (c x).val (c y).val = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h)]
      simp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h), ones_bit_iff, ones_bit_iff,
        size_cons]
      rw [decide_eq_true (slot_lt ht hi), decide_eq_true hi]
  | port k x y j => exact table_slice hd ht hi _ _ (pair_lt c x y)

theorem rowT_slice (hd : rad.drop pre.length = b :: r) (ht : t < b) (hi : i < Slice.size r) (word : Nat) :
    ∀ rs : List Rule, (rowT (Slice.ones (b :: r)) word (tablesAt pre rad rs)).testBit (t * Slice.size r + i) =
      (rowT (Slice.ones r) word (tablesAt (pre ++ [t]) rad rs)).testBit i
  | [] => by
    show (Slice.ones (b :: r)).testBit _ = (Slice.ones r).testBit _
    rw [ones_bit_iff, ones_bit_iff, size_cons, decide_eq_true (slot_lt ht hi), decide_eq_true hi]
  | rule :: rs => by
    show (cell _ (colour word) rule (tableAt pre rad rule) &&& rowT _ word (tablesAt pre rad rs)).testBit _ =
      (cell _ (colour word) rule (tableAt (pre ++ [t]) rad rule) &&& rowT _ word (tablesAt (pre ++ [t]) rad rs)).testBit _
    rw [Nat.testBit_and, Nat.testBit_and, cell_slice hd ht hi, rowT_slice hd ht hi word rs]

theorem covT_slice (hd : rad.drop pre.length = b :: r) (ht : t < b) (hi : i < Slice.size r) (rs : List Rule) :
    ∀ ws : List Nat, (covT (Slice.ones (b :: r)) (tablesAt pre rad rs) ws).testBit (t * Slice.size r + i) =
      (covT (Slice.ones r) (tablesAt (pre ++ [t]) rad rs) ws).testBit i
  | [] => by simp [covT]
  | w :: ws => by
    show (rowT _ w (tablesAt pre rad rs) ||| covT _ (tablesAt pre rad rs) ws).testBit _ =
      (rowT _ w (tablesAt (pre ++ [t]) rad rs) ||| covT _ (tablesAt (pre ++ [t]) rad rs) ws).testBit _
    rw [Nat.testBit_or, Nat.testBit_or, rowT_slice hd ht hi, covT_slice hd ht hi rs ws]

end Slice

/-! ## Bounds -/

theorem colAt_lt (pre rad : List Nat) (k : Kind) (j q : Nat) : colAt pre rad k j q < 2 ^ Slice.size (rad.drop pre.length) := by
  unfold colAt
  split
  · split
    · exact Slice.ones_lt _
    · exact Nat.two_pow_pos _
  · rw [Slice.fdig_eq]
    exact Slice.dig_lt _ _ _

theorem table_lt (pre rad : List Nat) (rule : Rule) (q : Nat) :
    (tableAt pre rad rule).getD q 0 < 2 ^ Slice.size (rad.drop pre.length) := by
  rw [List.getD_eq_getElem?_getD]
  cases e : (tableAt pre rad rule)[q]? with
  | none => exact Nat.two_pow_pos _
  | some x =>
    have hx := List.mem_of_getElem? e
    cases rule with
    | direct => simp [tableAt] at hx
    | port k x' y' j =>
      obtain ⟨q', _, rfl⟩ := List.mem_map.1 hx
      exact colAt_lt pre rad k j q'

theorem cell_lt (pre rad : List Nat) (c : Nat → Fin 7) (rule : Rule) :
    cell (Slice.ones (rad.drop pre.length)) c rule (tableAt pre rad rule) < 2 ^ Slice.size (rad.drop pre.length) := by
  cases rule with
  | direct x y =>
    show (if Slice.arcN (c x).val (c y).val = 0 then 0 else Slice.ones (rad.drop pre.length)) < _
    split
    · exact Nat.two_pow_pos _
    · exact Slice.ones_lt _
  | port k x y j => exact table_lt pre rad _ _

theorem rowT_lt (pre rad : List Nat) (word : Nat) :
    ∀ rs : List Rule, rowT (Slice.ones (rad.drop pre.length)) word (tablesAt pre rad rs) <
      2 ^ Slice.size (rad.drop pre.length)
  | [] => Slice.ones_lt _
  | rule :: _ => Nat.lt_of_le_of_lt Nat.and_le_left (cell_lt pre rad _ rule)

theorem covT_lt (pre rad : List Nat) (rs : List Rule) :
    ∀ ws : List Nat, covT (Slice.ones (rad.drop pre.length)) (tablesAt pre rad rs) ws <
      2 ^ Slice.size (rad.drop pre.length)
  | [] => Nat.two_pow_pos _
  | w :: ws => Nat.or_lt_two_pow (rowT_lt pre rad w rs) (covT_lt pre rad rs ws)

/-! ## Assembling the slices -/

theorem full_of_slices {rad pre r : List Nat} {b : Nat} {rs : List Rule} {ws B : List Nat}
    (hd : rad.drop pre.length = b :: r) (hS : 0 < Slice.size r) (hB : B.all (fun n => n < b * Slice.size r) = true)
    (h : ∀ t, t < b → Full rad (pre ++ [t]) rs ws (sliceBad (Slice.size r) t B)) : Full rad pre rs ws B := by
  have hB' : ∀ n ∈ B, n < b * Slice.size r := fun n hn => of_decide_eq_true (List.all_eq_true.1 hB n hn)
  unfold Full
  apply Nat.eq_of_testBit_eq
  intro n
  rw [Nat.testBit_or]
  by_cases hn : n < b * Slice.size r
  · have e : n = n / Slice.size r * Slice.size r + n % Slice.size r := by
      have := Nat.div_add_mod n (Slice.size r)
      rw [Nat.mul_comm] at this
      omega
    have ht : n / Slice.size r < b := (Nat.div_lt_iff_lt_mul hS).2 hn
    have hi : n % Slice.size r < Slice.size r := Nat.mod_lt _ hS
    have full := h _ ht
    unfold Full at full
    rw [drop_full hd] at full
    rw [e, hd, covT_slice hd ht hi]
    have ex : (exceptions B).testBit (n / Slice.size r * Slice.size r + n % Slice.size r) =
        (exceptions (sliceBad (Slice.size r) (n / Slice.size r) B)).testBit (n % Slice.size r) := by
      apply Bool.eq_iff_iff.2
      rw [exceptions_bit, exceptions_bit, mem_sliceBad hi]
    rw [ex, ← Nat.testBit_or, full, ones_bit_iff, ones_bit_iff, size_cons, decide_eq_true hi,
      decide_eq_true (slot_lt ht hi)]
  · have low := covT_lt pre rad rs ws
    rw [hd, size_cons] at low
    rw [hd, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le low (Nat.pow_le_pow_right (by omega) (by omega))),
      ones_bit_iff, size_cons, decide_eq_false hn]
    have : (exceptions B).testBit n = false := by
      apply Bool.eq_false_iff.2
      intro m
      exact hn (hB' n ((exceptions_bit B n).1 m))
    rw [this]
    rfl
where
  drop_full {rad pre r : List Nat} {b t : Nat} (hd : rad.drop pre.length = b :: r) :
      rad.drop (pre ++ [t]).length = r := by
    rw [List.length_append, List.length_singleton]
    exact drop_succ hd

/-! ## Fewer words in a slice -/

theorem covT_of_mem {top : Nat} {rts : List (Rule × List Nat)} {w n : Nat} (hw : (rowT top w rts).testBit n = true) :
    ∀ {ws : List Nat}, w ∈ ws → (covT top rts ws).testBit n = true
  | [], h => absurd h (List.not_mem_nil)
  | v :: ws, h => by
    show (rowT top v rts ||| covT top rts ws).testBit n = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.1 h with e | h
    · exact Or.inl (e ▸ hw)
    · exact Or.inr (covT_of_mem hw h)

theorem covT_mono {top : Nat} {rts : List (Rule × List Nat)} {ws : List Nat} {n : Nat} :
    ∀ {ws' : List Nat}, (∀ w ∈ ws', w ∈ ws) → (covT top rts ws').testBit n = true → (covT top rts ws).testBit n = true
  | [], _, h => by simp [covT] at h
  | v :: vs, hs, h => by
    change (rowT top v rts ||| covT top rts vs).testBit n = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact covT_of_mem h (hs v (List.mem_cons_self ..))
    · exact covT_mono (fun w hw => hs w (List.mem_cons_of_mem _ hw)) h

theorem full_mono {rad pre : List Nat} {rs : List Rule} {ws ws' B : List Nat} (hs : ∀ w ∈ ws', w ∈ ws)
    (h : Full rad pre rs ws' B) : Full rad pre rs ws B := by
  unfold Full at h ⊢
  apply Nat.eq_of_testBit_eq
  intro n
  have hn := congrArg (fun x => Nat.testBit x n) h
  simp only [Nat.testBit_or] at hn ⊢
  by_cases m : n < Slice.size (rad.drop pre.length)
  · rw [ones_bit_iff, decide_eq_true m] at hn ⊢
    rcases Bool.or_eq_true _ _ ▸ hn with k | k
    · rw [covT_mono hs k, Bool.true_or]
    · rw [k, Bool.or_true]
  · rw [ones_bit_iff, decide_eq_false m] at hn ⊢
    have low := covT_lt pre rad rs ws
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le low (Nat.pow_le_pow_right (by omega) (by omega)))]
    rw [Bool.or_eq_false_iff] at hn
    rw [hn.2]
    rfl

/-- the slices may use fewer words, each of them among the words of the whole statement -/
theorem full_of_slices_sub {rad pre r : List Nat} {b : Nat} {rs : List Rule} {ws B : List Nat}
    (ws' : Nat → List Nat) (hd : rad.drop pre.length = b :: r) (hS : 0 < Slice.size r)
    (hB : B.all (fun n => n < b * Slice.size r) = true)
    (h : ∀ t, t < b → (ws' t).all (fun w => ws.contains w) = true ∧
      Full rad (pre ++ [t]) rs (ws' t) (sliceBad (Slice.size r) t B)) : Full rad pre rs ws B :=
  full_of_slices hd hS hB fun t ht => full_mono
    (fun w hw => by
      have := List.all_eq_true.1 (h t ht).1 w hw
      simpa using this) (h t ht).2

end Seven.GateMirror
