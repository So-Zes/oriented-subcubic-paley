module

public import Draft.Core.TwoOpenBank

@[expose] public section

/-! Whole-word comparisons for the nine seven-colour lanes. -/

namespace Seven.TwoOpen.Lanes

open CleanWindow OneOpen

private def pos (j : Pair) (x : Colour) := 7*j.val+x.val

private theorem entry (w : ℕ) (j : Pair) (x : Colour) :
    bit (TwoOpen.rowAt w j) x = w.testBit (pos j x) := by
  change ((w >>> (7*j.val)) % 2^7).testBit x.val = _
  calc
    _ = (decide (x.val < 7) && (w >>> (7*j.val)).testBit x.val) :=
      Nat.testBit_mod_two_pow _ 7 x.val
    _ = _ := by rw [decide_eq_true x.isLt,Bool.true_and,Nat.testBit_shiftRight,pos]

private def spreadBits (m : ℕ) := 72624976668147841*m

private theorem spread_digit : ∀ (m : Mask) (j : Pair) (x : Colour),
    (spreadBits m.val).testBit (pos j x) = bit m x := by decide +kernel

private def rotate (w : ℕ) (k : Colour) :=
  ((w <<< k.val) &&& spreadBits (128-2^k.val)) |||
    ((w >>> (7-k.val)) &&& spreadBits (2^k.val-1))

private theorem guards : ∀ (j : Pair) (x k : Colour),
    (spreadBits (128-2^k.val)).testBit (pos j x) = decide (k.val ≤ x.val) ∧
    (spreadBits (2^k.val-1)).testBit (pos j x) = decide (x.val < k.val) ∧
    (k.val ≤ x.val → k.val ≤ pos j x ∧ pos j x-k.val = pos j (x-k)) ∧
    (x.val < k.val → 7-k.val+pos j x = pos j (x-k)) := by decide +kernel

private theorem rotated (w : ℕ) (j : Pair) (x k : Colour) :
    (rotate w k).testBit (pos j x) = w.testBit (pos j (x-k)) := by
  obtain ⟨la,ra,left,right⟩ := guards j x k
  simp only [rotate,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight,la,ra]
  by_cases h : k.val ≤ x.val
  · obtain ⟨whole,atPos⟩ := left h
    simp [h,whole,atPos,Nat.not_lt_of_ge h]
  · have smaller := Nat.lt_of_not_ge h
    simp [h,smaller,right smaller]

private def wide (s : Bool) (w : ℕ) (m : Mask) : ℕ :=
  let v := w &&& spreadBits m.val
  if s then rotate v 1 ||| rotate v 2 ||| rotate v 4
  else rotate v 3 ||| rotate v 5 ||| rotate v 6

private theorem arcs : ∀ (s : Bool) (m : Mask) (x : Colour), bit (sweep s m) x =
    (if s then bit m (x-1) || bit m (x-2) || bit m (x-4)
     else bit m (x-3) || bit m (x-5) || bit m (x-6)) := by decide +kernel

private theorem bit_wide (s : Bool) (w : ℕ) (m : Mask) (j : Pair) (x : Colour) :
    (wide s w m).testBit (pos j x) = bit (sweep s (meet (TwoOpen.rowAt w j) m)) x := by
  have atMask (y : Colour) : (w &&& spreadBits m.val).testBit (pos j y) =
      bit (meet (TwoOpen.rowAt w j) m) y := by
    calc
      _ = (w.testBit (pos j y) && (spreadBits m.val).testBit (pos j y)) := Nat.testBit_and ..
      _ = (bit (TwoOpen.rowAt w j) y && bit m y) := by rw [entry,spread_digit]
      _ = _ := (Nat.testBit_and ..).symm
  cases s <;> simp only [wide,arcs,Bool.false_eq_true,ite_false,ite_true,Nat.testBit_or,rotated,atMask]

private theorem includes_iff (small big : Mask) : AlternatingPath.includes big small = true ↔
    ∀ x : Colour, bit small x = true → bit big x = true := by
  constructor
  · exact fun ok _ => AlternatingPath.includes_sound ok
  · intro included
    apply beq_iff_eq.2
    apply Nat.eq_of_testBit_eq
    intro n
    rw [Nat.testBit_and]
    by_cases lt : n < 7
    · let x : Colour := ⟨n,lt⟩
      by_cases hit : small.val.testBit n = true
      · have want := included x hit
        change big.val.testBit n = true at want
        simp [hit,want]
      · simp [Bool.eq_false_iff.2 hit]
    · have higher : 2^7 ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
      have above : small.val < 2^n := lt_of_lt_of_le small.isLt higher
      simp [Nat.testBit_lt_two_pow above]

private theorem mask_digit : ∀ (j : Pair) (x : Colour),
    (9223372036854775807 : ℕ).testBit (pos j x) = true := by decide +kernel

def flat (w target : ℕ) (pin : Bool) (m : Mask) : Bool :=
  let wanted := target &&& 9223372036854775807
  (TwoOpen.side target == !TwoOpen.side w) && (!TwoOpen.previous target || pin) &&
    ((wide (!TwoOpen.side w) w m &&& wanted) == wanted)

theorem read_flat {w target : ℕ} {pin : Bool} {m : Mask} (h : flat w target pin m = true) :
    TwoOpen.check target (!TwoOpen.side w) pin (fun j => sweep (!TwoOpen.side w) (meet (TwoOpen.rowAt w j) m)) = true := by
  let wanted := target &&& 9223372036854775807
  obtain ⟨controls,test⟩ := Bool.and_eq_true_iff.1 h
  have eq : wide (!TwoOpen.side w) w m &&& wanted = wanted := beq_iff_eq.1 test
  apply Bool.and_eq_true_iff.2
  refine ⟨controls,List.all_eq_true.2 (fun j _ => (includes_iff ..).2 ?_)⟩
  intro x observed
  have take : wanted.testBit (pos j x) = true := by
    change (target &&& 9223372036854775807).testBit (pos j x) = true
    rw [Nat.testBit_and,mask_digit,Bool.and_true,← entry]
    exact observed
  have both := congrArg (fun v : ℕ => v.testBit (pos j x)) eq
  rwa [Nat.testBit_and,take,Bool.and_true,bit_wide] at both

def step (g : Family) (w target : ℕ) (l : OneOpen.Letter) : Bool :=
  if isE g then decide (7 ≤ l.val) || flat w target false
    (neighbourhood (TwoOpen.side w) ⟨l.val % 7,Nat.mod_lt _ (by decide)⟩)
  else (TwoOpen.previous w && pinned l) || flat w target (pinned l) (palette (TwoOpen.side w) l)

theorem read_step {g : Family} {w target : ℕ} {l : OneOpen.Letter} (ok : step g w target l = true) :
    stepTest g w target l = true := by
  by_cases e : isE g = true
  · rw [step,ite_eq_left e] at ok
    rw [stepTest,ite_eq_left e]
    apply Bool.or_eq_true_iff.2
    rcases Bool.or_eq_true_iff.1 ok with a | b
    · exact Or.inl a
    · apply Or.inr
      have rows : stepRows g w l = (fun j => sweep (!TwoOpen.side w) (meet (TwoOpen.rowAt w j)
          (neighbourhood (TwoOpen.side w) ⟨l.val%7,Nat.mod_lt _ (by decide)⟩))) := by
        funext j
        rw [stepRows,ite_eq_left e]
      rw [rows]
      exact read_flat b
  · rw [step,ite_eq_right e] at ok
    rw [stepTest,ite_eq_right e]
    apply Bool.or_eq_true_iff.2
    rcases Bool.or_eq_true_iff.1 ok with a | b
    · exact Or.inl a
    · apply Or.inr
      have rows : stepRows g w l = (fun j => sweep (!TwoOpen.side w) (meet (TwoOpen.rowAt w j)
          (palette (TwoOpen.side w) l))) := by
        funext j
        rw [stepRows,ite_eq_right e]
      rw [rows]
      exact read_flat b

end Seven.TwoOpen.Lanes
