module

public import Draft.Core.PathStateMasks

@[expose] public section

/-!
# Mask semantics for the one-open-arm invariant

The endpoint at the start of the open arm is normalised to colour zero.
Its three possible colours index three seven-bit rows. The two remaining
state bits are the next type and whether the previous site was pinned.
-/

namespace Seven.OneOpen

open CleanWindow

theorem bit_sweep {s : Bool} {m : Mask} {x : Colour} : bit (sweep s m) x = true ↔
    ∃ y, bit m y = true ∧ incident s y x := by
  cases s <;> simp [sweep,AlternatingPath.bit_post,and_comm]

@[simp] theorem bit_neighbourhood {s : Bool} {a x : Colour} : bit (neighbourhood s a) x = true ↔ incident s a x := by
  rw [neighbourhood,AlternatingPath.bit_port,incident_not]

theorem read {w : ℕ} {t p : Bool} {U : Slot → Mask} (h : check w t p U = true) :
    side w = t ∧ (previous w = true → p = true) ∧ ∀ j x, bit (rowAt w j) x = true → bit (U j) x = true := by
  obtain ⟨flags,rows⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨type,allowed⟩ := Bool.and_eq_true_iff.1 flags
  exact ⟨beq_iff_eq.1 type,fun old => by simpa only [old,Bool.not_true,Bool.false_or] using allowed,
    fun j x hx => AlternatingPath.includes_sound (List.all_eq_true.1 rows j (List.mem_finRange j)) hx⟩

/-- The last arm can be coloured between the first arm and r, and
receives an arc from the path site x. -/
theorem bit_closing {r x : Colour} {j : Slot} : bit (closing r j) x = true ↔
    ∃ b, paley (arm j) b ∧ paley b r ∧ paley x b := by
  simp [closing,bit_sweep,and_assoc]

theorem bit_collected {w : ℕ} {last : Slot → Mask} {x : Colour} : bit (collected w last) x = true ↔
    ∃ j, bit (rowAt w j) x = true ∧ bit (last j) x = true := by
  rw [collected,bit_join,bit_join,bit_meet,bit_meet,bit_meet]
  constructor
  · rintro (a | b | c)
    exacts [⟨0,a⟩,⟨1,b⟩,⟨2,c⟩]
  · rintro ⟨j,h⟩
    fin_cases j <;> tauto

theorem large_sound : ∀ m : Mask, large m = true ↔ 3 ≤ (view m).card := by decide +kernel

end Seven.OneOpen
