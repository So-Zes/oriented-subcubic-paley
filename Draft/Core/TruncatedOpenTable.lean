module

public import Draft.Core.TruncatedRowChecks

@[expose] public section

/-! # Reading the checked representatives for a fixed suffix -/

namespace Seven.OneOpen.Truncated

open CleanWindow

private theorem missing : ∀ z x : Colour, bit (omitted z) x = true ↔ x ≠ z := by decide +kernel

theorem starts : ∀ z x : Colour, check (record (seed z x)) true true (startRows z x) = true := by decide +kernel

theorem steps (i : Index) (x : Colour) :
    check (record (next i x)) (!(side (record i))) true (fixedRows (record i) x) = true := by
  have found := (Bool.and_eq_true_iff.1 (block_read blocks i)).2
  have read := List.all_eq_true.1 found x.val (List.mem_range.2 x.isLt)
  have eq : colourAt x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
  simpa only [eq,checkedStep] using read

private theorem terminals : ∀ r : Colour, bit (neighbourhood false 0) r = true →
    r=3 ∨ r=5 ∨ r=6 := by decide +kernel

theorem ends (i : Index) (r x : Colour) (edge : bit (neighbourhood false 0) r = true) :
    (meet (collected (record i) (closing r)) (neighbourhood false x)).val ≠ 0 := by
  have checked := (Bool.and_eq_true_iff.1 (block_read blocks i)).1
  obtain ⟨left,c⟩ := Bool.and_eq_true_iff.1 checked
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.1 left
  rcases terminals r edge with h | h | h <;> subst r
  exacts [meets_every_sound _ a x,meets_every_sound _ b x,meets_every_sound _ c x]

private theorem some_bit : ∀ m : Mask, m.val ≠ 0 → ∃ x : Colour, bit m x = true := by decide +kernel

theorem seed_hit {z x v : Colour} {j : Slot} (h : bit (startRows z x j) v = true) :
    ∃ c d, paley (arm j) c ∧ c ≠ z ∧ paley d c ∧ paley d x ∧ paley d v := by
  simp only [startRows,bit_sweep,bit_meet,bit_neighbourhood,missing,incident_true,incident_false] at h
  obtain ⟨d,⟨⟨c,⟨ac,ne⟩,dc⟩,dx⟩,dv⟩ := h
  exact ⟨c,d,ac,ne,dc,dx,dv⟩

theorem terminal_hit (i : Index) {r : Colour} (arc : paley r 0) (x : Colour) :
    ∃ j v b, bit (rowAt (record i) j) v = true ∧ paley (arm j) b ∧ paley b r ∧ paley v b ∧ paley v x := by
  obtain ⟨v,hit⟩ := some_bit _ (ends i r x (bit_neighbourhood.2 (incident_false.2 arc)))
  obtain ⟨close,last⟩ := bit_meet.1 hit
  obtain ⟨j,front,ok⟩ := bit_collected.1 close
  obtain ⟨b,ab,br,vb⟩ := bit_closing.1 ok
  exact ⟨j,v,b,front,ab,br,vb,incident_false.1 (bit_neighbourhood.1 last)⟩

end Seven.OneOpen.Truncated
