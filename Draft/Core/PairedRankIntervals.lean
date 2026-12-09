module

public import Draft.Core.PairedRowBlocks

@[expose] public section

/-! Checked intervals inside one 32-state rank of a paired path table. -/

namespace Seven.TwoOpen.CheckedRows

def interval (g : Family) (entries : Array ℕ) (hints : Array (ℕ × ℕ))
    (b first width : ℕ) : Bool :=
  (List.range width).all fun d =>
    let n := first + d
    row g entries (index g (224 * b + n)) (rowAnswers g hints n)

theorem block_of_intervals {g : Family} {entries : Array ℕ} {hints : Array (ℕ × ℕ)}
    {b : ℕ} {rank : Fin 7}
    (cert : ∀ q : Fin 4, interval g entries hints b (32 * rank.val + 8 * q.val) 8 = true) :
    block g entries hints b rank = true := by
  apply List.all_eq_true.2
  intro d membership
  have bound : d < 32 := List.mem_range.1 membership
  let q : Fin 4 := ⟨d / 8, by omega⟩
  have checked := List.all_eq_true.1 (cert q) (d % 8) (List.mem_range.2 (Nat.mod_lt _ (by decide)))
  have split : 32 * rank.val + 8 * q.val + d % 8 = 32 * rank.val + d := by
    change 32 * rank.val + 8 * (d / 8) + d % 8 = 32 * rank.val + d
    omega
  change row g entries (index g (224 * b + (32 * rank.val + 8 * q.val + d % 8)))
    (rowAnswers g hints (32 * rank.val + 8 * q.val + d % 8)) = true at checked
  rw [split] at checked
  exact checked

end Seven.TwoOpen.CheckedRows
