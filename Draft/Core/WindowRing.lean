module

public import Draft.Core.WindowMasks
public import Draft.Core.CycleChart

@[expose] public section

/-!
# Filling the rest of a directed cycle

Number the sites from 0 to k+4. The fixed exit is site 4. Successively
colour 5 through k+4 and then 0 from common outgoing neighbours. This
also colours site 0 correctly when the cycle has exactly five vertices.
-/

namespace Seven.CleanWindow

private noncomputable def nextColour (a b : Colour) : Colour := (exists_common true a b).choose

private theorem step_colour (a b : Colour) : paley a (nextColour a b) ∧ paley b (nextColour a b) :=
  (exists_common true a b).choose_spec

/-- Exactly three sites have a modified palette; all other sites receive an
incoming spoke from the colour named by their ordinary origin. -/
def palette {k : ℕ} (out : Site k → Colour) (m₁ m₂ m₃ : Mask) (i : Site k) : Mask :=
  match i.val with
  | 1 => m₁
  | 2 => m₂
  | 3 => m₃
  | _ => row (out i)

theorem colour_ring {k : ℕ} (out : Site k → Colour) (m₁ m₂ m₃ : Mask) (z : Colour)
    (exitColour : paley (out 4) z) (window : ∀ x, paley (out 0) x → ∃ b c d,
      bit m₁ b = true ∧ bit m₂ c = true ∧ bit m₃ d = true ∧
      paley x b ∧ paley b c ∧ paley c d ∧ paley d z) :
    ∃ f : Site k → Colour, (∀ i, paley (f i) (f (i+1))) ∧
      ∀ i, bit (palette out m₁ m₂ m₃ i) (f i) = true := by
  let idx (t : ℕ) : Site k := Fin.ofNat (k+5) (t+4)
  let walk : ℕ → Colour := Nat.rec z fun t c => nextColour c (out (idx (t+1)))
  have step (t : ℕ) : paley (walk t) (walk (t+1)) ∧ paley (out (idx (t+1))) (walk (t+1)) :=
    step_colour (walk t) (out (idx (t+1)))
  have back : idx (k+1) = 0 := Fin.ext (by change (k+5)%(k+5) = 0; simp)
  obtain ⟨b,c,d,b₁,c₂,d₃,first,second,third,fourth⟩ := window (walk (k+1)) (back ▸ (step k).2)
  let fill : ℕ → Colour
    | 0 => walk (k+1)
    | 1 => b
    | 2 => c
    | 3 => d
    | t+4 => walk t
  have along (t : ℕ) : paley (fill t) (fill (t+1)) := by
    match t with
    | 0 => exact first
    | 1 => exact second
    | 2 => exact third
    | 3 => exact fourth
    | u+4 => exact (step u).1
  have lower (i : Site k) : (i+1).val = (i.val+1)%(k+5) := by
    simp (disch := omega) [Fin.val_add,Nat.mod_eq_of_lt]
  refine ⟨fun i => fill i.val,fun i => ?_,?_⟩
  · change paley (fill i.val) (fill (i+1 : Site k).val)
    rw [lower]
    by_cases lt : i.val+1 < k+5
    · rw [Nat.mod_eq_of_lt lt]
      exact along _
    · have hi : i.val = k+4 := by omega
      rw [hi,show k+4+1 = k+5 by omega,Nat.mod_self]
      exact (step k).1
  · rintro ⟨t,ht⟩
    match t with
    | 0 =>
      apply bit_row.2
      change paley (out ⟨0,ht⟩) (walk (k+1))
      have site : idx (k+1) = ⟨0,ht⟩ := Fin.ext (by change (k+5)%(k+5) = 0; simp)
      simpa only [site] using (step k).2
    | 1 => exact b₁
    | 2 => exact c₂
    | 3 => exact d₃
    | 4 => exact bit_row.2 (by convert exitColour using 2; apply Fin.ext; simp [Nat.mod_eq_of_lt (by omega : 4 < k+5)])
    | j+5 =>
      have site : idx (j+1) = ⟨j+5,ht⟩ := Fin.ext (by change (j+5)%(k+5) = j+5; exact Nat.mod_eq_of_lt ht)
      apply bit_row.2
      change paley (out ⟨j+5,ht⟩) (walk (j+1))
      simpa only [site] using (step j).2

end Seven.CleanWindow
