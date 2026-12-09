module

public import Draft.Core.TwoSiteCubePart0
public import Draft.Core.TwoSiteCubePart1
public import Draft.Core.TwoSiteCubePart2

@[expose] public section

/-! Combine the three verified pieces of the reversed-cube certificate. -/

namespace Seven.TwoSites
open PairTable

theorem model43_cert : lightVerified witnesses model43Rows (((sporadic[3]?.getD []).map Prod.swap)) = true := by
  change cubeRows.all cubeTest = true
  conv_lhs => rw [← List.take_append_drop 165 cubeRows, List.all_append]
  have tail : (cubeRows.drop 165).all cubeTest = true := by
    conv_lhs => rw [← List.take_append_drop 165 (cubeRows.drop 165), List.all_append]
    rw [cubePart1,cubePart2,Bool.and_true]
  rw [cubePart0,tail,Bool.and_true]
theorem model43_blocked {ms : List Edge} (sub : ms.Sublist (((sporadic[3]?.getD []).map Prod.swap))) (h : ms.length = 4)
    (j : ℕ) (hj : j < 16) :
    ¬ Girth5 (frame (((sporadic[3]?.getD []).map Prod.swap)) ms j).toFinset ∨ ¬ NoSharedPentagon (frame (((sporadic[3]?.getD []).map Prod.swap)) ms j).toFinset :=
  lightVerified_sound model43_cert sub h j hj

end Seven.TwoSites
