module

public import Draft.Core.TwoSiteCases0
public import Draft.Core.TwoSiteCases1
public import Draft.Core.TwoSiteCases2
public import Draft.Core.TwoSiteCases3
public import Draft.Core.TwoSiteCases4
public import Draft.Core.TwoSiteCases5
public import Draft.Core.TwoSiteCases6
public import Draft.Core.TwoSiteCases7
public import Draft.Core.TwoSiteCases8
public import Draft.Core.TwoSiteCases9
public import Draft.Core.TwoSiteCases10
public import Draft.Core.TwoSiteCases11
public import Draft.Core.TwoSiteCases12

@[expose] public section

/-! All four-edge placements on all the elementary and sporadic models. -/

namespace Seven.TwoSites
open PairTable

theorem shape_blocked {l ms : List Edge} (shape : Shape l) (sub : ms.Sublist l)
    (len : ms.length = 4) (j : ℕ) (hj : j < 16) :
    ¬ Girth5 (frame l ms j).toFinset ∨ ¬ NoSharedPentagon (frame l ms j).toFinset := by
  cases shape with
  | gamma r k =>
    cases r <;> cases k
    · exact model0_blocked sub len j hj
    · exact model1_blocked sub len j hj
    · exact model2_blocked sub len j hj
    · exact model3_blocked sub len j hj
  | square s r k t b =>
    cases s <;> cases r <;> cases k <;> cases t <;> cases b
    · exact model4_blocked sub len j hj
    · exact model5_blocked sub len j hj
    · exact model6_blocked sub len j hj
    · exact model7_blocked sub len j hj
    · exact model8_blocked sub len j hj
    · exact model9_blocked sub len j hj
    · exact model10_blocked sub len j hj
    · exact model11_blocked sub len j hj
    · exact model12_blocked sub len j hj
    · exact model13_blocked sub len j hj
    · exact model14_blocked sub len j hj
    · exact model15_blocked sub len j hj
    · exact model16_blocked sub len j hj
    · exact model17_blocked sub len j hj
    · exact model18_blocked sub len j hj
    · exact model19_blocked sub len j hj
    · exact model20_blocked sub len j hj
    · exact model21_blocked sub len j hj
    · exact model22_blocked sub len j hj
    · exact model23_blocked sub len j hj
    · exact model24_blocked sub len j hj
    · exact model25_blocked sub len j hj
    · exact model26_blocked sub len j hj
    · exact model27_blocked sub len j hj
    · exact model28_blocked sub len j hj
    · exact model29_blocked sub len j hj
    · exact model30_blocked sub len j hj
    · exact model31_blocked sub len j hj
    · exact model32_blocked sub len j hj
    · exact model33_blocked sub len j hj
    · exact model34_blocked sub len j hj
    · exact model35_blocked sub len j hj
  | spor _ hk =>
    simp only [sporadic,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact model36_blocked sub len j hj
    · exact model37_blocked sub len j hj
    · exact model38_blocked sub len j hj
    · exact model39_blocked sub len j hj
  | reversed l hk =>
    simp only [sporadic,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact model40_blocked sub len j hj
    · exact model41_blocked sub len j hj
    · exact model42_blocked sub len j hj
    · exact model43_blocked sub len j hj

end Seven.TwoSites
