module

public import Draft.Core.GateG1Rows
public import Draft.Core.RefereeG1.Words0
public import Draft.Core.RefereeG1.Words1
public import Draft.Core.RefereeG1.Words2
public import Draft.Core.RefereeG1.Words3
public import Draft.Core.RefereeG1.Words4
public import Draft.Core.RefereeG1.Words5
public import Draft.Core.RefereeG1.Words6
public import Draft.Core.RefereeG1.Words7
public import Draft.Core.RefereeG1.Words8
public import Draft.Core.RefereeG1.Words9

@[expose] public section

/-! # The 2,135 canonical G1 certificates as physical gate rows -/

namespace Seven.GateG1
open GateCore GateTable

theorem rows : G1Rows := by
  intro j
  fin_cases j
  · exact Words0.rows
  · exact Words1.rows
  · exact Words2.rows
  · exact Words3.rows
  · exact Words4.rows
  · exact fun w hw => (Words5.rows w hw).1
  · exact fun w hw => (Words6.rows w hw).1
  · exact Words7.rows
  · exact fun w hw => (Words8.rows w hw).1
  · exact Words9.rows
  · intro w hw
    change w ∈ ([] : List ℕ) at hw
    exact (List.not_mem_nil hw).elim
  · intro w hw
    change w ∈ ([] : List ℕ) at hw
    exact (List.not_mem_nil hw).elim
  · intro w hw
    change w ∈ ([] : List ℕ) at hw
    exact (List.not_mem_nil hw).elim

theorem full_rows : G1FullRows := by
  intro j w selected hw
  rcases selected with rfl | rfl | rfl
  · exact (Words8.rows w hw).2
  · exact (Words5.rows w hw).2
  · exact (Words6.rows w hw).2

end Seven.GateG1
