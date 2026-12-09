module

public import Draft.Core.GatePublishedPlanRead
public import Draft.Core.GateG1Codes
public import Draft.Core.RefereeG1.Requests9Page0
public import Draft.Core.RefereeG1.Requests9Page1
public import Draft.Core.RefereeG1.Requests9Page2
public import Draft.Core.RefereeG1.Requests9Page3
public import Draft.Core.RefereeG1.Requests9Page4
public import Draft.Core.RefereeG1.Requests9Page5
public import Draft.Core.RefereeG1.Requests9Page6
public import Draft.Core.RefereeG1.Requests9Page7
public import Draft.Core.RefereeG1.Requests9Page8
public import Draft.Core.RefereeG1.Requests9Page9
public import Draft.Core.RefereeG1.Requests9Page10
public import Draft.Core.RefereeG1.Requests9Page11

@[expose] public section

/-! # Published rows on the vertices of one physical gate -/

namespace Seven.GateG1.Words9

open GateCore GateTable GateSheet

def codes : List ℕ := (((Requests9Page0.codes ++ (Requests9Page1.codes ++ Requests9Page2.codes)) ++ (Requests9Page3.codes ++ (Requests9Page4.codes ++ Requests9Page5.codes))) ++ ((Requests9Page6.codes ++ (Requests9Page7.codes ++ Requests9Page8.codes)) ++ (Requests9Page9.codes ++ (Requests9Page10.codes ++ Requests9Page11.codes))))

private theorem recorded : ∀ w ∈ codes, Published.Row (stencil GateBits.models[9]! w) := by
  simp only [codes, List.forall_mem_append]
  exact ⟨⟨⟨Requests9Page0.rows, ⟨Requests9Page1.rows, Requests9Page2.rows⟩⟩, ⟨Requests9Page3.rows, ⟨Requests9Page4.rows, Requests9Page5.rows⟩⟩⟩, ⟨⟨Requests9Page6.rows, ⟨Requests9Page7.rows, Requests9Page8.rows⟩⟩, ⟨Requests9Page9.rows, ⟨Requests9Page10.rows, Requests9Page11.rows⟩⟩⟩⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem listed : exceptions model9 = exceptions codes := by decide +kernel

theorem rows : ∀ w ∈ model9, (packedStencil 9 w).RowBank := by
  intro w hw
  have member := (exception_bit model9 w).2 hw
  rw [listed] at member
  exact Published.Row.read (recorded w ((exception_bit codes w).1 member))

end Seven.GateG1.Words9
