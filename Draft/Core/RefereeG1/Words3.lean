module

public import Draft.Core.GatePublishedPlanRead
public import Draft.Core.GateG1Codes
public import Draft.Core.RefereeG1.Requests3Page0
public import Draft.Core.RefereeG1.Requests3Page1
public import Draft.Core.RefereeG1.Requests3Page2
public import Draft.Core.RefereeG1.Requests3Page3
public import Draft.Core.RefereeG1.Requests3Page4
public import Draft.Core.RefereeG1.Requests3Page5
public import Draft.Core.RefereeG1.Requests3Page6
public import Draft.Core.RefereeG1.Requests3Page7
public import Draft.Core.RefereeG1.Requests3Page8
public import Draft.Core.RefereeG1.Requests3Page9
public import Draft.Core.RefereeG1.Requests3Page10

@[expose] public section

/-! # Published rows on the vertices of one physical gate -/

namespace Seven.GateG1.Words3

open GateCore GateTable GateSheet

def codes : List ℕ := (((Requests3Page0.codes ++ Requests3Page1.codes) ++ (Requests3Page2.codes ++ (Requests3Page3.codes ++ Requests3Page4.codes))) ++ ((Requests3Page5.codes ++ (Requests3Page6.codes ++ Requests3Page7.codes)) ++ (Requests3Page8.codes ++ (Requests3Page9.codes ++ Requests3Page10.codes))))

private theorem recorded : ∀ w ∈ codes, Published.Row (stencil GateBits.models[3]! w) := by
  simp only [codes, List.forall_mem_append]
  exact ⟨⟨⟨Requests3Page0.rows, Requests3Page1.rows⟩, ⟨Requests3Page2.rows, ⟨Requests3Page3.rows, Requests3Page4.rows⟩⟩⟩, ⟨⟨Requests3Page5.rows, ⟨Requests3Page6.rows, Requests3Page7.rows⟩⟩, ⟨Requests3Page8.rows, ⟨Requests3Page9.rows, Requests3Page10.rows⟩⟩⟩⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem listed : exceptions model3 = exceptions codes := by decide +kernel

theorem rows : ∀ w ∈ model3, (packedStencil 3 w).RowBank := by
  intro w hw
  have member := (exception_bit model3 w).2 hw
  rw [listed] at member
  exact Published.Row.read (recorded w ((exception_bit codes w).1 member))

end Seven.GateG1.Words3
