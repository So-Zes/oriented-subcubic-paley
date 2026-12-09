module

public import Draft.Core.GatePublishedPlanRead
public import Draft.Core.GateG1Codes
public import Draft.Core.RefereeG1.Requests1Page0
public import Draft.Core.RefereeG1.Requests1Page1
public import Draft.Core.RefereeG1.Requests1Page2
public import Draft.Core.RefereeG1.Requests1Page3
public import Draft.Core.RefereeG1.Requests1Page4

@[expose] public section

/-! # Published rows on the vertices of one physical gate -/

namespace Seven.GateG1.Words1

open GateCore GateTable GateSheet

def codes : List ℕ := ((Requests1Page0.codes ++ Requests1Page1.codes) ++ (Requests1Page2.codes ++ (Requests1Page3.codes ++ Requests1Page4.codes)))

private theorem recorded : ∀ w ∈ codes, Published.Row (stencil GateBits.models[1]! w) := by
  simp only [codes, List.forall_mem_append]
  exact ⟨⟨Requests1Page0.rows, Requests1Page1.rows⟩, ⟨Requests1Page2.rows, ⟨Requests1Page3.rows, Requests1Page4.rows⟩⟩⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem listed : exceptions model1 = exceptions codes := by decide +kernel

theorem rows : ∀ w ∈ model1, (packedStencil 1 w).RowBank := by
  intro w hw
  have member := (exception_bit model1 w).2 hw
  rw [listed] at member
  exact Published.Row.read (recorded w ((exception_bit codes w).1 member))

end Seven.GateG1.Words1
