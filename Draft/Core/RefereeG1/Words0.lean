module

public import Draft.Core.GatePublishedPlanRead
public import Draft.Core.GateG1Codes
public import Draft.Core.RefereeG1.Requests0Page0
public import Draft.Core.RefereeG1.Requests0Page1
public import Draft.Core.RefereeG1.Requests0Page2
public import Draft.Core.RefereeG1.Requests0Page3

@[expose] public section

/-! # Published rows on the vertices of one physical gate -/

namespace Seven.GateG1.Words0

open GateCore GateTable GateSheet

def codes : List ℕ := ((Requests0Page0.codes ++ Requests0Page1.codes) ++ (Requests0Page2.codes ++ Requests0Page3.codes))

private theorem recorded : ∀ w ∈ codes, Published.Row (stencil GateBits.models[0]! w) := by
  simp only [codes, List.forall_mem_append]
  exact ⟨⟨Requests0Page0.rows, Requests0Page1.rows⟩, ⟨Requests0Page2.rows, Requests0Page3.rows⟩⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem listed : exceptions model0 = exceptions codes := by decide +kernel

theorem rows : ∀ w ∈ model0, (packedStencil 0 w).RowBank := by
  intro w hw
  have member := (exception_bit model0 w).2 hw
  rw [listed] at member
  exact Published.Row.read (recorded w ((exception_bit codes w).1 member))

end Seven.GateG1.Words0
