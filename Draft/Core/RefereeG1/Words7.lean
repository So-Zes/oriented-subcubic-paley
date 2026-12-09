module

public import Draft.Core.GatePublishedPlanRead
public import Draft.Core.GateG1Codes
public import Draft.Core.RefereeG1.Requests7Page0

@[expose] public section

/-! # Published rows on the vertices of one physical gate -/

namespace Seven.GateG1.Words7

open GateCore GateTable GateSheet

def codes : List ℕ := Requests7Page0.codes

private theorem recorded : ∀ w ∈ codes, Published.Row (stencil GateBits.models[7]! w) := by
  exact Requests7Page0.rows

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem listed : exceptions model7 = exceptions codes := by decide +kernel

theorem rows : ∀ w ∈ model7, (packedStencil 7 w).RowBank := by
  intro w hw
  have member := (exception_bit model7 w).2 hw
  rw [listed] at member
  exact Published.Row.read (recorded w ((exception_bit codes w).1 member))

end Seven.GateG1.Words7
