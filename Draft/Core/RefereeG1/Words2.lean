module

public import Draft.Core.GatePublishedPlanRead
public import Draft.Core.GateG1Codes
public import Draft.Core.RefereeG1.Requests2Page0
public import Draft.Core.RefereeG1.Requests2Page1

@[expose] public section

/-! # Published rows on the vertices of one physical gate -/

namespace Seven.GateG1.Words2

open GateCore GateTable GateSheet

def codes : List ℕ := (Requests2Page0.codes ++ Requests2Page1.codes)

private theorem recorded : ∀ w ∈ codes, Published.Row (stencil GateBits.models[2]! w) := by
  simp only [codes, List.forall_mem_append]
  exact ⟨Requests2Page0.rows, Requests2Page1.rows⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem listed : exceptions model2 = exceptions codes := by decide +kernel

theorem rows : ∀ w ∈ model2, (packedStencil 2 w).RowBank := by
  intro w hw
  have member := (exception_bit model2 w).2 hw
  rw [listed] at member
  exact Published.Row.read (recorded w ((exception_bit codes w).1 member))

end Seven.GateG1.Words2
