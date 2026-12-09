module

public import Draft.Core.GatePublishedFullRead
public import Draft.Core.GateG1Codes
public import Draft.Core.RefereeG1.Full5Page0

@[expose] public section

/-! # All published full covers for one physical gate -/

namespace Seven.GateG1.Words5
open GateCore GateTable GateSheet

def codes : List ℕ := Full5Page0.codes

private theorem recorded : ∀ w ∈ codes, PublishedFull (stencil GateBits.models[5]! w) := by
  exact Full5Page0.rows

private theorem covered : ∀ w ∈ codes, (packedStencil 5 w).RowBank ∧ Covers (packedStencil 5 w).kinds (packedStencil 5 w).rules [] :=
  fun w member => PublishedFull.read (recorded w member)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem listed : exceptions model5 = exceptions codes := by decide +kernel

theorem rows : ∀ w ∈ model5, (packedStencil 5 w).RowBank ∧ Covers (packedStencil 5 w).kinds (packedStencil 5 w).rules [] := by
  intro w hw
  have hit := (exception_bit model5 w).2 hw
  rw [listed] at hit
  exact covered w ((exception_bit codes w).1 hit)

end Seven.GateG1.Words5
