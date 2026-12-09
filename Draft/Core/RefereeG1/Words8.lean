module

public import Draft.Core.GatePublishedFullRead
public import Draft.Core.GateG1Codes
public import Draft.Core.RefereeG1.Full8Page0
public import Draft.Core.RefereeG1.Full8Page1
public import Draft.Core.RefereeG1.Full8Page2
public import Draft.Core.RefereeG1.Full8Page3
public import Draft.Core.RefereeG1.Full8Page4
public import Draft.Core.RefereeG1.Full8Page5
public import Draft.Core.RefereeG1.Full8Page6
public import Draft.Core.RefereeG1.Full8Page7
public import Draft.Core.RefereeG1.Full8Page8
public import Draft.Core.RefereeG1.Full8Page9
public import Draft.Core.RefereeG1.Full8Page10
public import Draft.Core.RefereeG1.Full8Page11
public import Draft.Core.RefereeG1.Full8Page12
public import Draft.Core.RefereeG1.Full8Page13
public import Draft.Core.RefereeG1.Full8Page14
public import Draft.Core.RefereeG1.Full8Page15
public import Draft.Core.RefereeG1.Full8Page16
public import Draft.Core.RefereeG1.Full8Page17
public import Draft.Core.RefereeG1.Full8Page18
public import Draft.Core.RefereeG1.Full8Page19

@[expose] public section

/-! # All published full covers for one physical gate -/

namespace Seven.GateG1.Words8
open GateCore GateTable GateSheet

def codes : List ℕ := ((((Full8Page0.codes ++ Full8Page1.codes) ++ (Full8Page2.codes ++ (Full8Page3.codes ++ Full8Page4.codes))) ++ ((Full8Page5.codes ++ Full8Page6.codes) ++ (Full8Page7.codes ++ (Full8Page8.codes ++ Full8Page9.codes)))) ++ (((Full8Page10.codes ++ Full8Page11.codes) ++ (Full8Page12.codes ++ (Full8Page13.codes ++ Full8Page14.codes))) ++ ((Full8Page15.codes ++ Full8Page16.codes) ++ (Full8Page17.codes ++ (Full8Page18.codes ++ Full8Page19.codes)))))

private theorem recorded : ∀ w ∈ codes, PublishedFull (stencil GateBits.models[8]! w) := by
  simp only [codes, List.forall_mem_append]
  exact ⟨⟨⟨⟨Full8Page0.rows, Full8Page1.rows⟩, ⟨Full8Page2.rows, ⟨Full8Page3.rows, Full8Page4.rows⟩⟩⟩, ⟨⟨Full8Page5.rows, Full8Page6.rows⟩, ⟨Full8Page7.rows, ⟨Full8Page8.rows, Full8Page9.rows⟩⟩⟩⟩, ⟨⟨⟨Full8Page10.rows, Full8Page11.rows⟩, ⟨Full8Page12.rows, ⟨Full8Page13.rows, Full8Page14.rows⟩⟩⟩, ⟨⟨Full8Page15.rows, Full8Page16.rows⟩, ⟨Full8Page17.rows, ⟨Full8Page18.rows, Full8Page19.rows⟩⟩⟩⟩⟩

private theorem covered : ∀ w ∈ codes, (packedStencil 8 w).RowBank ∧ Covers (packedStencil 8 w).kinds (packedStencil 8 w).rules [] :=
  fun w member => PublishedFull.read (recorded w member)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem listed : exceptions model8 = exceptions codes := by decide +kernel

theorem rows : ∀ w ∈ model8, (packedStencil 8 w).RowBank ∧ Covers (packedStencil 8 w).kinds (packedStencil 8 w).rules [] := by
  intro w hw
  have hit := (exception_bit model8 w).2 hw
  rw [listed] at hit
  exact covered w ((exception_bit codes w).1 hit)

end Seven.GateG1.Words8
