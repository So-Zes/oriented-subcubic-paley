module

public import Draft.Core.GateProbeReading
public import Draft.Core.GateScreenRead
public import Draft.Core.GateG1Supply
public import Draft.Core.GateModeSpanReading
public import Draft.Core.GateRowsData.prism1ProbeWalks
public import Draft.Core.GateRowsData.prism1Screen
public import Draft.Core.GateRowsData.prism1ModeTable

@[expose] public section

/-! # Physical gate rows from the published and unrestricted numerical cases -/

namespace Seven.GateCore.prism1G1Dispatch

open GateModeBits GateTable GateSheet GateBits

def localCodes := prism1ModeTable.codes

theorem localRows : ∀ w ∈ localCodes, (packedStencil 5 w).NamedBank := by
  intro w member
  exact (prism1ModeTable.complete w member).named

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem listed : records (GateG1.codes 5 ++ localCodes)=records prism1Screen.rows := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sound : prism1Screen.witnesses.all (fun r => decide ((⟨r.1,r.2⟩ : CycleProbe).Hit 5))=true :=
  CycleProbe.sound_of_checked GateProbe.prism1ProbeWalks.tested

theorem extension (partner : G1Rows) (w : Fin (3^(arcs 5).length)) (money : RowBudget 5 (packedMode 5 w))
    (girth : Girth5 (skeleton (arcs 5).toFinset (packedMode 5 w)))
    (apart : NoSharedPentagon (skeleton (arcs 5).toFinset (packedMode 5 w))) : (packedStencil 5 w).NamedBank :=
  table_of_screen 5 prism1Screen.mark prism1Screen.run prism1Screen.witnesses prism1Screen.rows (CycleProbe.flags 5)
    sound prism1Screen.checked (partner.read listed localRows) w money girth apart

end Seven.GateCore.prism1G1Dispatch
