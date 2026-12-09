module

public import Draft.Core.GateProbeReading
public import Draft.Core.GateScreenRead
public import Draft.Core.GateG1Supply
public import Draft.Core.GateModeSpanReading
public import Draft.Core.GateRowsData.prism0ProbeWalks
public import Draft.Core.GateRowsData.prism0Screen
public import Draft.Core.GateRowsData.prism0ModeTable

@[expose] public section

/-! # Physical gate rows from the published and unrestricted numerical cases -/

namespace Seven.GateCore.prism0G1Dispatch

open GateModeBits GateTable GateSheet GateBits

def localCodes := prism0ModeTable.codes

theorem localRows : ∀ w ∈ localCodes, (packedStencil 4 w).NamedBank := by
  intro w member
  exact (prism0ModeTable.complete w member).named

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem listed : records (GateG1.codes 4 ++ localCodes)=records prism0Screen.rows := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sound : prism0Screen.witnesses.all (fun r => decide ((⟨r.1,r.2⟩ : CycleProbe).Hit 4))=true :=
  CycleProbe.sound_of_checked GateProbe.prism0ProbeWalks.tested

theorem extension (partner : G1Rows) (w : Fin (3^(arcs 4).length)) (money : RowBudget 4 (packedMode 4 w))
    (girth : Girth5 (skeleton (arcs 4).toFinset (packedMode 4 w)))
    (apart : NoSharedPentagon (skeleton (arcs 4).toFinset (packedMode 4 w))) : (packedStencil 4 w).NamedBank :=
  table_of_screen 4 prism0Screen.mark prism0Screen.run prism0Screen.witnesses prism0Screen.rows (CycleProbe.flags 4)
    sound prism0Screen.checked (partner.read listed localRows) w money girth apart

end Seven.GateCore.prism0G1Dispatch
