module

public import Draft.Core.GateProbeReading
public import Draft.Core.GateScreenRead
public import Draft.Core.GateG1Supply
public import Draft.Core.GateModeSpanReading
public import Draft.Core.GateRowsData.cubeProbeWalks
public import Draft.Core.GateRowsData.cubeScreen
public import Draft.Core.GateRowsData.cubeModeTable

@[expose] public section

/-! # Physical gate rows from the published and unrestricted numerical cases -/

namespace Seven.GateCore.cubeG1Dispatch

open GateModeBits GateTable GateSheet GateBits

def localCodes := cubeModeTable.codes

theorem localRows : ∀ w ∈ localCodes, (packedStencil 7 w).NamedBank := by
  intro w member
  exact (cubeModeTable.complete w member).named

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem listed : records (GateG1.codes 7 ++ localCodes)=records cubeScreen.rows := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sound : cubeScreen.witnesses.all (fun r => decide ((⟨r.1,r.2⟩ : CycleProbe).Hit 7))=true :=
  CycleProbe.sound_of_checked GateProbe.cubeProbeWalks.tested

theorem extension (partner : G1Rows) (w : Fin (3^(arcs 7).length)) (money : RowBudget 7 (packedMode 7 w))
    (girth : Girth5 (skeleton (arcs 7).toFinset (packedMode 7 w)))
    (apart : NoSharedPentagon (skeleton (arcs 7).toFinset (packedMode 7 w))) : (packedStencil 7 w).NamedBank :=
  table_of_screen 7 cubeScreen.mark cubeScreen.run cubeScreen.witnesses cubeScreen.rows (CycleProbe.flags 7)
    sound cubeScreen.checked (partner.read listed localRows) w money girth apart

end Seven.GateCore.cubeG1Dispatch
