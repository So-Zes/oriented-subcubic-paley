module

public import Draft.Core.GateProbeReading
public import Draft.Core.GateScreenRead
public import Draft.Core.GateG1Supply
public import Draft.Core.GateModeSpanReading
public import Draft.Core.GateRowsData.doubleK4ProbeWalks
public import Draft.Core.GateRowsData.doubleK4Screen
public import Draft.Core.GateRowsData.doubleK4ModeTable

@[expose] public section

/-! # Physical gate rows from the published and unrestricted numerical cases -/

namespace Seven.GateCore.doubleK4G1Dispatch

open GateModeBits GateTable GateSheet GateBits

def localCodes := doubleK4ModeTable.codes

theorem localRows : ∀ w ∈ localCodes, (packedStencil 6 w).NamedBank := by
  intro w member
  exact (doubleK4ModeTable.complete w member).named

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem listed : records (GateG1.codes 6 ++ localCodes)=records doubleK4Screen.rows := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sound : doubleK4Screen.witnesses.all (fun r => decide ((⟨r.1,r.2⟩ : CycleProbe).Hit 6))=true :=
  CycleProbe.sound_of_checked GateProbe.doubleK4ProbeWalks.tested

theorem extension (partner : G1Rows) (w : Fin (3^(arcs 6).length)) (money : RowBudget 6 (packedMode 6 w))
    (girth : Girth5 (skeleton (arcs 6).toFinset (packedMode 6 w)))
    (apart : NoSharedPentagon (skeleton (arcs 6).toFinset (packedMode 6 w))) : (packedStencil 6 w).NamedBank :=
  table_of_screen 6 doubleK4Screen.mark doubleK4Screen.run doubleK4Screen.witnesses doubleK4Screen.rows (CycleProbe.flags 6)
    sound doubleK4Screen.checked (partner.read listed localRows) w money girth apart

end Seven.GateCore.doubleK4G1Dispatch
