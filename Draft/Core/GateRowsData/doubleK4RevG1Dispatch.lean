import Draft.Core.GateProbeReading
import Draft.Core.GateScreenRead
import Draft.Core.GateG1Supply
import Draft.Core.GateModeSpanReading
import Draft.Core.GateSymmetryAttachment
import Draft.Core.GateRowsData.doubleK4RevProbeWalks
import Draft.Core.GateRowsData.doubleK4RevScreen
import Draft.Core.GateRowsData.doubleK4RevModeTable
import Draft.Core.GateRowsData.doubleK4RevRenamedG1

/-! # Physical gate rows from the published and unrestricted numerical cases -/

namespace Seven.GateCore.doubleK4RevG1Dispatch

open GateModeBits GateTable GateSheet GateBits

def localCodes := doubleK4RevModeTable.codes ++ doubleK4RevRenamedG1.codes

theorem localRows (full : G1FullRows) : ∀ w ∈ localCodes, (packedStencil 12 w).NamedBank := by
  intro w member
  rcases List.mem_append.1 member with direct | transported
  · exact (doubleK4RevModeTable.complete w direct).named
  · exact Reordered.named full (doubleK4RevRenamedG1.complete w transported)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem listed : records (GateG1.codes 12 ++ localCodes)=records doubleK4RevScreen.rows := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sound : doubleK4RevScreen.witnesses.all (fun r => decide ((⟨r.1,r.2⟩ : CycleProbe).Hit 12))=true :=
  CycleProbe.sound_of_checked GateProbe.doubleK4RevProbeWalks.tested

theorem extension (partner : G1Rows) (full : G1FullRows) (w : Fin (3^(arcs 12).length)) (money : RowBudget 12 (packedMode 12 w))
    (girth : Girth5 (skeleton (arcs 12).toFinset (packedMode 12 w)))
    (apart : NoSharedPentagon (skeleton (arcs 12).toFinset (packedMode 12 w))) : (packedStencil 12 w).NamedBank :=
  table_of_screen 12 doubleK4RevScreen.mark doubleK4RevScreen.run doubleK4RevScreen.witnesses doubleK4RevScreen.rows (CycleProbe.flags 12)
    sound doubleK4RevScreen.checked (partner.read listed (localRows full)) w money girth apart

end Seven.GateCore.doubleK4RevG1Dispatch
