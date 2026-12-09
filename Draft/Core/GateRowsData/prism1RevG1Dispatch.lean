module

public import Draft.Core.GateProbeReading
public import Draft.Core.GateScreenRead
public import Draft.Core.GateG1Supply
public import Draft.Core.GateModeSpanReading
public import Draft.Core.GateSymmetryAttachment
public import Draft.Core.GateRowsData.prism1RevProbeWalks
public import Draft.Core.GateRowsData.prism1RevScreen
public import Draft.Core.GateRowsData.prism1RevModeTable
public import Draft.Core.GateRowsData.prism1RevRenamedG1

@[expose] public section

/-! # Physical gate rows from the published and unrestricted numerical cases -/

namespace Seven.GateCore.prism1RevG1Dispatch

open GateModeBits GateTable GateSheet GateBits

def localCodes := prism1RevModeTable.codes ++ prism1RevRenamedG1.codes

theorem localRows (full : G1FullRows) : ∀ w ∈ localCodes, (packedStencil 11 w).NamedBank := by
  intro w member
  rcases List.mem_append.1 member with direct | transported
  · exact (prism1RevModeTable.complete w direct).named
  · exact Reordered.named full (prism1RevRenamedG1.complete w transported)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem listed : records (GateG1.codes 11 ++ localCodes)=records prism1RevScreen.rows := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sound : prism1RevScreen.witnesses.all (fun r => decide ((⟨r.1,r.2⟩ : CycleProbe).Hit 11))=true :=
  CycleProbe.sound_of_checked GateProbe.prism1RevProbeWalks.tested

theorem extension (partner : G1Rows) (full : G1FullRows) (w : Fin (3^(arcs 11).length)) (money : RowBudget 11 (packedMode 11 w))
    (girth : Girth5 (skeleton (arcs 11).toFinset (packedMode 11 w)))
    (apart : NoSharedPentagon (skeleton (arcs 11).toFinset (packedMode 11 w))) : (packedStencil 11 w).NamedBank :=
  table_of_screen 11 prism1RevScreen.mark prism1RevScreen.run prism1RevScreen.witnesses prism1RevScreen.rows (CycleProbe.flags 11)
    sound prism1RevScreen.checked (partner.read listed (localRows full)) w money girth apart

end Seven.GateCore.prism1RevG1Dispatch
