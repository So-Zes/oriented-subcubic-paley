module

public import Draft.Core.GateRowsData.K33_1ProbeWalks
public import Draft.Core.GateProbeReading
public import Draft.Core.GateScreenRead
public import Draft.Core.BicliqueFrameReading
public import Draft.Core.GateRowsData.K33_1FrameTables

@[expose] public section

/-! # The common graph reader for every numerical placement of one biclique -/

namespace Seven.GateCore.K33_1ReceiptDispatch

open GateTable GateModeBits GateSheet

def localCodes := K33_1FrameTables.codes

theorem localRows : ∀ w ∈ localCodes, (packedStencil 9 w).NamedBank :=
  K33_1FrameTables.named_local K33_1FrameTables.complete

theorem listed : records (GateG1.codes 9 ++ localCodes)=records K33_1Screen.rows :=
  K33_1FrameTables.screened

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sound : K33_1Screen.witnesses.all (fun r => decide ((⟨r.1,r.2⟩ : CycleProbe).Hit 9))=true :=
  CycleProbe.sound_of_checked GateProbe.K33_1ProbeWalks.tested

theorem extension (partner : G1Rows) (w : Fin (3^(arcs 9).length)) (money : RowBudget 9 (packedMode 9 w))
    (girth : Girth5 (skeleton (arcs 9).toFinset (packedMode 9 w)))
    (apart : NoSharedPentagon (skeleton (arcs 9).toFinset (packedMode 9 w))) : (packedStencil 9 w).NamedBank :=
  table_of_screen 9 K33_1Screen.mark K33_1Screen.run K33_1Screen.witnesses K33_1Screen.rows (CycleProbe.flags 9)
    sound K33_1Screen.checked (K33_1FrameTables.named_screen partner K33_1FrameTables.complete) w money girth apart

end Seven.GateCore.K33_1ReceiptDispatch
