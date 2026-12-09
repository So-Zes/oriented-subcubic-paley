module

public import Draft.Core.GateRowsData.K33_0ProbeWalks
public import Draft.Core.GateProbeReading
public import Draft.Core.GateScreenRead
public import Draft.Core.BicliqueFrameReading
public import Draft.Core.GateRowsData.K33_0FrameTables

@[expose] public section

/-! # The common graph reader for every numerical placement of one biclique -/

namespace Seven.GateCore.K33_0ReceiptDispatch

open GateTable GateModeBits GateSheet

def localCodes := K33_0FrameTables.codes ++ K33_0RenamedG1.codes

theorem localRows (full : G1FullRows) : ∀ w ∈ localCodes, (packedStencil 8 w).NamedBank :=
  K33_0FrameTables.named_local full K33_0FrameTables.complete

theorem listed : records (GateG1.codes 8 ++ localCodes)=records K33_0Screen.rows :=
  K33_0FrameTables.screened

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sound : K33_0Screen.witnesses.all (fun r => decide ((⟨r.1,r.2⟩ : CycleProbe).Hit 8))=true :=
  CycleProbe.sound_of_checked GateProbe.K33_0ProbeWalks.tested

theorem extension (partner : G1Rows) (full : G1FullRows) (w : Fin (3^(arcs 8).length)) (money : RowBudget 8 (packedMode 8 w))
    (girth : Girth5 (skeleton (arcs 8).toFinset (packedMode 8 w)))
    (apart : NoSharedPentagon (skeleton (arcs 8).toFinset (packedMode 8 w))) : (packedStencil 8 w).NamedBank :=
  table_of_screen 8 K33_0Screen.mark K33_0Screen.run K33_0Screen.witnesses K33_0Screen.rows (CycleProbe.flags 8)
    sound K33_0Screen.checked (K33_0FrameTables.named_screen partner full K33_0FrameTables.complete) w money girth apart

end Seven.GateCore.K33_0ReceiptDispatch
