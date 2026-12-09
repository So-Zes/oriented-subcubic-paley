module

public import Draft.Core.GateRowsData.K4ProbeWalks
public import Draft.Core.GateProbeReading
public import Draft.Core.GateScreenRead
public import Draft.Core.GateG1Supply
public import Draft.Core.GateRowsData.K4Screen
public import Draft.Core.GateRowsData.K4CompactBank0
public import Draft.Core.GateRowsData.K4CompactBank1
public import Draft.Core.GateRowsData.K4CompactBank2
public import Draft.Core.GateRowsData.K4CompactBank3

@[expose] public section

/-! # Separate the published G1 entries from the remaining elementary gate rows -/

namespace Seven.GateCore.K4CompactDispatch

open GateModeBits GateTable

def localCodes : List ℕ := K4CompactBank0.codes ++ K4CompactBank1.codes ++ K4CompactBank2.codes ++ K4CompactBank3.codes

theorem localRows : ∀ w ∈ localCodes, (packedStencil 0 w).NamedBank := by
  simp only [localCodes,List.forall_mem_append]
  exact ⟨⟨⟨K4CompactBank0.covered,K4CompactBank1.covered⟩,K4CompactBank2.covered⟩,K4CompactBank3.covered⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem listed : records (GateG1.codes 0 ++ localCodes)=records K4Screen.rows := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sound : K4Screen.witnesses.all (fun r => decide ((⟨r.1,r.2⟩ : CycleProbe).Hit 0))=true :=
  CycleProbe.sound_of_checked GateProbe.K4ProbeWalks.tested

theorem extension (partner : G1Rows) (w : Fin (3^(arcs 0).length)) (money : RowBudget 0 (packedMode 0 w))
    (girth : Girth5 (skeleton (arcs 0).toFinset (packedMode 0 w)))
    (apart : NoSharedPentagon (skeleton (arcs 0).toFinset (packedMode 0 w))) : (packedStencil 0 w).NamedBank :=
  table_of_screen 0 K4Screen.mark K4Screen.run K4Screen.witnesses K4Screen.rows (CycleProbe.flags 0)
    sound K4Screen.checked (partner.read listed localRows) w money girth apart

end Seven.GateCore.K4CompactDispatch
