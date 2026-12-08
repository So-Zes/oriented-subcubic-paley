import Draft.Core.GateRowsData.gamma0betaProbeWalks
import Draft.Core.GateProbeReading
import Draft.Core.GateScreenRead
import Draft.Core.GateG1Supply
import Draft.Core.GateRowsData.gamma0betaScreen
import Draft.Core.GateRowsData.gamma0betaCompactBank0
import Draft.Core.GateRowsData.gamma0betaCompactBank1
import Draft.Core.GateRowsData.gamma0betaCompactBank2
import Draft.Core.GateRowsData.gamma0betaCompactBank3
import Draft.Core.GateRowsData.gamma0betaCompactBank4
import Draft.Core.GateRowsData.gamma0betaCompactBank5
import Draft.Core.GateRowsData.gamma0betaCompactBank6
import Draft.Core.GateRowsData.gamma0betaCompactBank7
import Draft.Core.GateRowsData.gamma0betaCompactBank8
import Draft.Core.GateRowsData.gamma0betaCompactBank9
import Draft.Core.GateRowsData.gamma0betaCompactBank10
import Draft.Core.GateRowsData.gamma0betaCompactBank11
import Draft.Core.GateRowsData.gamma0betaCompactBank12
import Draft.Core.GateRowsData.gamma0betaCompactBank13
import Draft.Core.GateRowsData.gamma0betaCompactBank14
import Draft.Core.GateRowsData.gamma0betaCompactBank15

/-! # Separate the published G1 entries from the remaining elementary gate rows -/

namespace Seven.GateCore.gamma0betaCompactDispatch

open GateModeBits GateTable

def localCodes : List ℕ := gamma0betaCompactBank0.codes ++ gamma0betaCompactBank1.codes ++ gamma0betaCompactBank2.codes ++ gamma0betaCompactBank3.codes ++ gamma0betaCompactBank4.codes ++ gamma0betaCompactBank5.codes ++ gamma0betaCompactBank6.codes ++ gamma0betaCompactBank7.codes ++ gamma0betaCompactBank8.codes ++ gamma0betaCompactBank9.codes ++ gamma0betaCompactBank10.codes ++ gamma0betaCompactBank11.codes ++ gamma0betaCompactBank12.codes ++ gamma0betaCompactBank13.codes ++ gamma0betaCompactBank14.codes ++ gamma0betaCompactBank15.codes

theorem localRows : ∀ w ∈ localCodes, (packedStencil 2 w).NamedBank := by
  simp only [localCodes,List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨gamma0betaCompactBank0.covered,gamma0betaCompactBank1.covered⟩,gamma0betaCompactBank2.covered⟩,gamma0betaCompactBank3.covered⟩,gamma0betaCompactBank4.covered⟩,gamma0betaCompactBank5.covered⟩,gamma0betaCompactBank6.covered⟩,gamma0betaCompactBank7.covered⟩,gamma0betaCompactBank8.covered⟩,gamma0betaCompactBank9.covered⟩,gamma0betaCompactBank10.covered⟩,gamma0betaCompactBank11.covered⟩,gamma0betaCompactBank12.covered⟩,gamma0betaCompactBank13.covered⟩,gamma0betaCompactBank14.covered⟩,gamma0betaCompactBank15.covered⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem listed : records (GateG1.codes 2 ++ localCodes)=records gamma0betaScreen.rows := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sound : gamma0betaScreen.witnesses.all (fun r => decide ((⟨r.1,r.2⟩ : CycleProbe).Hit 2))=true :=
  CycleProbe.sound_of_checked GateProbe.gamma0betaProbeWalks.tested

theorem extension (partner : G1Rows) (w : Fin (3^(arcs 2).length)) (money : RowBudget 2 (packedMode 2 w))
    (girth : Girth5 (skeleton (arcs 2).toFinset (packedMode 2 w)))
    (apart : NoSharedPentagon (skeleton (arcs 2).toFinset (packedMode 2 w))) : (packedStencil 2 w).NamedBank :=
  table_of_screen 2 gamma0betaScreen.mark gamma0betaScreen.run gamma0betaScreen.witnesses gamma0betaScreen.rows (CycleProbe.flags 2)
    sound gamma0betaScreen.checked (partner.read listed localRows) w money girth apart

end Seven.GateCore.gamma0betaCompactDispatch
