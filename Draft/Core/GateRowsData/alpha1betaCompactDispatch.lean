import Draft.Core.GateRowsData.alpha1betaProbeWalks
import Draft.Core.GateProbeReading
import Draft.Core.GateScreenRead
import Draft.Core.GateG1Supply
import Draft.Core.GateRowsData.alpha1betaScreen
import Draft.Core.GateRowsData.alpha1betaCompactBank0
import Draft.Core.GateRowsData.alpha1betaCompactBank1
import Draft.Core.GateRowsData.alpha1betaCompactBank2
import Draft.Core.GateRowsData.alpha1betaCompactBank3
import Draft.Core.GateRowsData.alpha1betaCompactBank4
import Draft.Core.GateRowsData.alpha1betaCompactBank5
import Draft.Core.GateRowsData.alpha1betaCompactBank6
import Draft.Core.GateRowsData.alpha1betaCompactBank7
import Draft.Core.GateRowsData.alpha1betaCompactBank8
import Draft.Core.GateRowsData.alpha1betaCompactBank9
import Draft.Core.GateRowsData.alpha1betaCompactBank10
import Draft.Core.GateRowsData.alpha1betaCompactBank11
import Draft.Core.GateRowsData.alpha1betaCompactBank12
import Draft.Core.GateRowsData.alpha1betaCompactBank13
import Draft.Core.GateRowsData.alpha1betaCompactBank14
import Draft.Core.GateRowsData.alpha1betaCompactBank15
import Draft.Core.GateRowsData.alpha1betaCompactBank16
import Draft.Core.GateRowsData.alpha1betaCompactBank17

/-! # Separate the published G1 entries from the remaining elementary gate rows -/

namespace Seven.GateCore.alpha1betaCompactDispatch

open GateModeBits GateTable

def localCodes : List ℕ := alpha1betaCompactBank0.codes ++ alpha1betaCompactBank1.codes ++ alpha1betaCompactBank2.codes ++ alpha1betaCompactBank3.codes ++ alpha1betaCompactBank4.codes ++ alpha1betaCompactBank5.codes ++ alpha1betaCompactBank6.codes ++ alpha1betaCompactBank7.codes ++ alpha1betaCompactBank8.codes ++ alpha1betaCompactBank9.codes ++ alpha1betaCompactBank10.codes ++ alpha1betaCompactBank11.codes ++ alpha1betaCompactBank12.codes ++ alpha1betaCompactBank13.codes ++ alpha1betaCompactBank14.codes ++ alpha1betaCompactBank15.codes ++ alpha1betaCompactBank16.codes ++ alpha1betaCompactBank17.codes

theorem localRows : ∀ w ∈ localCodes, (packedStencil 1 w).NamedBank := by
  simp only [localCodes,List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨alpha1betaCompactBank0.covered,alpha1betaCompactBank1.covered⟩,alpha1betaCompactBank2.covered⟩,alpha1betaCompactBank3.covered⟩,alpha1betaCompactBank4.covered⟩,alpha1betaCompactBank5.covered⟩,alpha1betaCompactBank6.covered⟩,alpha1betaCompactBank7.covered⟩,alpha1betaCompactBank8.covered⟩,alpha1betaCompactBank9.covered⟩,alpha1betaCompactBank10.covered⟩,alpha1betaCompactBank11.covered⟩,alpha1betaCompactBank12.covered⟩,alpha1betaCompactBank13.covered⟩,alpha1betaCompactBank14.covered⟩,alpha1betaCompactBank15.covered⟩,alpha1betaCompactBank16.covered⟩,alpha1betaCompactBank17.covered⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem listed : records (GateG1.codes 1 ++ localCodes)=records alpha1betaScreen.rows := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sound : alpha1betaScreen.witnesses.all (fun r => decide ((⟨r.1,r.2⟩ : CycleProbe).Hit 1))=true :=
  CycleProbe.sound_of_checked GateProbe.alpha1betaProbeWalks.tested

theorem extension (partner : G1Rows) (w : Fin (3^(arcs 1).length)) (money : RowBudget 1 (packedMode 1 w))
    (girth : Girth5 (skeleton (arcs 1).toFinset (packedMode 1 w)))
    (apart : NoSharedPentagon (skeleton (arcs 1).toFinset (packedMode 1 w))) : (packedStencil 1 w).NamedBank :=
  table_of_screen 1 alpha1betaScreen.mark alpha1betaScreen.run alpha1betaScreen.witnesses alpha1betaScreen.rows (CycleProbe.flags 1)
    sound alpha1betaScreen.checked (partner.read listed localRows) w money girth apart

end Seven.GateCore.alpha1betaCompactDispatch
