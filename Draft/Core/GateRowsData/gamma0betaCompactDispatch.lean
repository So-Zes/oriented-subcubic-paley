module

public import Draft.Core.GateRowsData.gamma0betaProbeWalks
public import Draft.Core.GateProbeReading
public import Draft.Core.GateScreenRead
public import Draft.Core.GateG1Supply
public import Draft.Core.GateRowsData.gamma0betaScreen
public import Draft.Core.GateRowsData.gamma0betaCompactBank0
public import Draft.Core.GateRowsData.gamma0betaCompactBank1
public import Draft.Core.GateRowsData.gamma0betaCompactBank2
public import Draft.Core.GateRowsData.gamma0betaCompactBank3
public import Draft.Core.GateRowsData.gamma0betaCompactBank4
public import Draft.Core.GateRowsData.gamma0betaCompactBank5
public import Draft.Core.GateRowsData.gamma0betaCompactBank6
public import Draft.Core.GateRowsData.gamma0betaCompactBank7
public import Draft.Core.GateRowsData.gamma0betaCompactBank8
public import Draft.Core.GateRowsData.gamma0betaCompactBank9
public import Draft.Core.GateRowsData.gamma0betaCompactBank10
public import Draft.Core.GateRowsData.gamma0betaCompactBank11
public import Draft.Core.GateRowsData.gamma0betaCompactBank12
public import Draft.Core.GateRowsData.gamma0betaCompactBank13
public import Draft.Core.GateRowsData.gamma0betaCompactBank14
public import Draft.Core.GateRowsData.gamma0betaCompactBank15

@[expose] public section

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
