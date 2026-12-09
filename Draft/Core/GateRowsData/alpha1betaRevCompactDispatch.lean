module

public import Draft.Core.GateRowsData.alpha1betaRevProbeWalks
public import Draft.Core.GateProbeReading
public import Draft.Core.GateScreenRead
public import Draft.Core.GateG1Supply
public import Draft.Core.GateRowsData.alpha1betaRevScreen
public import Draft.Core.GateRowsData.alpha1betaRevCompactBank0
public import Draft.Core.GateRowsData.alpha1betaRevCompactBank1
public import Draft.Core.GateRowsData.alpha1betaRevCompactBank2
public import Draft.Core.GateRowsData.alpha1betaRevCompactBank3
public import Draft.Core.GateRowsData.alpha1betaRevCompactBank4
public import Draft.Core.GateRowsData.alpha1betaRevCompactBank5
public import Draft.Core.GateRowsData.alpha1betaRevCompactBank6
public import Draft.Core.GateRowsData.alpha1betaRevCompactBank7
public import Draft.Core.GateRowsData.alpha1betaRevCompactBank8
public import Draft.Core.GateRowsData.alpha1betaRevCompactBank9
public import Draft.Core.GateRowsData.alpha1betaRevCompactBank10
public import Draft.Core.GateRowsData.alpha1betaRevCompactBank11
public import Draft.Core.GateRowsData.alpha1betaRevCompactBank12
public import Draft.Core.GateRowsData.alpha1betaRevCompactBank13
public import Draft.Core.GateRowsData.alpha1betaRevCompactBank14
public import Draft.Core.GateRowsData.alpha1betaRevCompactBank15
public import Draft.Core.GateRowsData.alpha1betaRevCompactBank16
public import Draft.Core.GateRowsData.alpha1betaRevCompactBank17
public import Draft.Core.GateRowsData.alpha1betaRevCompactBank18
public import Draft.Core.GateRowsData.alpha1betaRevCompactBank19
public import Draft.Core.GateRowsData.alpha1betaRevCompactBank20
public import Draft.Core.GateRowsData.alpha1betaRevCompactBank21
public import Draft.Core.GateRowsData.alpha1betaRevCompactBank22
public import Draft.Core.GateRowsData.alpha1betaRevCompactBank23
public import Draft.Core.GateRowsData.alpha1betaRevCompactBank24
public import Draft.Core.GateRowsData.alpha1betaRevCompactBank25
public import Draft.Core.GateRowsData.alpha1betaRevCompactBank26
public import Draft.Core.GateRowsData.alpha1betaRevCompactBank27
public import Draft.Core.GateRowsData.alpha1betaRevCompactBank28
public import Draft.Core.GateRowsData.alpha1betaRevCompactBank29
public import Draft.Core.GateRowsData.alpha1betaRevCompactBank30

@[expose] public section

/-! # Separate the published G1 entries from the remaining elementary gate rows -/

namespace Seven.GateCore.alpha1betaRevCompactDispatch

open GateModeBits GateTable

def localCodes : List ℕ := alpha1betaRevCompactBank0.codes ++ alpha1betaRevCompactBank1.codes ++ alpha1betaRevCompactBank2.codes ++ alpha1betaRevCompactBank3.codes ++ alpha1betaRevCompactBank4.codes ++ alpha1betaRevCompactBank5.codes ++ alpha1betaRevCompactBank6.codes ++ alpha1betaRevCompactBank7.codes ++ alpha1betaRevCompactBank8.codes ++ alpha1betaRevCompactBank9.codes ++ alpha1betaRevCompactBank10.codes ++ alpha1betaRevCompactBank11.codes ++ alpha1betaRevCompactBank12.codes ++ alpha1betaRevCompactBank13.codes ++ alpha1betaRevCompactBank14.codes ++ alpha1betaRevCompactBank15.codes ++ alpha1betaRevCompactBank16.codes ++ alpha1betaRevCompactBank17.codes ++ alpha1betaRevCompactBank18.codes ++ alpha1betaRevCompactBank19.codes ++ alpha1betaRevCompactBank20.codes ++ alpha1betaRevCompactBank21.codes ++ alpha1betaRevCompactBank22.codes ++ alpha1betaRevCompactBank23.codes ++ alpha1betaRevCompactBank24.codes ++ alpha1betaRevCompactBank25.codes ++ alpha1betaRevCompactBank26.codes ++ alpha1betaRevCompactBank27.codes ++ alpha1betaRevCompactBank28.codes ++ alpha1betaRevCompactBank29.codes ++ alpha1betaRevCompactBank30.codes

theorem localRows : ∀ w ∈ localCodes, (packedStencil 10 w).NamedBank := by
  simp only [localCodes,List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨alpha1betaRevCompactBank0.covered,alpha1betaRevCompactBank1.covered⟩,alpha1betaRevCompactBank2.covered⟩,alpha1betaRevCompactBank3.covered⟩,alpha1betaRevCompactBank4.covered⟩,alpha1betaRevCompactBank5.covered⟩,alpha1betaRevCompactBank6.covered⟩,alpha1betaRevCompactBank7.covered⟩,alpha1betaRevCompactBank8.covered⟩,alpha1betaRevCompactBank9.covered⟩,alpha1betaRevCompactBank10.covered⟩,alpha1betaRevCompactBank11.covered⟩,alpha1betaRevCompactBank12.covered⟩,alpha1betaRevCompactBank13.covered⟩,alpha1betaRevCompactBank14.covered⟩,alpha1betaRevCompactBank15.covered⟩,alpha1betaRevCompactBank16.covered⟩,alpha1betaRevCompactBank17.covered⟩,alpha1betaRevCompactBank18.covered⟩,alpha1betaRevCompactBank19.covered⟩,alpha1betaRevCompactBank20.covered⟩,alpha1betaRevCompactBank21.covered⟩,alpha1betaRevCompactBank22.covered⟩,alpha1betaRevCompactBank23.covered⟩,alpha1betaRevCompactBank24.covered⟩,alpha1betaRevCompactBank25.covered⟩,alpha1betaRevCompactBank26.covered⟩,alpha1betaRevCompactBank27.covered⟩,alpha1betaRevCompactBank28.covered⟩,alpha1betaRevCompactBank29.covered⟩,alpha1betaRevCompactBank30.covered⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem listed : records (GateG1.codes 10 ++ localCodes)=records alpha1betaRevScreen.rows := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sound : alpha1betaRevScreen.witnesses.all (fun r => decide ((⟨r.1,r.2⟩ : CycleProbe).Hit 10))=true :=
  CycleProbe.sound_of_checked GateProbe.alpha1betaRevProbeWalks.tested

theorem extension (partner : G1Rows) (w : Fin (3^(arcs 10).length)) (money : RowBudget 10 (packedMode 10 w))
    (girth : Girth5 (skeleton (arcs 10).toFinset (packedMode 10 w)))
    (apart : NoSharedPentagon (skeleton (arcs 10).toFinset (packedMode 10 w))) : (packedStencil 10 w).NamedBank :=
  table_of_screen 10 alpha1betaRevScreen.mark alpha1betaRevScreen.run alpha1betaRevScreen.witnesses alpha1betaRevScreen.rows (CycleProbe.flags 10)
    sound alpha1betaRevScreen.checked (partner.read listed localRows) w money girth apart

end Seven.GateCore.alpha1betaRevCompactDispatch
