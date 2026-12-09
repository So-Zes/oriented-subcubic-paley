module

public import Draft.Core.GateRowsData.beta1betaProbeWalks
public import Draft.Core.GateProbeReading
public import Draft.Core.GateScreenRead
public import Draft.Core.GateG1Supply
public import Draft.Core.GateRowsData.beta1betaScreen
public import Draft.Core.GateRowsData.beta1betaCompactBank0
public import Draft.Core.GateRowsData.beta1betaCompactBank1
public import Draft.Core.GateRowsData.beta1betaCompactBank2
public import Draft.Core.GateRowsData.beta1betaCompactBank3
public import Draft.Core.GateRowsData.beta1betaCompactBank4
public import Draft.Core.GateRowsData.beta1betaCompactBank5
public import Draft.Core.GateRowsData.beta1betaCompactBank6
public import Draft.Core.GateRowsData.beta1betaCompactBank7
public import Draft.Core.GateRowsData.beta1betaCompactBank8
public import Draft.Core.GateRowsData.beta1betaCompactBank9
public import Draft.Core.GateRowsData.beta1betaCompactBank10
public import Draft.Core.GateRowsData.beta1betaCompactBank11
public import Draft.Core.GateRowsData.beta1betaCompactBank12
public import Draft.Core.GateRowsData.beta1betaCompactBank13
public import Draft.Core.GateRowsData.beta1betaCompactBank14
public import Draft.Core.GateRowsData.beta1betaCompactBank15
public import Draft.Core.GateRowsData.beta1betaCompactBank16
public import Draft.Core.GateRowsData.beta1betaCompactBank17
public import Draft.Core.GateRowsData.beta1betaCompactBank18
public import Draft.Core.GateRowsData.beta1betaCompactBank19
public import Draft.Core.GateRowsData.beta1betaCompactBank20
public import Draft.Core.GateRowsData.beta1betaCompactBank21
public import Draft.Core.GateRowsData.beta1betaCompactBank22
public import Draft.Core.GateRowsData.beta1betaCompactBank23
public import Draft.Core.GateRowsData.beta1betaCompactBank24
public import Draft.Core.GateRowsData.beta1betaCompactBank25
public import Draft.Core.GateRowsData.beta1betaCompactBank26
public import Draft.Core.GateRowsData.beta1betaCompactBank27
public import Draft.Core.GateRowsData.beta1betaCompactBank28
public import Draft.Core.GateRowsData.beta1betaCompactBank29
public import Draft.Core.GateRowsData.beta1betaCompactBank30
public import Draft.Core.GateRowsData.beta1betaCompactBank31
public import Draft.Core.GateRowsData.beta1betaCompactBank32
public import Draft.Core.GateRowsData.beta1betaCompactBank33
public import Draft.Core.GateRowsData.beta1betaCompactBank34
public import Draft.Core.GateRowsData.beta1betaCompactBank35
public import Draft.Core.GateRowsData.beta1betaCompactBank36
public import Draft.Core.GateRowsData.beta1betaCompactBank37
public import Draft.Core.GateRowsData.beta1betaCompactBank38
public import Draft.Core.GateRowsData.beta1betaCompactBank39
public import Draft.Core.GateRowsData.beta1betaCompactBank40
public import Draft.Core.GateRowsData.beta1betaCompactBank41
public import Draft.Core.GateRowsData.beta1betaCompactBank42
public import Draft.Core.GateRowsData.beta1betaCompactBank43
public import Draft.Core.GateRowsData.beta1betaCompactBank44
public import Draft.Core.GateRowsData.beta1betaCompactBank45
public import Draft.Core.GateRowsData.beta1betaCompactBank46
public import Draft.Core.GateRowsData.beta1betaCompactBank47
public import Draft.Core.GateRowsData.beta1betaCompactBank48
public import Draft.Core.GateRowsData.beta1betaCompactBank49
public import Draft.Core.GateRowsData.beta1betaCompactBank50
public import Draft.Core.GateRowsData.beta1betaCompactBank51
public import Draft.Core.GateRowsData.beta1betaCompactBank52
public import Draft.Core.GateRowsData.beta1betaCompactBank53
public import Draft.Core.GateRowsData.beta1betaCompactBank54
public import Draft.Core.GateRowsData.beta1betaCompactBank55
public import Draft.Core.GateRowsData.beta1betaCompactBank56
public import Draft.Core.GateRowsData.beta1betaCompactBank57
public import Draft.Core.GateRowsData.beta1betaCompactBank58
public import Draft.Core.GateRowsData.beta1betaCompactBank59
public import Draft.Core.GateRowsData.beta1betaCompactBank60

@[expose] public section

/-! # Separate the published G1 entries from the remaining elementary gate rows -/

namespace Seven.GateCore.beta1betaCompactDispatch

open GateModeBits GateTable

def localCodes : List ℕ := beta1betaCompactBank0.codes ++ beta1betaCompactBank1.codes ++ beta1betaCompactBank2.codes ++ beta1betaCompactBank3.codes ++ beta1betaCompactBank4.codes ++ beta1betaCompactBank5.codes ++ beta1betaCompactBank6.codes ++ beta1betaCompactBank7.codes ++ beta1betaCompactBank8.codes ++ beta1betaCompactBank9.codes ++ beta1betaCompactBank10.codes ++ beta1betaCompactBank11.codes ++ beta1betaCompactBank12.codes ++ beta1betaCompactBank13.codes ++ beta1betaCompactBank14.codes ++ beta1betaCompactBank15.codes ++ beta1betaCompactBank16.codes ++ beta1betaCompactBank17.codes ++ beta1betaCompactBank18.codes ++ beta1betaCompactBank19.codes ++ beta1betaCompactBank20.codes ++ beta1betaCompactBank21.codes ++ beta1betaCompactBank22.codes ++ beta1betaCompactBank23.codes ++ beta1betaCompactBank24.codes ++ beta1betaCompactBank25.codes ++ beta1betaCompactBank26.codes ++ beta1betaCompactBank27.codes ++ beta1betaCompactBank28.codes ++ beta1betaCompactBank29.codes ++ beta1betaCompactBank30.codes ++ beta1betaCompactBank31.codes ++ beta1betaCompactBank32.codes ++ beta1betaCompactBank33.codes ++ beta1betaCompactBank34.codes ++ beta1betaCompactBank35.codes ++ beta1betaCompactBank36.codes ++ beta1betaCompactBank37.codes ++ beta1betaCompactBank38.codes ++ beta1betaCompactBank39.codes ++ beta1betaCompactBank40.codes ++ beta1betaCompactBank41.codes ++ beta1betaCompactBank42.codes ++ beta1betaCompactBank43.codes ++ beta1betaCompactBank44.codes ++ beta1betaCompactBank45.codes ++ beta1betaCompactBank46.codes ++ beta1betaCompactBank47.codes ++ beta1betaCompactBank48.codes ++ beta1betaCompactBank49.codes ++ beta1betaCompactBank50.codes ++ beta1betaCompactBank51.codes ++ beta1betaCompactBank52.codes ++ beta1betaCompactBank53.codes ++ beta1betaCompactBank54.codes ++ beta1betaCompactBank55.codes ++ beta1betaCompactBank56.codes ++ beta1betaCompactBank57.codes ++ beta1betaCompactBank58.codes ++ beta1betaCompactBank59.codes ++ beta1betaCompactBank60.codes

theorem localRows : ∀ w ∈ localCodes, (packedStencil 3 w).NamedBank := by
  simp only [localCodes,List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨beta1betaCompactBank0.covered,beta1betaCompactBank1.covered⟩,beta1betaCompactBank2.covered⟩,beta1betaCompactBank3.covered⟩,beta1betaCompactBank4.covered⟩,beta1betaCompactBank5.covered⟩,beta1betaCompactBank6.covered⟩,beta1betaCompactBank7.covered⟩,beta1betaCompactBank8.covered⟩,beta1betaCompactBank9.covered⟩,beta1betaCompactBank10.covered⟩,beta1betaCompactBank11.covered⟩,beta1betaCompactBank12.covered⟩,beta1betaCompactBank13.covered⟩,beta1betaCompactBank14.covered⟩,beta1betaCompactBank15.covered⟩,beta1betaCompactBank16.covered⟩,beta1betaCompactBank17.covered⟩,beta1betaCompactBank18.covered⟩,beta1betaCompactBank19.covered⟩,beta1betaCompactBank20.covered⟩,beta1betaCompactBank21.covered⟩,beta1betaCompactBank22.covered⟩,beta1betaCompactBank23.covered⟩,beta1betaCompactBank24.covered⟩,beta1betaCompactBank25.covered⟩,beta1betaCompactBank26.covered⟩,beta1betaCompactBank27.covered⟩,beta1betaCompactBank28.covered⟩,beta1betaCompactBank29.covered⟩,beta1betaCompactBank30.covered⟩,beta1betaCompactBank31.covered⟩,beta1betaCompactBank32.covered⟩,beta1betaCompactBank33.covered⟩,beta1betaCompactBank34.covered⟩,beta1betaCompactBank35.covered⟩,beta1betaCompactBank36.covered⟩,beta1betaCompactBank37.covered⟩,beta1betaCompactBank38.covered⟩,beta1betaCompactBank39.covered⟩,beta1betaCompactBank40.covered⟩,beta1betaCompactBank41.covered⟩,beta1betaCompactBank42.covered⟩,beta1betaCompactBank43.covered⟩,beta1betaCompactBank44.covered⟩,beta1betaCompactBank45.covered⟩,beta1betaCompactBank46.covered⟩,beta1betaCompactBank47.covered⟩,beta1betaCompactBank48.covered⟩,beta1betaCompactBank49.covered⟩,beta1betaCompactBank50.covered⟩,beta1betaCompactBank51.covered⟩,beta1betaCompactBank52.covered⟩,beta1betaCompactBank53.covered⟩,beta1betaCompactBank54.covered⟩,beta1betaCompactBank55.covered⟩,beta1betaCompactBank56.covered⟩,beta1betaCompactBank57.covered⟩,beta1betaCompactBank58.covered⟩,beta1betaCompactBank59.covered⟩,beta1betaCompactBank60.covered⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem listed : records (GateG1.codes 3 ++ localCodes)=records beta1betaScreen.rows := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sound : beta1betaScreen.witnesses.all (fun r => decide ((⟨r.1,r.2⟩ : CycleProbe).Hit 3))=true :=
  CycleProbe.sound_of_checked GateProbe.beta1betaProbeWalks.tested

theorem extension (partner : G1Rows) (w : Fin (3^(arcs 3).length)) (money : RowBudget 3 (packedMode 3 w))
    (girth : Girth5 (skeleton (arcs 3).toFinset (packedMode 3 w)))
    (apart : NoSharedPentagon (skeleton (arcs 3).toFinset (packedMode 3 w))) : (packedStencil 3 w).NamedBank :=
  table_of_screen 3 beta1betaScreen.mark beta1betaScreen.run beta1betaScreen.witnesses beta1betaScreen.rows (CycleProbe.flags 3)
    sound beta1betaScreen.checked (partner.read listed localRows) w money girth apart

end Seven.GateCore.beta1betaCompactDispatch
