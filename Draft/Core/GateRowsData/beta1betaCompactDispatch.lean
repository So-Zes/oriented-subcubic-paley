import Draft.Core.GateRowsData.beta1betaProbeWalks
import Draft.Core.GateProbeReading
import Draft.Core.GateScreenRead
import Draft.Core.GateG1Supply
import Draft.Core.GateRowsData.beta1betaScreen
import Draft.Core.GateRowsData.beta1betaCompactBank0
import Draft.Core.GateRowsData.beta1betaCompactBank1
import Draft.Core.GateRowsData.beta1betaCompactBank2
import Draft.Core.GateRowsData.beta1betaCompactBank3
import Draft.Core.GateRowsData.beta1betaCompactBank4
import Draft.Core.GateRowsData.beta1betaCompactBank5
import Draft.Core.GateRowsData.beta1betaCompactBank6
import Draft.Core.GateRowsData.beta1betaCompactBank7
import Draft.Core.GateRowsData.beta1betaCompactBank8
import Draft.Core.GateRowsData.beta1betaCompactBank9
import Draft.Core.GateRowsData.beta1betaCompactBank10
import Draft.Core.GateRowsData.beta1betaCompactBank11
import Draft.Core.GateRowsData.beta1betaCompactBank12
import Draft.Core.GateRowsData.beta1betaCompactBank13
import Draft.Core.GateRowsData.beta1betaCompactBank14
import Draft.Core.GateRowsData.beta1betaCompactBank15
import Draft.Core.GateRowsData.beta1betaCompactBank16
import Draft.Core.GateRowsData.beta1betaCompactBank17
import Draft.Core.GateRowsData.beta1betaCompactBank18
import Draft.Core.GateRowsData.beta1betaCompactBank19
import Draft.Core.GateRowsData.beta1betaCompactBank20
import Draft.Core.GateRowsData.beta1betaCompactBank21
import Draft.Core.GateRowsData.beta1betaCompactBank22
import Draft.Core.GateRowsData.beta1betaCompactBank23
import Draft.Core.GateRowsData.beta1betaCompactBank24
import Draft.Core.GateRowsData.beta1betaCompactBank25
import Draft.Core.GateRowsData.beta1betaCompactBank26
import Draft.Core.GateRowsData.beta1betaCompactBank27
import Draft.Core.GateRowsData.beta1betaCompactBank28
import Draft.Core.GateRowsData.beta1betaCompactBank29
import Draft.Core.GateRowsData.beta1betaCompactBank30
import Draft.Core.GateRowsData.beta1betaCompactBank31
import Draft.Core.GateRowsData.beta1betaCompactBank32
import Draft.Core.GateRowsData.beta1betaCompactBank33
import Draft.Core.GateRowsData.beta1betaCompactBank34
import Draft.Core.GateRowsData.beta1betaCompactBank35
import Draft.Core.GateRowsData.beta1betaCompactBank36
import Draft.Core.GateRowsData.beta1betaCompactBank37
import Draft.Core.GateRowsData.beta1betaCompactBank38
import Draft.Core.GateRowsData.beta1betaCompactBank39
import Draft.Core.GateRowsData.beta1betaCompactBank40
import Draft.Core.GateRowsData.beta1betaCompactBank41
import Draft.Core.GateRowsData.beta1betaCompactBank42
import Draft.Core.GateRowsData.beta1betaCompactBank43
import Draft.Core.GateRowsData.beta1betaCompactBank44
import Draft.Core.GateRowsData.beta1betaCompactBank45
import Draft.Core.GateRowsData.beta1betaCompactBank46
import Draft.Core.GateRowsData.beta1betaCompactBank47
import Draft.Core.GateRowsData.beta1betaCompactBank48
import Draft.Core.GateRowsData.beta1betaCompactBank49
import Draft.Core.GateRowsData.beta1betaCompactBank50
import Draft.Core.GateRowsData.beta1betaCompactBank51
import Draft.Core.GateRowsData.beta1betaCompactBank52
import Draft.Core.GateRowsData.beta1betaCompactBank53
import Draft.Core.GateRowsData.beta1betaCompactBank54
import Draft.Core.GateRowsData.beta1betaCompactBank55
import Draft.Core.GateRowsData.beta1betaCompactBank56
import Draft.Core.GateRowsData.beta1betaCompactBank57
import Draft.Core.GateRowsData.beta1betaCompactBank58
import Draft.Core.GateRowsData.beta1betaCompactBank59
import Draft.Core.GateRowsData.beta1betaCompactBank60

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
