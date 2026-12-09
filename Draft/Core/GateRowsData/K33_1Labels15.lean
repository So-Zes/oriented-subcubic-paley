module

public import Draft.Core.GateRowsData.K33_1Traces15
public import Draft.Core.GateRowsData.BicliqueRectangle27
public import Draft.Core.GateRowsData.BicliqueRectangle80
public import Draft.Core.GateRowsData.BicliqueRectangle222
public import Draft.Core.GateRowsData.BicliqueRectangle250
public import Draft.Core.GateRowsData.BicliqueRectangle262
public import Draft.Core.GateRowsData.BicliqueRectangle273
public import Draft.Core.GateRowsData.BicliqueRectangle292
public import Draft.Core.GateRowsData.BicliqueRectangle319
public import Draft.Core.GateRowsData.BicliqueRectangle324
public import Draft.Core.GateRowsData.BicliqueRectangle369
public import Draft.Core.GateRowsData.BicliqueRectangle471
public import Draft.Core.GateRowsData.BicliqueRectangle478
public import Draft.Core.GateRowsData.BicliqueRectangle489
public import Draft.Core.GateRowsData.BicliqueRectangle491
public import Draft.Core.GateRowsData.BicliqueRectangle710
public import Draft.Core.GateRowsData.BicliqueRectangle791
public import Draft.Core.GateRowsData.BicliqueRectangle889
public import Draft.Core.GateRowsData.BicliqueRectangle903
public import Draft.Core.GateRowsData.BicliqueRectangle908
public import Draft.Core.GateRowsData.BicliqueRectangle916
public import Draft.Core.GateRowsData.BicliqueRectangle928
public import Draft.Core.GateRowsData.BicliqueRectangle931
public import Draft.Core.GateRowsData.BicliqueRectangle933
public import Draft.Core.GateRowsData.BicliqueRectangle982
public import Draft.Core.GateRowsData.BicliqueRectangle1223
public import Draft.Core.GateRowsData.BicliqueRectangle1239
public import Draft.Core.GateRowsData.BicliqueRectangle1703
public import Draft.Core.GateRowsData.BicliqueRectangle1850
public import Draft.Core.GateRowsData.BicliqueRectangle1893
public import Draft.Core.GateRowsData.BicliqueRectangle1895
public import Draft.Core.GateRowsData.BicliqueRectangle1909
public import Draft.Core.GateRowsData.BicliqueRectangle1911
public import Draft.Core.GateRowsData.BicliqueRectangle1973
public import Draft.Core.GateRowsData.BicliqueRectangle2032
public import Draft.Core.GateRowsData.BicliqueRectangle2329
public import Draft.Core.GateRowsData.BicliqueRectangle2567
public import Draft.Core.GateRowsData.BicliqueRectangle2610
public import Draft.Core.GateRowsData.BicliqueRectangle2661
public import Draft.Core.GateRowsData.BicliqueRectangle2678
public import Draft.Core.GateRowsData.BicliqueRectangle2847
public import Draft.Core.GateRowsData.BicliqueRectangle3010
public import Draft.Core.GateRowsData.BicliqueRectangle3022
public import Draft.Core.GateRowsData.BicliqueRectangle3023
public import Draft.Core.GateRowsData.BicliqueRectangle3035
public import Draft.Core.GateRowsData.BicliqueRectangle3062

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_1Labels15

open K33_1Traces15 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r013111144,GateStar.Bank.r001134214,GateStar.Bank.r034543141,GateStar.Bank.r001234114,GateStar.Bank.r001131441,GateStar.Bank.r013413445,GateStar.Bank.r001131144,GateStar.Bank.r034111114,GateStar.Bank.r013443415,GateStar.Bank.r001113144,GateStar.Bank.r014134111,GateStar.Bank.r011113144,GateStar.Bank.r002113144,GateStar.Bank.r013413544,GateStar.Bank.r001231144,GateStar.Bank.r001123414,GateStar.Bank.r035353141,GateStar.Bank.r013344514,GateStar.Bank.r035443141,GateStar.Bank.r001134124,GateStar.Bank.r035533141,GateStar.Bank.r001231441,GateStar.Bank.r013443514,GateStar.Bank.r001123144,GateStar.Bank.r055333114,GateStar.Bank.r133344114,GateStar.Bank.r133345114,GateStar.Bank.r133345141,GateStar.Bank.r004011414,GateStar.Bank.r004021414,GateStar.Bank.r004011144,GateStar.Bank.r004111144,GateStar.Bank.r001024414,GateStar.Bank.r004011424,GateStar.Bank.r001014424,GateStar.Bank.r004044111,GateStar.Bank.r004044211,GateStar.Bank.r134343114,GateStar.Bank.r014404111,GateStar.Bank.r002140144,GateStar.Bank.r004011144,GateStar.Bank.r004111144,GateStar.Bank.r011104144,GateStar.Bank.r133434151,GateStar.Bank.r004044121,GateStar.Bank.r001240144,GateStar.Bank.r001024414,GateStar.Bank.r001140441,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[9]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_1Labels15
