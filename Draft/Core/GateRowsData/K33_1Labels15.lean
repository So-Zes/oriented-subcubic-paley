import Draft.Core.GateRowsData.K33_1Traces15
import Draft.Core.GateRowsData.BicliqueRectangle27
import Draft.Core.GateRowsData.BicliqueRectangle80
import Draft.Core.GateRowsData.BicliqueRectangle222
import Draft.Core.GateRowsData.BicliqueRectangle250
import Draft.Core.GateRowsData.BicliqueRectangle262
import Draft.Core.GateRowsData.BicliqueRectangle273
import Draft.Core.GateRowsData.BicliqueRectangle292
import Draft.Core.GateRowsData.BicliqueRectangle319
import Draft.Core.GateRowsData.BicliqueRectangle324
import Draft.Core.GateRowsData.BicliqueRectangle369
import Draft.Core.GateRowsData.BicliqueRectangle471
import Draft.Core.GateRowsData.BicliqueRectangle478
import Draft.Core.GateRowsData.BicliqueRectangle489
import Draft.Core.GateRowsData.BicliqueRectangle491
import Draft.Core.GateRowsData.BicliqueRectangle710
import Draft.Core.GateRowsData.BicliqueRectangle791
import Draft.Core.GateRowsData.BicliqueRectangle889
import Draft.Core.GateRowsData.BicliqueRectangle903
import Draft.Core.GateRowsData.BicliqueRectangle908
import Draft.Core.GateRowsData.BicliqueRectangle916
import Draft.Core.GateRowsData.BicliqueRectangle928
import Draft.Core.GateRowsData.BicliqueRectangle931
import Draft.Core.GateRowsData.BicliqueRectangle933
import Draft.Core.GateRowsData.BicliqueRectangle982
import Draft.Core.GateRowsData.BicliqueRectangle1223
import Draft.Core.GateRowsData.BicliqueRectangle1239
import Draft.Core.GateRowsData.BicliqueRectangle1703
import Draft.Core.GateRowsData.BicliqueRectangle1850
import Draft.Core.GateRowsData.BicliqueRectangle1893
import Draft.Core.GateRowsData.BicliqueRectangle1895
import Draft.Core.GateRowsData.BicliqueRectangle1909
import Draft.Core.GateRowsData.BicliqueRectangle1911
import Draft.Core.GateRowsData.BicliqueRectangle1973
import Draft.Core.GateRowsData.BicliqueRectangle2032
import Draft.Core.GateRowsData.BicliqueRectangle2329
import Draft.Core.GateRowsData.BicliqueRectangle2567
import Draft.Core.GateRowsData.BicliqueRectangle2610
import Draft.Core.GateRowsData.BicliqueRectangle2661
import Draft.Core.GateRowsData.BicliqueRectangle2678
import Draft.Core.GateRowsData.BicliqueRectangle2847
import Draft.Core.GateRowsData.BicliqueRectangle3010
import Draft.Core.GateRowsData.BicliqueRectangle3022
import Draft.Core.GateRowsData.BicliqueRectangle3023
import Draft.Core.GateRowsData.BicliqueRectangle3035
import Draft.Core.GateRowsData.BicliqueRectangle3062

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_1Labels15

open K33_1Traces15 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r013111144,GateStar.Bank.r001134214,GateStar.Bank.r034543141,GateStar.Bank.r001234114,GateStar.Bank.r001131441,GateStar.Bank.r013413445,GateStar.Bank.r001131144,GateStar.Bank.r034111114,GateStar.Bank.r013443415,GateStar.Bank.r001113144,GateStar.Bank.r014134111,GateStar.Bank.r011113144,GateStar.Bank.r002113144,GateStar.Bank.r013413544,GateStar.Bank.r001231144,GateStar.Bank.r001123414,GateStar.Bank.r035353141,GateStar.Bank.r013344514,GateStar.Bank.r035443141,GateStar.Bank.r001134124,GateStar.Bank.r035533141,GateStar.Bank.r001231441,GateStar.Bank.r013443514,GateStar.Bank.r001123144,GateStar.Bank.r055333114,GateStar.Bank.r133344114,GateStar.Bank.r133345114,GateStar.Bank.r133345141,GateStar.Bank.r004011414,GateStar.Bank.r004021414,GateStar.Bank.r004011144,GateStar.Bank.r004111144,GateStar.Bank.r001024414,GateStar.Bank.r004011424,GateStar.Bank.r001014424,GateStar.Bank.r004044111,GateStar.Bank.r004044211,GateStar.Bank.r134343114,GateStar.Bank.r014404111,GateStar.Bank.r002140144,GateStar.Bank.r004011144,GateStar.Bank.r004111144,GateStar.Bank.r011104144,GateStar.Bank.r133434151,GateStar.Bank.r004044121,GateStar.Bank.r001240144,GateStar.Bank.r001024414,GateStar.Bank.r001140441,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[9]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_1Labels15
