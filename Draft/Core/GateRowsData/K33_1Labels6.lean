import Draft.Core.GateRowsData.K33_1Traces6
import Draft.Core.GateRowsData.BicliqueRectangle273
import Draft.Core.GateRowsData.BicliqueRectangle283
import Draft.Core.GateRowsData.BicliqueRectangle292
import Draft.Core.GateRowsData.BicliqueRectangle293
import Draft.Core.GateRowsData.BicliqueRectangle308
import Draft.Core.GateRowsData.BicliqueRectangle409
import Draft.Core.GateRowsData.BicliqueRectangle445
import Draft.Core.GateRowsData.BicliqueRectangle471
import Draft.Core.GateRowsData.BicliqueRectangle668
import Draft.Core.GateRowsData.BicliqueRectangle739
import Draft.Core.GateRowsData.BicliqueRectangle768
import Draft.Core.GateRowsData.BicliqueRectangle862
import Draft.Core.GateRowsData.BicliqueRectangle1324
import Draft.Core.GateRowsData.BicliqueRectangle1330
import Draft.Core.GateRowsData.BicliqueRectangle1346
import Draft.Core.GateRowsData.BicliqueRectangle1589
import Draft.Core.GateRowsData.BicliqueRectangle1624
import Draft.Core.GateRowsData.BicliqueRectangle1642
import Draft.Core.GateRowsData.BicliqueRectangle1831
import Draft.Core.GateRowsData.BicliqueRectangle1833
import Draft.Core.GateRowsData.BicliqueRectangle1849
import Draft.Core.GateRowsData.BicliqueRectangle1851
import Draft.Core.GateRowsData.BicliqueRectangle1877
import Draft.Core.GateRowsData.BicliqueRectangle1893
import Draft.Core.GateRowsData.BicliqueRectangle1894
import Draft.Core.GateRowsData.BicliqueRectangle1895
import Draft.Core.GateRowsData.BicliqueRectangle1900
import Draft.Core.GateRowsData.BicliqueRectangle1901
import Draft.Core.GateRowsData.BicliqueRectangle1903
import Draft.Core.GateRowsData.BicliqueRectangle1906
import Draft.Core.GateRowsData.BicliqueRectangle1910
import Draft.Core.GateRowsData.BicliqueRectangle1918
import Draft.Core.GateRowsData.BicliqueRectangle1920
import Draft.Core.GateRowsData.BicliqueRectangle1923
import Draft.Core.GateRowsData.BicliqueRectangle1933
import Draft.Core.GateRowsData.BicliqueRectangle1987
import Draft.Core.GateRowsData.BicliqueRectangle1990
import Draft.Core.GateRowsData.BicliqueRectangle1993
import Draft.Core.GateRowsData.BicliqueRectangle2146
import Draft.Core.GateRowsData.BicliqueRectangle2296
import Draft.Core.GateRowsData.BicliqueRectangle2329
import Draft.Core.GateRowsData.BicliqueRectangle2363
import Draft.Core.GateRowsData.BicliqueRectangle2394
import Draft.Core.GateRowsData.BicliqueRectangle2609
import Draft.Core.GateRowsData.BicliqueRectangle2935
import Draft.Core.GateRowsData.BicliqueRectangle3321
import Draft.Core.GateRowsData.BicliqueRectangle3378

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_1Labels6

open K33_1Traces6 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r002131243,GateStar.Bank.r013503445,GateStar.Bank.r013503544,GateStar.Bank.r023034112,GateStar.Bank.r012430321,GateStar.Bank.r013434505,GateStar.Bank.r013345504,GateStar.Bank.r013504444,GateStar.Bank.r001143232,GateStar.Bank.r011302423,GateStar.Bank.r001132243,GateStar.Bank.r013434505,GateStar.Bank.r013344505,GateStar.Bank.r013443505,GateStar.Bank.r014304220,GateStar.Bank.r014304111,GateStar.Bank.r014304121,GateStar.Bank.r013314544,GateStar.Bank.r345033115,GateStar.Bank.r011301442,GateStar.Bank.r001230244,GateStar.Bank.r013404220,GateStar.Bank.r013315534,GateStar.Bank.r355033114,GateStar.Bank.r024304111,GateStar.Bank.r035353114,GateStar.Bank.r012300424,GateStar.Bank.r002130244,GateStar.Bank.r013413535,GateStar.Bank.r001131441,GateStar.Bank.r013413445,GateStar.Bank.r013413544,GateStar.Bank.r034353151,GateStar.Bank.r001131442,GateStar.Bank.r123000424,GateStar.Bank.r013434414,GateStar.Bank.r013435414,GateStar.Bank.r013534414,GateStar.Bank.r011301414,GateStar.Bank.r012310441,GateStar.Bank.r001131144,GateStar.Bank.r034111114,GateStar.Bank.r001231144,GateStar.Bank.r034344151,GateStar.Bank.r001131244,GateStar.Bank.r002340142,GateStar.Bank.r013434415,GateStar.Bank.r002043241,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[9]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_1Labels6
