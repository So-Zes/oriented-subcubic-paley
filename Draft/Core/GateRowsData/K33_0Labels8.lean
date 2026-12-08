import Draft.Core.GateRowsData.K33_0Traces8
import Draft.Core.GateRowsData.BicliqueRectangle69
import Draft.Core.GateRowsData.BicliqueRectangle77
import Draft.Core.GateRowsData.BicliqueRectangle255
import Draft.Core.GateRowsData.BicliqueRectangle490
import Draft.Core.GateRowsData.BicliqueRectangle581
import Draft.Core.GateRowsData.BicliqueRectangle583
import Draft.Core.GateRowsData.BicliqueRectangle618
import Draft.Core.GateRowsData.BicliqueRectangle622
import Draft.Core.GateRowsData.BicliqueRectangle624
import Draft.Core.GateRowsData.BicliqueRectangle732
import Draft.Core.GateRowsData.BicliqueRectangle737
import Draft.Core.GateRowsData.BicliqueRectangle913
import Draft.Core.GateRowsData.BicliqueRectangle921
import Draft.Core.GateRowsData.BicliqueRectangle925
import Draft.Core.GateRowsData.BicliqueRectangle985
import Draft.Core.GateRowsData.BicliqueRectangle1011
import Draft.Core.GateRowsData.BicliqueRectangle1012
import Draft.Core.GateRowsData.BicliqueRectangle1013
import Draft.Core.GateRowsData.BicliqueRectangle1015
import Draft.Core.GateRowsData.BicliqueRectangle1057
import Draft.Core.GateRowsData.BicliqueRectangle1076
import Draft.Core.GateRowsData.BicliqueRectangle1077
import Draft.Core.GateRowsData.BicliqueRectangle1295
import Draft.Core.GateRowsData.BicliqueRectangle1582
import Draft.Core.GateRowsData.BicliqueRectangle1784
import Draft.Core.GateRowsData.BicliqueRectangle1861
import Draft.Core.GateRowsData.BicliqueRectangle1976
import Draft.Core.GateRowsData.BicliqueRectangle1979
import Draft.Core.GateRowsData.BicliqueRectangle1981
import Draft.Core.GateRowsData.BicliqueRectangle2269
import Draft.Core.GateRowsData.BicliqueRectangle2272
import Draft.Core.GateRowsData.BicliqueRectangle2276
import Draft.Core.GateRowsData.BicliqueRectangle2280
import Draft.Core.GateRowsData.BicliqueRectangle2423
import Draft.Core.GateRowsData.BicliqueRectangle2426
import Draft.Core.GateRowsData.BicliqueRectangle2508
import Draft.Core.GateRowsData.BicliqueRectangle2611
import Draft.Core.GateRowsData.BicliqueRectangle3027
import Draft.Core.GateRowsData.BicliqueRectangle3037
import Draft.Core.GateRowsData.BicliqueRectangle3095
import Draft.Core.GateRowsData.BicliqueRectangle3189
import Draft.Core.GateRowsData.BicliqueRectangle3234
import Draft.Core.GateRowsData.BicliqueRectangle3246
import Draft.Core.GateRowsData.BicliqueRectangle3335
import Draft.Core.GateRowsData.BicliqueRectangle3357
import Draft.Core.GateRowsData.BicliqueRectangle3360
import Draft.Core.GateRowsData.BicliqueRectangle3379
import Draft.Core.GateRowsData.BicliqueRectangle3383

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels8

open K33_0Traces8 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r355033414,GateStar.Bank.r345033451,GateStar.Bank.r034413355,GateStar.Bank.r013240111,GateStar.Bank.r002130214,GateStar.Bank.r014230102,GateStar.Bank.r035353414,GateStar.Bank.r144303544,GateStar.Bank.r345303541,GateStar.Bank.r034413454,GateStar.Bank.r034453414,GateStar.Bank.r014230012,GateStar.Bank.r355303441,GateStar.Bank.r013401202,GateStar.Bank.r012300214,GateStar.Bank.r011203420,GateStar.Bank.r002130124,GateStar.Bank.r024030112,GateStar.Bank.r345303451,GateStar.Bank.r001123240,GateStar.Bank.r004140120,GateStar.Bank.r002040204,GateStar.Bank.r004140102,GateStar.Bank.r133434351,GateStar.Bank.r004140021,GateStar.Bank.r004140012,GateStar.Bank.r133413355,GateStar.Bank.r004120141,GateStar.Bank.r002040214,GateStar.Bank.r014140102,GateStar.Bank.r134353414,GateStar.Bank.r002014240,GateStar.Bank.r004041121,GateStar.Bank.r004021141,GateStar.Bank.r001240114,GateStar.Bank.r024000421,GateStar.Bank.r004042120,GateStar.Bank.r002040124,GateStar.Bank.r001024240,GateStar.Bank.r024000412,GateStar.Bank.r233334351,GateStar.Bank.r005041120,GateStar.Bank.r233335441,GateStar.Bank.r002014150,GateStar.Bank.r024000511,GateStar.Bank.r005130111,GateStar.Bank.r005130120,GateStar.Bank.r001023510,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels8
