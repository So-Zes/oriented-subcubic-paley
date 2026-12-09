module

public import Draft.Core.GateRowsData.K33_0Traces8
public import Draft.Core.GateRowsData.BicliqueRectangle69
public import Draft.Core.GateRowsData.BicliqueRectangle77
public import Draft.Core.GateRowsData.BicliqueRectangle255
public import Draft.Core.GateRowsData.BicliqueRectangle490
public import Draft.Core.GateRowsData.BicliqueRectangle581
public import Draft.Core.GateRowsData.BicliqueRectangle583
public import Draft.Core.GateRowsData.BicliqueRectangle618
public import Draft.Core.GateRowsData.BicliqueRectangle622
public import Draft.Core.GateRowsData.BicliqueRectangle624
public import Draft.Core.GateRowsData.BicliqueRectangle732
public import Draft.Core.GateRowsData.BicliqueRectangle737
public import Draft.Core.GateRowsData.BicliqueRectangle913
public import Draft.Core.GateRowsData.BicliqueRectangle921
public import Draft.Core.GateRowsData.BicliqueRectangle925
public import Draft.Core.GateRowsData.BicliqueRectangle985
public import Draft.Core.GateRowsData.BicliqueRectangle1011
public import Draft.Core.GateRowsData.BicliqueRectangle1012
public import Draft.Core.GateRowsData.BicliqueRectangle1013
public import Draft.Core.GateRowsData.BicliqueRectangle1015
public import Draft.Core.GateRowsData.BicliqueRectangle1057
public import Draft.Core.GateRowsData.BicliqueRectangle1076
public import Draft.Core.GateRowsData.BicliqueRectangle1077
public import Draft.Core.GateRowsData.BicliqueRectangle1295
public import Draft.Core.GateRowsData.BicliqueRectangle1582
public import Draft.Core.GateRowsData.BicliqueRectangle1784
public import Draft.Core.GateRowsData.BicliqueRectangle1861
public import Draft.Core.GateRowsData.BicliqueRectangle1976
public import Draft.Core.GateRowsData.BicliqueRectangle1979
public import Draft.Core.GateRowsData.BicliqueRectangle1981
public import Draft.Core.GateRowsData.BicliqueRectangle2269
public import Draft.Core.GateRowsData.BicliqueRectangle2272
public import Draft.Core.GateRowsData.BicliqueRectangle2276
public import Draft.Core.GateRowsData.BicliqueRectangle2280
public import Draft.Core.GateRowsData.BicliqueRectangle2423
public import Draft.Core.GateRowsData.BicliqueRectangle2426
public import Draft.Core.GateRowsData.BicliqueRectangle2508
public import Draft.Core.GateRowsData.BicliqueRectangle2611
public import Draft.Core.GateRowsData.BicliqueRectangle3027
public import Draft.Core.GateRowsData.BicliqueRectangle3037
public import Draft.Core.GateRowsData.BicliqueRectangle3095
public import Draft.Core.GateRowsData.BicliqueRectangle3189
public import Draft.Core.GateRowsData.BicliqueRectangle3234
public import Draft.Core.GateRowsData.BicliqueRectangle3246
public import Draft.Core.GateRowsData.BicliqueRectangle3335
public import Draft.Core.GateRowsData.BicliqueRectangle3357
public import Draft.Core.GateRowsData.BicliqueRectangle3360
public import Draft.Core.GateRowsData.BicliqueRectangle3379
public import Draft.Core.GateRowsData.BicliqueRectangle3383

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels8

open K33_0Traces8 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r355033414,GateStar.Bank.r345033451,GateStar.Bank.r034413355,GateStar.Bank.r013240111,GateStar.Bank.r002130214,GateStar.Bank.r014230102,GateStar.Bank.r035353414,GateStar.Bank.r144303544,GateStar.Bank.r345303541,GateStar.Bank.r034413454,GateStar.Bank.r034453414,GateStar.Bank.r014230012,GateStar.Bank.r355303441,GateStar.Bank.r013401202,GateStar.Bank.r012300214,GateStar.Bank.r011203420,GateStar.Bank.r002130124,GateStar.Bank.r024030112,GateStar.Bank.r345303451,GateStar.Bank.r001123240,GateStar.Bank.r004140120,GateStar.Bank.r002040204,GateStar.Bank.r004140102,GateStar.Bank.r133434351,GateStar.Bank.r004140021,GateStar.Bank.r004140012,GateStar.Bank.r133413355,GateStar.Bank.r004120141,GateStar.Bank.r002040214,GateStar.Bank.r014140102,GateStar.Bank.r134353414,GateStar.Bank.r002014240,GateStar.Bank.r004041121,GateStar.Bank.r004021141,GateStar.Bank.r001240114,GateStar.Bank.r024000421,GateStar.Bank.r004042120,GateStar.Bank.r002040124,GateStar.Bank.r001024240,GateStar.Bank.r024000412,GateStar.Bank.r233334351,GateStar.Bank.r005041120,GateStar.Bank.r233335441,GateStar.Bank.r002014150,GateStar.Bank.r024000511,GateStar.Bank.r005130111,GateStar.Bank.r005130120,GateStar.Bank.r001023510,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels8
