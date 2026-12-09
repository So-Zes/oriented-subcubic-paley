module

public import Draft.Core.GateRowsData.K33_0Traces7
public import Draft.Core.GateRowsData.BicliqueRectangle25
public import Draft.Core.GateRowsData.BicliqueRectangle28
public import Draft.Core.GateRowsData.BicliqueRectangle29
public import Draft.Core.GateRowsData.BicliqueRectangle77
public import Draft.Core.GateRowsData.BicliqueRectangle104
public import Draft.Core.GateRowsData.BicliqueRectangle111
public import Draft.Core.GateRowsData.BicliqueRectangle151
public import Draft.Core.GateRowsData.BicliqueRectangle329
public import Draft.Core.GateRowsData.BicliqueRectangle333
public import Draft.Core.GateRowsData.BicliqueRectangle335
public import Draft.Core.GateRowsData.BicliqueRectangle337
public import Draft.Core.GateRowsData.BicliqueRectangle346
public import Draft.Core.GateRowsData.BicliqueRectangle490
public import Draft.Core.GateRowsData.BicliqueRectangle886
public import Draft.Core.GateRowsData.BicliqueRectangle887
public import Draft.Core.GateRowsData.BicliqueRectangle896
public import Draft.Core.GateRowsData.BicliqueRectangle909
public import Draft.Core.GateRowsData.BicliqueRectangle918
public import Draft.Core.GateRowsData.BicliqueRectangle919
public import Draft.Core.GateRowsData.BicliqueRectangle926
public import Draft.Core.GateRowsData.BicliqueRectangle941
public import Draft.Core.GateRowsData.BicliqueRectangle981
public import Draft.Core.GateRowsData.BicliqueRectangle1058
public import Draft.Core.GateRowsData.BicliqueRectangle1069
public import Draft.Core.GateRowsData.BicliqueRectangle1070
public import Draft.Core.GateRowsData.BicliqueRectangle1221
public import Draft.Core.GateRowsData.BicliqueRectangle1383
public import Draft.Core.GateRowsData.BicliqueRectangle1387
public import Draft.Core.GateRowsData.BicliqueRectangle1890
public import Draft.Core.GateRowsData.BicliqueRectangle1976
public import Draft.Core.GateRowsData.BicliqueRectangle1977
public import Draft.Core.GateRowsData.BicliqueRectangle1978
public import Draft.Core.GateRowsData.BicliqueRectangle2289
public import Draft.Core.GateRowsData.BicliqueRectangle2984
public import Draft.Core.GateRowsData.BicliqueRectangle3020
public import Draft.Core.GateRowsData.BicliqueRectangle3028
public import Draft.Core.GateRowsData.BicliqueRectangle3056
public import Draft.Core.GateRowsData.BicliqueRectangle3075
public import Draft.Core.GateRowsData.BicliqueRectangle3095
public import Draft.Core.GateRowsData.BicliqueRectangle3110
public import Draft.Core.GateRowsData.BicliqueRectangle3234
public import Draft.Core.GateRowsData.BicliqueRectangle3240
public import Draft.Core.GateRowsData.BicliqueRectangle3294

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels7

open K33_0Traces7 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r014140201,GateStar.Bank.r134343414,GateStar.Bank.r014140111,GateStar.Bank.r001140214,GateStar.Bank.r014140102,GateStar.Bank.r001240114,GateStar.Bank.r004041111,GateStar.Bank.r133413445,GateStar.Bank.r004011141,GateStar.Bank.r004111141,GateStar.Bank.r004011241,GateStar.Bank.r134343414,GateStar.Bank.r014140111,GateStar.Bank.r011104141,GateStar.Bank.r134353414,GateStar.Bank.r004041112,GateStar.Bank.r001014421,GateStar.Bank.r001140214,GateStar.Bank.r004042210,GateStar.Bank.r133344514,GateStar.Bank.r011401240,GateStar.Bank.r001140124,GateStar.Bank.r001024240,GateStar.Bank.r001041421,GateStar.Bank.r004011142,GateStar.Bank.r001140124,GateStar.Bank.r133323435,GateStar.Bank.r005110140,GateStar.Bank.r233334351,GateStar.Bank.r004011510,GateStar.Bank.r001014510,GateStar.Bank.r004050111,GateStar.Bank.r001014510,GateStar.Bank.r001140105,GateStar.Bank.r005041210,GateStar.Bank.r005110141,GateStar.Bank.r233334451,GateStar.Bank.r011401150,GateStar.Bank.r234343414,GateStar.Bank.r134433352,GateStar.Bank.r001041511,GateStar.Bank.r001014511,GateStar.Bank.r001140115,GateStar.Bank.r134334523,GateStar.Bank.r001050124,GateStar.Bank.r001140025,GateStar.Bank.r024300111,GateStar.Bank.r013410201,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels7
