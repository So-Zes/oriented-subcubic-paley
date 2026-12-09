module

public import Draft.Core.GateRowsData.K33_0Traces9
public import Draft.Core.GateRowsData.BicliqueRectangle28
public import Draft.Core.GateRowsData.BicliqueRectangle29
public import Draft.Core.GateRowsData.BicliqueRectangle111
public import Draft.Core.GateRowsData.BicliqueRectangle151
public import Draft.Core.GateRowsData.BicliqueRectangle166
public import Draft.Core.GateRowsData.BicliqueRectangle167
public import Draft.Core.GateRowsData.BicliqueRectangle577
public import Draft.Core.GateRowsData.BicliqueRectangle578
public import Draft.Core.GateRowsData.BicliqueRectangle909
public import Draft.Core.GateRowsData.BicliqueRectangle910
public import Draft.Core.GateRowsData.BicliqueRectangle941
public import Draft.Core.GateRowsData.BicliqueRectangle943
public import Draft.Core.GateRowsData.BicliqueRectangle1057
public import Draft.Core.GateRowsData.BicliqueRectangle1058
public import Draft.Core.GateRowsData.BicliqueRectangle1067
public import Draft.Core.GateRowsData.BicliqueRectangle1069
public import Draft.Core.GateRowsData.BicliqueRectangle1070
public import Draft.Core.GateRowsData.BicliqueRectangle1073
public import Draft.Core.GateRowsData.BicliqueRectangle1076
public import Draft.Core.GateRowsData.BicliqueRectangle1077
public import Draft.Core.GateRowsData.BicliqueRectangle1079
public import Draft.Core.GateRowsData.BicliqueRectangle1124
public import Draft.Core.GateRowsData.BicliqueRectangle1145
public import Draft.Core.GateRowsData.BicliqueRectangle1179
public import Draft.Core.GateRowsData.BicliqueRectangle2079
public import Draft.Core.GateRowsData.BicliqueRectangle2091
public import Draft.Core.GateRowsData.BicliqueRectangle2276
public import Draft.Core.GateRowsData.BicliqueRectangle2448
public import Draft.Core.GateRowsData.BicliqueRectangle2639
public import Draft.Core.GateRowsData.BicliqueRectangle2984
public import Draft.Core.GateRowsData.BicliqueRectangle3001
public import Draft.Core.GateRowsData.BicliqueRectangle3056
public import Draft.Core.GateRowsData.BicliqueRectangle3233
public import Draft.Core.GateRowsData.BicliqueRectangle3234
public import Draft.Core.GateRowsData.BicliqueRectangle3237
public import Draft.Core.GateRowsData.BicliqueRectangle3239
public import Draft.Core.GateRowsData.BicliqueRectangle3240
public import Draft.Core.GateRowsData.BicliqueRectangle3245
public import Draft.Core.GateRowsData.BicliqueRectangle3246
public import Draft.Core.GateRowsData.BicliqueRectangle3350
public import Draft.Core.GateRowsData.BicliqueRectangle3369

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels9

open K33_0Traces9 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r005130120,GateStar.Bank.r002013510,GateStar.Bank.r345303244,GateStar.Bank.r005131210,GateStar.Bank.r034434424,GateStar.Bank.r011023501,GateStar.Bank.r035433424,GateStar.Bank.r345330244,GateStar.Bank.r005110231,GateStar.Bank.r002013511,GateStar.Bank.r011013502,GateStar.Bank.r004050210,GateStar.Bank.r133323435,GateStar.Bank.r004050111,GateStar.Bank.r133323435,GateStar.Bank.r004011510,GateStar.Bank.r005110140,GateStar.Bank.r001014510,GateStar.Bank.r233334351,GateStar.Bank.r233334351,GateStar.Bank.r133335424,GateStar.Bank.r005041210,GateStar.Bank.r001041511,GateStar.Bank.r005041120,GateStar.Bank.r024000511,GateStar.Bank.r233335414,GateStar.Bank.r004011511,GateStar.Bank.r005110141,GateStar.Bank.r001014511,GateStar.Bank.r233335441,GateStar.Bank.r001050412,GateStar.Bank.r233334451,GateStar.Bank.r134334523,GateStar.Bank.r001050421,GateStar.Bank.r001050124,GateStar.Bank.r233334324,GateStar.Bank.r233334324,GateStar.Bank.r233334324,GateStar.Bank.r233334424,GateStar.Bank.r005110051,GateStar.Bank.r015000511,GateStar.Bank.r233334424,GateStar.Bank.r233334442,GateStar.Bank.r015300111,GateStar.Bank.r015300111,GateStar.Bank.r005130111,GateStar.Bank.r011103150,GateStar.Bank.r002013510,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels9
