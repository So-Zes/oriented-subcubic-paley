module

public import Draft.Core.GateRowsData.K33_0Traces24
public import Draft.Core.GateRowsData.BicliqueRectangle35
public import Draft.Core.GateRowsData.BicliqueRectangle78
public import Draft.Core.GateRowsData.BicliqueRectangle120
public import Draft.Core.GateRowsData.BicliqueRectangle166
public import Draft.Core.GateRowsData.BicliqueRectangle184
public import Draft.Core.GateRowsData.BicliqueRectangle226
public import Draft.Core.GateRowsData.BicliqueRectangle238
public import Draft.Core.GateRowsData.BicliqueRectangle239
public import Draft.Core.GateRowsData.BicliqueRectangle244
public import Draft.Core.GateRowsData.BicliqueRectangle265
public import Draft.Core.GateRowsData.BicliqueRectangle266
public import Draft.Core.GateRowsData.BicliqueRectangle298
public import Draft.Core.GateRowsData.BicliqueRectangle300
public import Draft.Core.GateRowsData.BicliqueRectangle313
public import Draft.Core.GateRowsData.BicliqueRectangle387
public import Draft.Core.GateRowsData.BicliqueRectangle389
public import Draft.Core.GateRowsData.BicliqueRectangle419
public import Draft.Core.GateRowsData.BicliqueRectangle496
public import Draft.Core.GateRowsData.BicliqueRectangle584
public import Draft.Core.GateRowsData.BicliqueRectangle712
public import Draft.Core.GateRowsData.BicliqueRectangle1073
public import Draft.Core.GateRowsData.BicliqueRectangle1079
public import Draft.Core.GateRowsData.BicliqueRectangle1145
public import Draft.Core.GateRowsData.BicliqueRectangle1218
public import Draft.Core.GateRowsData.BicliqueRectangle1262
public import Draft.Core.GateRowsData.BicliqueRectangle1277
public import Draft.Core.GateRowsData.BicliqueRectangle1341
public import Draft.Core.GateRowsData.BicliqueRectangle1564
public import Draft.Core.GateRowsData.BicliqueRectangle1601
public import Draft.Core.GateRowsData.BicliqueRectangle1699
public import Draft.Core.GateRowsData.BicliqueRectangle1912
public import Draft.Core.GateRowsData.BicliqueRectangle2075
public import Draft.Core.GateRowsData.BicliqueRectangle2083
public import Draft.Core.GateRowsData.BicliqueRectangle2084
public import Draft.Core.GateRowsData.BicliqueRectangle2086
public import Draft.Core.GateRowsData.BicliqueRectangle2490
public import Draft.Core.GateRowsData.BicliqueRectangle2496
public import Draft.Core.GateRowsData.BicliqueRectangle2510
public import Draft.Core.GateRowsData.BicliqueRectangle2570
public import Draft.Core.GateRowsData.BicliqueRectangle2745
public import Draft.Core.GateRowsData.BicliqueRectangle2749
public import Draft.Core.GateRowsData.BicliqueRectangle2982
public import Draft.Core.GateRowsData.BicliqueRectangle3118
public import Draft.Core.GateRowsData.BicliqueRectangle3120
public import Draft.Core.GateRowsData.BicliqueRectangle3207
public import Draft.Core.GateRowsData.BicliqueRectangle3209
public import Draft.Core.GateRowsData.BicliqueRectangle3240

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels24

open K33_0Traces24 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r134443451,GateStar.Bank.r134434451,GateStar.Bank.r002014241,GateStar.Bank.r001141412,GateStar.Bank.r001141214,GateStar.Bank.r001114241,GateStar.Bank.r124000421,GateStar.Bank.r001240412,GateStar.Bank.r001042214,GateStar.Bank.r001024241,GateStar.Bank.r145333451,GateStar.Bank.r001050412,GateStar.Bank.r233334451,GateStar.Bank.r015000421,GateStar.Bank.r001150412,GateStar.Bank.r001051214,GateStar.Bank.r001015241,GateStar.Bank.r145333424,GateStar.Bank.r015030211,GateStar.Bank.r015030112,GateStar.Bank.r015030121,GateStar.Bank.r012301150,GateStar.Bank.r011103520,GateStar.Bank.r005131210,GateStar.Bank.r013501111,GateStar.Bank.r001113250,GateStar.Bank.r005110231,GateStar.Bank.r001123510,GateStar.Bank.r011302150,GateStar.Bank.r011023501,GateStar.Bank.r011203051,GateStar.Bank.r013051211,GateStar.Bank.r001131512,GateStar.Bank.r001132511,GateStar.Bank.r034453442,GateStar.Bank.r034443452,GateStar.Bank.r012131510,GateStar.Bank.r044434424,GateStar.Bank.r001113251,GateStar.Bank.r011123501,GateStar.Bank.r001123511,GateStar.Bank.r034543442,GateStar.Bank.r011123501,GateStar.Bank.r002113151,GateStar.Bank.r001131521,GateStar.Bank.r034443542,GateStar.Bank.r044434523,GateStar.Bank.r001113152,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels24
