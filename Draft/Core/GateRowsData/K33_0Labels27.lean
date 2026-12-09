module

public import Draft.Core.GateRowsData.K33_0Traces27
public import Draft.Core.GateRowsData.BicliqueRectangle17
public import Draft.Core.GateRowsData.BicliqueRectangle33
public import Draft.Core.GateRowsData.BicliqueRectangle35
public import Draft.Core.GateRowsData.BicliqueRectangle76
public import Draft.Core.GateRowsData.BicliqueRectangle86
public import Draft.Core.GateRowsData.BicliqueRectangle94
public import Draft.Core.GateRowsData.BicliqueRectangle180
public import Draft.Core.GateRowsData.BicliqueRectangle239
public import Draft.Core.GateRowsData.BicliqueRectangle243
public import Draft.Core.GateRowsData.BicliqueRectangle279
public import Draft.Core.GateRowsData.BicliqueRectangle298
public import Draft.Core.GateRowsData.BicliqueRectangle377
public import Draft.Core.GateRowsData.BicliqueRectangle384
public import Draft.Core.GateRowsData.BicliqueRectangle392
public import Draft.Core.GateRowsData.BicliqueRectangle423
public import Draft.Core.GateRowsData.BicliqueRectangle438
public import Draft.Core.GateRowsData.BicliqueRectangle501
public import Draft.Core.GateRowsData.BicliqueRectangle820
public import Draft.Core.GateRowsData.BicliqueRectangle1309
public import Draft.Core.GateRowsData.BicliqueRectangle1345
public import Draft.Core.GateRowsData.BicliqueRectangle1379
public import Draft.Core.GateRowsData.BicliqueRectangle1985
public import Draft.Core.GateRowsData.BicliqueRectangle2079
public import Draft.Core.GateRowsData.BicliqueRectangle2127
public import Draft.Core.GateRowsData.BicliqueRectangle2135
public import Draft.Core.GateRowsData.BicliqueRectangle2374
public import Draft.Core.GateRowsData.BicliqueRectangle2451
public import Draft.Core.GateRowsData.BicliqueRectangle2490
public import Draft.Core.GateRowsData.BicliqueRectangle2517
public import Draft.Core.GateRowsData.BicliqueRectangle2518
public import Draft.Core.GateRowsData.BicliqueRectangle2519
public import Draft.Core.GateRowsData.BicliqueRectangle2608
public import Draft.Core.GateRowsData.BicliqueRectangle2656
public import Draft.Core.GateRowsData.BicliqueRectangle2657
public import Draft.Core.GateRowsData.BicliqueRectangle2658
public import Draft.Core.GateRowsData.BicliqueRectangle2668
public import Draft.Core.GateRowsData.BicliqueRectangle2676
public import Draft.Core.GateRowsData.BicliqueRectangle2688
public import Draft.Core.GateRowsData.BicliqueRectangle2899
public import Draft.Core.GateRowsData.BicliqueRectangle3119
public import Draft.Core.GateRowsData.BicliqueRectangle3207
public import Draft.Core.GateRowsData.BicliqueRectangle3208
public import Draft.Core.GateRowsData.BicliqueRectangle3237
public import Draft.Core.GateRowsData.BicliqueRectangle3239
public import Draft.Core.GateRowsData.BicliqueRectangle3315
public import Draft.Core.GateRowsData.BicliqueRectangle3336

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels27

open K33_0Traces27 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r011401115,GateStar.Bank.r001041215,GateStar.Bank.r134443442,GateStar.Bank.r001141115,GateStar.Bank.r001015241,GateStar.Bank.r001141511,GateStar.Bank.r001141115,GateStar.Bank.r001114151,GateStar.Bank.r145333424,GateStar.Bank.r001240511,GateStar.Bank.r001041125,GateStar.Bank.r001024151,GateStar.Bank.r145333442,GateStar.Bank.r233334424,GateStar.Bank.r233334442,GateStar.Bank.r015000511,GateStar.Bank.r001150511,GateStar.Bank.r001051115,GateStar.Bank.r001015151,GateStar.Bank.r244333424,GateStar.Bank.r011301125,GateStar.Bank.r034443452,GateStar.Bank.r034434452,GateStar.Bank.r001131512,GateStar.Bank.r001131215,GateStar.Bank.r001113251,GateStar.Bank.r001140512,GateStar.Bank.r001041215,GateStar.Bank.r001014251,GateStar.Bank.r114000251,GateStar.Bank.r034503445,GateStar.Bank.r034503454,GateStar.Bank.r034503544,GateStar.Bank.r035350444,GateStar.Bank.r035440454,GateStar.Bank.r035440544,GateStar.Bank.r035440445,GateStar.Bank.r035450444,GateStar.Bank.r035530555,GateStar.Bank.r035540444,GateStar.Bank.r022203322,GateStar.Bank.r022302223,GateStar.Bank.r002223232,GateStar.Bank.r014302120,GateStar.Bank.r011302240,GateStar.Bank.r345033514,GateStar.Bank.r034344514,GateStar.Bank.r001230124,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels27
