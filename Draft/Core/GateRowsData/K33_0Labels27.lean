import Draft.Core.GateRowsData.K33_0Traces27
import Draft.Core.GateRowsData.BicliqueRectangle17
import Draft.Core.GateRowsData.BicliqueRectangle33
import Draft.Core.GateRowsData.BicliqueRectangle35
import Draft.Core.GateRowsData.BicliqueRectangle76
import Draft.Core.GateRowsData.BicliqueRectangle86
import Draft.Core.GateRowsData.BicliqueRectangle94
import Draft.Core.GateRowsData.BicliqueRectangle180
import Draft.Core.GateRowsData.BicliqueRectangle239
import Draft.Core.GateRowsData.BicliqueRectangle243
import Draft.Core.GateRowsData.BicliqueRectangle279
import Draft.Core.GateRowsData.BicliqueRectangle298
import Draft.Core.GateRowsData.BicliqueRectangle377
import Draft.Core.GateRowsData.BicliqueRectangle384
import Draft.Core.GateRowsData.BicliqueRectangle392
import Draft.Core.GateRowsData.BicliqueRectangle423
import Draft.Core.GateRowsData.BicliqueRectangle438
import Draft.Core.GateRowsData.BicliqueRectangle501
import Draft.Core.GateRowsData.BicliqueRectangle820
import Draft.Core.GateRowsData.BicliqueRectangle1309
import Draft.Core.GateRowsData.BicliqueRectangle1345
import Draft.Core.GateRowsData.BicliqueRectangle1379
import Draft.Core.GateRowsData.BicliqueRectangle1985
import Draft.Core.GateRowsData.BicliqueRectangle2079
import Draft.Core.GateRowsData.BicliqueRectangle2127
import Draft.Core.GateRowsData.BicliqueRectangle2135
import Draft.Core.GateRowsData.BicliqueRectangle2374
import Draft.Core.GateRowsData.BicliqueRectangle2451
import Draft.Core.GateRowsData.BicliqueRectangle2490
import Draft.Core.GateRowsData.BicliqueRectangle2517
import Draft.Core.GateRowsData.BicliqueRectangle2518
import Draft.Core.GateRowsData.BicliqueRectangle2519
import Draft.Core.GateRowsData.BicliqueRectangle2608
import Draft.Core.GateRowsData.BicliqueRectangle2656
import Draft.Core.GateRowsData.BicliqueRectangle2657
import Draft.Core.GateRowsData.BicliqueRectangle2658
import Draft.Core.GateRowsData.BicliqueRectangle2668
import Draft.Core.GateRowsData.BicliqueRectangle2676
import Draft.Core.GateRowsData.BicliqueRectangle2688
import Draft.Core.GateRowsData.BicliqueRectangle2899
import Draft.Core.GateRowsData.BicliqueRectangle3119
import Draft.Core.GateRowsData.BicliqueRectangle3207
import Draft.Core.GateRowsData.BicliqueRectangle3208
import Draft.Core.GateRowsData.BicliqueRectangle3237
import Draft.Core.GateRowsData.BicliqueRectangle3239
import Draft.Core.GateRowsData.BicliqueRectangle3315
import Draft.Core.GateRowsData.BicliqueRectangle3336

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels27

open K33_0Traces27 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r011401115,GateStar.Bank.r001041215,GateStar.Bank.r134443442,GateStar.Bank.r001141115,GateStar.Bank.r001015241,GateStar.Bank.r001141511,GateStar.Bank.r001141115,GateStar.Bank.r001114151,GateStar.Bank.r145333424,GateStar.Bank.r001240511,GateStar.Bank.r001041125,GateStar.Bank.r001024151,GateStar.Bank.r145333442,GateStar.Bank.r233334424,GateStar.Bank.r233334442,GateStar.Bank.r015000511,GateStar.Bank.r001150511,GateStar.Bank.r001051115,GateStar.Bank.r001015151,GateStar.Bank.r244333424,GateStar.Bank.r011301125,GateStar.Bank.r034443452,GateStar.Bank.r034434452,GateStar.Bank.r001131512,GateStar.Bank.r001131215,GateStar.Bank.r001113251,GateStar.Bank.r001140512,GateStar.Bank.r001041215,GateStar.Bank.r001014251,GateStar.Bank.r114000251,GateStar.Bank.r034503445,GateStar.Bank.r034503454,GateStar.Bank.r034503544,GateStar.Bank.r035350444,GateStar.Bank.r035440454,GateStar.Bank.r035440544,GateStar.Bank.r035440445,GateStar.Bank.r035450444,GateStar.Bank.r035530555,GateStar.Bank.r035540444,GateStar.Bank.r022203322,GateStar.Bank.r022302223,GateStar.Bank.r002223232,GateStar.Bank.r014302120,GateStar.Bank.r011302240,GateStar.Bank.r345033514,GateStar.Bank.r034344514,GateStar.Bank.r001230124,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels27
