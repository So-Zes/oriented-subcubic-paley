module

public import Draft.Core.GateRowsData.K33_0Traces34
public import Draft.Core.GateRowsData.BicliqueRectangle8
public import Draft.Core.GateRowsData.BicliqueRectangle76
public import Draft.Core.GateRowsData.BicliqueRectangle86
public import Draft.Core.GateRowsData.BicliqueRectangle151
public import Draft.Core.GateRowsData.BicliqueRectangle167
public import Draft.Core.GateRowsData.BicliqueRectangle181
public import Draft.Core.GateRowsData.BicliqueRectangle226
public import Draft.Core.GateRowsData.BicliqueRectangle251
public import Draft.Core.GateRowsData.BicliqueRectangle271
public import Draft.Core.GateRowsData.BicliqueRectangle300
public import Draft.Core.GateRowsData.BicliqueRectangle329
public import Draft.Core.GateRowsData.BicliqueRectangle379
public import Draft.Core.GateRowsData.BicliqueRectangle420
public import Draft.Core.GateRowsData.BicliqueRectangle480
public import Draft.Core.GateRowsData.BicliqueRectangle501
public import Draft.Core.GateRowsData.BicliqueRectangle504
public import Draft.Core.GateRowsData.BicliqueRectangle695
public import Draft.Core.GateRowsData.BicliqueRectangle854
public import Draft.Core.GateRowsData.BicliqueRectangle859
public import Draft.Core.GateRowsData.BicliqueRectangle2072
public import Draft.Core.GateRowsData.BicliqueRectangle2320
public import Draft.Core.GateRowsData.BicliqueRectangle2378
public import Draft.Core.GateRowsData.BicliqueRectangle2455
public import Draft.Core.GateRowsData.BicliqueRectangle2496
public import Draft.Core.GateRowsData.BicliqueRectangle2619
public import Draft.Core.GateRowsData.BicliqueRectangle2664
public import Draft.Core.GateRowsData.BicliqueRectangle2687
public import Draft.Core.GateRowsData.BicliqueRectangle2749
public import Draft.Core.GateRowsData.BicliqueRectangle2855
public import Draft.Core.GateRowsData.BicliqueRectangle2894
public import Draft.Core.GateRowsData.BicliqueRectangle3021
public import Draft.Core.GateRowsData.BicliqueRectangle3056
public import Draft.Core.GateRowsData.BicliqueRectangle3208

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels34

open K33_0Traces34 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r001231511,GateStar.Bank.r035443442,GateStar.Bank.r044434523,GateStar.Bank.r001123151,GateStar.Bank.r035353552,GateStar.Bank.r002232520,GateStar.Bank.r055333525,GateStar.Bank.r002232520,GateStar.Bank.r035533552,GateStar.Bank.r002052223,GateStar.Bank.r133344523,GateStar.Bank.r001050421,GateStar.Bank.r015000412,GateStar.Bank.r134334523,GateStar.Bank.r001140025,GateStar.Bank.r001050124,GateStar.Bank.r001240511,GateStar.Bank.r001150421,GateStar.Bank.r145333442,GateStar.Bank.r001250411,GateStar.Bank.r001024151,GateStar.Bank.r001051124,GateStar.Bank.r002250520,GateStar.Bank.r025000252,GateStar.Bank.r025000252,GateStar.Bank.r025000252,GateStar.Bank.r034344542,GateStar.Bank.r034443542,GateStar.Bank.r034434542,GateStar.Bank.r001131521,GateStar.Bank.r001131125,GateStar.Bank.r001113152,GateStar.Bank.r001140521,GateStar.Bank.r001041125,GateStar.Bank.r001014152,GateStar.Bank.r114000152,GateStar.Bank.r035353552,GateStar.Bank.r035533552,GateStar.Bank.r055333525,GateStar.Bank.r025000252,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels34
