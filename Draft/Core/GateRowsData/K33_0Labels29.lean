module

public import Draft.Core.GateRowsData.K33_0Traces29
public import Draft.Core.GateRowsData.BicliqueRectangle235
public import Draft.Core.GateRowsData.BicliqueRectangle249
public import Draft.Core.GateRowsData.BicliqueRectangle255
public import Draft.Core.GateRowsData.BicliqueRectangle256
public import Draft.Core.GateRowsData.BicliqueRectangle261
public import Draft.Core.GateRowsData.BicliqueRectangle304
public import Draft.Core.GateRowsData.BicliqueRectangle306
public import Draft.Core.GateRowsData.BicliqueRectangle475
public import Draft.Core.GateRowsData.BicliqueRectangle477
public import Draft.Core.GateRowsData.BicliqueRectangle719
public import Draft.Core.GateRowsData.BicliqueRectangle983
public import Draft.Core.GateRowsData.BicliqueRectangle1124
public import Draft.Core.GateRowsData.BicliqueRectangle1238
public import Draft.Core.GateRowsData.BicliqueRectangle1242
public import Draft.Core.GateRowsData.BicliqueRectangle1250
public import Draft.Core.GateRowsData.BicliqueRectangle1259
public import Draft.Core.GateRowsData.BicliqueRectangle1260
public import Draft.Core.GateRowsData.BicliqueRectangle1261
public import Draft.Core.GateRowsData.BicliqueRectangle1274
public import Draft.Core.GateRowsData.BicliqueRectangle1301
public import Draft.Core.GateRowsData.BicliqueRectangle1302
public import Draft.Core.GateRowsData.BicliqueRectangle1490
public import Draft.Core.GateRowsData.BicliqueRectangle1505
public import Draft.Core.GateRowsData.BicliqueRectangle1563
public import Draft.Core.GateRowsData.BicliqueRectangle1778
public import Draft.Core.GateRowsData.BicliqueRectangle1865
public import Draft.Core.GateRowsData.BicliqueRectangle2280
public import Draft.Core.GateRowsData.BicliqueRectangle2283
public import Draft.Core.GateRowsData.BicliqueRectangle2452
public import Draft.Core.GateRowsData.BicliqueRectangle2457
public import Draft.Core.GateRowsData.BicliqueRectangle2492
public import Draft.Core.GateRowsData.BicliqueRectangle2498
public import Draft.Core.GateRowsData.BicliqueRectangle2500
public import Draft.Core.GateRowsData.BicliqueRectangle2513
public import Draft.Core.GateRowsData.BicliqueRectangle2532
public import Draft.Core.GateRowsData.BicliqueRectangle2563
public import Draft.Core.GateRowsData.BicliqueRectangle2564
public import Draft.Core.GateRowsData.BicliqueRectangle2646
public import Draft.Core.GateRowsData.BicliqueRectangle2658
public import Draft.Core.GateRowsData.BicliqueRectangle2666
public import Draft.Core.GateRowsData.BicliqueRectangle2688
public import Draft.Core.GateRowsData.BicliqueRectangle2752
public import Draft.Core.GateRowsData.BicliqueRectangle2858
public import Draft.Core.GateRowsData.BicliqueRectangle3357

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels29

open K33_0Traces29 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r034540454,GateStar.Bank.r044504444,GateStar.Bank.r011123231,GateStar.Bank.r013232111,GateStar.Bank.r011113232,GateStar.Bank.r035440544,GateStar.Bank.r034540445,GateStar.Bank.r011123231,GateStar.Bank.r035540444,GateStar.Bank.r035540444,GateStar.Bank.r035540444,GateStar.Bank.r011123132,GateStar.Bank.r012031420,GateStar.Bank.r004120132,GateStar.Bank.r012030421,GateStar.Bank.r034434514,GateStar.Bank.r035433514,GateStar.Bank.r024030211,GateStar.Bank.r013402111,GateStar.Bank.r011203042,GateStar.Bank.r111003142,GateStar.Bank.r034443514,GateStar.Bank.r024030112,GateStar.Bank.r001123240,GateStar.Bank.r345303451,GateStar.Bank.r012131420,GateStar.Bank.r011123402,GateStar.Bank.r034453541,GateStar.Bank.r011113412,GateStar.Bank.r001123412,GateStar.Bank.r034443551,GateStar.Bank.r001113242,GateStar.Bank.r034531454,GateStar.Bank.r011213411,GateStar.Bank.r002123141,GateStar.Bank.r034444541,GateStar.Bank.r011113142,GateStar.Bank.r034434551,GateStar.Bank.r001231412,GateStar.Bank.r001123241,GateStar.Bank.r001132214,GateStar.Bank.r011213402,GateStar.Bank.r035443541,GateStar.Bank.r001123142,GateStar.Bank.r001231421,GateStar.Bank.r001123142,GateStar.Bank.r001132124,GateStar.Bank.r011013502,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels29
