module

public import Draft.Core.GateRowsData.K33_1Traces22
public import Draft.Core.GateRowsData.BicliqueRectangle99
public import Draft.Core.GateRowsData.BicliqueRectangle143
public import Draft.Core.GateRowsData.BicliqueRectangle223
public import Draft.Core.GateRowsData.BicliqueRectangle232
public import Draft.Core.GateRowsData.BicliqueRectangle284
public import Draft.Core.GateRowsData.BicliqueRectangle358
public import Draft.Core.GateRowsData.BicliqueRectangle426
public import Draft.Core.GateRowsData.BicliqueRectangle428
public import Draft.Core.GateRowsData.BicliqueRectangle494
public import Draft.Core.GateRowsData.BicliqueRectangle528
public import Draft.Core.GateRowsData.BicliqueRectangle549
public import Draft.Core.GateRowsData.BicliqueRectangle570
public import Draft.Core.GateRowsData.BicliqueRectangle984
public import Draft.Core.GateRowsData.BicliqueRectangle990
public import Draft.Core.GateRowsData.BicliqueRectangle1276
public import Draft.Core.GateRowsData.BicliqueRectangle1349
public import Draft.Core.GateRowsData.BicliqueRectangle1435
public import Draft.Core.GateRowsData.BicliqueRectangle1453
public import Draft.Core.GateRowsData.BicliqueRectangle1663
public import Draft.Core.GateRowsData.BicliqueRectangle1796
public import Draft.Core.GateRowsData.BicliqueRectangle1886
public import Draft.Core.GateRowsData.BicliqueRectangle1998
public import Draft.Core.GateRowsData.BicliqueRectangle2293
public import Draft.Core.GateRowsData.BicliqueRectangle2299
public import Draft.Core.GateRowsData.BicliqueRectangle2300
public import Draft.Core.GateRowsData.BicliqueRectangle2302
public import Draft.Core.GateRowsData.BicliqueRectangle2327
public import Draft.Core.GateRowsData.BicliqueRectangle2328
public import Draft.Core.GateRowsData.BicliqueRectangle2369
public import Draft.Core.GateRowsData.BicliqueRectangle2444
public import Draft.Core.GateRowsData.BicliqueRectangle2445
public import Draft.Core.GateRowsData.BicliqueRectangle2446
public import Draft.Core.GateRowsData.BicliqueRectangle2477
public import Draft.Core.GateRowsData.BicliqueRectangle2479
public import Draft.Core.GateRowsData.BicliqueRectangle2480
public import Draft.Core.GateRowsData.BicliqueRectangle2482
public import Draft.Core.GateRowsData.BicliqueRectangle2634
public import Draft.Core.GateRowsData.BicliqueRectangle2733
public import Draft.Core.GateRowsData.BicliqueRectangle2776
public import Draft.Core.GateRowsData.BicliqueRectangle2845
public import Draft.Core.GateRowsData.BicliqueRectangle2965
public import Draft.Core.GateRowsData.BicliqueRectangle2967
public import Draft.Core.GateRowsData.BicliqueRectangle3013
public import Draft.Core.GateRowsData.BicliqueRectangle3068
public import Draft.Core.GateRowsData.BicliqueRectangle3371

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_1Labels22

open K33_1Traces22 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r001113145,GateStar.Bank.r001351141,GateStar.Bank.r001153141,GateStar.Bank.r034434241,GateStar.Bank.r024333415,GateStar.Bank.r001240351,GateStar.Bank.r001045123,GateStar.Bank.r035433241,GateStar.Bank.r024333514,GateStar.Bank.r034434223,GateStar.Bank.r055003111,GateStar.Bank.r034443223,GateStar.Bank.r034443232,GateStar.Bank.r044433223,GateStar.Bank.r024333424,GateStar.Bank.r025303444,GateStar.Bank.r013305112,GateStar.Bank.r024303454,GateStar.Bank.r034443205,GateStar.Bank.r034344250,GateStar.Bank.r034443250,GateStar.Bank.r034434250,GateStar.Bank.r013035112,GateStar.Bank.r001131253,GateStar.Bank.r001113235,GateStar.Bank.r133344205,GateStar.Bank.r012003415,GateStar.Bank.r002013415,GateStar.Bank.r123303454,GateStar.Bank.r134343205,GateStar.Bank.r345330412,GateStar.Bank.r001140352,GateStar.Bank.r001041253,GateStar.Bank.r002013145,GateStar.Bank.r025333414,GateStar.Bank.r045003211,GateStar.Bank.r123303544,GateStar.Bank.r123303454,GateStar.Bank.r014305120,GateStar.Bank.r011503420,GateStar.Bank.r004120315,GateStar.Bank.r013405111,GateStar.Bank.r001153240,GateStar.Bank.r133344205,GateStar.Bank.r134343205,GateStar.Bank.r011302540,GateStar.Bank.r004120135,GateStar.Bank.r011203045,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[9]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_1Labels22
