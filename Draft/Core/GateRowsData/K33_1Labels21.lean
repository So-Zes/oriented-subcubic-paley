module

public import Draft.Core.GateRowsData.K33_1Traces21
public import Draft.Core.GateRowsData.BicliqueRectangle145
public import Draft.Core.GateRowsData.BicliqueRectangle232
public import Draft.Core.GateRowsData.BicliqueRectangle247
public import Draft.Core.GateRowsData.BicliqueRectangle258
public import Draft.Core.GateRowsData.BicliqueRectangle305
public import Draft.Core.GateRowsData.BicliqueRectangle427
public import Draft.Core.GateRowsData.BicliqueRectangle428
public import Draft.Core.GateRowsData.BicliqueRectangle797
public import Draft.Core.GateRowsData.BicliqueRectangle984
public import Draft.Core.GateRowsData.BicliqueRectangle990
public import Draft.Core.GateRowsData.BicliqueRectangle1160
public import Draft.Core.GateRowsData.BicliqueRectangle1236
public import Draft.Core.GateRowsData.BicliqueRectangle1248
public import Draft.Core.GateRowsData.BicliqueRectangle1276
public import Draft.Core.GateRowsData.BicliqueRectangle1280
public import Draft.Core.GateRowsData.BicliqueRectangle1286
public import Draft.Core.GateRowsData.BicliqueRectangle1348
public import Draft.Core.GateRowsData.BicliqueRectangle1362
public import Draft.Core.GateRowsData.BicliqueRectangle1493
public import Draft.Core.GateRowsData.BicliqueRectangle1549
public import Draft.Core.GateRowsData.BicliqueRectangle1668
public import Draft.Core.GateRowsData.BicliqueRectangle1746
public import Draft.Core.GateRowsData.BicliqueRectangle1832
public import Draft.Core.GateRowsData.BicliqueRectangle1886
public import Draft.Core.GateRowsData.BicliqueRectangle2154
public import Draft.Core.GateRowsData.BicliqueRectangle2202
public import Draft.Core.GateRowsData.BicliqueRectangle2204
public import Draft.Core.GateRowsData.BicliqueRectangle2228
public import Draft.Core.GateRowsData.BicliqueRectangle2295
public import Draft.Core.GateRowsData.BicliqueRectangle2303
public import Draft.Core.GateRowsData.BicliqueRectangle2327
public import Draft.Core.GateRowsData.BicliqueRectangle2443
public import Draft.Core.GateRowsData.BicliqueRectangle2446
public import Draft.Core.GateRowsData.BicliqueRectangle2477
public import Draft.Core.GateRowsData.BicliqueRectangle2478
public import Draft.Core.GateRowsData.BicliqueRectangle2481
public import Draft.Core.GateRowsData.BicliqueRectangle2482
public import Draft.Core.GateRowsData.BicliqueRectangle2575
public import Draft.Core.GateRowsData.BicliqueRectangle2631
public import Draft.Core.GateRowsData.BicliqueRectangle2776
public import Draft.Core.GateRowsData.BicliqueRectangle2967
public import Draft.Core.GateRowsData.BicliqueRectangle3132
public import Draft.Core.GateRowsData.BicliqueRectangle3354
public import Draft.Core.GateRowsData.BicliqueRectangle3386

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_1Labels21

open K33_1Traces21 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r023305111,GateStar.Bank.r135003211,GateStar.Bank.r013315111,GateStar.Bank.r011203135,GateStar.Bank.r025303444,GateStar.Bank.r034443205,GateStar.Bank.r023304544,GateStar.Bank.r024303544,GateStar.Bank.r011203135,GateStar.Bank.r024403435,GateStar.Bank.r011305123,GateStar.Bank.r012130351,GateStar.Bank.r013135111,GateStar.Bank.r001123315,GateStar.Bank.r034443250,GateStar.Bank.r001113235,GateStar.Bank.r013035211,GateStar.Bank.r035113111,GateStar.Bank.r011035213,GateStar.Bank.r013135111,GateStar.Bank.r011113135,GateStar.Bank.r034434250,GateStar.Bank.r023403544,GateStar.Bank.r001153231,GateStar.Bank.r001123315,GateStar.Bank.r011302513,GateStar.Bank.r011203315,GateStar.Bank.r001123135,GateStar.Bank.r023035111,GateStar.Bank.r001132153,GateStar.Bank.r001123135,GateStar.Bank.r004120315,GateStar.Bank.r004120135,GateStar.Bank.r012030451,GateStar.Bank.r034434214,GateStar.Bank.r035433214,GateStar.Bank.r045003211,GateStar.Bank.r013405111,GateStar.Bank.r011203045,GateStar.Bank.r444033214,GateStar.Bank.r034443214,GateStar.Bank.r123303544,GateStar.Bank.r001153240,GateStar.Bank.r345303421,GateStar.Bank.r002140351,GateStar.Bank.r011113405,GateStar.Bank.r001045213,GateStar.Bank.r034443241,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[9]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_1Labels21
