module

public import Draft.Core.GateRowsData.K33_0Traces31
public import Draft.Core.GateRowsData.BicliqueRectangle77
public import Draft.Core.GateRowsData.BicliqueRectangle78
public import Draft.Core.GateRowsData.BicliqueRectangle96
public import Draft.Core.GateRowsData.BicliqueRectangle104
public import Draft.Core.GateRowsData.BicliqueRectangle249
public import Draft.Core.GateRowsData.BicliqueRectangle256
public import Draft.Core.GateRowsData.BicliqueRectangle337
public import Draft.Core.GateRowsData.BicliqueRectangle365
public import Draft.Core.GateRowsData.BicliqueRectangle385
public import Draft.Core.GateRowsData.BicliqueRectangle390
public import Draft.Core.GateRowsData.BicliqueRectangle475
public import Draft.Core.GateRowsData.BicliqueRectangle477
public import Draft.Core.GateRowsData.BicliqueRectangle496
public import Draft.Core.GateRowsData.BicliqueRectangle618
public import Draft.Core.GateRowsData.BicliqueRectangle634
public import Draft.Core.GateRowsData.BicliqueRectangle719
public import Draft.Core.GateRowsData.BicliqueRectangle802
public import Draft.Core.GateRowsData.BicliqueRectangle856
public import Draft.Core.GateRowsData.BicliqueRectangle925
public import Draft.Core.GateRowsData.BicliqueRectangle926
public import Draft.Core.GateRowsData.BicliqueRectangle983
public import Draft.Core.GateRowsData.BicliqueRectangle1261
public import Draft.Core.GateRowsData.BicliqueRectangle1274
public import Draft.Core.GateRowsData.BicliqueRectangle1299
public import Draft.Core.GateRowsData.BicliqueRectangle1301
public import Draft.Core.GateRowsData.BicliqueRectangle1302
public import Draft.Core.GateRowsData.BicliqueRectangle1345
public import Draft.Core.GateRowsData.BicliqueRectangle1385
public import Draft.Core.GateRowsData.BicliqueRectangle1387
public import Draft.Core.GateRowsData.BicliqueRectangle1563
public import Draft.Core.GateRowsData.BicliqueRectangle1683
public import Draft.Core.GateRowsData.BicliqueRectangle2269
public import Draft.Core.GateRowsData.BicliqueRectangle2532
public import Draft.Core.GateRowsData.BicliqueRectangle2665
public import Draft.Core.GateRowsData.BicliqueRectangle2666
public import Draft.Core.GateRowsData.BicliqueRectangle2669
public import Draft.Core.GateRowsData.BicliqueRectangle2689
public import Draft.Core.GateRowsData.BicliqueRectangle2856
public import Draft.Core.GateRowsData.BicliqueRectangle2897
public import Draft.Core.GateRowsData.BicliqueRectangle3020
public import Draft.Core.GateRowsData.BicliqueRectangle3092
public import Draft.Core.GateRowsData.BicliqueRectangle3209

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels31

open K33_0Traces31 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r011302240,GateStar.Bank.r004120132,GateStar.Bank.r011203042,GateStar.Bank.r034531454,GateStar.Bank.r001231412,GateStar.Bank.r013042112,GateStar.Bank.r035453441,GateStar.Bank.r035443451,GateStar.Bank.r012131420,GateStar.Bank.r011213411,GateStar.Bank.r001123241,GateStar.Bank.r134344550,GateStar.Bank.r055433414,GateStar.Bank.r035543441,GateStar.Bank.r011123402,GateStar.Bank.r002123141,GateStar.Bank.r001231421,GateStar.Bank.r035443541,GateStar.Bank.r011213402,GateStar.Bank.r001123142,GateStar.Bank.r004042210,GateStar.Bank.r004042120,GateStar.Bank.r002040421,GateStar.Bank.r001041421,GateStar.Bank.r024000412,GateStar.Bank.r004042210,GateStar.Bank.r011401240,GateStar.Bank.r001024240,GateStar.Bank.r133344514,GateStar.Bank.r001140124,GateStar.Bank.r004042120,GateStar.Bank.r001024240,GateStar.Bank.r002040124,GateStar.Bank.r002240411,GateStar.Bank.r001240412,GateStar.Bank.r002140421,GateStar.Bank.r001141421,GateStar.Bank.r145333451,GateStar.Bank.r001140422,GateStar.Bank.r114000242,GateStar.Bank.r002240411,GateStar.Bank.r011204411,GateStar.Bank.r001024241,GateStar.Bank.r011401214,GateStar.Bank.r001141124,GateStar.Bank.r001041224,GateStar.Bank.r001240412,GateStar.Bank.r001024241,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels31
