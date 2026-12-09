module

public import Draft.Core.GateRowsData.K33_0Traces30
public import Draft.Core.GateRowsData.BicliqueRectangle226
public import Draft.Core.GateRowsData.BicliqueRectangle251
public import Draft.Core.GateRowsData.BicliqueRectangle255
public import Draft.Core.GateRowsData.BicliqueRectangle347
public import Draft.Core.GateRowsData.BicliqueRectangle480
public import Draft.Core.GateRowsData.BicliqueRectangle568
public import Draft.Core.GateRowsData.BicliqueRectangle695
public import Draft.Core.GateRowsData.BicliqueRectangle708
public import Draft.Core.GateRowsData.BicliqueRectangle820
public import Draft.Core.GateRowsData.BicliqueRectangle854
public import Draft.Core.GateRowsData.BicliqueRectangle974
public import Draft.Core.GateRowsData.BicliqueRectangle1167
public import Draft.Core.GateRowsData.BicliqueRectangle1183
public import Draft.Core.GateRowsData.BicliqueRectangle1242
public import Draft.Core.GateRowsData.BicliqueRectangle1295
public import Draft.Core.GateRowsData.BicliqueRectangle1439
public import Draft.Core.GateRowsData.BicliqueRectangle1451
public import Draft.Core.GateRowsData.BicliqueRectangle1505
public import Draft.Core.GateRowsData.BicliqueRectangle1683
public import Draft.Core.GateRowsData.BicliqueRectangle1778
public import Draft.Core.GateRowsData.BicliqueRectangle1865
public import Draft.Core.GateRowsData.BicliqueRectangle1985
public import Draft.Core.GateRowsData.BicliqueRectangle2127
public import Draft.Core.GateRowsData.BicliqueRectangle2135
public import Draft.Core.GateRowsData.BicliqueRectangle2280
public import Draft.Core.GateRowsData.BicliqueRectangle2281
public import Draft.Core.GateRowsData.BicliqueRectangle2283
public import Draft.Core.GateRowsData.BicliqueRectangle2326
public import Draft.Core.GateRowsData.BicliqueRectangle2455
public import Draft.Core.GateRowsData.BicliqueRectangle2496
public import Draft.Core.GateRowsData.BicliqueRectangle2519
public import Draft.Core.GateRowsData.BicliqueRectangle2560
public import Draft.Core.GateRowsData.BicliqueRectangle2565
public import Draft.Core.GateRowsData.BicliqueRectangle2572
public import Draft.Core.GateRowsData.BicliqueRectangle2656
public import Draft.Core.GateRowsData.BicliqueRectangle2676
public import Draft.Core.GateRowsData.BicliqueRectangle2687
public import Draft.Core.GateRowsData.BicliqueRectangle2749
public import Draft.Core.GateRowsData.BicliqueRectangle2846
public import Draft.Core.GateRowsData.BicliqueRectangle2855
public import Draft.Core.GateRowsData.BicliqueRectangle2856
public import Draft.Core.GateRowsData.BicliqueRectangle2946
public import Draft.Core.GateRowsData.BicliqueRectangle3092

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels30

open K33_0Traces30 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r025030111,GateStar.Bank.r011103052,GateStar.Bank.r044434523,GateStar.Bank.r034443542,GateStar.Bank.r001113152,GateStar.Bank.r001231511,GateStar.Bank.r001123151,GateStar.Bank.r034434542,GateStar.Bank.r055303444,GateStar.Bank.r034503544,GateStar.Bank.r123030121,GateStar.Bank.r011103232,GateStar.Bank.r013232111,GateStar.Bank.r035440445,GateStar.Bank.r034540544,GateStar.Bank.r011113232,GateStar.Bank.r022302223,GateStar.Bank.r022203322,GateStar.Bank.r002223232,GateStar.Bank.r035530555,GateStar.Bank.r002223232,GateStar.Bank.r002223232,GateStar.Bank.r004110232,GateStar.Bank.r012003412,GateStar.Bank.r002013412,GateStar.Bank.r024030121,GateStar.Bank.r001140223,GateStar.Bank.r012003142,GateStar.Bank.r134344550,GateStar.Bank.r034543541,GateStar.Bank.r002113142,GateStar.Bank.r013042112,GateStar.Bank.r055433414,GateStar.Bank.r034534541,GateStar.Bank.r002232520,GateStar.Bank.r002052223,GateStar.Bank.r035533552,GateStar.Bank.r055333525,GateStar.Bank.r024030211,GateStar.Bank.r024030112,GateStar.Bank.r024030121,GateStar.Bank.r014302120,GateStar.Bank.r011203420,GateStar.Bank.r012031420,GateStar.Bank.r013402111,GateStar.Bank.r001123240,GateStar.Bank.r004110232,GateStar.Bank.r001140223,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels30
