module

public import Draft.Core.GateRowsData.K33_0Traces0
public import Draft.Core.GateRowsData.BicliqueRectangle1439
public import Draft.Core.GateRowsData.BicliqueRectangle1451
public import Draft.Core.GateRowsData.BicliqueRectangle1489
public import Draft.Core.GateRowsData.BicliqueRectangle1490
public import Draft.Core.GateRowsData.BicliqueRectangle1582
public import Draft.Core.GateRowsData.BicliqueRectangle1813
public import Draft.Core.GateRowsData.BicliqueRectangle1814
public import Draft.Core.GateRowsData.BicliqueRectangle1815
public import Draft.Core.GateRowsData.BicliqueRectangle2083
public import Draft.Core.GateRowsData.BicliqueRectangle2084
public import Draft.Core.GateRowsData.BicliqueRectangle2086
public import Draft.Core.GateRowsData.BicliqueRectangle2091
public import Draft.Core.GateRowsData.BicliqueRectangle2280
public import Draft.Core.GateRowsData.BicliqueRectangle2281
public import Draft.Core.GateRowsData.BicliqueRectangle2283
public import Draft.Core.GateRowsData.BicliqueRectangle2289
public import Draft.Core.GateRowsData.BicliqueRectangle2326
public import Draft.Core.GateRowsData.BicliqueRectangle2788
public import Draft.Core.GateRowsData.BicliqueRectangle2789
public import Draft.Core.GateRowsData.BicliqueRectangle2846
public import Draft.Core.GateRowsData.BicliqueRectangle2858
public import Draft.Core.GateRowsData.BicliqueRectangle2863
public import Draft.Core.GateRowsData.BicliqueRectangle2902
public import Draft.Core.GateRowsData.BicliqueRectangle2945
public import Draft.Core.GateRowsData.BicliqueRectangle2946
public import Draft.Core.GateRowsData.BicliqueRectangle2948
public import Draft.Core.GateRowsData.BicliqueRectangle2959
public import Draft.Core.GateRowsData.BicliqueRectangle3186
public import Draft.Core.GateRowsData.BicliqueRectangle3188
public import Draft.Core.GateRowsData.BicliqueRectangle3189
public import Draft.Core.GateRowsData.BicliqueRectangle3331
public import Draft.Core.GateRowsData.BicliqueRectangle3332
public import Draft.Core.GateRowsData.BicliqueRectangle3334
public import Draft.Core.GateRowsData.BicliqueRectangle3335
public import Draft.Core.GateRowsData.BicliqueRectangle3336
public import Draft.Core.GateRowsData.BicliqueRectangle3350
public import Draft.Core.GateRowsData.BicliqueRectangle3356
public import Draft.Core.GateRowsData.BicliqueRectangle3357
public import Draft.Core.GateRowsData.BicliqueRectangle3360
public import Draft.Core.GateRowsData.BicliqueRectangle3367
public import Draft.Core.GateRowsData.BicliqueRectangle3369
public import Draft.Core.GateRowsData.BicliqueRectangle3375
public import Draft.Core.GateRowsData.BicliqueRectangle3377
public import Draft.Core.GateRowsData.BicliqueRectangle3379
public import Draft.Core.GateRowsData.BicliqueRectangle3381
public import Draft.Core.GateRowsData.BicliqueRectangle3383
public import Draft.Core.GateRowsData.BicliqueRectangle3388

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels0

open K33_0Traces0 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r123300121,GateStar.Bank.r045303454,GateStar.Bank.r045303544,GateStar.Bank.r123030211,GateStar.Bank.r123030121,GateStar.Bank.r123030112,GateStar.Bank.r055303444,GateStar.Bank.r024300111,GateStar.Bank.r355303144,GateStar.Bank.r144303444,GateStar.Bank.r114030211,GateStar.Bank.r144303454,GateStar.Bank.r355033414,GateStar.Bank.r144303544,GateStar.Bank.r355303441,GateStar.Bank.r012030412,GateStar.Bank.r345330154,GateStar.Bank.r345033415,GateStar.Bank.r111003241,GateStar.Bank.r345330514,GateStar.Bank.r345033451,GateStar.Bank.r345303541,GateStar.Bank.r024030211,GateStar.Bank.r024030121,GateStar.Bank.r024030112,GateStar.Bank.r012030421,GateStar.Bank.r012003412,GateStar.Bank.r345033514,GateStar.Bank.r111003142,GateStar.Bank.r012003142,GateStar.Bank.r012300214,GateStar.Bank.r345303451,GateStar.Bank.r015300111,GateStar.Bank.r015030211,GateStar.Bank.r015030121,GateStar.Bank.r015030112,GateStar.Bank.r345303244,GateStar.Bank.r345330244,GateStar.Bank.r345033424,GateStar.Bank.r444033424,GateStar.Bank.r345330424,GateStar.Bank.r345033442,GateStar.Bank.r345303442,GateStar.Bank.r025030111,GateStar.Bank.r123300121,GateStar.Bank.r013311111,GateStar.Bank.r013311121,GateStar.Bank.r013311112,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels0
