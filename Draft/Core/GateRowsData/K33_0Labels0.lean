import Draft.Core.GateRowsData.K33_0Traces0
import Draft.Core.GateRowsData.BicliqueRectangle1439
import Draft.Core.GateRowsData.BicliqueRectangle1451
import Draft.Core.GateRowsData.BicliqueRectangle1489
import Draft.Core.GateRowsData.BicliqueRectangle1490
import Draft.Core.GateRowsData.BicliqueRectangle1582
import Draft.Core.GateRowsData.BicliqueRectangle1813
import Draft.Core.GateRowsData.BicliqueRectangle1814
import Draft.Core.GateRowsData.BicliqueRectangle1815
import Draft.Core.GateRowsData.BicliqueRectangle2083
import Draft.Core.GateRowsData.BicliqueRectangle2084
import Draft.Core.GateRowsData.BicliqueRectangle2086
import Draft.Core.GateRowsData.BicliqueRectangle2091
import Draft.Core.GateRowsData.BicliqueRectangle2280
import Draft.Core.GateRowsData.BicliqueRectangle2281
import Draft.Core.GateRowsData.BicliqueRectangle2283
import Draft.Core.GateRowsData.BicliqueRectangle2289
import Draft.Core.GateRowsData.BicliqueRectangle2326
import Draft.Core.GateRowsData.BicliqueRectangle2788
import Draft.Core.GateRowsData.BicliqueRectangle2789
import Draft.Core.GateRowsData.BicliqueRectangle2846
import Draft.Core.GateRowsData.BicliqueRectangle2858
import Draft.Core.GateRowsData.BicliqueRectangle2863
import Draft.Core.GateRowsData.BicliqueRectangle2902
import Draft.Core.GateRowsData.BicliqueRectangle2945
import Draft.Core.GateRowsData.BicliqueRectangle2946
import Draft.Core.GateRowsData.BicliqueRectangle2948
import Draft.Core.GateRowsData.BicliqueRectangle2959
import Draft.Core.GateRowsData.BicliqueRectangle3186
import Draft.Core.GateRowsData.BicliqueRectangle3188
import Draft.Core.GateRowsData.BicliqueRectangle3189
import Draft.Core.GateRowsData.BicliqueRectangle3331
import Draft.Core.GateRowsData.BicliqueRectangle3332
import Draft.Core.GateRowsData.BicliqueRectangle3334
import Draft.Core.GateRowsData.BicliqueRectangle3335
import Draft.Core.GateRowsData.BicliqueRectangle3336
import Draft.Core.GateRowsData.BicliqueRectangle3350
import Draft.Core.GateRowsData.BicliqueRectangle3356
import Draft.Core.GateRowsData.BicliqueRectangle3357
import Draft.Core.GateRowsData.BicliqueRectangle3360
import Draft.Core.GateRowsData.BicliqueRectangle3367
import Draft.Core.GateRowsData.BicliqueRectangle3369
import Draft.Core.GateRowsData.BicliqueRectangle3375
import Draft.Core.GateRowsData.BicliqueRectangle3377
import Draft.Core.GateRowsData.BicliqueRectangle3379
import Draft.Core.GateRowsData.BicliqueRectangle3381
import Draft.Core.GateRowsData.BicliqueRectangle3383
import Draft.Core.GateRowsData.BicliqueRectangle3388

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels0

open K33_0Traces0 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r123300121,GateStar.Bank.r045303454,GateStar.Bank.r045303544,GateStar.Bank.r123030211,GateStar.Bank.r123030121,GateStar.Bank.r123030112,GateStar.Bank.r055303444,GateStar.Bank.r024300111,GateStar.Bank.r355303144,GateStar.Bank.r144303444,GateStar.Bank.r114030211,GateStar.Bank.r144303454,GateStar.Bank.r355033414,GateStar.Bank.r144303544,GateStar.Bank.r355303441,GateStar.Bank.r012030412,GateStar.Bank.r345330154,GateStar.Bank.r345033415,GateStar.Bank.r111003241,GateStar.Bank.r345330514,GateStar.Bank.r345033451,GateStar.Bank.r345303541,GateStar.Bank.r024030211,GateStar.Bank.r024030121,GateStar.Bank.r024030112,GateStar.Bank.r012030421,GateStar.Bank.r012003412,GateStar.Bank.r345033514,GateStar.Bank.r111003142,GateStar.Bank.r012003142,GateStar.Bank.r012300214,GateStar.Bank.r345303451,GateStar.Bank.r015300111,GateStar.Bank.r015030211,GateStar.Bank.r015030121,GateStar.Bank.r015030112,GateStar.Bank.r345303244,GateStar.Bank.r345330244,GateStar.Bank.r345033424,GateStar.Bank.r444033424,GateStar.Bank.r345330424,GateStar.Bank.r345033442,GateStar.Bank.r345303442,GateStar.Bank.r025030111,GateStar.Bank.r123300121,GateStar.Bank.r013311111,GateStar.Bank.r013311121,GateStar.Bank.r013311112,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels0
