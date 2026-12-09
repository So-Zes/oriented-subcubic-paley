module

public import Draft.Core.GateRowsData.K33_0Traces23
public import Draft.Core.GateRowsData.BicliqueRectangle25
public import Draft.Core.GateRowsData.BicliqueRectangle256
public import Draft.Core.GateRowsData.BicliqueRectangle263
public import Draft.Core.GateRowsData.BicliqueRectangle306
public import Draft.Core.GateRowsData.BicliqueRectangle346
public import Draft.Core.GateRowsData.BicliqueRectangle472
public import Draft.Core.GateRowsData.BicliqueRectangle475
public import Draft.Core.GateRowsData.BicliqueRectangle571
public import Draft.Core.GateRowsData.BicliqueRectangle624
public import Draft.Core.GateRowsData.BicliqueRectangle633
public import Draft.Core.GateRowsData.BicliqueRectangle650
public import Draft.Core.GateRowsData.BicliqueRectangle717
public import Draft.Core.GateRowsData.BicliqueRectangle737
public import Draft.Core.GateRowsData.BicliqueRectangle800
public import Draft.Core.GateRowsData.BicliqueRectangle896
public import Draft.Core.GateRowsData.BicliqueRectangle906
public import Draft.Core.GateRowsData.BicliqueRectangle919
public import Draft.Core.GateRowsData.BicliqueRectangle978
public import Draft.Core.GateRowsData.BicliqueRectangle994
public import Draft.Core.GateRowsData.BicliqueRectangle1142
public import Draft.Core.GateRowsData.BicliqueRectangle1340
public import Draft.Core.GateRowsData.BicliqueRectangle1489
public import Draft.Core.GateRowsData.BicliqueRectangle1502
public import Draft.Core.GateRowsData.BicliqueRectangle1600
public import Draft.Core.GateRowsData.BicliqueRectangle1750
public import Draft.Core.GateRowsData.BicliqueRectangle1755
public import Draft.Core.GateRowsData.BicliqueRectangle1961
public import Draft.Core.GateRowsData.BicliqueRectangle2272
public import Draft.Core.GateRowsData.BicliqueRectangle2417
public import Draft.Core.GateRowsData.BicliqueRectangle2433
public import Draft.Core.GateRowsData.BicliqueRectangle2435
public import Draft.Core.GateRowsData.BicliqueRectangle2485
public import Draft.Core.GateRowsData.BicliqueRectangle2499
public import Draft.Core.GateRowsData.BicliqueRectangle2511
public import Draft.Core.GateRowsData.BicliqueRectangle2559
public import Draft.Core.GateRowsData.BicliqueRectangle2571
public import Draft.Core.GateRowsData.BicliqueRectangle2592
public import Draft.Core.GateRowsData.BicliqueRectangle2637
public import Draft.Core.GateRowsData.BicliqueRectangle2665
public import Draft.Core.GateRowsData.BicliqueRectangle2747
public import Draft.Core.GateRowsData.BicliqueRectangle2863
public import Draft.Core.GateRowsData.BicliqueRectangle3090
public import Draft.Core.GateRowsData.BicliqueRectangle3331
public import Draft.Core.GateRowsData.BicliqueRectangle3335
public import Draft.Core.GateRowsData.BicliqueRectangle3360
public import Draft.Core.GateRowsData.BicliqueRectangle3367
public import Draft.Core.GateRowsData.BicliqueRectangle3377

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels23

open K33_0Traces23 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r345033415,GateStar.Bank.r345033451,GateStar.Bank.r012030412,GateStar.Bank.r111003241,GateStar.Bank.r345303541,GateStar.Bank.r345330154,GateStar.Bank.r345330514,GateStar.Bank.r013140121,GateStar.Bank.r002130214,GateStar.Bank.r004131112,GateStar.Bank.r034443415,GateStar.Bank.r002013421,GateStar.Bank.r035343415,GateStar.Bank.r035433415,GateStar.Bank.r034354451,GateStar.Bank.r012301124,GateStar.Bank.r034453451,GateStar.Bank.r034444451,GateStar.Bank.r012031214,GateStar.Bank.r034543451,GateStar.Bank.r034534451,GateStar.Bank.r034431455,GateStar.Bank.r013141121,GateStar.Bank.r012031214,GateStar.Bank.r014131112,GateStar.Bank.r044434451,GateStar.Bank.r002113241,GateStar.Bank.r034431545,GateStar.Bank.r001231214,GateStar.Bank.r001123421,GateStar.Bank.r011302124,GateStar.Bank.r035443451,GateStar.Bank.r011023241,GateStar.Bank.r001231412,GateStar.Bank.r001132214,GateStar.Bank.r001123241,GateStar.Bank.r002040412,GateStar.Bank.r004110241,GateStar.Bank.r002040214,GateStar.Bank.r004011421,GateStar.Bank.r004011241,GateStar.Bank.r004041112,GateStar.Bank.r001140214,GateStar.Bank.r001014421,GateStar.Bank.r024000421,GateStar.Bank.r002140412,GateStar.Bank.r134344451,GateStar.Bank.r002041214,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels23
