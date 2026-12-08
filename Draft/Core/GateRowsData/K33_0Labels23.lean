import Draft.Core.GateRowsData.K33_0Traces23
import Draft.Core.GateRowsData.BicliqueRectangle25
import Draft.Core.GateRowsData.BicliqueRectangle256
import Draft.Core.GateRowsData.BicliqueRectangle263
import Draft.Core.GateRowsData.BicliqueRectangle306
import Draft.Core.GateRowsData.BicliqueRectangle346
import Draft.Core.GateRowsData.BicliqueRectangle472
import Draft.Core.GateRowsData.BicliqueRectangle475
import Draft.Core.GateRowsData.BicliqueRectangle571
import Draft.Core.GateRowsData.BicliqueRectangle624
import Draft.Core.GateRowsData.BicliqueRectangle633
import Draft.Core.GateRowsData.BicliqueRectangle650
import Draft.Core.GateRowsData.BicliqueRectangle717
import Draft.Core.GateRowsData.BicliqueRectangle737
import Draft.Core.GateRowsData.BicliqueRectangle800
import Draft.Core.GateRowsData.BicliqueRectangle896
import Draft.Core.GateRowsData.BicliqueRectangle906
import Draft.Core.GateRowsData.BicliqueRectangle919
import Draft.Core.GateRowsData.BicliqueRectangle978
import Draft.Core.GateRowsData.BicliqueRectangle994
import Draft.Core.GateRowsData.BicliqueRectangle1142
import Draft.Core.GateRowsData.BicliqueRectangle1340
import Draft.Core.GateRowsData.BicliqueRectangle1489
import Draft.Core.GateRowsData.BicliqueRectangle1502
import Draft.Core.GateRowsData.BicliqueRectangle1600
import Draft.Core.GateRowsData.BicliqueRectangle1750
import Draft.Core.GateRowsData.BicliqueRectangle1755
import Draft.Core.GateRowsData.BicliqueRectangle1961
import Draft.Core.GateRowsData.BicliqueRectangle2272
import Draft.Core.GateRowsData.BicliqueRectangle2417
import Draft.Core.GateRowsData.BicliqueRectangle2433
import Draft.Core.GateRowsData.BicliqueRectangle2435
import Draft.Core.GateRowsData.BicliqueRectangle2485
import Draft.Core.GateRowsData.BicliqueRectangle2499
import Draft.Core.GateRowsData.BicliqueRectangle2511
import Draft.Core.GateRowsData.BicliqueRectangle2559
import Draft.Core.GateRowsData.BicliqueRectangle2571
import Draft.Core.GateRowsData.BicliqueRectangle2592
import Draft.Core.GateRowsData.BicliqueRectangle2637
import Draft.Core.GateRowsData.BicliqueRectangle2665
import Draft.Core.GateRowsData.BicliqueRectangle2747
import Draft.Core.GateRowsData.BicliqueRectangle2863
import Draft.Core.GateRowsData.BicliqueRectangle3090
import Draft.Core.GateRowsData.BicliqueRectangle3331
import Draft.Core.GateRowsData.BicliqueRectangle3335
import Draft.Core.GateRowsData.BicliqueRectangle3360
import Draft.Core.GateRowsData.BicliqueRectangle3367
import Draft.Core.GateRowsData.BicliqueRectangle3377

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels23

open K33_0Traces23 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r345033415,GateStar.Bank.r345033451,GateStar.Bank.r012030412,GateStar.Bank.r111003241,GateStar.Bank.r345303541,GateStar.Bank.r345330154,GateStar.Bank.r345330514,GateStar.Bank.r013140121,GateStar.Bank.r002130214,GateStar.Bank.r004131112,GateStar.Bank.r034443415,GateStar.Bank.r002013421,GateStar.Bank.r035343415,GateStar.Bank.r035433415,GateStar.Bank.r034354451,GateStar.Bank.r012301124,GateStar.Bank.r034453451,GateStar.Bank.r034444451,GateStar.Bank.r012031214,GateStar.Bank.r034543451,GateStar.Bank.r034534451,GateStar.Bank.r034431455,GateStar.Bank.r013141121,GateStar.Bank.r012031214,GateStar.Bank.r014131112,GateStar.Bank.r044434451,GateStar.Bank.r002113241,GateStar.Bank.r034431545,GateStar.Bank.r001231214,GateStar.Bank.r001123421,GateStar.Bank.r011302124,GateStar.Bank.r035443451,GateStar.Bank.r011023241,GateStar.Bank.r001231412,GateStar.Bank.r001132214,GateStar.Bank.r001123241,GateStar.Bank.r002040412,GateStar.Bank.r004110241,GateStar.Bank.r002040214,GateStar.Bank.r004011421,GateStar.Bank.r004011241,GateStar.Bank.r004041112,GateStar.Bank.r001140214,GateStar.Bank.r001014421,GateStar.Bank.r024000421,GateStar.Bank.r002140412,GateStar.Bank.r134344451,GateStar.Bank.r002041214,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels23
