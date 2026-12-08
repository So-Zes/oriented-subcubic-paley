import Draft.Core.GateRowsData.K33_0Traces5
import Draft.Core.GateRowsData.BicliqueRectangle104
import Draft.Core.GateRowsData.BicliqueRectangle166
import Draft.Core.GateRowsData.BicliqueRectangle167
import Draft.Core.GateRowsData.BicliqueRectangle333
import Draft.Core.GateRowsData.BicliqueRectangle374
import Draft.Core.GateRowsData.BicliqueRectangle618
import Draft.Core.GateRowsData.BicliqueRectangle634
import Draft.Core.GateRowsData.BicliqueRectangle887
import Draft.Core.GateRowsData.BicliqueRectangle901
import Draft.Core.GateRowsData.BicliqueRectangle909
import Draft.Core.GateRowsData.BicliqueRectangle910
import Draft.Core.GateRowsData.BicliqueRectangle925
import Draft.Core.GateRowsData.BicliqueRectangle941
import Draft.Core.GateRowsData.BicliqueRectangle943
import Draft.Core.GateRowsData.BicliqueRectangle944
import Draft.Core.GateRowsData.BicliqueRectangle945
import Draft.Core.GateRowsData.BicliqueRectangle969
import Draft.Core.GateRowsData.BicliqueRectangle1174
import Draft.Core.GateRowsData.BicliqueRectangle1748
import Draft.Core.GateRowsData.BicliqueRectangle1750
import Draft.Core.GateRowsData.BicliqueRectangle1888
import Draft.Core.GateRowsData.BicliqueRectangle1889
import Draft.Core.GateRowsData.BicliqueRectangle1890
import Draft.Core.GateRowsData.BicliqueRectangle2072
import Draft.Core.GateRowsData.BicliqueRectangle2075
import Draft.Core.GateRowsData.BicliqueRectangle2269
import Draft.Core.GateRowsData.BicliqueRectangle2289
import Draft.Core.GateRowsData.BicliqueRectangle2323
import Draft.Core.GateRowsData.BicliqueRectangle2358
import Draft.Core.GateRowsData.BicliqueRectangle2360
import Draft.Core.GateRowsData.BicliqueRectangle2361
import Draft.Core.GateRowsData.BicliqueRectangle2577
import Draft.Core.GateRowsData.BicliqueRectangle2578
import Draft.Core.GateRowsData.BicliqueRectangle2592
import Draft.Core.GateRowsData.BicliqueRectangle2863
import Draft.Core.GateRowsData.BicliqueRectangle2902
import Draft.Core.GateRowsData.BicliqueRectangle2984
import Draft.Core.GateRowsData.BicliqueRectangle3001
import Draft.Core.GateRowsData.BicliqueRectangle3003
import Draft.Core.GateRowsData.BicliqueRectangle3018
import Draft.Core.GateRowsData.BicliqueRectangle3020
import Draft.Core.GateRowsData.BicliqueRectangle3021
import Draft.Core.GateRowsData.BicliqueRectangle3040
import Draft.Core.GateRowsData.BicliqueRectangle3186
import Draft.Core.GateRowsData.BicliqueRectangle3245
import Draft.Core.GateRowsData.BicliqueRectangle3331

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels5

open K33_0Traces5 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r001041421,GateStar.Bank.r004042120,GateStar.Bank.r024000412,GateStar.Bank.r002040421,GateStar.Bank.r004011412,GateStar.Bank.r133344514,GateStar.Bank.r004011142,GateStar.Bank.r002040124,GateStar.Bank.r133323435,GateStar.Bank.r004050210,GateStar.Bank.r004050111,GateStar.Bank.r004050210,GateStar.Bank.r004011510,GateStar.Bank.r004110150,GateStar.Bank.r001140105,GateStar.Bank.r233335414,GateStar.Bank.r001050412,GateStar.Bank.r004051210,GateStar.Bank.r004051111,GateStar.Bank.r015000421,GateStar.Bank.r001140502,GateStar.Bank.r025000411,GateStar.Bank.r133335424,GateStar.Bank.r004011511,GateStar.Bank.r133344424,GateStar.Bank.r133434442,GateStar.Bank.r133335442,GateStar.Bank.r001050421,GateStar.Bank.r133344523,GateStar.Bank.r015000412,GateStar.Bank.r024300111,GateStar.Bank.r011103140,GateStar.Bank.r013410111,GateStar.Bank.r013410201,GateStar.Bank.r035313444,GateStar.Bank.r013410102,GateStar.Bank.r013410102,GateStar.Bank.r035313543,GateStar.Bank.r345033415,GateStar.Bank.r013140111,GateStar.Bank.r034341454,GateStar.Bank.r013140121,GateStar.Bank.r034341553,GateStar.Bank.r034341544,GateStar.Bank.r035343415,GateStar.Bank.r144303444,GateStar.Bank.r114030211,GateStar.Bank.r111003241,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels5
