module

public import Draft.Core.GateRowsData.K33_0Traces5
public import Draft.Core.GateRowsData.BicliqueRectangle104
public import Draft.Core.GateRowsData.BicliqueRectangle166
public import Draft.Core.GateRowsData.BicliqueRectangle167
public import Draft.Core.GateRowsData.BicliqueRectangle333
public import Draft.Core.GateRowsData.BicliqueRectangle374
public import Draft.Core.GateRowsData.BicliqueRectangle618
public import Draft.Core.GateRowsData.BicliqueRectangle634
public import Draft.Core.GateRowsData.BicliqueRectangle887
public import Draft.Core.GateRowsData.BicliqueRectangle901
public import Draft.Core.GateRowsData.BicliqueRectangle909
public import Draft.Core.GateRowsData.BicliqueRectangle910
public import Draft.Core.GateRowsData.BicliqueRectangle925
public import Draft.Core.GateRowsData.BicliqueRectangle941
public import Draft.Core.GateRowsData.BicliqueRectangle943
public import Draft.Core.GateRowsData.BicliqueRectangle944
public import Draft.Core.GateRowsData.BicliqueRectangle945
public import Draft.Core.GateRowsData.BicliqueRectangle969
public import Draft.Core.GateRowsData.BicliqueRectangle1174
public import Draft.Core.GateRowsData.BicliqueRectangle1748
public import Draft.Core.GateRowsData.BicliqueRectangle1750
public import Draft.Core.GateRowsData.BicliqueRectangle1888
public import Draft.Core.GateRowsData.BicliqueRectangle1889
public import Draft.Core.GateRowsData.BicliqueRectangle1890
public import Draft.Core.GateRowsData.BicliqueRectangle2072
public import Draft.Core.GateRowsData.BicliqueRectangle2075
public import Draft.Core.GateRowsData.BicliqueRectangle2269
public import Draft.Core.GateRowsData.BicliqueRectangle2289
public import Draft.Core.GateRowsData.BicliqueRectangle2323
public import Draft.Core.GateRowsData.BicliqueRectangle2358
public import Draft.Core.GateRowsData.BicliqueRectangle2360
public import Draft.Core.GateRowsData.BicliqueRectangle2361
public import Draft.Core.GateRowsData.BicliqueRectangle2577
public import Draft.Core.GateRowsData.BicliqueRectangle2578
public import Draft.Core.GateRowsData.BicliqueRectangle2592
public import Draft.Core.GateRowsData.BicliqueRectangle2863
public import Draft.Core.GateRowsData.BicliqueRectangle2902
public import Draft.Core.GateRowsData.BicliqueRectangle2984
public import Draft.Core.GateRowsData.BicliqueRectangle3001
public import Draft.Core.GateRowsData.BicliqueRectangle3003
public import Draft.Core.GateRowsData.BicliqueRectangle3018
public import Draft.Core.GateRowsData.BicliqueRectangle3020
public import Draft.Core.GateRowsData.BicliqueRectangle3021
public import Draft.Core.GateRowsData.BicliqueRectangle3040
public import Draft.Core.GateRowsData.BicliqueRectangle3186
public import Draft.Core.GateRowsData.BicliqueRectangle3245
public import Draft.Core.GateRowsData.BicliqueRectangle3331

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels5

open K33_0Traces5 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r001041421,GateStar.Bank.r004042120,GateStar.Bank.r024000412,GateStar.Bank.r002040421,GateStar.Bank.r004011412,GateStar.Bank.r133344514,GateStar.Bank.r004011142,GateStar.Bank.r002040124,GateStar.Bank.r133323435,GateStar.Bank.r004050210,GateStar.Bank.r004050111,GateStar.Bank.r004050210,GateStar.Bank.r004011510,GateStar.Bank.r004110150,GateStar.Bank.r001140105,GateStar.Bank.r233335414,GateStar.Bank.r001050412,GateStar.Bank.r004051210,GateStar.Bank.r004051111,GateStar.Bank.r015000421,GateStar.Bank.r001140502,GateStar.Bank.r025000411,GateStar.Bank.r133335424,GateStar.Bank.r004011511,GateStar.Bank.r133344424,GateStar.Bank.r133434442,GateStar.Bank.r133335442,GateStar.Bank.r001050421,GateStar.Bank.r133344523,GateStar.Bank.r015000412,GateStar.Bank.r024300111,GateStar.Bank.r011103140,GateStar.Bank.r013410111,GateStar.Bank.r013410201,GateStar.Bank.r035313444,GateStar.Bank.r013410102,GateStar.Bank.r013410102,GateStar.Bank.r035313543,GateStar.Bank.r345033415,GateStar.Bank.r013140111,GateStar.Bank.r034341454,GateStar.Bank.r013140121,GateStar.Bank.r034341553,GateStar.Bank.r034341544,GateStar.Bank.r035343415,GateStar.Bank.r144303444,GateStar.Bank.r114030211,GateStar.Bank.r111003241,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels5
