module

public import Draft.Core.GateRowsData.K33_0Traces10
public import Draft.Core.GateRowsData.BicliqueRectangle28
public import Draft.Core.GateRowsData.BicliqueRectangle32
public import Draft.Core.GateRowsData.BicliqueRectangle69
public import Draft.Core.GateRowsData.BicliqueRectangle238
public import Draft.Core.GateRowsData.BicliqueRectangle265
public import Draft.Core.GateRowsData.BicliqueRectangle329
public import Draft.Core.GateRowsData.BicliqueRectangle333
public import Draft.Core.GateRowsData.BicliqueRectangle335
public import Draft.Core.GateRowsData.BicliqueRectangle374
public import Draft.Core.GateRowsData.BicliqueRectangle581
public import Draft.Core.GateRowsData.BicliqueRectangle909
public import Draft.Core.GateRowsData.BicliqueRectangle941
public import Draft.Core.GateRowsData.BicliqueRectangle943
public import Draft.Core.GateRowsData.BicliqueRectangle944
public import Draft.Core.GateRowsData.BicliqueRectangle945
public import Draft.Core.GateRowsData.BicliqueRectangle969
public import Draft.Core.GateRowsData.BicliqueRectangle1067
public import Draft.Core.GateRowsData.BicliqueRectangle1167
public import Draft.Core.GateRowsData.BicliqueRectangle1218
public import Draft.Core.GateRowsData.BicliqueRectangle1277
public import Draft.Core.GateRowsData.BicliqueRectangle1314
public import Draft.Core.GateRowsData.BicliqueRectangle1322
public import Draft.Core.GateRowsData.BicliqueRectangle1341
public import Draft.Core.GateRowsData.BicliqueRectangle1383
public import Draft.Core.GateRowsData.BicliqueRectangle1601
public import Draft.Core.GateRowsData.BicliqueRectangle1912
public import Draft.Core.GateRowsData.BicliqueRectangle2072
public import Draft.Core.GateRowsData.BicliqueRectangle2075
public import Draft.Core.GateRowsData.BicliqueRectangle2079
public import Draft.Core.GateRowsData.BicliqueRectangle2083
public import Draft.Core.GateRowsData.BicliqueRectangle2084
public import Draft.Core.GateRowsData.BicliqueRectangle2086
public import Draft.Core.GateRowsData.BicliqueRectangle2326
public import Draft.Core.GateRowsData.BicliqueRectangle2403
public import Draft.Core.GateRowsData.BicliqueRectangle2486
public import Draft.Core.GateRowsData.BicliqueRectangle2593
public import Draft.Core.GateRowsData.BicliqueRectangle3018
public import Draft.Core.GateRowsData.BicliqueRectangle3021
public import Draft.Core.GateRowsData.BicliqueRectangle3040
public import Draft.Core.GateRowsData.BicliqueRectangle3233
public import Draft.Core.GateRowsData.BicliqueRectangle3239
public import Draft.Core.GateRowsData.BicliqueRectangle3294
public import Draft.Core.GateRowsData.BicliqueRectangle3332
public import Draft.Core.GateRowsData.BicliqueRectangle3334
public import Draft.Core.GateRowsData.BicliqueRectangle3356
public import Draft.Core.GateRowsData.BicliqueRectangle3375
public import Draft.Core.GateRowsData.BicliqueRectangle3388

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels10

open K33_0Traces10 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r001023510,GateStar.Bank.r345033424,GateStar.Bank.r012301150,GateStar.Bank.r011301151,GateStar.Bank.r011302150,GateStar.Bank.r035343424,GateStar.Bank.r015030211,GateStar.Bank.r444033424,GateStar.Bank.r013501111,GateStar.Bank.r034443424,GateStar.Bank.r011203051,GateStar.Bank.r015030121,GateStar.Bank.r345330424,GateStar.Bank.r001123510,GateStar.Bank.r011301250,GateStar.Bank.r025030111,GateStar.Bank.r011103052,GateStar.Bank.r004050210,GateStar.Bank.r004110150,GateStar.Bank.r004011510,GateStar.Bank.r001140105,GateStar.Bank.r004050111,GateStar.Bank.r001140105,GateStar.Bank.r001014510,GateStar.Bank.r004051210,GateStar.Bank.r133344424,GateStar.Bank.r011401150,GateStar.Bank.r001140115,GateStar.Bank.r002014150,GateStar.Bank.r004051111,GateStar.Bank.r133434442,GateStar.Bank.r234343414,GateStar.Bank.r015000421,GateStar.Bank.r133344523,GateStar.Bank.r001140025,GateStar.Bank.r015000412,GateStar.Bank.r233334324,GateStar.Bank.r005110051,GateStar.Bank.r233334442,GateStar.Bank.r001015150,GateStar.Bank.r015000511,GateStar.Bank.r345033442,GateStar.Bank.r011103520,GateStar.Bank.r034353424,GateStar.Bank.r015030112,GateStar.Bank.r345303442,GateStar.Bank.r001113250,GateStar.Bank.r001140502,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels10
