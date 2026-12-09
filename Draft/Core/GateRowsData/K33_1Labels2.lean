module

public import Draft.Core.GateRowsData.K33_1Traces2
public import Draft.Core.GateRowsData.BicliqueRectangle326
public import Draft.Core.GateRowsData.BicliqueRectangle338
public import Draft.Core.GateRowsData.BicliqueRectangle348
public import Draft.Core.GateRowsData.BicliqueRectangle367
public import Draft.Core.GateRowsData.BicliqueRectangle514
public import Draft.Core.GateRowsData.BicliqueRectangle525
public import Draft.Core.GateRowsData.BicliqueRectangle626
public import Draft.Core.GateRowsData.BicliqueRectangle664
public import Draft.Core.GateRowsData.BicliqueRectangle869
public import Draft.Core.GateRowsData.BicliqueRectangle871
public import Draft.Core.GateRowsData.BicliqueRectangle948
public import Draft.Core.GateRowsData.BicliqueRectangle979
public import Draft.Core.GateRowsData.BicliqueRectangle1007
public import Draft.Core.GateRowsData.BicliqueRectangle1008
public import Draft.Core.GateRowsData.BicliqueRectangle1022
public import Draft.Core.GateRowsData.BicliqueRectangle1024
public import Draft.Core.GateRowsData.BicliqueRectangle1027
public import Draft.Core.GateRowsData.BicliqueRectangle1043
public import Draft.Core.GateRowsData.BicliqueRectangle1048
public import Draft.Core.GateRowsData.BicliqueRectangle1054
public import Draft.Core.GateRowsData.BicliqueRectangle1059
public import Draft.Core.GateRowsData.BicliqueRectangle1060
public import Draft.Core.GateRowsData.BicliqueRectangle1061
public import Draft.Core.GateRowsData.BicliqueRectangle1088
public import Draft.Core.GateRowsData.BicliqueRectangle1152
public import Draft.Core.GateRowsData.BicliqueRectangle1153
public import Draft.Core.GateRowsData.BicliqueRectangle1358
public import Draft.Core.GateRowsData.BicliqueRectangle1359
public import Draft.Core.GateRowsData.BicliqueRectangle1396
public import Draft.Core.GateRowsData.BicliqueRectangle1397
public import Draft.Core.GateRowsData.BicliqueRectangle1399
public import Draft.Core.GateRowsData.BicliqueRectangle1400
public import Draft.Core.GateRowsData.BicliqueRectangle1695
public import Draft.Core.GateRowsData.BicliqueRectangle1744
public import Draft.Core.GateRowsData.BicliqueRectangle1745
public import Draft.Core.GateRowsData.BicliqueRectangle1758
public import Draft.Core.GateRowsData.BicliqueRectangle1845
public import Draft.Core.GateRowsData.BicliqueRectangle1846
public import Draft.Core.GateRowsData.BicliqueRectangle1897
public import Draft.Core.GateRowsData.BicliqueRectangle1907
public import Draft.Core.GateRowsData.BicliqueRectangle1925
public import Draft.Core.GateRowsData.BicliqueRectangle1954
public import Draft.Core.GateRowsData.BicliqueRectangle2102
public import Draft.Core.GateRowsData.BicliqueRectangle2290
public import Draft.Core.GateRowsData.BicliqueRectangle2297
public import Draft.Core.GateRowsData.BicliqueRectangle3318

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_1Labels2

open K33_1Traces2 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r013044534,GateStar.Bank.r005343144,GateStar.Bank.r345030144,GateStar.Bank.r004143354,GateStar.Bank.r004353144,GateStar.Bank.r002043213,GateStar.Bank.r004344153,GateStar.Bank.r011304410,GateStar.Bank.r013134345,GateStar.Bank.r013344135,GateStar.Bank.r011403014,GateStar.Bank.r004143210,GateStar.Bank.r011034140,GateStar.Bank.r013134444,GateStar.Bank.r001134240,GateStar.Bank.r004110243,GateStar.Bank.r001140234,GateStar.Bank.r013344135,GateStar.Bank.r004143120,GateStar.Bank.r013443135,GateStar.Bank.r002040234,GateStar.Bank.r002340411,GateStar.Bank.r011403104,GateStar.Bank.r013143435,GateStar.Bank.r014043111,GateStar.Bank.r001140432,GateStar.Bank.r015333144,GateStar.Bank.r002340411,GateStar.Bank.r011304411,GateStar.Bank.r013434144,GateStar.Bank.r011034141,GateStar.Bank.r013533144,GateStar.Bank.r001341420,GateStar.Bank.r005043210,GateStar.Bank.r005043201,GateStar.Bank.r005043111,GateStar.Bank.r004053210,GateStar.Bank.r013344234,GateStar.Bank.r011403015,GateStar.Bank.r001140135,GateStar.Bank.r002340510,GateStar.Bank.r001350411,GateStar.Bank.r011403105,GateStar.Bank.r024333144,GateStar.Bank.r024303111,GateStar.Bank.r004134443,GateStar.Bank.r004134444,GateStar.Bank.r004443135,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[9]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_1Labels2
