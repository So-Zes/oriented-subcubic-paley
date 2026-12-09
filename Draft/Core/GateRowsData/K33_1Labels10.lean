module

public import Draft.Core.GateRowsData.K33_1Traces10
public import Draft.Core.GateRowsData.BicliqueRectangle206
public import Draft.Core.GateRowsData.BicliqueRectangle228
public import Draft.Core.GateRowsData.BicliqueRectangle254
public import Draft.Core.GateRowsData.BicliqueRectangle308
public import Draft.Core.GateRowsData.BicliqueRectangle317
public import Draft.Core.GateRowsData.BicliqueRectangle397
public import Draft.Core.GateRowsData.BicliqueRectangle405
public import Draft.Core.GateRowsData.BicliqueRectangle412
public import Draft.Core.GateRowsData.BicliqueRectangle509
public import Draft.Core.GateRowsData.BicliqueRectangle715
public import Draft.Core.GateRowsData.BicliqueRectangle768
public import Draft.Core.GateRowsData.BicliqueRectangle813
public import Draft.Core.GateRowsData.BicliqueRectangle872
public import Draft.Core.GateRowsData.BicliqueRectangle1141
public import Draft.Core.GateRowsData.BicliqueRectangle1243
public import Draft.Core.GateRowsData.BicliqueRectangle1289
public import Draft.Core.GateRowsData.BicliqueRectangle1346
public import Draft.Core.GateRowsData.BicliqueRectangle1427
public import Draft.Core.GateRowsData.BicliqueRectangle1504
public import Draft.Core.GateRowsData.BicliqueRectangle1521
public import Draft.Core.GateRowsData.BicliqueRectangle1524
public import Draft.Core.GateRowsData.BicliqueRectangle1613
public import Draft.Core.GateRowsData.BicliqueRectangle1733
public import Draft.Core.GateRowsData.BicliqueRectangle1736
public import Draft.Core.GateRowsData.BicliqueRectangle1740
public import Draft.Core.GateRowsData.BicliqueRectangle1783
public import Draft.Core.GateRowsData.BicliqueRectangle1822
public import Draft.Core.GateRowsData.BicliqueRectangle1878
public import Draft.Core.GateRowsData.BicliqueRectangle1885
public import Draft.Core.GateRowsData.BicliqueRectangle1922
public import Draft.Core.GateRowsData.BicliqueRectangle1997
public import Draft.Core.GateRowsData.BicliqueRectangle2013
public import Draft.Core.GateRowsData.BicliqueRectangle2095
public import Draft.Core.GateRowsData.BicliqueRectangle2098
public import Draft.Core.GateRowsData.BicliqueRectangle2100
public import Draft.Core.GateRowsData.BicliqueRectangle2146
public import Draft.Core.GateRowsData.BicliqueRectangle2192
public import Draft.Core.GateRowsData.BicliqueRectangle2334
public import Draft.Core.GateRowsData.BicliqueRectangle2343
public import Draft.Core.GateRowsData.BicliqueRectangle2473
public import Draft.Core.GateRowsData.BicliqueRectangle2475
public import Draft.Core.GateRowsData.BicliqueRectangle2627
public import Draft.Core.GateRowsData.BicliqueRectangle2780
public import Draft.Core.GateRowsData.BicliqueRectangle3257
public import Draft.Core.GateRowsData.BicliqueRectangle3353
public import Draft.Core.GateRowsData.BicliqueRectangle3385

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_1Labels10

open K33_1Traces10 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r013504111,GateStar.Bank.r002143150,GateStar.Bank.r444033124,GateStar.Bank.r034443124,GateStar.Bank.r045030112,GateStar.Bank.r001143250,GateStar.Bank.r345303412,GateStar.Bank.r002341150,GateStar.Bank.r011413501,GateStar.Bank.r001054213,GateStar.Bank.r034443142,GateStar.Bank.r001113154,GateStar.Bank.r001341151,GateStar.Bank.r001143151,GateStar.Bank.r001134115,GateStar.Bank.r014334523,GateStar.Bank.r001143052,GateStar.Bank.r035433142,GateStar.Bank.r015303445,GateStar.Bank.r015303544,GateStar.Bank.r234003112,GateStar.Bank.r023304112,GateStar.Bank.r013314112,GateStar.Bank.r015304543,GateStar.Bank.r234003112,GateStar.Bank.r012103234,GateStar.Bank.r014304553,GateStar.Bank.r013404355,GateStar.Bank.r012304123,GateStar.Bank.r013134202,GateStar.Bank.r013234111,GateStar.Bank.r012031243,GateStar.Bank.r012103324,GateStar.Bank.r002113234,GateStar.Bank.r034113112,GateStar.Bank.r002131243,GateStar.Bank.r013134112,GateStar.Bank.r011113234,GateStar.Bank.r002113234,GateStar.Bank.r013404553,GateStar.Bank.r013134022,GateStar.Bank.r011302423,GateStar.Bank.r011203324,GateStar.Bank.r011023234,GateStar.Bank.r023034112,GateStar.Bank.r001132243,GateStar.Bank.r001123234,GateStar.Bank.r034113535,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[9]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_1Labels10
