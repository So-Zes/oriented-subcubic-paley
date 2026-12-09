module

public import Draft.Core.GateRowsData.K33_1Traces17
public import Draft.Core.GateRowsData.BicliqueRectangle15
public import Draft.Core.GateRowsData.BicliqueRectangle27
public import Draft.Core.GateRowsData.BicliqueRectangle98
public import Draft.Core.GateRowsData.BicliqueRectangle237
public import Draft.Core.GateRowsData.BicliqueRectangle283
public import Draft.Core.GateRowsData.BicliqueRectangle293
public import Draft.Core.GateRowsData.BicliqueRectangle350
public import Draft.Core.GateRowsData.BicliqueRectangle412
public import Draft.Core.GateRowsData.BicliqueRectangle415
public import Draft.Core.GateRowsData.BicliqueRectangle417
public import Draft.Core.GateRowsData.BicliqueRectangle509
public import Draft.Core.GateRowsData.BicliqueRectangle561
public import Draft.Core.GateRowsData.BicliqueRectangle813
public import Draft.Core.GateRowsData.BicliqueRectangle863
public import Draft.Core.GateRowsData.BicliqueRectangle872
public import Draft.Core.GateRowsData.BicliqueRectangle908
public import Draft.Core.GateRowsData.BicliqueRectangle929
public import Draft.Core.GateRowsData.BicliqueRectangle980
public import Draft.Core.GateRowsData.BicliqueRectangle1074
public import Draft.Core.GateRowsData.BicliqueRectangle1086
public import Draft.Core.GateRowsData.BicliqueRectangle1087
public import Draft.Core.GateRowsData.BicliqueRectangle1417
public import Draft.Core.GateRowsData.BicliqueRectangle1427
public import Draft.Core.GateRowsData.BicliqueRectangle1607
public import Draft.Core.GateRowsData.BicliqueRectangle1639
public import Draft.Core.GateRowsData.BicliqueRectangle1646
public import Draft.Core.GateRowsData.BicliqueRectangle1898
public import Draft.Core.GateRowsData.BicliqueRectangle1922
public import Draft.Core.GateRowsData.BicliqueRectangle2065
public import Draft.Core.GateRowsData.BicliqueRectangle2076
public import Draft.Core.GateRowsData.BicliqueRectangle2106
public import Draft.Core.GateRowsData.BicliqueRectangle2262
public import Draft.Core.GateRowsData.BicliqueRectangle2273
public import Draft.Core.GateRowsData.BicliqueRectangle2442
public import Draft.Core.GateRowsData.BicliqueRectangle2584
public import Draft.Core.GateRowsData.BicliqueRectangle2629
public import Draft.Core.GateRowsData.BicliqueRectangle2780
public import Draft.Core.GateRowsData.BicliqueRectangle2781
public import Draft.Core.GateRowsData.BicliqueRectangle2782
public import Draft.Core.GateRowsData.BicliqueRectangle2801
public import Draft.Core.GateRowsData.BicliqueRectangle2898
public import Draft.Core.GateRowsData.BicliqueRectangle2935
public import Draft.Core.GateRowsData.BicliqueRectangle2987
public import Draft.Core.GateRowsData.BicliqueRectangle2993
public import Draft.Core.GateRowsData.BicliqueRectangle3035
public import Draft.Core.GateRowsData.BicliqueRectangle3067
public import Draft.Core.GateRowsData.BicliqueRectangle3226
public import Draft.Core.GateRowsData.BicliqueRectangle3230

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_1Labels17

open K33_1Traces17 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r034434151,GateStar.Bank.r002013244,GateStar.Bank.r001131442,GateStar.Bank.r001131244,GateStar.Bank.r001113244,GateStar.Bank.r123000424,GateStar.Bank.r035343151,GateStar.Bank.r035433151,GateStar.Bank.r045333151,GateStar.Bank.r133335115,GateStar.Bank.r004110244,GateStar.Bank.r133335151,GateStar.Bank.r004011424,GateStar.Bank.r133434151,GateStar.Bank.r004044112,GateStar.Bank.r001140244,GateStar.Bank.r001014424,GateStar.Bank.r024000424,GateStar.Bank.r134343151,GateStar.Bank.r001041244,GateStar.Bank.r001014244,GateStar.Bank.r114000244,GateStar.Bank.r024000244,GateStar.Bank.r233334115,GateStar.Bank.r233334151,GateStar.Bank.r015000424,GateStar.Bank.r015000244,GateStar.Bank.r045030211,GateStar.Bank.r045030112,GateStar.Bank.r045030121,GateStar.Bank.r012301450,GateStar.Bank.r013434325,GateStar.Bank.r005134210,GateStar.Bank.r013504111,GateStar.Bank.r001143250,GateStar.Bank.r005110234,GateStar.Bank.r001150243,GateStar.Bank.r012403510,GateStar.Bank.r005134120,GateStar.Bank.r002143150,GateStar.Bank.r002340151,GateStar.Bank.r002341150,GateStar.Bank.r001341151,GateStar.Bank.r001150342,GateStar.Bank.r015333424,GateStar.Bank.r012430510,GateStar.Bank.r011403511,GateStar.Bank.r011413501,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[9]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_1Labels17
