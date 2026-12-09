module

public import Draft.Core.GateRowsData.K33_1Traces9
public import Draft.Core.GateRowsData.BicliqueRectangle222
public import Draft.Core.GateRowsData.BicliqueRectangle237
public import Draft.Core.GateRowsData.BicliqueRectangle250
public import Draft.Core.GateRowsData.BicliqueRectangle262
public import Draft.Core.GateRowsData.BicliqueRectangle319
public import Draft.Core.GateRowsData.BicliqueRectangle324
public import Draft.Core.GateRowsData.BicliqueRectangle402
public import Draft.Core.GateRowsData.BicliqueRectangle403
public import Draft.Core.GateRowsData.BicliqueRectangle411
public import Draft.Core.GateRowsData.BicliqueRectangle507
public import Draft.Core.GateRowsData.BicliqueRectangle511
public import Draft.Core.GateRowsData.BicliqueRectangle812
public import Draft.Core.GateRowsData.BicliqueRectangle815
public import Draft.Core.GateRowsData.BicliqueRectangle873
public import Draft.Core.GateRowsData.BicliqueRectangle1086
public import Draft.Core.GateRowsData.BicliqueRectangle1087
public import Draft.Core.GateRowsData.BicliqueRectangle1100
public import Draft.Core.GateRowsData.BicliqueRectangle1239
public import Draft.Core.GateRowsData.BicliqueRectangle1388
public import Draft.Core.GateRowsData.BicliqueRectangle1421
public import Draft.Core.GateRowsData.BicliqueRectangle1426
public import Draft.Core.GateRowsData.BicliqueRectangle1496
public import Draft.Core.GateRowsData.BicliqueRectangle1688
public import Draft.Core.GateRowsData.BicliqueRectangle1703
public import Draft.Core.GateRowsData.BicliqueRectangle1707
public import Draft.Core.GateRowsData.BicliqueRectangle1876
public import Draft.Core.GateRowsData.BicliqueRectangle1973
public import Draft.Core.GateRowsData.BicliqueRectangle1974
public import Draft.Core.GateRowsData.BicliqueRectangle2036
public import Draft.Core.GateRowsData.BicliqueRectangle2350
public import Draft.Core.GateRowsData.BicliqueRectangle2440
public import Draft.Core.GateRowsData.BicliqueRectangle2442
public import Draft.Core.GateRowsData.BicliqueRectangle2471
public import Draft.Core.GateRowsData.BicliqueRectangle2472
public import Draft.Core.GateRowsData.BicliqueRectangle2474
public import Draft.Core.GateRowsData.BicliqueRectangle2476
public import Draft.Core.GateRowsData.BicliqueRectangle2506
public import Draft.Core.GateRowsData.BicliqueRectangle2507
public import Draft.Core.GateRowsData.BicliqueRectangle2625
public import Draft.Core.GateRowsData.BicliqueRectangle2629
public import Draft.Core.GateRowsData.BicliqueRectangle2660
public import Draft.Core.GateRowsData.BicliqueRectangle2661
public import Draft.Core.GateRowsData.BicliqueRectangle2782
public import Draft.Core.GateRowsData.BicliqueRectangle2864
public import Draft.Core.GateRowsData.BicliqueRectangle2887
public import Draft.Core.GateRowsData.BicliqueRectangle2905
public import Draft.Core.GateRowsData.BicliqueRectangle3184
public import Draft.Core.GateRowsData.BicliqueRectangle3358

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_1Labels9

open K33_1Traces9 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r144003211,GateStar.Bank.r034443114,GateStar.Bank.r013111414,GateStar.Bank.r035443114,GateStar.Bank.r111003244,GateStar.Bank.r034443115,GateStar.Bank.r013404211,GateStar.Bank.r002143240,GateStar.Bank.r114033454,GateStar.Bank.r034453114,GateStar.Bank.r345303511,GateStar.Bank.r011401413,GateStar.Bank.r014413435,GateStar.Bank.r014134120,GateStar.Bank.r034443141,GateStar.Bank.r034453141,GateStar.Bank.r001113144,GateStar.Bank.r014134111,GateStar.Bank.r001123414,GateStar.Bank.r034443151,GateStar.Bank.r001113244,GateStar.Bank.r013044111,GateStar.Bank.r034131454,GateStar.Bank.r001143141,GateStar.Bank.r011413411,GateStar.Bank.r002143141,GateStar.Bank.r011013144,GateStar.Bank.r013111144,GateStar.Bank.r011113144,GateStar.Bank.r034434151,GateStar.Bank.r001341142,GateStar.Bank.r001143241,GateStar.Bank.r001134214,GateStar.Bank.r002341240,GateStar.Bank.r011404213,GateStar.Bank.r113343505,GateStar.Bank.r035443141,GateStar.Bank.r001123144,GateStar.Bank.r035433151,GateStar.Bank.r001341241,GateStar.Bank.r001143142,GateStar.Bank.r001134124,GateStar.Bank.r005134210,GateStar.Bank.r005134120,GateStar.Bank.r012030541,GateStar.Bank.r034434124,GateStar.Bank.r035433124,GateStar.Bank.r045030211,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[9]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_1Labels9
