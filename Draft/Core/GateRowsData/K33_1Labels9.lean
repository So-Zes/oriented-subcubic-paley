import Draft.Core.GateRowsData.K33_1Traces9
import Draft.Core.GateRowsData.BicliqueRectangle222
import Draft.Core.GateRowsData.BicliqueRectangle237
import Draft.Core.GateRowsData.BicliqueRectangle250
import Draft.Core.GateRowsData.BicliqueRectangle262
import Draft.Core.GateRowsData.BicliqueRectangle319
import Draft.Core.GateRowsData.BicliqueRectangle324
import Draft.Core.GateRowsData.BicliqueRectangle402
import Draft.Core.GateRowsData.BicliqueRectangle403
import Draft.Core.GateRowsData.BicliqueRectangle411
import Draft.Core.GateRowsData.BicliqueRectangle507
import Draft.Core.GateRowsData.BicliqueRectangle511
import Draft.Core.GateRowsData.BicliqueRectangle812
import Draft.Core.GateRowsData.BicliqueRectangle815
import Draft.Core.GateRowsData.BicliqueRectangle873
import Draft.Core.GateRowsData.BicliqueRectangle1086
import Draft.Core.GateRowsData.BicliqueRectangle1087
import Draft.Core.GateRowsData.BicliqueRectangle1100
import Draft.Core.GateRowsData.BicliqueRectangle1239
import Draft.Core.GateRowsData.BicliqueRectangle1388
import Draft.Core.GateRowsData.BicliqueRectangle1421
import Draft.Core.GateRowsData.BicliqueRectangle1426
import Draft.Core.GateRowsData.BicliqueRectangle1496
import Draft.Core.GateRowsData.BicliqueRectangle1688
import Draft.Core.GateRowsData.BicliqueRectangle1703
import Draft.Core.GateRowsData.BicliqueRectangle1707
import Draft.Core.GateRowsData.BicliqueRectangle1876
import Draft.Core.GateRowsData.BicliqueRectangle1973
import Draft.Core.GateRowsData.BicliqueRectangle1974
import Draft.Core.GateRowsData.BicliqueRectangle2036
import Draft.Core.GateRowsData.BicliqueRectangle2350
import Draft.Core.GateRowsData.BicliqueRectangle2440
import Draft.Core.GateRowsData.BicliqueRectangle2442
import Draft.Core.GateRowsData.BicliqueRectangle2471
import Draft.Core.GateRowsData.BicliqueRectangle2472
import Draft.Core.GateRowsData.BicliqueRectangle2474
import Draft.Core.GateRowsData.BicliqueRectangle2476
import Draft.Core.GateRowsData.BicliqueRectangle2506
import Draft.Core.GateRowsData.BicliqueRectangle2507
import Draft.Core.GateRowsData.BicliqueRectangle2625
import Draft.Core.GateRowsData.BicliqueRectangle2629
import Draft.Core.GateRowsData.BicliqueRectangle2660
import Draft.Core.GateRowsData.BicliqueRectangle2661
import Draft.Core.GateRowsData.BicliqueRectangle2782
import Draft.Core.GateRowsData.BicliqueRectangle2864
import Draft.Core.GateRowsData.BicliqueRectangle2887
import Draft.Core.GateRowsData.BicliqueRectangle2905
import Draft.Core.GateRowsData.BicliqueRectangle3184
import Draft.Core.GateRowsData.BicliqueRectangle3358

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_1Labels9

open K33_1Traces9 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r144003211,GateStar.Bank.r034443114,GateStar.Bank.r013111414,GateStar.Bank.r035443114,GateStar.Bank.r111003244,GateStar.Bank.r034443115,GateStar.Bank.r013404211,GateStar.Bank.r002143240,GateStar.Bank.r114033454,GateStar.Bank.r034453114,GateStar.Bank.r345303511,GateStar.Bank.r011401413,GateStar.Bank.r014413435,GateStar.Bank.r014134120,GateStar.Bank.r034443141,GateStar.Bank.r034453141,GateStar.Bank.r001113144,GateStar.Bank.r014134111,GateStar.Bank.r001123414,GateStar.Bank.r034443151,GateStar.Bank.r001113244,GateStar.Bank.r013044111,GateStar.Bank.r034131454,GateStar.Bank.r001143141,GateStar.Bank.r011413411,GateStar.Bank.r002143141,GateStar.Bank.r011013144,GateStar.Bank.r013111144,GateStar.Bank.r011113144,GateStar.Bank.r034434151,GateStar.Bank.r001341142,GateStar.Bank.r001143241,GateStar.Bank.r001134214,GateStar.Bank.r002341240,GateStar.Bank.r011404213,GateStar.Bank.r113343505,GateStar.Bank.r035443141,GateStar.Bank.r001123144,GateStar.Bank.r035433151,GateStar.Bank.r001341241,GateStar.Bank.r001143142,GateStar.Bank.r001134124,GateStar.Bank.r005134210,GateStar.Bank.r005134120,GateStar.Bank.r012030541,GateStar.Bank.r034434124,GateStar.Bank.r035433124,GateStar.Bank.r045030211,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[9]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_1Labels9
