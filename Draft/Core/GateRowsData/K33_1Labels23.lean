module

public import Draft.Core.GateRowsData.K33_1Traces23
public import Draft.Core.GateRowsData.BicliqueRectangle91
public import Draft.Core.GateRowsData.BicliqueRectangle99
public import Draft.Core.GateRowsData.BicliqueRectangle109
public import Draft.Core.GateRowsData.BicliqueRectangle124
public import Draft.Core.GateRowsData.BicliqueRectangle143
public import Draft.Core.GateRowsData.BicliqueRectangle145
public import Draft.Core.GateRowsData.BicliqueRectangle195
public import Draft.Core.GateRowsData.BicliqueRectangle202
public import Draft.Core.GateRowsData.BicliqueRectangle205
public import Draft.Core.GateRowsData.BicliqueRectangle207
public import Draft.Core.GateRowsData.BicliqueRectangle311
public import Draft.Core.GateRowsData.BicliqueRectangle343
public import Draft.Core.GateRowsData.BicliqueRectangle358
public import Draft.Core.GateRowsData.BicliqueRectangle372
public import Draft.Core.GateRowsData.BicliqueRectangle426
public import Draft.Core.GateRowsData.BicliqueRectangle479
public import Draft.Core.GateRowsData.BicliqueRectangle494
public import Draft.Core.GateRowsData.BicliqueRectangle500
public import Draft.Core.GateRowsData.BicliqueRectangle518
public import Draft.Core.GateRowsData.BicliqueRectangle528
public import Draft.Core.GateRowsData.BicliqueRectangle542
public import Draft.Core.GateRowsData.BicliqueRectangle621
public import Draft.Core.GateRowsData.BicliqueRectangle637
public import Draft.Core.GateRowsData.BicliqueRectangle771
public import Draft.Core.GateRowsData.BicliqueRectangle797
public import Draft.Core.GateRowsData.BicliqueRectangle805
public import Draft.Core.GateRowsData.BicliqueRectangle875
public import Draft.Core.GateRowsData.BicliqueRectangle940
public import Draft.Core.GateRowsData.BicliqueRectangle968
public import Draft.Core.GateRowsData.BicliqueRectangle1248
public import Draft.Core.GateRowsData.BicliqueRectangle1395
public import Draft.Core.GateRowsData.BicliqueRectangle2219
public import Draft.Core.GateRowsData.BicliqueRectangle2244
public import Draft.Core.GateRowsData.BicliqueRectangle2247
public import Draft.Core.GateRowsData.BicliqueRectangle2254
public import Draft.Core.GateRowsData.BicliqueRectangle2271
public import Draft.Core.GateRowsData.BicliqueRectangle2299
public import Draft.Core.GateRowsData.BicliqueRectangle2302
public import Draft.Core.GateRowsData.BicliqueRectangle2328
public import Draft.Core.GateRowsData.BicliqueRectangle2974
public import Draft.Core.GateRowsData.BicliqueRectangle2977
public import Draft.Core.GateRowsData.BicliqueRectangle3192

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_1Labels23

open K33_1Traces23 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r002350141,GateStar.Bank.r001350142,GateStar.Bank.r002140351,GateStar.Bank.r001351141,GateStar.Bank.r024333415,GateStar.Bank.r001140352,GateStar.Bank.r025333414,GateStar.Bank.r002131450,GateStar.Bank.r023434414,GateStar.Bank.r001053241,GateStar.Bank.r011113405,GateStar.Bank.r001153141,GateStar.Bank.r001041253,GateStar.Bank.r001132450,GateStar.Bank.r023533414,GateStar.Bank.r001045213,GateStar.Bank.r023334514,GateStar.Bank.r001240351,GateStar.Bank.r024333514,GateStar.Bank.r001231450,GateStar.Bank.r001053142,GateStar.Bank.r001045123,GateStar.Bank.r004045210,GateStar.Bank.r001042450,GateStar.Bank.r002040451,GateStar.Bank.r001041451,GateStar.Bank.r024000415,GateStar.Bank.r004045210,GateStar.Bank.r011401540,GateStar.Bank.r001054240,GateStar.Bank.r004110145,GateStar.Bank.r001140154,GateStar.Bank.r001042450,GateStar.Bank.r001054240,GateStar.Bank.r002040154,GateStar.Bank.r002140450,GateStar.Bank.r001450141,GateStar.Bank.r123333415,GateStar.Bank.r001140451,GateStar.Bank.r144333214,GateStar.Bank.r001450141,GateStar.Bank.r001054141,GateStar.Bank.r001041154,GateStar.Bank.r123333415,GateStar.Bank.r001240450,GateStar.Bank.r123333514,GateStar.Bank.r024000145,GateStar.Bank.r123333514,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[9]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_1Labels23
