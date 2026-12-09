module

public import Draft.Core.GateRowsData.K33_1Traces13
public import Draft.Core.GateRowsData.BicliqueRectangle98
public import Draft.Core.GateRowsData.BicliqueRectangle114
public import Draft.Core.GateRowsData.BicliqueRectangle128
public import Draft.Core.GateRowsData.BicliqueRectangle131
public import Draft.Core.GateRowsData.BicliqueRectangle133
public import Draft.Core.GateRowsData.BicliqueRectangle134
public import Draft.Core.GateRowsData.BicliqueRectangle138
public import Draft.Core.GateRowsData.BicliqueRectangle141
public import Draft.Core.GateRowsData.BicliqueRectangle350
public import Draft.Core.GateRowsData.BicliqueRectangle369
public import Draft.Core.GateRowsData.BicliqueRectangle386
public import Draft.Core.GateRowsData.BicliqueRectangle391
public import Draft.Core.GateRowsData.BicliqueRectangle491
public import Draft.Core.GateRowsData.BicliqueRectangle499
public import Draft.Core.GateRowsData.BicliqueRectangle533
public import Draft.Core.GateRowsData.BicliqueRectangle534
public import Draft.Core.GateRowsData.BicliqueRectangle540
public import Draft.Core.GateRowsData.BicliqueRectangle673
public import Draft.Core.GateRowsData.BicliqueRectangle791
public import Draft.Core.GateRowsData.BicliqueRectangle804
public import Draft.Core.GateRowsData.BicliqueRectangle881
public import Draft.Core.GateRowsData.BicliqueRectangle884
public import Draft.Core.GateRowsData.BicliqueRectangle980
public import Draft.Core.GateRowsData.BicliqueRectangle1065
public import Draft.Core.GateRowsData.BicliqueRectangle1066
public import Draft.Core.GateRowsData.BicliqueRectangle1419
public import Draft.Core.GateRowsData.BicliqueRectangle1422
public import Draft.Core.GateRowsData.BicliqueRectangle2032
public import Draft.Core.GateRowsData.BicliqueRectangle2034
public import Draft.Core.GateRowsData.BicliqueRectangle2262
public import Draft.Core.GateRowsData.BicliqueRectangle2870
public import Draft.Core.GateRowsData.BicliqueRectangle2898
public import Draft.Core.GateRowsData.BicliqueRectangle2907
public import Draft.Core.GateRowsData.BicliqueRectangle2909
public import Draft.Core.GateRowsData.BicliqueRectangle2989
public import Draft.Core.GateRowsData.BicliqueRectangle2993
public import Draft.Core.GateRowsData.BicliqueRectangle3010
public import Draft.Core.GateRowsData.BicliqueRectangle3022
public import Draft.Core.GateRowsData.BicliqueRectangle3023
public import Draft.Core.GateRowsData.BicliqueRectangle3062
public import Draft.Core.GateRowsData.BicliqueRectangle3067
public import Draft.Core.GateRowsData.BicliqueRectangle3181

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_1Labels13

open K33_1Traces13 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r014404210,GateStar.Bank.r133344114,GateStar.Bank.r133345114,GateStar.Bank.r134343114,GateStar.Bank.r014404111,GateStar.Bank.r001240144,GateStar.Bank.r004110244,GateStar.Bank.r001140244,GateStar.Bank.r113133355,GateStar.Bank.r014404210,GateStar.Bank.r002044240,GateStar.Bank.r133345141,GateStar.Bank.r002140144,GateStar.Bank.r133335151,GateStar.Bank.r001440141,GateStar.Bank.r002440141,GateStar.Bank.r001440142,GateStar.Bank.r001140441,GateStar.Bank.r002140441,GateStar.Bank.r114333144,GateStar.Bank.r001141441,GateStar.Bank.r144000214,GateStar.Bank.r134343151,GateStar.Bank.r114000244,GateStar.Bank.r001440141,GateStar.Bank.r002440141,GateStar.Bank.r001044141,GateStar.Bank.r011404411,GateStar.Bank.r001044241,GateStar.Bank.r001044114,GateStar.Bank.r011404114,GateStar.Bank.r001141144,GateStar.Bank.r001041244,GateStar.Bank.r001440142,GateStar.Bank.r001044241,GateStar.Bank.r001044214,GateStar.Bank.r002440240,GateStar.Bank.r001440241,GateStar.Bank.r001240441,GateStar.Bank.r114333154,GateStar.Bank.r024000244,GateStar.Bank.r001440241,GateStar.Bank.r001044142,GateStar.Bank.r001044124,GateStar.Bank.r005044210,GateStar.Bank.r005044120,GateStar.Bank.r133335124,GateStar.Bank.r001041541,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[9]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_1Labels13
