module

public import Draft.Core.GateRowsData.K33_1Traces25
public import Draft.Core.GateRowsData.BicliqueRectangle115
public import Draft.Core.GateRowsData.BicliqueRectangle154
public import Draft.Core.GateRowsData.BicliqueRectangle196
public import Draft.Core.GateRowsData.BicliqueRectangle332
public import Draft.Core.GateRowsData.BicliqueRectangle519
public import Draft.Core.GateRowsData.BicliqueRectangle2057
public import Draft.Core.GateRowsData.BicliqueRectangle2074
public import Draft.Core.GateRowsData.BicliqueRectangle2300
public import Draft.Core.GateRowsData.BicliqueRectangle2366
public import Draft.Core.GateRowsData.BicliqueRectangle2444
public import Draft.Core.GateRowsData.BicliqueRectangle2479
public import Draft.Core.GateRowsData.BicliqueRectangle2480
public import Draft.Core.GateRowsData.BicliqueRectangle2699
public import Draft.Core.GateRowsData.BicliqueRectangle2733
public import Draft.Core.GateRowsData.BicliqueRectangle2761
public import Draft.Core.GateRowsData.BicliqueRectangle2844
public import Draft.Core.GateRowsData.BicliqueRectangle2845
public import Draft.Core.GateRowsData.BicliqueRectangle3015
public import Draft.Core.GateRowsData.BicliqueRectangle3071
public import Draft.Core.GateRowsData.BicliqueRectangle3231

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_1Labels25

open K33_1Traces25 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r015000415,GateStar.Bank.r015000145,GateStar.Bank.r055003111,GateStar.Bank.r034344223,GateStar.Bank.r034434223,GateStar.Bank.r034443223,GateStar.Bank.r001350151,GateStar.Bank.r034443232,GateStar.Bank.r024333424,GateStar.Bank.r044334223,GateStar.Bank.r001053151,GateStar.Bank.r044433223,GateStar.Bank.r133344223,GateStar.Bank.r233334214,GateStar.Bank.r015000415,GateStar.Bank.r001041550,GateStar.Bank.r001140055,GateStar.Bank.r001050154,GateStar.Bank.r134343232,GateStar.Bank.r045000115,GateStar.Bank.r015000145,GateStar.Bank.r055000114,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[9]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_1Labels25
