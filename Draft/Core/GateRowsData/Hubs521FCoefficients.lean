module

public import Draft.Core.GateRowsData.Hubs521F
public import Draft.Core.GateRowsData.P1FW1
public import Draft.Core.GateRowsData.P2FW14
public import Draft.Core.GateRowsData.P5FW686

@[expose] public section

/-! # The three coefficient arrays of a signed star -/

namespace Seven.GateStar.Hubs521F

def projected : Projection := ⟨P5FW686.weights,P2FW14.weights,P1FW1.weights⟩
theorem fits : projected.Matches ⟨5,2,1⟩ false :=
  ⟨P5FW686.correct,P2FW14.correct,P1FW1.correct⟩

end Seven.GateStar.Hubs521F
