module

public import Draft.Core.GateRowsData.Hubs512F
public import Draft.Core.GateRowsData.P1FW49
public import Draft.Core.GateRowsData.P2FW1
public import Draft.Core.GateRowsData.P5FW686

@[expose] public section

/-! # The three coefficient arrays of a signed star -/

namespace Seven.GateStar.Hubs512F

def projected : Projection := ⟨P5FW686.weights,P1FW49.weights,P2FW1.weights⟩
theorem fits : projected.Matches ⟨5,1,2⟩ false :=
  ⟨P5FW686.correct,P1FW49.correct,P2FW1.correct⟩

end Seven.GateStar.Hubs512F
