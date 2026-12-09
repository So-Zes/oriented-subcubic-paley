module

public import Draft.Core.GateRowsData.Hubs221F
public import Draft.Core.GateRowsData.P1FW1
public import Draft.Core.GateRowsData.P2FW14
public import Draft.Core.GateRowsData.P2FW686

@[expose] public section

/-! # The three coefficient arrays of a signed star -/

namespace Seven.GateStar.Hubs221F

def projected : Projection := ⟨P2FW686.weights,P2FW14.weights,P1FW1.weights⟩
theorem fits : projected.Matches ⟨2,2,1⟩ false :=
  ⟨P2FW686.correct,P2FW14.correct,P1FW1.correct⟩

end Seven.GateStar.Hubs221F
