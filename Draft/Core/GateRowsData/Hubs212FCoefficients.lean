module

public import Draft.Core.GateRowsData.Hubs212F
public import Draft.Core.GateRowsData.P1FW49
public import Draft.Core.GateRowsData.P2FW1
public import Draft.Core.GateRowsData.P2FW686

@[expose] public section

/-! # The three coefficient arrays of a signed star -/

namespace Seven.GateStar.Hubs212F

def projected : Projection := ⟨P2FW686.weights,P1FW49.weights,P2FW1.weights⟩
theorem fits : projected.Matches ⟨2,1,2⟩ false :=
  ⟨P2FW686.correct,P1FW49.correct,P2FW1.correct⟩

end Seven.GateStar.Hubs212F
