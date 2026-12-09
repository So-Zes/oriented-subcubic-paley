module

public import Draft.Core.GateRowsData.Hubs215F
public import Draft.Core.GateRowsData.P1FW49
public import Draft.Core.GateRowsData.P2FW686
public import Draft.Core.GateRowsData.P5FW1

@[expose] public section

/-! # The three coefficient arrays of a signed star -/

namespace Seven.GateStar.Hubs215F

def projected : Projection := ⟨P2FW686.weights,P1FW49.weights,P5FW1.weights⟩
theorem fits : projected.Matches ⟨2,1,5⟩ false :=
  ⟨P2FW686.correct,P1FW49.correct,P5FW1.correct⟩

end Seven.GateStar.Hubs215F
