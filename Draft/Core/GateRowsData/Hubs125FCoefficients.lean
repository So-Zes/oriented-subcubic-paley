module

public import Draft.Core.GateRowsData.Hubs125F
public import Draft.Core.GateRowsData.P1FW2401
public import Draft.Core.GateRowsData.P2FW49
public import Draft.Core.GateRowsData.P5FW1

@[expose] public section

/-! # The three coefficient arrays of a signed star -/

namespace Seven.GateStar.Hubs125F

def projected : Projection := ⟨P1FW2401.weights,P2FW49.weights,P5FW1.weights⟩
theorem fits : projected.Matches ⟨1,2,5⟩ false :=
  ⟨P1FW2401.correct,P2FW49.correct,P5FW1.correct⟩

end Seven.GateStar.Hubs125F
