module

public import Draft.Core.GateRowsData.Hubs251F
public import Draft.Core.GateRowsData.P1FW1
public import Draft.Core.GateRowsData.P2FW686
public import Draft.Core.GateRowsData.P5FW14

@[expose] public section

/-! # The three coefficient arrays of a signed star -/

namespace Seven.GateStar.Hubs251F

def projected : Projection := ⟨P2FW686.weights,P5FW14.weights,P1FW1.weights⟩
theorem fits : projected.Matches ⟨2,5,1⟩ false :=
  ⟨P2FW686.correct,P5FW14.correct,P1FW1.correct⟩

end Seven.GateStar.Hubs251F
