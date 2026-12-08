import Draft.Core.GateRowsData.Hubs512F
import Draft.Core.GateRowsData.P1FW49
import Draft.Core.GateRowsData.P2FW1
import Draft.Core.GateRowsData.P5FW686

/-! # The three coefficient arrays of a signed star -/

namespace Seven.GateStar.Hubs512F

def projected : Projection := ⟨P5FW686.weights,P1FW49.weights,P2FW1.weights⟩
theorem fits : projected.Matches ⟨5,1,2⟩ false :=
  ⟨P5FW686.correct,P1FW49.correct,P2FW1.correct⟩

end Seven.GateStar.Hubs512F
