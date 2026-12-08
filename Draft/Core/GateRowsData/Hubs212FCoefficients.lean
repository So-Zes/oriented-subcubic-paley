import Draft.Core.GateRowsData.Hubs212F
import Draft.Core.GateRowsData.P1FW49
import Draft.Core.GateRowsData.P2FW1
import Draft.Core.GateRowsData.P2FW686

/-! # The three coefficient arrays of a signed star -/

namespace Seven.GateStar.Hubs212F

def projected : Projection := ⟨P2FW686.weights,P1FW49.weights,P2FW1.weights⟩
theorem fits : projected.Matches ⟨2,1,2⟩ false :=
  ⟨P2FW686.correct,P1FW49.correct,P2FW1.correct⟩

end Seven.GateStar.Hubs212F
