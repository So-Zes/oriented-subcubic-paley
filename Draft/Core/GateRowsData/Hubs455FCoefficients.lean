import Draft.Core.GateRowsData.Hubs455F
import Draft.Core.GateRowsData.P4FW2401
import Draft.Core.GateRowsData.P5FW1
import Draft.Core.GateRowsData.P5FW49

/-! # The three coefficient arrays of a signed star -/

namespace Seven.GateStar.Hubs455F

def projected : Projection := ⟨P4FW2401.weights,P5FW49.weights,P5FW1.weights⟩
theorem fits : projected.Matches ⟨4,5,5⟩ false :=
  ⟨P4FW2401.correct,P5FW49.correct,P5FW1.correct⟩

end Seven.GateStar.Hubs455F
